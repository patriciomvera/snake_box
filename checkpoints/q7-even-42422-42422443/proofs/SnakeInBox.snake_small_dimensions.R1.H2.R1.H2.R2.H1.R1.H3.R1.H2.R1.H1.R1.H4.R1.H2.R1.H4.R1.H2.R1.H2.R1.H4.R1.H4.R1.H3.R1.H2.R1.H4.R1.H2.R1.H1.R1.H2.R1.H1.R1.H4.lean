import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s23510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080977171206242382) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 1080963973643681836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1794139) (lf 122606955855914) (lf 1794139) (lf 1794139)) (node (lf 8658067553) (lf 7748398213060121411620) (lf 8658067553) (lf 8658067553))) (node (node (lf 81000834017453136196747268) (lf 963853888912687128) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816619602099) (lf 9150566944242804670516) (lf 102816619602099) (lf 102816619602099)) (node (lf 942115) (lf 122610311299164) (lf 942115) (lf 942115)) (node (lf 3309863) (lf 93465468403754) (lf 3309863) (lf 3309863))) (node (node (lf 3691175955) (lf 9298167903037351002136) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023593) (lf 1135039055815114828) (lf 66524816023593) (lf 66524816023593)) (node (lf 16913400045) (lf 1062947375842476040) (lf 16913400045) (lf 16913400045)) (lf 3244381)) (node (node (lf 270351) (lf 9298239962830412316700) (lf 270351) (lf 270351)) (node (lf 1053962173398212746) (lf 122604942458892) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66528305946681) (lf 909804097522712588) (lf 66528305946681) (lf 66528305946681)) (lf 83567178965016))) (node (node (node (lf 1409359877) (lf 702640709660016656) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 138546787221548) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029675162) (lf 105015709204536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 8707691955289546227748) (lf 3187075) (lf 3187075))) (node (node (lf 13892722831) (lf 7895990173451506008088) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864357) (lf 8265069186607118663734) (lf 64325255864357) (lf 64325255864357)) (node (lf 6912794663) (lf 945832893064773640) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 8117477217419641045042) (lf 3506487) (lf 3506487))) (node (node (lf 48932092846089) (lf 1134992876326158364) (lf 48932092846089) (lf 48932092846089)) (node (lf 16845856947) (lf 9298276023513268551766) (lf 16845856947) (lf 16845856947)) (node (lf 70926084186217) (lf 7785349128) (lf 70926084186217) (lf 70926084186217)) (lf 3260777)) (node (node (lf 1237135) (lf 1116991671687872552) (lf 1237135) (lf 1237135)) (node (lf 1071978770998050958) (lf 81370236370964) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332443) (lf 6789140490831622602772) (lf 8255332443) (lf 8255332443)) (lf 1080953531236483100))) (node (node (node (lf 9739988966106397196292) (lf 810727102059282448) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964965) (lf 1117015860944044076) (lf 59926403964965) (lf 59926403964965)) (node (lf 12839492374438441746460) (lf 6980100166) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3293453) (lf 90167738826788) (lf 3293453) (lf 3293453))) (node (node (lf 3422724115) (lf 9297978751853001097240) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 963883575726948416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925227) (lf 765702099425329160) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 909828286778523704) (lf 3227975) (lf 3227975))) (node (node (lf 6107389979) (lf 7600869292068403839004) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 90166329114632) (lf 516151) (lf 516151)) (node (lf 7718199347) (lf 6789140486433576091660) (lf 7718199347) (lf 7718199347)) (lf 3195253)) (node (node (lf 10805813393) (lf 138546787123240) (lf 10805813393) (lf 10805813393)) (node (lf 12470512451469747699730) (lf 90166329393188) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599021) (lf 801722104512135188) (lf 16980599021) (lf 16980599021)) (lf 837765199141748782))) (node (node (node (lf 13624369291) (lf 702645107706527768) (lf 13624369291) (lf 13624369291)) (node (lf 16040452263) (lf 1008905279020466228) (lf 16040452263) (lf 16040452263)) (node (lf 778319) (lf 115455096979538) (lf 778319) (lf 778319)) (node (lf 3244315) (lf 945847188998209574) (lf 3244315) (lf 3244315))) (node (node (lf 29138736029701) (lf 1116976278525280280) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737953558581) (lf 1008919572671742028) (lf 35737953558581) (lf 35737953558581)) (node (lf 62129722712141) (lf 91266444738568) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162451) (lf 111057654448202) (lf 3162451) (lf 3162451))) (node (node (lf 85837127537679366701088780) (lf 963856087936237596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736546106338197510) (lf 6980100104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121147447) (lf 8117333081340843999244) (lf 8121147447) (lf 8121147447)) (lf 3408255)) (node (node (lf 24741763391493) (lf 1135026961187029032) (lf 24741763391493) (lf 24741763391493)) (node (lf 103366625961301253300994070) (lf 860288695038050342) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105583) (lf 81371645935636) (lf 2105583) (lf 2105583)) (lf 123156241842240)))) (node (node (node (node (lf 155655) (lf 1135039058432458864) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 113254932676652) (lf 31338833174565) (lf 31338833174565)) (node (lf 104576584825608357357961290) (lf 860288695843356722) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658034753) (lf 8707628904894762926116) (lf 8658034753) (lf 8658034753))) (node (node (lf 10470137994) (lf 1116976278524985368) (lf 10470137994) (lf 10470137994)) (node (lf 6863008549520194945170) (lf 9298276004821570879540) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990891) (lf 129757338239080) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 1062942977796407338) (lf 3309867) (lf 3309867))) (node (node (lf 12282175639) (lf 85764860084252) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297269) (lf 8855446074954330406990) (lf 136901614297269) (lf 136901614297269)) (node (lf 7584211023) (lf 101162049536008) (lf 7584211023) (lf 7584211023)) (lf 3440993)) (node (node (lf 188431) (lf 4295327784) (lf 188431) (lf 188431)) (node (lf 59929625468941) (lf 76972794044428) (lf 59929625468941) (lf 59929625468941)) (node (lf 113643749955258445145505848) (lf 990868890010189836) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 89620398833688))) (node (node (node (lf 2483200005) (lf 9150287701274697891856) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1080977167783411756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332555817037) (lf 122607895380024) (lf 53332555817037) (lf 53332555817037)) (node (lf 3285391) (lf 90166933372964) (lf 3285391) (lf 3285391))) (node (node (lf 13892706439) (lf 7896017195049270280216) (lf 13892706439) (lf 13892706439)) (node (lf 11363716797751741415444) (lf 1008908577555447866) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 66528037642343) (lf 1062926485121237000) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 8117513246216660074546) (lf 3506491) (lf 3506491))) (node (node (lf 84628054252200188107194376) (lf 837755296490553372) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 9150666044325327929434) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1657395039200706664) (lf 129749620686856) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244397)) (node (node (lf 8191210140627507527822) (lf 1080963973643681832) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16175079631) (lf 122605479329812) (lf 16175079631) (lf 16175079631)) (node (lf 16980599019) (lf 8707601874500905631764) (lf 16980599019) (lf 16980599019)) (lf 123156241842216))) (node (node (node (lf 9740061028098951421956) (lf 1008885487811166224) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1351139264859291684) (lf 1135043453861691436) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 16980353243) (lf 7785406534) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 1062939679261524004) (lf 3457297) (lf 3457297))) (node (node (lf 5570453523) (lf 83567984508952) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 1080981565829988416) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040960235) (lf 909817289648668680) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 990893080071340088) (lf 3162443) (lf 3162443))) (node (node (lf 12550643867) (lf 8855247889082935050268) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 122606955347976) (lf 1564847) (lf 1564847)) (node (lf 16846315699) (lf 738667310608580620) (lf 16846315699) (lf 16846315699)) (lf 3252619)) (node (node (lf 15100813457) (lf 123151745384488) (lf 15100813457) (lf 15100813457)) (node (lf 14430134419) (lf 1004418176631062564) (lf 14430134419) (lf 14430134419)) (node (lf 16980484317) (lf 828743702276407316) (lf 16980484317) (lf 16980484317)) (lf 981880387217866798))) (node (node (node (lf 15944059559947) (lf 8043483061248158040088) (lf 15944059559947) (lf 15944059559947)) (node (lf 1425552) (lf 927840484519936052) (lf 1425552) (lf 1425552)) (node (lf 1827023) (lf 122609640210514) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 1062940778773151782) (lf 3359007) (lf 3359007))) (node (node (lf 10182836929063844724740) (lf 9150512885654113337368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558553) (lf 1008923970718318668) (lf 35737953558553) (lf 35737953558553)) (node (lf 68727060930637) (lf 93464394285064) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342675) (lf 1062960569982451786) (lf 3342675) (lf 3342675))) (node (node (lf 10537361557) (lf 1116978477548535836) (lf 10537361557) (lf 10537361557)) (node (lf 43435877294091) (lf 7785406472) (lf 43435877294091) (lf 43435877294091)) (node (lf 16712130775) (lf 8117369110137863028748) (lf 16712130775) (lf 16712130775)) (lf 734170311808974864)) (node (node (lf 88255274414891845003001860) (lf 1117024657037197352) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 122060220809366) (lf 105014501244966) (lf 122060220809366) (lf 122060220809366)) (node (lf 2056431) (lf 6789149506826970382372) (lf 2056431) (lf 2056431)) (lf 113260637044812)))) (node (node (node (node (lf 1138823) (lf 6641512492847125954576) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 136347495432236) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510733439179) (lf 1004423675128807474) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050873) (lf 7748434241857140441124) (lf 17249050873) (lf 17249050873))) (node (node (lf 3154255887) (lf 83567984345112) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 1008906378532094006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852597349) (lf 129757338304620) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 8117396152626348228658) (lf 3457327) (lf 3457327))) (node (node (lf 14429905047) (lf 85766202261532) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475188) (lf 8855419057754612645974) (lf 136351858475188) (lf 136351858475188)) (node (lf 16175194347) (lf 945866977925742600) (lf 16175194347) (lf 16175194347)) (lf 3539297)) (node (node (lf 1319063) (lf 131948911886376) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 122604942688268) (lf 1695823) (lf 1695823)) (node (lf 16712122552) (lf 990868890815528972) (lf 16712122552) (lf 16712122552)) (lf 1134990677303123992))) (node (node (node (lf 4764852231) (lf 1008885487810969616) (lf 4764852231) (lf 4764852231)) (node (lf 129204361715851) (lf 1080981565829988396) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133398229021) (lf 111057050353734) (lf 51133398229021) (lf 51133398229021)) (node (lf 3350935) (lf 909817291662245924) (lf 3350935) (lf 3350935))) (node (node (lf 1224996691971784716) (lf 9150395792063801491480) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12148170917) (lf 9298167921729048674362) (lf 12148170917) (lf 12148170917)) (node (lf 62129454227497) (lf 801722100888010760) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408193) (lf 97863514914866) (lf 3408193) (lf 3408193))) (node (node (lf 828750302635278484) (lf 963856087935975452) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16980025501) (lf 9298276029010826690656) (lf 16980025501) (lf 16980025501)) (node (lf 2105585) (lf 6272559594774731063308) (lf 2105585) (lf 2105585)) (lf 3375473)) (node (node (lf 6509830173) (lf 1116994970222805032) (lf 6509830173) (lf 6509830173)) (node (lf 1974417) (lf 1062972117538930708) (lf 1974417) (lf 1974417)) (node (lf 16846250203) (lf 6789167512429386874900) (lf 16846250203) (lf 16846250203)) (lf 10939367468))) (node (node (node (lf 5033271307) (lf 1134986279256686608) (lf 5033271307) (lf 5033271307)) (node (lf 25841409253391) (lf 9298167915131978907694) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101304989) (lf 122609103208522) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 8707628905994274553894) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 1080947480969347096) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 1135026961187029056) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040943819) (lf 90166933094408) (lf 16040943819) (lf 16040943819)) (node (lf 3375437) (lf 120952453791814) (lf 3375437) (lf 3375437))) (node (node (lf 12550627467) (lf 9150404801462079504412) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253865320480) (lf 14965850120) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68727597867061) (lf 738667312487628812) (lf 68727597867061) (lf 68727597867061)) (lf 3539321)) (node (node (lf 352291) (lf 1008919572671741992) (lf 352291) (lf 352291)) (node (lf 1810643) (lf 90166933577764) (lf 1810643) (lf 1810643)) (node (lf 1007735) (lf 81371645657108) (lf 1007735) (lf 1007735)) (lf 1116991674574110772))) (node (node (node (lf 24740957921293) (lf 9297861658262689251352) (lf 24740957921293) (lf 24740957921293)) (node (lf 1966224) (lf 1080962874132234292) (lf 1966224) (lf 1966224)) (node (lf 106390194929471084095537184) (lf 122610311200856) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178789) (lf 828755796904312874) (lf 3178789) (lf 3178789))) (node (node (lf 10537312403) (lf 8855401009271242670104) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136281) (lf 1008926169741606988) (lf 66524279136281) (lf 66524279136281)) (node (lf 110016824881924623630630956) (lf 93466273333256) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3211609) (lf 1062970465587003480) (lf 3211609) (lf 3211609))) (node (node (lf 10805813389) (lf 8265105201110486532124) (lf 10805813389) (lf 10805813389)) (node (lf 99740291179273090748661770) (lf 860278797688422412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781975) (lf 8117396131735627300876) (lf 16577781975) (lf 16577781975)) (lf 783715955024183312)) (node (node (lf 12080947362) (lf 98960341893164) (lf 12080947362) (lf 12080947362)) (node (lf 53332287348761) (lf 105014501474342) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023647) (lf 747687704002871332) (lf 2023647) (lf 2023647)) (lf 123156241842252)))) (node (node (node (node (lf 1335435) (lf 8264825971336519286800) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 119852807847980) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410684874907) (lf 101161445670968) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 8707664933691781955620) (lf 17249018081) (lf 17249018081))) (node (node (lf 5301985295) (lf 1080947480969183256) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 963870381587398710) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852564517) (lf 765688905285599240) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 97863514767410) (lf 3359031) (lf 3359031))) (node (node (lf 31337759285257) (lf 981870486713860124) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957909018) (lf 9150593984532266614870) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040911023) (lf 115456506216456) (lf 16040911023) (lf 16040911023)) (lf 3309923)) (node (node (lf 1269911) (lf 1116988373152940072) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339945998) (lf 1004396185324437524) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389615731) (lf 76973599424524) (lf 8389615731) (lf 8389615731)) (lf 89620667170844))) (node (node (node (lf 91269532598407) (lf 79169937834000) (lf 91269532598407) (lf 91269532598407)) (node (lf 1053937981793255562) (lf 1080983764853276716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725987057693) (lf 6376063046) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260681) (lf 945846089486581796) (lf 3260681) (lf 3260681))) (node (node (lf 1187983) (lf 7600878297068635340824) (lf 1187983) (lf 1187983)) (node (lf 101716973625493) (lf 123151745384512) (lf 101716973625493) (lf 101716973625493)) (node (lf 13282160193960349040680) (lf 81370839941128) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522881) (lf 990889782341763122) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 1116978477548273692) (lf 1269787) (lf 1269787)) (node (lf 138550948823196) (lf 122604941836296) (lf 138550948823196) (lf 138550948823196)) (node (lf 7852679251) (lf 8707529812508821061644) (lf 7852679251) (lf 7852679251)) (lf 3482023)) (node (node (lf 4362346513) (lf 119852807749672) (lf 4362346513) (lf 4362346513)) (node (lf 63228026216531) (lf 1004396186398179364) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329366109) (lf 801722102230433812) (lf 68727329366109) (lf 68727329366109)) (lf 131952334995500))) (node (node (node (lf 11476770955) (lf 8265123208911926280208) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 9150422829054728552500) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 122609103339594) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 91265371258918) (lf 3326229) (lf 3326229))) (node (node (lf 14161436819) (lf 963853888912982040) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 1117024657037197376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772246187) (lf 828753594659684360) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 1062970465587003462) (lf 3359055) (lf 3359055))) (node (node (lf 1286173) (lf 981870486714056732) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 6376062984) (lf 47834057990151) (lf 47834057990151)) (node (lf 13724936101522781798452) (lf 8707610877302113878028) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3416479)) (node (node (lf 1400995) (lf 1117010363385823272) (lf 1400995) (lf 1400995)) (node (lf 14765670548) (lf 90167738884132) (lf 14765670548) (lf 14765670548)) (node (lf 909375) (lf 1062930883168370708) (lf 909375) (lf 909375)) (lf 1080966176089964602))) (node (node (node (lf 42334217805837) (lf 819738698689347608) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284424723) (lf 8043744285419708792884) (lf 32439284424723) (lf 32439284424723)) (node (lf 843877) (lf 129757338239064) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 1062942977796128810) (lf 3309861) (lf 3309861))) (node (node (lf 810733705035423890) (lf 9150566928849641881624) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 31339638497305) (lf 1080987063388209228) (lf 31339638497305) (lf 31339638497305)) (node (lf 138554573168874) (lf 945853783786012680) (lf 138554573168874) (lf 138554573168874)) (node (lf 3391835) (lf 129750157590616) (lf 3391835) (lf 3391835))) (node (node (lf 14832345237) (lf 8855446047466539712540) (lf 14832345237) (lf 14832345237)) (node (lf 128657491869899) (lf 122604942311436) (lf 128657491869899) (lf 128657491869899)) (node (lf 2039929) (lf 76971720097804) (lf 2039929) (lf 2039929)) (lf 981874338628845584)) (node (node (lf 56628540153895) (lf 1080962874132037676) (lf 56628540153895) (lf 56628540153895)) (node (lf 1549291054346977304) (lf 1004418177033715754) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9445859000902036996286) (lf 747687705881919524) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 136350381572172))))) (node (node (node (node (node (lf 90117) (lf 1135020366734786638) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 1116992771199516716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133398278219) (lf 1062972119015325738) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067521) (lf 765702102512386084) (lf 8658067521) (lf 8658067521))) (node (node (lf 85771571798154) (lf 981868287690604568) (lf 85771571798154) (lf 85771571798154)) (node (lf 133602945179827) (lf 8855446060660679245876) (lf 133602945179827) (lf 133602945179827)) (node (lf 106994141370981130044981282) (lf 1062972122370768988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 1062942977796276266) (lf 3326247) (lf 3326247))) (node (node (lf 5838921751) (lf 9150666008041444212760) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023577) (lf 1135043453861691468) (lf 66524816023577) (lf 66524816023577)) (node (lf 1957999) (lf 97864319909896) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 778273) (lf 9298275991627431346204) (lf 778273) (lf 778273)) (node (lf 59929625469003) (lf 1004423672578670604) (lf 59929625469003) (lf 59929625469003)) (node (lf 70926621024345) (lf 8707773006888699510796) (lf 70926621024345) (lf 70926621024345)) (lf 89620398735384))) (node (node (node (lf 2483101701) (lf 702640711002193936) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 963883575726948396) (lf 32438747504683) (lf 32438747504683)) (node (lf 9224371956933029609626) (lf 122607895248952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 828752499174735908) (lf 3219847) (lf 3219847))) (node (node (lf 11745222795) (lf 810731500105793560) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 8855401025763917086774) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040911015) (lf 76971719622664) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 909824988243640370) (lf 3522871) (lf 3522871))) (node (node (lf 84626873552489231146975240) (lf 783712100156801052) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550758555) (lf 8855446081551400173658) (lf 12550758555) (lf 12550758555)) (node (lf 1657386792662171752) (lf 120953259130888) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3309929)) (node (node (lf 1564823) (lf 100059853537320) (lf 1564823) (lf 1564823)) (node (lf 1843407) (lf 122605479182356) (lf 1843407) (lf 1843407)) (node (lf 8255332411) (lf 738671707447132180) (lf 8255332411) (lf 8255332411)) (lf 10939105320))) (node (node (node (lf 9740061023700435124228) (lf 8264952072126085890064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 1135030259721961516) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101305051) (lf 14966128710) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 990882084955062308) (lf 3326221) (lf 3326221))) (node (node (lf 5570207763) (lf 837753098675372056) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1008919572671742016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315742795) (lf 801730896981164040) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 101162049798200) (lf 3260743) (lf 3260743))) (node (node (lf 85232590957988797898440714) (lf 7896017197248293535772) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516143) (lf 122606552645640) (lf 516143) (lf 516143)) (node (lf 16577880275) (lf 738667309400621068) (lf 16577880275) (lf 16577880275)) (lf 3277173)) (node (node (lf 15100813469) (lf 113254932774952) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668770955282) (lf 122606552924196) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599005) (lf 8707664924895688933396) (lf 16980599005) (lf 16980599005)) (lf 95668450885678))) (node (node (node (lf 13624500363) (lf 702645109048705048) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 1080962874132135988) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843423) (lf 122609640079442) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 91266445148198) (lf 3391773) (lf 3391773))) (node (node (lf 83417800140907063963435012) (lf 1134990677303197720) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 1117005965339246668) (lf 31339772813353) (lf 31339772813353)) (node (lf 68726792478797) (lf 1062940778772611080) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195219) (lf 1062960569982320714) (lf 3195219) (lf 3195219))) (node (node (lf 10478164982626875817996) (lf 981870486714155036) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736550504384708614) (lf 14966128648) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986667575) (lf 765688909446594572) (lf 7986667575) (lf 7986667575)) (lf 3473791)) (node (node (lf 55528357437477) (lf 1080987063388209192) (lf 55528357437477) (lf 55528357437477)) (node (lf 103367511432038939215151126) (lf 122606687141926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105567) (lf 1062930883705405460) (lf 2105567) (lf 2105567)) (lf 131952334995520)))) (node (node (node (node (lf 286739) (lf 5756068777307456864272) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 117653516058668) (lf 22542605918217) (lf 22542605918217)) (node (lf 104576584825608357357961242) (lf 122607492448306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969249) (lf 765702104391434276) (lf 8657969249) (lf 8657969249))) (node (node (lf 10470162573) (lf 1134990677302902808) (lf 10470162573) (lf 10470162573)) (node (lf 8929061901273753084066) (lf 100060658925622) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1925283) (lf 7785480287) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 93466273841194) (lf 3326251) (lf 3326251))) (node (node (lf 14429659287) (lf 783712100156768284) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297241) (lf 9150593980134220103758) (lf 136901614297241) (lf 136901614297241)) (node (lf 7584210991) (lf 1062950674377408520) (lf 7584210991) (lf 7584210991)) (lf 3473761)) (node (node (lf 778255) (lf 5100634152) (lf 778255) (lf 778255)) (node (lf 1495245658989871116) (lf 122604942589964) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 17181909238) (lf 76972793987084) (lf 17181909238) (lf 17181909238)) (lf 83567984533528))) (node (node (node (lf 1105927) (lf 79167790317584) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1117005965339246636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 68725987057755) (lf 105015709433912) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293443) (lf 1062939679261245476) (lf 3293443) (lf 3293443))) (node (node (lf 13892968591) (lf 8043591147639215128600) (lf 13892968591) (lf 13892968591)) (node (lf 12416622771) (lf 1116994970222952506) (lf 12416622771) (lf 12416622771)) (node (lf 62129454243881) (lf 76973598670856) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522875) (lf 945853785262669874) (lf 3522875) (lf 3522875))) (node (node (lf 101715094462613) (lf 85766202294300) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840477) (lf 9298239996915272777818) (lf 12550840477) (lf 12550840477)) (node (lf 16175194349) (lf 129750157590536) (lf 16175194349) (lf 16175194349)) (lf 3260781)) (node (node (lf 2214830105) (lf 1116992771199516712) (lf 2214830105) (lf 2214830105)) (node (lf 16174932113) (lf 1004423673115541524) (lf 16174932113) (lf 16174932113)) (node (lf 16980599003) (lf 738671710534139924) (lf 16980599003) (lf 16980599003)) (lf 131952334995496))) (node (node (node (lf 1138699) (lf 963849490866470928) (lf 1138699) (lf 1138699)) (node (lf 1351139264859291660) (lf 6715425586424339398702) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14832853149) (lf 14966227014) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 90167738957860) (lf 3490065) (lf 3490065))) (node (node (lf 10134659219) (lf 927825091357048856) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1117010363385823296) (lf 101717107859607) (lf 101717107859607)) (node (lf 16846266603) (lf 945846087204503560) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 1062950674377801784) (lf 3244363) (lf 3244363))) (node (node (lf 14698127515) (lf 9150395794262824747036) (lf 14698127515) (lf 14698127515)) (node (lf 1441187619047669792) (lf 105015708942344) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16309182643) (lf 8117306059743079727116) (lf 16309182643) (lf 16309182643)) (lf 3424633)) (node (node (lf 1008894837687255184) (lf 131948912148520) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 16309248211) (lf 90166329540644) (lf 16309248211) (lf 16309248211)) (node (lf 1153060609606910172) (lf 8707691946493453205524) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 1008901984982138926))) (node (node (node (lf 42332338626571) (lf 8264843990133075312664) (lf 42332338626571) (lf 42332338626571)) (node (lf 1966254) (lf 963869282075770932) (lf 1966254) (lf 1966254)) (node (lf 1843297) (lf 1062972121699680338) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 801734198066298922) (lf 3408159) (lf 3408159))) (node (node (lf 10182836931262867980292) (lf 9298086838244058185752) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 1080981565829988428) (lf 66524816023607) (lf 66524816023607)) (node (lf 68727060930605) (lf 990885382684229640) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 111058459885642) (lf 3424599) (lf 3424599))) (node (node (lf 10537361549) (lf 1134992876326453276) (lf 10537361549) (lf 10537361549)) (node (lf 50033081278475) (lf 14966226952) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712130743) (lf 801717706465624076) (lf 16712130743) (lf 16712130743)) (lf 734172510832263184)) (node (node (lf 88255274414894044026257412) (lf 1135039055815114792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1108007568553951382) (lf 1004423674323501094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056415) (lf 747687702794911780) (lf 2056415) (lf 2056415)) (lf 117658683621452)))) (node (node (node (node (lf 1204359) (lf 684626312492679184) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 138546787123244) (lf 57727112241161) (lf 57727112241161)) (node (lf 138003542139083) (lf 122607492726834) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050865) (lf 801730899531415588) (lf 17249050865) (lf 17249050865))) (node (node (lf 5301739535) (lf 963853888912719896) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 1080963973643763766) (lf 1482805) (lf 1482805)) (node (lf 7047258149) (lf 666609712007053320) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 945853783786176562) (lf 3162419) (lf 3162419))) (node (node (lf 7896026202252887867526) (lf 85767007567900) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136351858475160) (lf 9150566962934502342742) (lf 136351858475160) (lf 136351858475160)) (node (lf 16175194343) (lf 111056580591624) (lf 16175194343) (lf 16175194343)) (lf 3162467)) (node (node (lf 1319055) (lf 136347495268392) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 1004392886789505044) (lf 61028197556295) (lf 61028197556295)) (node (lf 140754200477880) (lf 8707854071681992327180) (lf 140754200477880) (lf 140754200477880)) (lf 89620666974236))) (node (node (node (lf 4765048839) (lf 1116971880478474256) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 1117010363385823276) (lf 129205167022219) (lf 129205167022219)) (node (lf 68725718605853) (lf 122609103093830) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 909817292467552292) (lf 3178761) (lf 3178761))) (node (node (lf 1224996691971784712) (lf 9297969744653746339864) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12148170901) (lf 113254932774976) (lf 12148170901) (lf 12148170901)) (node (lf 66527500738601) (lf 828743699054886920) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 1062947375842787378) (lf 3440961) (lf 3440961))) (node (node (lf 101165338640532) (lf 981870486713892892) (lf 101165338640532) (lf 101165338640532)) (node (lf 12483723420) (lf 9298276037806919712880) (lf 12483723420) (lf 12483723420)) (node (lf 1990771) (lf 6789068428839538032652) (lf 1990771) (lf 1990771)) (lf 3408241)) (node (node (lf 2214797329) (lf 5100797992) (lf 2214797329) (lf 2214797329)) (node (lf 16175079569) (lf 122605479559188) (lf 16175079569) (lf 16175079569)) (node (lf 16846119099) (lf 765693307493105684) (lf 16846119099) (lf 16846119099)) (lf 113260637044780))) (node (node (node (lf 5033517067) (lf 8043744265628499492880) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 6863008549512073887796) (lf 61026049810471) (lf 61026049810471)) (node (lf 139103322218653) (lf 1004423676739420234) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227925) (lf 828753596807315494) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 1116976278525181976) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 1080987063388209216) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040943787) (lf 1062939679260966920) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 6980042822) (lf 3391821) (lf 3391821))) (node (node (lf 14698111115) (lf 8264979100320919928860) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 122609103093768) (lf 581699) (lf 581699)) (node (lf 13724936103172250681444) (lf 6272640659568023879692) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3187075)) (node (node (lf 417827) (lf 1117005965339246632) (lf 417827) (lf 417827)) (node (lf 14832787605) (lf 122606553202724) (lf 14832787605) (lf 14832787605)) (node (lf 1007727) (lf 909808494495481876) (lf 1007727) (lf 1007727)) (lf 100066497495094))) (node (node (node (lf 42333143965709) (lf 83565836828696) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 1116991671688069172) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695200) (lf 6980100184) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195173) (lf 8707691958588081111082) (lf 3195173) (lf 3195173))) (node (node (lf 10537345173) (lf 9150548914451132366872) (lf 10537345173) (lf 10537345173)) (node (lf 35737953542185) (lf 1080983764853276748) (lf 35737953542185) (lf 35737953542185)) (node (lf 110016382146554406048989228) (lf 828760191729549320) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277145) (lf 120954064437336) (lf 3277145) (lf 3277145))) (node (node (lf 14832378013) (lf 8265123215508996046876) (lf 14832378013) (lf 14832378013)) (node (lf 99740291233316286277107722) (lf 1004396184787566604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781943) (lf 828739304229896204) (lf 16577781943) (lf 16577781943)) (lf 89619861864464)) (node (node (lf 1368103) (lf 927840484519739436) (lf 1368103) (lf 1368103)) (node (lf 66526426882073) (lf 860288695306485802) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023615) (lf 8117315080136474017828) (lf 2023615) (lf 2023615)) (lf 123151745384515)))) (node (node (node (node (lf 1335443) (lf 9150269686876188377104) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 123151745384492) (lf 57728185999369) (lf 57728185999369)) (node (lf 138003407790235) (lf 122607895101496) (lf 138003407790235) (lf 138003407790235)) (node (lf 17248952545) (lf 828752497295687716) (lf 17248952545) (lf 17248952545))) (node (node (lf 9731956875) (lf 1116976278525018136) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412517) (lf 1008906378532192310) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892455) (lf 801717702841434120) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 97864320073778) (lf 3408183) (lf 3408183))) (node (node (lf 48929945329673) (lf 1008892084880736284) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751532957843482) (lf 9298167937122211463254) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040714415) (lf 120952453791752) (lf 16040714415) (lf 16040714415)) (lf 3342691)) (node (node (lf 1269903) (lf 819754091852234792) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339913230) (lf 1004400583371014164) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389615723) (lf 1062926485658894348) (lf 8389615723) (lf 8389615723)) (lf 85767007526940))) (node (node (node (lf 22541129293831) (lf 1008885487811002384) (lf 22541129293831) (lf 22541129293831)) (node (lf 1053944578863022218) (lf 1117012562409111596) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 68725718491165) (lf 14965997638) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293449) (lf 990882084149723172) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 8264961083723387158552) (lf 10805715085) (lf 10805715085)) (node (lf 12148056213) (lf 131948912148544) (lf 12148056213) (lf 12148056213)) (node (lf 13282196222757368004648) (lf 1062930883167813640) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3547567) (lf 1062947375842918450) (lf 3547567) (lf 3547567))) (node (node (lf 3959660571) (lf 1134992876326191132) (lf 3959660571) (lf 3959660571)) (node (lf 16912908444) (lf 81370235961352) (lf 16912908444) (lf 16912908444)) (node (lf 7852679219) (lf 666609718449569804) (lf 7852679219) (lf 7852679219)) (lf 3506545)) (node (node (lf 6509830161) (lf 123151745286184) (lf 6509830161) (lf 6509830161)) (node (lf 50033618214931) (lf 1004400584444756004) (lf 50033618214931) (lf 50033618214931)) (node (lf 14020102025499227619436) (lf 7748434233061047418900) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 138549404860460))) (node (node (node (lf 13624254603) (lf 9150593946049359642640) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 98961147297844) (lf 11745452175) (lf 11745452175)) (node (lf 794719) (lf 1062972121162809418) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 1062940778772873254) (lf 3408153) (lf 3408153))) (node (node (lf 1220629) (lf 981868287690899480) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1135039055815114816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224444023324234301610) (lf 909818389160312840) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408207) (lf 120954064437318) (lf 3408207) (lf 3408207))) (node (node (lf 51129505521685) (lf 1008892084880932892) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687883271) (lf 14965997576) (lf 56630687883271) (lf 56630687883271)) (node (lf 13724936103172250566708) (lf 6789167508031340363788) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3539325)) (node (node (lf 1466531) (lf 1135024762163740712) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 122606553301028) (lf 1761367) (lf 1761367)) (node (lf 115457138689183988937637950) (lf 81371645804564) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 10939367488))) (node (node (node (lf 80999653353768227677749252) (lf 83567179005976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 63225878437907) (lf 8265105214304626065460) (lf 63225878437907) (lf 63225878437907)) (node (lf 942181) (lf 7785406552) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 8117477213021594533930) (lf 3326245) (lf 3326245))) (node (node (lf 1237015) (lf 9298140881439586730008) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 1117015860944044108) (lf 66524279119913) (lf 66524279119913)) (node (lf 138554573168874) (lf 97862440861704) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473755) (lf 1062970465587101788) (lf 3473755) (lf 3473755))) (node (node (lf 14832345229) (lf 9150593952646429409308) (lf 14832345229) (lf 14832345229)) (node (lf 119860593516682) (lf 1004413776973873164) (lf 119860593516682) (lf 119860593516682)) (node (lf 70926621122649) (lf 76972793839628) (lf 70926621122649) (lf 70926621122649)) (lf 1080953530431176720)) (node (node (lf 88859811084653856798556166) (lf 1116991671687872556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1549304248486510616) (lf 93464864423978) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2105473) (lf 6567806592340562624548) (lf 2105473) (lf 2105473)) (lf 138549404860492))))) (node (node (node (node (node (lf 155653) (lf 1080983768276009050) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 1008908577555300396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51133398212635) (lf 93466273767466) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034801) (lf 8117333094534983532580) (lf 8658034801) (lf 8658034801))) (node (node (lf 85771571798154) (lf 1008889885857480728) (lf 85771571798154) (lf 85771571798154)) (node (lf 102816485367955) (lf 9150593965840568942644) (lf 102816485367955) (lf 102816485367955)) (node (lf 1925351) (lf 122610311397468) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 8707854088174666743850) (lf 3424553) (lf 3424553))) (node (node (lf 10268893331) (lf 9298239960631389061144) (lf 10268893331) (lf 10268893331)) (node (lf 66524279021593) (lf 8265105228598277226574) (lf 66524279021593) (lf 66524279021593)) (node (lf 7584211051) (lf 101160975794184) (lf 7584211051) (lf 7584211051)) (lf 3375457)) (node (node (lf 221207) (lf 98959536521256) (lf 221207) (lf 221207)) (node (lf 51132458688525) (lf 76972793782284) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500640313) (lf 945832894541742092) (lf 66527500640313) (lf 66527500640313)) (lf 83567380529176))) (node (node (node (lf 1409392645) (lf 702640711807500304) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 981897974504865836) (lf 58827026571307) (lf 58827026571307)) (node (lf 9224371956382669815962) (lf 105015709335608) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 90165859631140) (lf 3227907) (lf 3227907))) (node (node (lf 13892706443) (lf 810731500911099928) (lf 13892706443) (lf 13892706443)) (node (lf 64324987297813) (lf 8855446061760190873654) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577781927) (lf 990868890009567240) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 909824989048946738) (lf 3359035) (lf 3359035))) (node (node (lf 84628054252200188107210772) (lf 810733698323677212) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845856939) (lf 9150593986731289870426) (lf 16845856939) (lf 16845856939)) (node (lf 1657395039200723052) (lf 1062970465587003400) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342697)) (node (node (lf 1826967) (lf 100060658843688) (lf 1826967) (lf 1826967)) (node (lf 1974479) (lf 1004413777510744084) (lf 1974479) (lf 1974479)) (node (lf 8255135803) (lf 738671708655091732) (lf 8255135803) (lf 8255135803)) (lf 10939269160))) (node (node (node (lf 9740061028098481635332) (lf 9150395787665754980368) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 1117024657037197356) (lf 59926403915789) (lf 59926403915789)) (node (lf 139103322218715) (lf 129749620613190) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375377) (lf 8707854084876131860516) (lf 3375377) (lf 3375377))) (node (node (lf 5570224147) (lf 7896044216647034552344) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 981902372551442496) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315742763) (lf 828752495148040200) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 1062950674377670712) (lf 3293511) (lf 3293511))) (node (node (lf 10537361555) (lf 8043591149838238384156) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 105014500835336) (lf 1564859) (lf 1564859)) (node (lf 16577880243) (lf 7453223273088327909388) (lf 16577880243) (lf 16577880243)) (lf 3309941)) (node (node (lf 10805780625) (lf 117653516156968) (lf 10805780625) (lf 10805780625)) (node (lf 14698602707) (lf 1004413778584485924) (lf 14698602707) (lf 14698602707)) (node (lf 17249050861) (lf 801722105317441556) (lf 17249050861) (lf 17249050861)) (lf 95668450983982))) (node (node (node (lf 7453250302387237781643) (lf 702645109854011416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1116991671687970868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827035) (lf 1004423677276291154) (lf 1827035) (lf 1827035)) (node (lf 3473693) (lf 1062940778773020710) (lf 3473693) (lf 3473693))) (node (node (lf 10182728842672787832836) (lf 7896134288639582126104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 1135020364117164108) (lf 66524279136309) (lf 66524279136309)) (node (lf 68726792478765) (lf 801734195516096520) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277139) (lf 111058459754570) (lf 3277139) (lf 3277139))) (node (node (lf 10478164980977407000588) (lf 1008892084881031196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 129749620613128) (lf 1663051) (lf 1663051)) (node (lf 16712130803) (lf 765688910251900940) (lf 16712130803) (lf 16712130803)) (lf 3506559)) (node (node (lf 55528894341157) (lf 1117015860944044072) (lf 55528894341157) (lf 55528894341157)) (node (lf 103367511432038389123694614) (lf 945860936248999974) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105535) (lf 6272640672762163413028) (lf 2105535) (lf 2105535)) (lf 138549404860480)))) (node (node (node (node (lf 548883) (lf 684626310882066448) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 123151745286188) (lf 57727112241189) (lf 57727112241189)) (node (lf 104576584825608357357895706) (lf 1004418177570586674) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969217) (lf 801730898323456036) (lf 8657969217) (lf 8657969217))) (node (node (lf 1171471) (lf 810731499300421656) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 927841584031465526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133056612319394) (lf 14966227048) (lf 133056612319394) (lf 133056612319394)) (node (lf 3391789) (lf 1062942978333311018) (lf 3391789) (lf 3391789))) (node (node (lf 14429642899) (lf 810733698323644444) (lf 14429642899) (lf 14429642899)) (node (lf 136901614280857) (lf 9298167932724164952142) (lf 136901614280857) (lf 136901614280857)) (node (lf 7449927759) (lf 101162854842376) (lf 7449927759) (lf 7449927759)) (lf 3490145)) (node (node (lf 86441664369572614215221262) (lf 117653515894824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1495254455082893324) (lf 1062972117002059788) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 140754200477880) (lf 1062926485121859596) (lf 140754200477880) (lf 140754200477880)) (lf 1008895936929988632))) (node (node (node (lf 2617319431) (lf 79169132494864) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 1135020364117164076) (lf 102816082649227) (lf 102816082649227)) (node (lf 53332555816989) (lf 101162855161912) (lf 53332555816989) (lf 53332555816989)) (node (lf 3318163) (lf 90167738679332) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 8264952076524132401176) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 8265069188806141919290) (lf 101716973740197) (lf 101716973740197)) (node (lf 66527500754985) (lf 738671705165299720) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 945853786067976242) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 85767007600668) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980074677) (lf 9150666047623862812768) (lf 16980074677) (lf 16980074677)) (node (lf 1974511) (lf 6051198665889813790732) (lf 1974511) (lf 1974511)) (lf 3342701)) (node (node (lf 2214830097) (lf 1135007169977434152) (lf 2214830097) (lf 2214830097)) (node (lf 1974497) (lf 81370840555540) (lf 1974497) (lf 1974497)) (node (lf 16980598971) (lf 7453232284685629177876) (lf 16980598971) (lf 16980598971)) (lf 138549404860456))) (node (node (node (lf 1812045835) (lf 1008885487811264528) (lf 1812045835) (lf 1812045835)) (node (lf 1351139264859242508) (lf 9150395804158429397038) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 139103053766813) (lf 1004418179181199434) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522833) (lf 1062939679798427684) (lf 3522833) (lf 3522833))) (node (node (lf 10403094675) (lf 981868287690801176) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1135024762163740736) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906726091) (lf 90165859352584) (lf 15906726091) (lf 15906726091)) (node (lf 3260747) (lf 1062950674914705464) (lf 3260747) (lf 3260747))) (node (node (lf 12550627475) (lf 819740898383806492) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253865320504) (lf 122607894986760) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68727597867123) (lf 738667311682322444) (lf 68727597867123) (lf 68727597867123)) (lf 3449251)) (node (node (lf 303139) (lf 136347495530536) (lf 303139) (lf 303139)) (node (lf 14698569875) (lf 122606553071652) (lf 14698569875) (lf 14698569875)) (node (lf 1056879) (lf 828743703081713684) (lf 1056879) (lf 1056879)) (lf 1116988376039227438))) (node (node (node (lf 42333143932939) (lf 8855139800492854706200) (lf 42333143932939) (lf 42333143932939)) (node (lf 16107552912) (lf 981883680853688372) (lf 16107552912) (lf 16107552912)) (node (lf 12987084341976450695256) (lf 122609640308818) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3440927) (lf 8117369126630537445418) (lf 3440927) (lf 3440927))) (node (node (lf 10182836931263069331460) (lf 8043744270026546003992) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772715033) (lf 1117010363385823308) (lf 31339772715033) (lf 31339772715033)) (node (lf 62129722466349) (lf 93465468026888) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490135) (lf 1062964968565866578) (lf 3490135) (lf 3490135))) (node (node (lf 14832345243) (lf 7896134290838605381660) (lf 14832345243) (lf 14832345243)) (node (lf 99740291233317385855918146) (lf 1004384090159480844) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880279) (lf 7453313345080875483148) (lf 16577880279) (lf 16577880279)) (lf 89619861667856)) (node (node (lf 12080947362) (lf 1135043453861691432) (lf 12080947362) (lf 12080947362)) (node (lf 135254830145686) (lf 105014501376038) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056383) (lf 7453232293481722200100) (lf 2056383) (lf 2056383)) (lf 119857706909772)))) (node (node (node (node (lf 1335431) (lf 684626313297985552) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 113254932774956) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510733373595) (lf 122607492825138) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050849) (lf 8117369123332002562084) (lf 17249050849) (lf 17249050849))) (node (node (lf 5301723147) (lf 981868287690637336) (lf 5301723147) (lf 5301723147)) (node (lf 31339638579237) (lf 1116992771199598646) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852630117) (lf 738667307118723080) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 97862441025586) (lf 3326259) (lf 3326259))) (node (node (lf 1253401) (lf 927827290380107804) (lf 1253401) (lf 1253401)) (node (lf 136351858458776) (lf 9298140915524447191126) (lf 136351858458776) (lf 136351858458776)) (node (lf 16175194319) (lf 111057654333448) (lf 16175194319) (lf 16175194319)) (lf 3195235)) (node (node (lf 1564833) (lf 138546786959400) (lf 1564833) (lf 1564833)) (node (lf 43435743043599) (lf 860278798225293332) (lf 43435743043599) (lf 43435743043599)) (node (lf 17181909176) (lf 990868891620835340) (lf 17181909176) (lf 17181909176)) (lf 89620667007004))) (node (node (node (lf 11208351879) (lf 1134986279256391696) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 1135024762163740716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725987057741) (lf 115455096930374) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 945846087607533604) (lf 3211529) (lf 3211529))) (node (node (lf 1224996691971768328) (lf 819738699360550936) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12416622757) (lf 117653516156992) (lf 12416622757) (lf 12416622757)) (node (lf 66528037642281) (lf 909808493555515400) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 97864320221234) (lf 3473729) (lf 3473729))) (node (node (lf 101165808427158) (lf 1008892084880769052) (lf 101165808427158) (lf 101165808427158)) (node (lf 16912957620) (lf 122605479125012) (lf 16912957620) (lf 16912957620)) (node (lf 7986913395) (lf 666609716570521612) (lf 7986913395) (lf 7986913395)) (lf 3441009)) (node (node (lf 4362346521) (lf 113254932676648) (lf 4362346521) (lf 4362346521)) (node (lf 131956429406352) (lf 860278799299035172) (lf 131956429406352) (lf 131956429406352)) (node (lf 9298289549712696230074) (lf 8707628896098669903892) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 119857706909740))) (node (node (node (lf 9597722763) (lf 8265105194513416765456) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 819754092523339828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16980353181) (lf 111063493050442) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 828753597881057318) (lf 3277077) (lf 3277077))) (node (node (lf 12013756563) (lf 1134990677303099416) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1117015860944044096) (lf 135801968320663) (lf 135801968320663)) (node (lf 16846250187) (lf 90167738400776) (lf 16846250187) (lf 16846250187)) (node (lf 3457357) (lf 129749620555846) (lf 3457357) (lf 3457357))) (node (node (lf 14698373275) (lf 85767007764508) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 115455096930312) (lf 614467) (lf 614467)) (node (lf 13724936103172250681396) (lf 747674509863337996) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3219847)) (node (node (lf 1351843) (lf 1135020364117164072) (lf 1351843) (lf 1351843)) (node (lf 1728661) (lf 1062939679261450276) (lf 1728661) (lf 1728661)) (node (lf 974959) (lf 909808495569223700) (lf 974959) (lf 974959)) (lf 1008906383028650038))) (node (node (node (lf 42334217707533) (lf 783709901133512728) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 1135006070465986612) (lf 32439284441139) (lf 32439284441139)) (node (lf 12987084341976450662432) (lf 14966128728) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3227941) (lf 828755797709619242) (lf 3227941) (lf 3227941))) (node (node (lf 12147957909) (lf 9298122867041077215256) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542169) (lf 1117012562409111628) (lf 35737953542169) (lf 35737953542169)) (node (lf 110016824868412175078228012) (lf 97861232902152) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342681) (lf 129749620686936) (lf 3342681) (lf 3342681))) (node (node (lf 10537312397) (lf 9150566931048665137180) (lf 10537312397) (lf 10537312397)) (node (lf 99740291233317385788735498) (lf 1004400582834143244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577650871) (lf 8707691942095406694412) (lf 16577650871) (lf 16577650871)) (lf 89619861962768)) (node (node (lf 30239724216359) (lf 963869282075574316) (lf 30239724216359) (lf 30239724216359)) (node (lf 66526963769369) (lf 93464864276522) (lf 66526963769369) (lf 66526963769369)) (node (lf 1958111) (lf 747687705076613156) (lf 1958111) (lf 1958111)) (lf 131952334995532)))) (node (node (node (node (lf 89070240874630) (lf 9297843639466133225488) (lf 89070240874630) (lf 89070240874630)) (node (lf 10920724715757726105608) (lf 131948912148524) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9224371956933029675210) (lf 945860937456959544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1157563659344281824) (lf 8117396144929766834212) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 9731956871) (lf 1134990677302935576) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 1116992771199696950) (lf 64324987412501) (lf 64324987412501)) (node (lf 7047274567) (lf 828739301008310280) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 7748542335944778924082) (lf 3424567) (lf 3424567))) (node (node (lf 48932092846101) (lf 1080949679992406044) (lf 48932092846101) (lf 48932092846101)) (node (lf 12550824107) (lf 9150666042126304673878) (lf 12550824107) (lf 12550824107)) (node (lf 1974385) (lf 6980042760) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 1564827) (lf 98960341893160) (lf 1564827) (lf 1564827)) (node (lf 16040714443) (lf 860288693830090772) (lf 16040714443) (lf 16040714443)) (node (lf 8389615707) (lf 6125057704176870785044) (lf 8389615707) (lf 8389615707)) (lf 89620667269148))) (node (node (node (lf 22541129293829) (lf 1116971880478507024) (lf 22541129293829) (lf 22541129293829)) (node (lf 8633913991695749628042) (lf 1135026961187029036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12839492374438441861196) (lf 120952655151174) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3326217) (lf 90166933520420) (lf 3326217) (lf 3326217))) (node (node (lf 1187981) (lf 8855256894083166552088) (lf 1187981) (lf 1187981)) (node (lf 828761849185206420) (lf 136347495530560) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 13282196226605860044840) (lf 81371645247496) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162439) (lf 97864320352306) (lf 3162439) (lf 3162439))) (node (node (lf 6107144219) (lf 810733699129049116) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 122605478772744) (lf 532543) (lf 532543)) (node (lf 7986896979) (lf 6125057699778824273932) (lf 7986896979) (lf 7986896979)) (lf 3539313)) (node (node (lf 6510092321) (lf 131948912050216) (lf 6510092321) (lf 6510092321)) (node (lf 12470512453668972421186) (lf 860288694903832612) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 14020102025499227619420) (lf 801722103438393364) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 810743601377476654))) (node (node (node (lf 13624270987) (lf 9150666003643397701648) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 927840484519837748) (lf 16040452267) (lf 16040452267)) (node (lf 778331) (lf 111058459811914) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 7748542329347709157414) (lf 3424537) (lf 3424537))) (node (node (lf 29138736029715) (lf 1008889885857775640) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653868811560468630) (lf 963883575726948428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1941613) (lf 91265370996744) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 129749620686918) (lf 3457359) (lf 3457359))) (node (node (lf 51129237020685) (lf 1116978477548437532) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 120952655151112) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2023543) (lf 765688907164893196) (lf 2023543) (lf 2023543)) (lf 3359103)) (node (node (lf 1351717) (lf 1008926169741606952) (lf 1351717) (lf 1351717)) (node (lf 48934106587207) (lf 860280998456541222) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105595) (lf 990873288862040084) (lf 2105595) (lf 2105595)) (lf 113260637044800))) (node (node (node (lf 81000833945388945089052676) (lf 83567984312344) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92487031301390908245950482) (lf 9150548929844295155764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 942183) (lf 14966227032) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 909820590197129258) (lf 3162407) (lf 3162407))) (node (node (lf 3691192343) (lf 8855446045267516456984) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 1135030259721961548) (lf 66524279119897) (lf 66524279119897)) (node (lf 16108069098) (lf 990889780730806280) (lf 16108069098) (lf 16108069098)) (node (lf 3490139) (lf 120954064535644) (lf 3490139) (lf 3490139))) (node (node (lf 8117288054694580748428) (lf 9298167905236374257692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128656686538890) (lf 1004418175020449804) (lf 128656686538890) (lf 128656686538890)) (node (lf 66528306077785) (lf 1062926485121712140) (lf 66528306077785) (lf 66528306077785)) (lf 1134996725959720976)) (node (node (lf 100617059360903) (lf 100059853537324) (lf 100617059360903) (lf 100617059360903)) (node (lf 12691900407449987498008) (lf 1004423674591936554) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8658067577) (lf 6789167521225479897124) (lf 8658067577) (lf 8658067577)) (lf 981897979403911246))))) (node (node (node (node (node (lf 286725) (lf 1080987066810892384) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 5100797996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 67626072694859) (lf 122606955954218) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034785) (lf 765702103586127908) (lf 8658034785) (lf 8658034785))) (node (node (lf 9664831626) (lf 1080947480969150488) (lf 9664831626) (lf 9664831626)) (node (lf 102816619585683) (lf 9150666023434607001652) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990887) (lf 129749620686943) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 990885384295252010) (lf 3162411) (lf 3162411))) (node (node (lf 10268893319) (lf 9298275989428408090648) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974297) (lf 9150548944137946316878) (lf 101717107974297) (lf 101717107974297)) (node (lf 7584211047) (lf 990893079265738760) (lf 7584211047) (lf 7584211047)) (lf 3408225)) (node (node (lf 221199) (lf 100059182366760) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 105012756545548) (lf 59928551710733) (lf 59928551710733)) (node (lf 113643749955258445950812216) (lf 945832895347048460) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 83567984271384))) (node (node (node (lf 2483134469) (lf 8264843985735028801552) (lf 2483134469) (lf 2483134469)) (node (lf 32438747488267) (lf 1008919572671741996) (lf 32438747488267) (lf 32438747488267)) (node (lf 1810525) (lf 101162049855544) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 990882084149575716) (lf 3260675) (lf 3260675))) (node (node (lf 11745222791) (lf 7600869289869380583448) (lf 11745222791) (lf 11745222791)) (node (lf 11363446580124630417428) (lf 1008908577555349562) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135255904018598) (lf 76972793364488) (lf 135255904018598) (lf 135255904018598)) (node (lf 3391803) (lf 945853784188928050) (lf 3391803) (lf 3391803))) (node (node (lf 84628054252200188107210760) (lf 819740897712635932) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109979) (lf 9298167939321234718810) (lf 138001260109979) (lf 138001260109979)) (node (lf 1657395039200723048) (lf 120954064437256) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178861)) (node (node (lf 1826959) (lf 1008906378532012072) (lf 1826959) (lf 1826959)) (node (lf 1695889) (lf 1004418175557320724) (lf 1695889) (lf 1695889)) (node (lf 16980599027) (lf 738671709728833556) (lf 16980599027) (lf 16980599027)) (lf 10939367464))) (node (node (node (lf 9740061028098951421958) (lf 79169937997840) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1351104630041640972) (lf 1135039055815114796) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709890977949) (lf 129757338239046) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440913) (lf 990882085760368676) (lf 3440913) (lf 3440913))) (node (node (lf 5570256915) (lf 8264979098121896673304) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 1008923970718318656) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181262891) (lf 90164651393032) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 101162855104568) (lf 3342663) (lf 3342663))) (node (node (lf 10537361547) (lf 8264952078723155656732) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 122606686879752) (lf 1564855) (lf 1564855)) (node (lf 16846315731) (lf 7748371178268217606156) (lf 16846315731) (lf 16846315731)) (lf 3342709)) (node (node (lf 15100813465) (lf 119852807847976) (lf 15100813465) (lf 15100813465)) (node (lf 16309215443) (lf 945846088077295652) (lf 16309215443) (lf 16309215443)) (node (lf 17249050845) (lf 828743701202665492) (lf 17249050845) (lf 17249050845)) (lf 963865988708352046))) (node (node (node (lf 1155085) (lf 7895909108658213191704) (lf 1155085) (lf 1155085)) (node (lf 16174669969) (lf 1135006070465888308) (lf 16174669969) (lf 16174669969)) (node (lf 1827031) (lf 115455701016658) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 990883184466690086) (lf 3490077) (lf 3490077))) (node (node (lf 10182836931263069331474) (lf 8265069170114444247064) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953558569) (lf 981902372551442508) (lf 35737953558569) (lf 35737953558569)) (node (lf 59930564993069) (lf 828755793682972680) (lf 59930564993069) (lf 59930564993069)) (node (lf 3293523) (lf 990902975675990090) (lf 3293523) (lf 3293523))) (node (node (lf 10478164982626875768844) (lf 1080949679992700956) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 50033081294923) (lf 129757338238984) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130791) (lf 801717705391882252) (lf 16712130791) (lf 16712130791)) (lf 3539327)) (node (node (lf 88255274378863047984037892) (lf 1135030259721961512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 135254830145746) (lf 1004418176765280294) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056439) (lf 6567788577942053109796) (lf 2056439) (lf 2056439)) (lf 113254932774947)))) (node (node (node (node (lf 77978150488493595035746308) (lf 684626311150501904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 131948912050220) (lf 31338833174537) (lf 31338833174537)) (node (lf 104576584825607806998102042) (lf 122607492595762) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8657838145) (lf 7453286336677250744356) (lf 8657838145) (lf 8657838145))) (node (node (lf 1140973575) (lf 83567179038744) (lf 1140973575) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 963870381587300406) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7315726437) (lf 129750157590623) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 828760193877082162) (lf 3359023) (lf 3359023))) (node (node (lf 14429642887) (lf 819740897712603164) (lf 14429642887) (lf 14429642887)) (node (lf 101717040857240) (lf 8265123247394833252438) (lf 101717040857240) (lf 101717040857240)) (node (lf 7449731119) (lf 5906153480) (lf 7449731119) (lf 7449731119)) (lf 3514795)) (node (node (lf 1319067) (lf 123151745122344) (lf 1319067) (lf 1319067)) (node (lf 12249124504285601153036) (lf 76973599350796) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140754200477880) (lf 76973599293452) (lf 140754200477880) (lf 140754200477880)) (lf 1134990677302861848))) (node (node (node (lf 4764803079) (lf 79169937801232) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 1008923970718318636) (lf 129205167055019) (lf 129205167055019)) (node (lf 68725718605901) (lf 122607895478328) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326211) (lf 909817290588504100) (lf 3326211) (lf 3326211))) (node (node (lf 10035172900632860393480) (lf 8855247886883911794712) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 8855446063959214129210) (lf 101716973740181) (lf 101716973740181)) (node (lf 66528037642341) (lf 765693303332175880) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375425) (lf 990889780731117618) (lf 3375425) (lf 3375425))) (node (node (lf 87971199107220) (lf 927827290380140572) (lf 87971199107220) (lf 87971199107220)) (node (lf 16980074653) (lf 9298240000213807661152) (lf 16980074653) (lf 16980074653)) (node (lf 1974509) (lf 6124985642184786214924) (lf 1974509) (lf 1974509)) (lf 3285391)) (node (node (lf 4362346525) (lf 1008908577555300392) (lf 4362346525) (lf 4362346525)) (node (lf 1843345) (lf 122605479460884) (lf 1843345) (lf 1843345)) (node (lf 16846315739) (lf 747678909788897300) (lf 16846315739) (lf 16846315739)) (lf 10939269164))) (node (node (node (lf 2885787659) (lf 1116971880478769168) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 1008901980485681198) (lf 1433647) (lf 1433647)) (node (lf 16980386013) (lf 111057050468426) (lf 16980386013) (lf 16980386013)) (node (lf 3178773) (lf 765703203097755686) (lf 3178773) (lf 3178773))) (node (node (lf 12013707411) (lf 1008889885857677336) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1008926169741606976) (lf 135802102669463) (lf 135802102669463)) (node (lf 15906726059) (lf 990882084149297160) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 111057654333510) (lf 3293515) (lf 3293515))) (node (node (lf 14698111123) (lf 819740899189112860) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 6375915528) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727329415221) (lf 8707601870102859120652) (lf 68727329415221) (lf 68727329415221)) (lf 3506553)) (node (node (lf 319523) (lf 138546787221544) (lf 319523) (lf 319523)) (node (lf 1089990970954113170) (lf 1004423674189283364) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1056863) (lf 81370840350740) (lf 1056863) (lf 1056863)) (lf 1135002774548742190))) (node (node (node (lf 42332338626565) (lf 9150287705672744402968) (lf 42332338626565) (lf 42332338626565)) (node (lf 16107552912) (lf 1008905279020564532) (lf 16107552912) (lf 16107552912)) (node (lf 12986944728738600517664) (lf 120952655151192) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490079) (lf 828755795830571050) (lf 3490079) (lf 3490079))) (node (node (lf 10268876947) (lf 8265105198911463276568) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136297) (lf 1135024762163740748) (lf 66524279136297) (lf 66524279136297)) (node (lf 68726792233005) (lf 1062942977795899400) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178841) (lf 120953259130968) (lf 3178841) (lf 3178841))) (node (node (lf 10805813397) (lf 8043744272225569259548) (lf 10805813397) (lf 10805813397)) (node (lf 99739700883462732043010058) (lf 1004392886252634124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880247) (lf 828739303156154380) (lf 16577880247) (lf 16577880247)) (lf 89619861700624)) (node (node (lf 1351842) (lf 819754091852234796) (lf 1351842) (lf 1351842)) (node (lf 66526963769431) (lf 1062954526560845862) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023663) (lf 7748380198661611896868) (lf 2023663) (lf 2023663)) (lf 123151745384483)))) (node (node (node (node (lf 1204363) (lf 7895891089861657165840) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 117653516156972) (lf 57728185999397) (lf 57728185999397)) (node (lf 138003407855819) (lf 105015709057080) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018097) (lf 801730900605157412) (lf 17249018097) (lf 17249018097))) (node (node (lf 5301723143) (lf 1008889885857513496) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864371) (lf 1135007169977516086) (lf 64325255864371) (lf 64325255864371)) (node (lf 7315693605) (lf 747674506507681800) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 990889780730970162) (lf 3424565) (lf 3424565))) (node (node (lf 48929945346069) (lf 963856087935942684) (lf 48929945346069) (lf 48929945346069)) (node (lf 1531963) (lf 8855446079352376918102) (lf 1531963) (lf 1531963)) (node (lf 16175194287) (lf 111058459639816) (lf 16175194287) (lf 16175194287)) (lf 3260771)) (node (node (lf 1826977) (lf 1008901980485435432) (lf 1826977) (lf 1826977)) (node (lf 61028197556239) (lf 1004393986301149204) (lf 61028197556239) (lf 61028197556239)) (node (lf 2056315) (lf 1062926485121990668) (lf 2056315) (lf 2056315)) (lf 783715955829489692))) (node (node (node (lf 11208417415) (lf 79169132527632) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422562) (lf 1008926169741606956) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53332555702301) (lf 122609640030278) (lf 53332555702301) (lf 53332555702301)) (node (lf 3227913) (lf 8707809048879858073636) (lf 3227913) (lf 3227913))) (node (node (lf 9731956877) (lf 819738700165857304) (lf 9731956877) (lf 9731956877)) (node (lf 12416622741) (lf 119852807848000) (lf 12416622741) (lf 12416622741)) (node (lf 13282196226605860044900) (lf 81369766199304) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 990889781536456754) (lf 3506497) (lf 3506497))) (node (node (lf 101165808427156) (lf 1080949679992438812) (lf 101165808427156) (lf 101165808427156)) (node (lf 16912957596) (lf 122606552866852) (lf 16912957596) (lf 16912957596)) (node (lf 8255348851) (lf 666609717644263436) (lf 8255348851) (lf 8255348851)) (lf 3457393)) (node (node (lf 6509830169) (lf 117653516058664) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 1004393987374891044) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 765693308298412052) (lf 2072701) (lf 2072701)) (lf 123156241842220))) (node (node (node (lf 10403029131) (lf 9150548910053085855760) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 9150404814656219037748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1135030266232520860) (lf 111057654505546) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293461) (lf 8707691956389057855526) (lf 3293461) (lf 3293461))) (node (node (lf 14161240211) (lf 927825091357147160) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1135030259721961536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16846250155) (lf 765703198936973320) (lf 16846250155) (lf 16846250155)) (node (lf 3490125) (lf 7785349190) (lf 3490125) (lf 3490125))) (node (node (lf 8043618171440365453450) (lf 963856087936139292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 122609640030216) (lf 680003) (lf 680003)) (node (lf 13724918087124272316468) (lf 747674510937079820) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3391869)) (node (node (lf 1368227) (lf 1008923970718318632) (lf 1368227) (lf 1368227)) (node (lf 1810581) (lf 1062972118612672548) (lf 1810581) (lf 1810581)) (node (lf 909407) (lf 909808496374530068) (lf 909407) (lf 909407)) (lf 102265520750650))) (node (node (node (lf 42334217674757) (lf 810731499300388888) (lf 42334217674757) (lf 42334217674757)) (node (lf 30240126951443) (lf 9150512901047276126260) (lf 30240126951443) (lf 30240126951443)) (node (lf 1153045214564941984) (lf 129749620613208) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260709) (lf 93464394514474) (lf 3260709) (lf 3260709))) (node (node (lf 12147990677) (lf 8265123213309972791320) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023605) (lf 1135026961187029068) (lf 66524816023605) (lf 66524816023605)) (node (lf 139104396091627) (lf 909824986230177800) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359067) (lf 7785480280) (lf 3359067) (lf 3359067))) (node (node (lf 121506572181645) (lf 9298140883638609985564) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314768011) (lf 76972189859852) (lf 129207314768011) (lf 129207314768011)) (node (lf 9150697582724241866934) (lf 828739305035202572) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 927831143100301328)) (node (node (lf 30239321546759) (lf 1008905279020367916) (lf 30239321546759) (lf 30239321546759)) (node (lf 1549304248956297302) (lf 122606955577386) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1958079) (lf 8707610890496253411364) (lf 1958079) (lf 1958079)) (lf 136347495530531)))) (node (node (node (node (lf 872488965) (lf 702640709391581200) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440740) (lf 136347495530540) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8191345281055680184474) (lf 1004418177973239864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 828752498369429540) (lf 3162371) (lf 3162371))) (node (node (lf 11745239183) (lf 783709903146827800) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 7896134305132256542774) (lf 31339638464533) (lf 31339638464533)) (node (lf 7047274535) (lf 76970511663112) (lf 7047274535) (lf 7047274535)) (node (lf 3473719) (lf 909824987169898546) (lf 3473719) (lf 3473719))) (node (node (lf 48930482233353) (lf 1116978477548240924) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550824091) (lf 9298239994716249522262) (lf 12550824091) (lf 12550824091)) (node (lf 62129856946281) (lf 129749620555784) (lf 62129856946281) (lf 62129856946281)) (lf 3211625)) (node (node (lf 1826971) (lf 1008905279020367912) (lf 1826971) (lf 1826971)) (node (lf 13893197967) (lf 1004403881905946644) (lf 13893197967) (lf 13893197967)) (node (lf 8389615675) (lf 6272631656766815633428) (lf 8389615675) (lf 8389615675)) (lf 85767007789084))) (node (node (node (lf 22541666230281) (lf 1134986279256424464) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 1080987063388209196) (lf 24741897609229) (lf 24741897609229)) (node (lf 12839492372788972978204) (lf 122610311200838) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3244301) (lf 1062939679261392932) (lf 3244301) (lf 3244301))) (node (node (lf 1319057) (lf 9150404799263056248856) (lf 1319057) (lf 1319057)) (node (lf 1499191) (lf 138546787221568) (lf 1499191) (lf 1499191)) (node (lf 13282196226605860028456) (lf 747687700647411720) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211591) (lf 101160975908920) (lf 3211591) (lf 3211591))) (node (node (lf 3959644179) (lf 810733699934355484) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 105014366601224) (lf 516155) (lf 516155)) (node (lf 8255332435) (lf 6567779557548658819084) (lf 8255332435) (lf 8255332435)) (lf 3178869)) (node (node (lf 10805813401) (lf 136347495432232) (lf 10805813401) (lf 10805813401)) (node (lf 12470404365078690807826) (lf 1004403882979688484) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 14020102025499227553884) (lf 8117369114535909539860) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 819750800632234030))) (node (node (node (lf 11476885643) (lf 702645107438092312) (lf 11476885643) (lf 11476885643)) (node (lf 11745419407) (lf 981883680853590068) (lf 11745419407) (lf 11745419407)) (node (lf 778327) (lf 122609103437898) (lf 778327) (lf 778327)) (node (lf 3490073) (lf 909818391173873702) (lf 3490073) (lf 3490073))) (node (node (lf 29139004497941) (lf 1080947480969445400) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 981897974504865868) (lf 1515577) (lf 1515577)) (node (lf 68727060930667) (lf 990883183660941320) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490127) (lf 945866979402203210) (lf 3490127) (lf 3490127))) (node (node (lf 10477894764999764770828) (lf 927827290380402716) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027664488512300269574) (lf 122610311200776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121147479) (lf 765688908372852748) (lf 8121147479) (lf 8121147479)) (lf 3383707)) (node (node (lf 29140078370853) (lf 1117012562409111592) (lf 29140078370853) (lf 29140078370853)) (node (lf 65426915254343) (lf 860285396503117862) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105591) (lf 1062930883168501780) (lf 2105591) (lf 2105591)) (lf 119857706909760))) (node (node (node (lf 81000834017446539126980612) (lf 927825091356852248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031319405306755432466) (lf 8265123228703135580212) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942187) (lf 120953259155548) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 990885382684606506) (lf 3211559) (lf 3211559))) (node (node (lf 5838675991) (lf 9150593950447406153752) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 1117024657037197388) (lf 35737953443865) (lf 35737953443865)) (node (lf 16913375466) (lf 97863514603528) (lf 16913375466) (lf 16913375466)) (node (lf 3178845) (lf 129750157590632) (lf 3178845) (lf 3178845))) (node (node (lf 270363) (lf 9150666010240467468316) (lf 270363) (lf 270363)) (node (lf 128657491845258) (lf 76972190007308) (lf 128657491845258) (lf 128657491845258)) (node (lf 66528306077753) (lf 76973599145996) (lf 66528306077753) (lf 66528306077753)) (lf 783715955561054232)) (node (node (lf 127005875364007) (lf 100060658843692) (lf 127005875364007) (lf 127005875364007)) (node (lf 1549304248956297240) (lf 93465468461098) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 8658067569) (lf 765702101304426532) (lf 8658067569) (lf 8658067569)) (lf 1008919577168183374))))))
set_option maxRecDepth 524288 in
private def p23510 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197e387865e801f1ab4007467b8d5a19ea321c6ad0c8518f6356863c8d2b1ab434a462b8e0618aa320c7030c811b9e38186e68e6f1ce439b46dd8e721b72348c7390d211a5e3a686968dd71d3437547438eb21d5a37cc7590df11b4e3ac86d28d4f1d64353468d8eb21a3238ac75f0e2918be3af862e8def1d7c37b46d98ebe1b62352c75f0d491a663af86988e5f1cbc3a146f38e5e1bca0a1c74902851c063a487008d971d24365463f8e9218fa378c7550de119be3a9866e8c3f1d4c30f46e18ea61b822edc7630bb51c6e3b385da8e331d842ed47178eca176a38ac75d0bb5120e38b84828e271c54241466f8e26120a336c71b090519a638c8482831b19bc0c646618cda0632317c6690319050e3308142801f18bc007462b8c56003a313c627001d1896312800e8c3f187c0074319867e0c6218dc33f0635103e22e840e8817117420543e388be0f8a1f2c45f07c90f8622f83e0873711841cd436f86aa0dba1b9c35506e50db61aa836c87870d5c1e1447188b611c2236c45b08d911be22d846e9f3711947cd4f99837a3e6278cc4651e312a562318a949f03119c7c04f8f83b23e3a7d6c1bb1ee53c063078f009ecf152c7b34f29892e3ca27a5c1c31e953d3e19f8f4e9e830d4c7a04f5788ca3d5a786c44d1e1909961a48264874311a41d0423583b208d211cc1d9047108de0ec8236883b119420e4f0983b63c2216dc34705b50b761a382dc86530d14194420783ae081a101c1d7040508ee0ec823a8513076c144428d83b60a32100c1d704010fb623383ec87d7119c1f542d9868e0b62148c1db05210a2e0ed828a851f076c147423d83b208f21f3c46707cd0fa623383e888ef118c23b442588ca1092210c4650841107e232841e884711942114f8383b23e0a790c4671e413d1e0ed8f469e4f0d1c7934fa78e1219763a6865c94af03ec084810b1f4e295a7d5ca851f5310d45394fa794fa158c1614fa581e604ba335c66b03191a163a686849f4700fc66246ed8e1e1bb234ec74d0d393e8601a81a89f3f195c3a24f9d89ee12327cdc1531e31098e2fc82630351029e05380a300393e6622d860f08e13e5e22784769f2b042c7c8447588b611d2288c5130a22123216bc34702120b5a4d1c7090e971d343a548799f2a268c43d82eb10f1268e18182f113453e5618282ef060222d27c9c259046d26ae2ef85e70b9522fe4d588be9f23119c2b883ec9f1f13642464a95838e11da345c6ad0d1526ae54a82ff05d226aa54ac9bf05da2a5245fc8bf11120b9c46944a3894a128c2fc427d83a609f27a6c6131e993e3624e802f09763e2e0228f898e4618ee381863a9f0f071409a4f858122095a7c1c4d900c608ea1fdc3dd07f534ce7c18121023634ca7c1cd6f023234d26d8ca8715023ddc5444ce799ce36c408d8e6e96032bcc580842b15f13e0608583ea9eff063c0cc812e9efb063c0cc81349ef7030c01482a51e463de678d80e88caf1c0c32b46598d5a19622dac485090e16d27bbc5ff0b3a13a421785bf0a4a1cce3ab87590e650d46300833d037a0d427bac603069d3dce22d860b08e53dc624b84c503a2013c7948229000e19c27b7c53b018203a413e86930c9d3db608d80e89ed7099402e80ab06f93da602982288d271d4c3494137826e13ac2768afc826f286c2748a42826704cc0c881369ecf03641e742c186820b02780c33d1e013d9602d837a9ec7052c0a3837a8d1f1d7c347416188b611cc0b08f618e0e198e3ac86629ebf042c09a46c98c16116c284839b0a4e1b2436c45a78b52169c2464a19885a2862102c1d704093d7602d837c9eb704f42064f598a16149a7abc5af079610827aac45b037a3c042398f538d6e1c36387870c9ea30d041738f009e9f16940a083189e9b14442fc4f4b88c6114423b4f4988ca0d142d985f89e8f152c06c828c9e8b0bfc1768a8a9e87124c0f44f41894200cc1b14f3f83ce3cf60218f3b8ce618d63aa86349e7302f40434f37815a09b22cac5ad0bf116462ca85df0b213cd630985ca9e671ca433a4f318432079a797c5b9071213d2796c5c90a013cae2dc85589e530734013824503d51ca63a487289e4f15d408882d89e4b030c0754f2389320a940f54f218aea04441f54f1f86ae14e406183c29e3b03ac78dc6770cab1cbc32a474f8cbe1c3c3a74f198b561082041c05901053c5e398812d01f11cc606581a9025603e238fc4d900c60df236ac05904b208e2066c0f9002e032c05d80828197033406581a88cfb1b5433e468388d2146c1d046318c621a0a362c7030d891b962ed85270eba1b263af87308d7b1d4c36446218c421af236ac7530e391a1e39c86d4800f1d4c3434003800e000c26282288d7f042c0d446298c521b92311c6230e3d0ae631186be83db075415c81ec9e2b18b434446cf8046007c6a6467f8eaa19fa316c62d0d9d07be0ea81ee9e271d4c33e41f183aa07c2788c70b0c931ce4324410f821a043c00e40a188ca028404e801d079a108420f84d506f93c3e083810500393c362d5814b08413c2e19e83509e130abc067828c815f01c405742e585ca0bdc17082f313550b961728a9505c626fa172c2e505f6268a783c8e115f60fc45764f05837e042409a41e7839a079a781cf031e0a007c0118d2c9e0b3c0c656802719253c0e010802500523252780c1bd069d) (q (ReplayFast.packedGroup 6 0x3fc54c501b8c0e06dc1fa8fc6a033180c2ce842f1fa5405e1a2814903513ffe0818ffea02b088c458501382de032a7e2c1bd1f89404604981ad1fae3c4678880b0a01f03bc00e41178376116c05986450c9218bc385811708e90fae1e283eaa01340240a78288a0133d1c804828a89af135c11d500d83623f5a805d00b12f610ec57d500b887210d44b450098a921082803c2751e9d401639d8524a007033c1444f5b82220fb22decf5b0b793d0e3008f42a00306240594fff8ac60b027fec70508e5196e32d815e9ff717fc0d684eb00e21932330c65d0cc13fe608583ec9fef188c3894ff5878a3c8209fc13f06313fce32e86b3069d3eae08481309f4f18547d54f7b9ef60e62396c6f90e0d1b6e1238f0082c73c2c0b186670d6d051e04980b0828b05140a3801c85a306a416882648c871be436d412988ea3e9c09444f589ea190c3964ff18c063f3a7f7c6d907313fb62b685f89fd70d9c7f4c50f073115162a285f884ab143c12a4fe789763f9631186729fc703f41614fe18d6e1c3423a4fdf878a10842f383ea9fbb187c33881ea9fb718543ae40918122142c3264f7b9ef602c27ecc5ef04c93f5e21c860108e53d6638587370c921c1434780910a163d641a1821301653f5609d859f06351afe23386be9fa73c2c2df8fd18e861ac27e7c1b900ea29ca7e6c22306353f2e07981329e9b06f47a64fc99f6a14927e3c4751f4e049a532c60d14c93ea678884749e5f1a3c3224d5f8b4a0d9c2064a8988722a02542c5b308492a060d880711f5a293438581870c9202c253ec10905b129ce78582470161299643c894b83921492458c1410b4a0c6a3e8cd5f048a3a0a05aca89016a2a143e88a731296299430781bd1f8a1adc3868f4d08ea109c2148a8108ca16ac786814b078a108c53e83f1116206fc079817d00b606fc7e1494b94e602d45428f2f1295199633280b0951302d45428a8914ca06f47d48f4c9f873c3c0974fc1832606840974fbf82120b6a7a1cf6908e502d61d680b4950f180c7854a778296108a52cc5090731295e09e8433108b167420640b594e602d45428fc104e102d653980b50bf62a1c30a8a8914ca13a41d7884503723c2c35a87370a4a14241d18a76949b06c47e149fb837e03cc0be452982aa16cc21145238a52173429149a1836211ca43cc1af1e5502d65398a87016a268443c8a850c1629645448f2f129629944fd833d037a3f142768f4d0d661adc35a84290d3a1c3439b8a8108ea149429484651e1a052c1e285090a16085c1068a7d14ee29341f88349015622c40df8a5703513cbe0d884371f7d296630584e9086a296423981bd14c92966383870b0e861cdc52c487994e62a1c43c8f2f089e252a797cfab108a06b40398f430c921ad45328f2b8c1a3c2a43cc87915123cac4a54a598b7e174c29240b5816a29ca123c64b0d6d02d679780b514ca27ec1978a59089e2a1430781bd1e161adc3258247044629347e3884504e201d40588093074a29da7e3c2671f81091e0de860f1e161ac4346824704920e247a64fc194ca27ec0de860f1e161ad439b8a8709da149428483a714ed114e23383c51e19113e2298fb2816b252c05a8a85089e3f027e2c60f1e153f0e7d68f6102c53f064a580b5150a06c47dfca651e9b183c7a64fbd826604241884fbb8c9202ca7dcc7370a4d3ede09d8162889f10dc53940b5889e02d27d7c5ab08453d0e1d18f430161113e0e38477089e3cba0e4c6b90e7902d64a589a111623edc0e48845007e06ac5328faf0d6e192c05a41c9884e072423b466380f213b4126465b8cc6196a7dbc8b11e5e26847d58845007e299418a82ff089e341a7d7c2ff06953eae0e4875c9e5f2a247978faf1f553ed67c284749f67070c23b465f8cbe1ada797ca8914ca180c7d78a85037a3cbc1a84fb188a205f27d7cf4b067502d605a807314e53e5e28485269f2711cc7c2c70d0e753dee36c86448ccb19243324f758b3a102a399c7330b7d3dc625b8f6f8a3a09c27b6c1a102693da62df8f5b8e861c1a7aacfad1ea33c440594f4d9e5e3c2a7a1c09314ed3cbe35b870d08e521e60e188788c5718ac334487988ee0e8c1d6844710f11c5e0c687169e570e8c1d683af14ee29cc54388450126142403984e90bfe06b4326c0b10a4a193439e4f23837e3e9239cc59d0e7136c604980b2917f10e4238487994ee29cc54385091b611aae35587108143026c05042638692098a3b3c1d31edd05860d881608ecb00847b64763892a3caa3b0c4951e5d1d7e19e8f54815f06b4057475d88c63e5a2d4c5a91e991d660eb8f9286870d0c7c2475790f222fa3aac33d1ee91d4e0e68f7a8e9b09147b84749898e3da239cc45d1eb51c3e0148f228e0707347a146fd8c1e3d4236ac5670b151aee0ec86d484ab0d0c12a422b83a208aa114c1d104510dd61aa837488e7116c239435d86a60d721b1c35306c50b0e1a082c283f7073c0fd42578686095a1b8c35506e107a60e681e883d707340f5427f83a609fa1a7c33d069d0d3619e834c86970cf41a543c186ae0f021afc35306bd0d861a98360877b0d5c1de43bf86ae0efa206c45d08190e6623083988813117420446b98d761ae2355c6bb0d551a8e35d86a28c9b1aec326418d8e1e0632333c70f0ccd1b5e38786d68dbf1c3c36f46ad8e1e1bf2325c70f0c95) (ReplayFast.packedGroup 6 0x3cc1eb896f086e320203ed0d1034a118c233819708ca11a403e8b0515d20d9c62c8f6521862e2c644838921b901f686881a5032e04bc8688b110c16119c232846900fa3d9462c818106ce058421680f312c1058623484651eca31640c0836700ce036c2338c8102ee05844b0418180ce036c233846915ba10a4640817712da058609e816080fb43442348b631622182c05682df08ce2e2c03e8add08521d7c560407d8c161424293873b0e7a1c3435c807d08e6109c562407d8c161424293873b0dbe007c0c081b10d920e64017836700a2010403e863f0c6d2c460d2846308ce065c2328b1715d62c4486fc42921bb320486dc3d7025d4366306850903723ee67dc834ea1af3e1429350d58c7e1892869c60d06992b16233819f08ca3c04562842d13f6255a868c467112611a423388e508ca23b446c90d321a20d9c5c58c8918b2090c38f8c009f733ee435a50d188d2119c472846511da430c86850d388d2119c472846511da3d94868c8d906ce3162867cbed00914336162830ea1970fcc53d50c9856a07c2863c2a503d1431615d81f0a187119423490c1899a0de2227c615089d3f4e301859d1fa542fe14e8f4e90e321a4438886a90b7185c2c945958c26165242bc85b10ad42f62488be4a1770c5c11d46e78cae1b9c07483f3078142e601981faa0ef01441c29076a16f09143874cef847e33ba658ccb105360a746564cb199620a9466150b59e3a3ca2859d06f077942c62be83f6a15f16ac20e44ff899e13fa856c4cf09f942ae29784fca15313341be50a78aa6429627484b6a14713641bf4e8b8e9a3a2a850c2930aad0dc602884c306e1427e24e909d805e0d8284dc49d09750dc61c38370a1330b1414650978dd219640744f799ef23ca233fc67f0ce54256307847283f3126429d81e904fa1a4c33841f7839e07dc0fc862aa12718bc3575091835e058a847c0bd0115423608d8044a1171ae43a8472b8e5e1caa844c27f0d2a19b2843c609069d421600b8086a10705640455081802e021283fc57f0aad41f600b907b817a021283cc24503cd1d862628760a0ef100c1b94f339e6613ca83ac585097541ce24e84b8a0c315e41894ff7818603a27aec6c50cd101b6036861e9857121427f4c258c762fca60ec48509f1305e24284fc8e9f03fc2c3874f024930262668f5c97e700bc0224bf18052046410a904a89c7138c3374bdd809e01fa5cec02305361c0a5b8cff7097527be7f284b8918b131433745e5847a2ba481488d8847b0f6c78383ef07e62372113c9ef03460d142f283470be60d241f690610402080c5ef802b0022004c24284870936164c11e82910eae2fcc6048c17184a2d2c61088c5183a2fc42a08226918b0f545ce8c2b1143030414e8b711f3e1d92113c35306c61b1c3618629044e2e741ea8bdd1839089e0e8834506920084060811b001e231411388a0a0e30fd45874b7189220a745b8506f8c521b0a7f3c4931fce1c0a836c8f9085223fa835c3f1164941862f981a30bca06541a38135025e03d478dc58b06212fc660b83dd1839216e1f983f510a9215e42b881b07e2216a5f6cf3b03cd2f7e2f283470be62f7a5f4c4910afa3e325efc58b06252ed606082991e352dc629d8be4968b00a414f81191e3527be5f681ef176a124c5a286770e5e27bc1498bf117d22f7c5f24b4583de2ed48308b71004e27bc1498bed168a1c0a834c49d06b9419e02984c706e52f962be8556968b08645a24bdf8a762f945ef506581b2152c1484be5868a0d1c2998539052203645f25063a0b601fa830c349017a09a282fcf9f01d141760748f9f0aad02060278080a0b718fc33a50598afa02d278dc0e91e361c0a82bc49d005e0d8a801c02901d23c6c0f44bef8a822f7606483c09497047407448b3915a22ac21588b293df292c5ef900313dd2e560f5855714a71cbc33b4a4b83e22ed482b89ef868e0d245ca8a4b068a294c0f88bb513de088c5ee8237046a133c02c8bef048a2dc25f0c53b0aad2e561a38b95061e068c1a28195025e03cc1994b95972a17942f9858e972b2e541a380b506222f8417582ef13392e568018bdf20b22ed45f8829d052e2e540f68be0a0b3400c82b8bdea0070d141a39002a0af0a6c5f85003a0062e540f88bf1054a2ed282ac30d01ea04c281bc3f3206d167e19f859f0e2929ce306871b837229ca2a4c6b90e3515162a48544a0a7071c08584770bbe0fb2828c0991fd1413e31484829faf042c09745bd8856167430081b10b7a3f5a826c023042a1264150904b808a3cec0f45049836e049432e870908e9411e0aa85b308414116308858e813b18642c7409b8136027400e504388a2410630c8fb2848f091c1a7503f8c0210ac239503d8376051a81dc1bb08e940e62b18103058540de07f855f07c540d633d866c8d471a8c3884b2187ea0fc459050338a121492818cd0b0236372a09bd031026e28fa178c2f101fa15841615031826e2cbc2778af8a05f40bc76585811dfd40be2be85851d9940b68168a3d085a24ea816c42b087224ca7cbc4b51f2d3f1e0db8fc690e310ac438502b8b3a3d0a2c3c55f0b0d40a61fa8f0681a7035c06981a8a04f13b42748a4892ef10d421b842912ed409644e84e91131408e2768904a0430f141f3501fa03e10d421c8864a03f238c21b8870a03b05744964a9981fa))) (q (ReplayFast.packedGroup 6 0x1d8439582568773137c25b42578b72154a129cbb1006231a2128c5390aad00c6576807d191200c412982510f1e31aa129c49d188d09461298493039a1194234825109820de2129c3bb1806009c3388b0716cd09461ab866f0a723242018cb4915da0eec6448c0300fa13cc3208365166a310c5d382511746013c01384590062086459e403186ae131424981cd03ce19c433980070c4219bc31182290a7e14f425c851f0a42176c34886dd04ae4144018836084a30d5c262804f004e124c0e6846708b21194234820d03ce19c433980070cde188c114853f0a7a12e412882530a42176c36e8fe9144a0ee451146418f1e2bb2279cb49098a2bb41dd8c891806009c03e849308ca11a43c7837b06f200442428b4709e641e4583820d0e4e0f5c5af876116d513ce262846308d219e433a86410e522f745e984f2968f13140138493039a0e241eb8c85171631945af853906ae40d45834727809e1c9c0038229049e08145a34b4995da32241dd807d1806124c0e6846508d21e3c1bc8bf909820d5c5fb849d169219c43378539180d2d260138b071691300e122823f180532268618aec9903033c07c435982b20d6263ac49f005a084c0fd4c69a18a2f5a583c4931e612bb658383d715d9318e15b833a98b312745e14c29837a183c1a78f531f312c1e5768ba5174601f42f185f117662ea42c5857d07a22c1c1ee8ba695db019c0cb819f15da2eac5d2817d1851310e24e8ba298530e145d9807d0bc6118c2f88ba90b1615f462c8baf92d210b457d4aed975e2bb4614838507aa178c2f8858b1886118c2338c591e0e2bec079842d12d131662328af498870e142328c6308062bd2614cbaf15da0e141ea807d185215f4631840308ca2d6c86289c704322f32614c46308ca31f4636840315e2119c23283ef15cd2bb603e8c5f16322bb42be8c509633178c2f8858a95db31441ea8c4d08c6119c2328c3307ba2c4c58c842915d9304e24e8c328d9b024c0dd8fa9016518b6201835520ee1b3431686290cd2002c1e14c01819e0a3a5d7cbaf18a52f4e056851d07692ebe03e8c850bc617c41ea8c650b1631c42be8b0707ba30fa583c46708ca11a45898b0706ce2bb25c5c49d187d2d8e7c28524958b11942348f6494f7188437083c1077e11f41b3835c830305d407c407d88d206042328ac517163d9462c8b6300fa29ec6404ac5975e31641c28ac4975f430c6448389158b320453d8b6281030fd4583407d80fa31d4040811b08062ebc1ea8c6894f701f41eb8c7502362eba1b8c6250d960dc2459c9a30b11215657e845512c906060c0807d08c6119c63a83f307ea2ba20c0c07d022a178c23184670be231d42c58f06810301f42f1846308ce17c42328c750b1602048358b128103118c233846507e641c203ec081034a065c0978c7500fa0f540c0479194de24fc2168a6c8ec3090c3b0478f88ce1194234837b06f2005c31fc489079d0eee232846900c613641c043598b6e115a071c46308ca038c1b38ac481c7118c23480e28103020403e83d118ea060663483dd1885025e2e68472812b025404b861e81c7239c1f788e881033204231846514f6215464680e3175e18fc4598175171607c45e9829b1826020411f8c01063a0cd2040cc810102118c0c0842b112d060623288948103038c5d78c8108c6119453d885502ea2e2c31f88b3191a056403e846911f61e3c3c888eb120210a4078818117a60a6c0138c13162231a41dd840318b230a414784890702012c0318c01188608fc040835921a930a66408a7b0c7e22cc646818117a60a6c60980e3175e118c232885502ea2e2c18e889d047e30020c0c0e3175e07b40c0463f81c62ebc640846308ca29ec07b885481c73234640846308ca29ec42a8159030218fc14982ab056a304c5e980c10a7600a424c80e30c9e195c349874504fa155c15f90608c7f320453d8c8d11660a9431f48b388c611944594b1188ce11947b34a7b94f6178c2f8858b062a0602562c8f707de23e253dc181052616dc15582b7056a304c6468baf17a6030429d8499005229e6074896d9f3e1562438c5eb0bc6172a364c46511f210b4198886e830332042f185f108ca30a42c6887103020cc4364896d11f210b4437496d990230a42f185f10b1a21c40c083310d9211944b688cd0602220a4b6c42d08522192364c46311fe233c1808884830332346148c8108c61b240c048719902118c4388943120210bc46e4943885610a447148719902118c23288f711f610d446d485590e2215447b843911f5215621684331201060623288ad115610a4452407da1a201f40c081a5032e0f5c0984255813209520c0c1a5032e01f40c0813090a7119c2328ae708562bba0c0cc81185203cc07a818110a61b24646485388ce119453c842d1285060607a8c2908c6119c0c08a7a8d930a8431fc1f117a506062f1846308ce17c42c98b1905f6275a0b0d0d708e501f603e83b121a206942318467032e1194234816103022c145878ae906ce31647b28b8b00e63e944b84181a1a2119c232818115ce18dc0798961085a0f5c6404637834a065c0974181834a065c09783d7190210a40c0416188c60694233819708ca215442590df10a501f62318469076a434403e81a5032e0584097418188ce11942318b0f086e03cc4b7416188ce11942318b0f15ce) (q (ReplayFast.packedGroup 6 0x169437c50fd85ea02d287dc59f0d5d43e60cc8f18a1ef0edc81b4719899213ea37cc6f90e3143d626484fca1e7008c79e8b0694fb0f2c6054283850629f2878c29d1c253e061e38f80a1df0f1c1f3446d8c0211b2411c1b1104511b621a846c8d4f042c1f546439912190c646466b8d4e19aa814c3032051059603c81649f8f18047e3488da1de0c0c17b888ca1df223c17e89f094a7030c52950ed889a29da875c60708e943a608882dca1cf19bc31950b782060f8a838c5e10bde162a5fcc1b7036620c25fbcbf717f242dc72549d987e22762576c02f20ae2bb4021416782ce41c285bc29d054a385a340c681216d43960c78420a1c710e461450e181be049286fc60b08e9368e305846c97f32fdc6d3465b97f2368a092c1ab0cb6049286ec4450845059606f8164a1ab12747f350cf8046433a330c6610249434606a81a8a19734a468a8387194d42ee0118b07005e3cf216dc11105b542e60118027195142de25090b8945f28bc51950b581aa41825a3cb4718e932c60d7875482ff1be4358416783ba32c465e82991a0505960b2817f02cd42860608764963b2cb448183f1163926a64de82eb1351420618288d09c5b00dc1034da39c5a368c14e8e0ca0ff13ac55f507982aa0ca2827c037209d41de27584ed139d19f624f8c750cfa12e2838ccb119a941ae07f80fd1545418618f828ea0bf0fd451f50598c0e06dc1fa84749127225c1f78892945f0fd41f98a2e9b3b367414e8de69467226c52083f114651a0634086c51e81413e1658206a0970e1c1cc5035837a3f82814c1b5205140ae6cc8d37053a35aa2d0c5a106e540a61fa8fe09ffb033c1464feb82f6022a7f4c0cb01f13f863078fb79fc23c027d4c1751f4b420407c40d381a60f3a459c8b308e93e864c7887307e226324d1c9a308e93e7e02c80869f332d1c0214f859322272c27789ea9ef3030413e4f6b802208e2050c19b01413d6e01390b49e63009c7bc474f87e61d3a094c1b702513c76235902884af125412b41f9853607e278dc42b20552ed60148bb48ecf0a743b34f0d86923daa2c9c4930b253c1e01390788b2b0d142ca4d5f839a42da646c0991fd532260a08d5e8453090c1144b0780462c1a543c1af150d1d260e887488e1f07343874c6988ca3c3262cc33518870cec0a483288453013c2628228882310441bf4c378aea3d6a609c44b078a302e0a58420980f06640c8817c97f32fe414d82991ba12fe66dc82a51d352fde5fb8ebd054a37025fbc29b053237825f8c4a3040e041c7d04be58a8a0a3a5f1c1b50249202e0d781b9036a202a5cec3ef17392f760de81b511fd058e0d8860f02c51d7e307875e97a713ac2ff85249763024c284839a974b17842f485ca974718442c54665835e01c404986651f6d2e76303858684fb14ec13e4b8b854a0a745dd4b4588ce11945a2497188c6119c232896112de10a44b84b738856238a5b6c3dd17dd2d1621b8ac5885a2b9a529c0291e3a07a24a1c62f1ff9231682783c08d771aec0f78bc28d77250c34886bb07aa30da35dc94300622de45a88023092607340718357189614e45f186bb0cde19c42c98b4916da302a35dc4c1118a1aec6194943928630ea525c21909260a7c5a2800917e1250e5a8811b0432036c0cb81a5025e178c23184670be2221444083ef0b16222235dc4c70d762fda3a2c0c314951b2634981d30cde09fc26090ba81c712743648c0b01c60a4c0f88c590536312a364c49d189607bc62c849f093a2db4071c49d01c630ea2c9c21903d1155e52981e881c7038c24e8c4b0afa2dcc2f885e30b16155c34880f507ae164a2abc0e3093a312c2be8b730be2178c2c580db0aae18dc1e8859388ca23e423188ff17161b244a1455781c61274625857d08f211f42ab87450cae30dc061859303de3162071cac5093a312c5b980e3056e1a42562c49d02362d422c9c02901d1038e24e8593186e306c07181ef18b2085c348803116f211e423e8ac51826312c5ce873f0e8e1b8433d81e9000a0f0c20183d71715164e071823d87aa1a42071c49d08ce119407180c3018230dc7b38c0a81c706940cb80db0262127461d8c1b023a17c42f185930b0a118c23388f308ca11e423e8469047a038c6098f6516f2312c012905f17c92e7623c847d20fd2dce24e85e30be2162c82c8c3a96db178c2f882930542306c5f182c51e352d2610c8b9c968f3c4c3194b35863a08da0c0c0cf03012c4e0ba8c6295db18f43634a25805a412a454c8a9219622b2454c3ef07ea22a2511c3dd16251a460188b6d0d222ec43b0c46308d214bc36e472b8b6e1402348c03116da1cac0f78b93039a1d845d9869100fa310c24983550e26188c0188b6d017a01f40f78b930926310c231846917520ed42be851d096d2316232846900b60e023b0c4c3098a2e941dd8b988e572b145d2472780b23ce236ec0bd07691a4623384650a7214ec320cba71ece2e6a2edcb7307762dea29ec1d1091e2312279c2f51fe6049226fcc5b080631aa041c0bd0105094e07b808a80632bb486184df175200c426f8b9304a62bb403e85eb0bc617c45d9858b0afa13cc5d585cb071216e458144f3976615f41dd8b99098a0744621848f07a22e9c1ab85390cde1cfc85081f089bf094c0188aed077601f48628bb907ae2f3c1ea8bc9179a2f6c247857d0a72) (ReplayFast.packedGroup 6 0x3efe1858fbea2e715a42c55171837200fc123c247016509de13b82c0a2df182c81d516d8c22172a8adc3031e010126696829d1a7d011e2b483ec800301240008046a29b3dfc0be51498c3211da8a3c1d704c945160dc8f2aa2871ae41a64fd99fb20b72785c1b91e15450612380b0a27f1424795513d8a1203b24a5c4d506f113ee26584fa81db18344a5834c81cf03b400280e6a26f061c1cc48bb85fe0b9c45d510d8c16180456d452b8a5643d2877c605221943762d590dca1db15b4877475d838e1d722c9c0230b253c1e24b8f06850715bc1414a7d8b5e29f286bc5ab21d93e062b68f8085b715d416d508983a64222373c0c30dcd0b461a482d09467435c86f4a2f884e30a2449ca33145e224a57fd13d15fd3cee79d913f226e2af289fc301060a23226fec2451bf944f657c83f511bd2ebe5d78af4a26f0bfc470512d89a20de2895ce49227e365a7ccc9e513ae0fcc442465f824e197c1a54f93833210826c6c0610832055a114c52d04511f463e88d8c9e27263c733c87307ea264a6f9c30111fd368e0d781c896c7182c5b18da299bf337c6f982190416399a739c3f1159139a646483f11569395e54882ed119d338e8958ad493b3182c7c985249103276444483ef110127661fa89d88393072488946899d061a248b68e4e9353124c0178f3c845307bc11449a590fa26cc17489a48453338c11490f50bde0ebc89b91471cd208444d48e571f7e39cc276898913260bac4c34e73939a26cc17589a49caf395c2768f3a9cd308448a04e57931221cc181899299c707bc671825d04d5338e11490f50a06451c7348ce3131226441988a651211338e6718e211ce6334a671ce571ce608246714e579a16082c72b4e69845202f487a826b049e451c0568cef046e39cc7cc8d4f1bee007c01680430c663c4c7344f99852644f2739c215041e37da11bce211aea08fc7394229846e08a2344c245228508a605e90f5056a45147cc83af174a109c16f82930bde2e8c8a68229228e1a226f4cd1d19ba08346664689a29209ac127917119a212d4896875f148108a615a8f99228a45342f78ba3017a0ebc14980ad228e393c135824f22de45746f4801f04521a2431d8041022a0c4c61b8a2f1c7a084c6f8514d817a0a4c0568e83228e456a8a2cf99075e43d416f9141974a109c8b4916709da26f43af89e29f333e6415a91449f333e6411bc25d046d3e6605e90f505be2e9421382b5228e09ac1d78293015a093c8b48cef220e44f46a78e69003e3e6289ed14d228244f28b8cc970e9a335a8b7c20b04321d346ab515b9c9e456c8b6c24322b908de1968236a28b43d48a38dea9d073a0c8a251438416450a8b5c74d19d11f463e88e03048635228b4c9890ebe263a8b3c9b30ebe2722741c243048a33026c6ce831b1a08fc71f4e699c9231d46fb4deb9bd639a4724820b1a5137ae6f58cd3041a338a6f5c2191bd53cae0e48f2a935327a44de89a906063efc4435165931240d44c741c98392447a8b1cf9b2151337e66f8ccf041a348a8b0cd4d0416355a8afc0330c55325e64b820d194d45766a682131a7937ce72182131be5456e72781e32276086411f8d56a2b327141f8887c9e7721f44e683031365395671882131bd937ae6fb82131c9137a6016802f1bd527f618082ef13f9338601180411e7607aa66cc4931dfd08466f48cd919a232fc1088cc499b3336410b820919c1336666c8d089bd337a410d820f042a37d26f4ce551bd2084c70f4e558432082c72a4cd9841a33628abc49f041a3f9a8a6d13b1cd2441c8a651558a7214ec67c513b841644ea8a9c53b0ab1335e676820d19ad454629c8558a273082c89c514f81ea04ba8a6c2191e79452e6828e1b0416394a4d4c9a913d14526507875f147d05863058160a28f09841354e4f9c9e084c10c8de49c9f381c1058e4ea28b32641208c94a28709046a95141892644fe11f8e88a27b353c2498d9699df32a46778cd2a27700b479e47d184821f4289cc02d226944de2f085ef0b1d44d624b8f3ca267369408c8e1a9e7b008c79e81e8a20f00bc0168e5a89eb125c0f4407f898a090c02784f500fd1be619f86f89fab3f5488350d78c16435a7e4c60b1f9144c650f83f5112144260da83032225441e8849106a25f00640444fc989da3f22896cabd15b213b4508512b958e0fcc46751298c163f22893c1bd224b183c23a8f531f89448e3978638a24308fc71d511f8c1a1492806caa90446293a7ead109036a06bc435440b8b3a04f4219840a8d5740343558fd4973b3e0424649a38c0e0fbc4d18b9ca23b06640d080651e1d0e76268839d06f1446e22485caa233052c4fd51179b1e0e1c77248bf8bfa0fd445f5115888e29da868c6590e49422e2a885fd03720bdc3aa8587a116161a459c6070abe0fbc459506182e2072a5f6cbed0089215e08a88568bef17dc2fa85ef05ba06a483085f70bea034486851138c1a0d3a888c42d156d2c7658e9113222223f2889c3f507e62c5a888c3ef11e1443e6d4829d1c314436303860915a5442e14d8dc29e7f008c79f5109837a06c40db8862a20f233c0d5895aa20b10ec2198af0a20713441be510180ae01540d444d389a608e213ac2751ffd11c62fe83f5086a11c2536c435085629b211bc4d3046d29f62258a7ca1ff07d481c4283860e0a0a37cc4611912)))) (q (q (ReplayFast.packedGroup 6 0x3a5a012c06b1d320e24035806d076e00942478cf51d363a5408d88c5214901b674983d11d2d01ae03681ef00d50d6e29c849d092a0f742be83c10dc61b84311873f214d01ae208849506ba0f441a9806b070e38447098e0f018614e41ee8063078237ec31481d1098a120c24e8e1680db10441ae83d106a607341528d5f0ce219dc33986e10e5e188c1e18eab018614e4036848106b60f021e1c49506a6127424083c31d4d120624a853909c64542208c35d07a23ad475680691a050d761c48eb907120d7467e43c38afa41ea1aec38900d60e1c75080631cda090c017835d1c2a3abc08d841086bb0e240128eaf1d6e046c240406b804a0e1c1c4835d078601ac1e88ea11d723abc26c811b1cda090c74b802f0822385475b848197d2086c0f882b51d21104624a8ea280d710441e18eab03de01aa208c3c306ba1304012838706ae030c2088481005e3ac474f848f093a136475a8e6b0a720744027862a89033a54208c3c308221202034c11b01860d5c01280688903046c0618357004a3a6c034c02f07ba1d4c240847d06c61b1c32c863d001e0394034804088230f0c08d80c306ba00941c384950a7242ec20887531d3223162be8ebc8ea7046c0618025005e0f741e090910dd110467078e0d09b237ec0e8804f06ae00bc1ee800f0dd20f021e1c38906ba33f41e884c1070e33e467b8d0319f60d5c06184d9092a14e46728cf503a233fc1ee849d11890d761c4835d078633f41e88cf887870e1c1ae802508220f447538e9d02360df41c88e93005e1d4c75583c3213d1d4e1ae841107a23a9c8528eaa88230e241c3835d1d423aa41bf837d08220f2c1c884951d5e3a5c08d802f0ea638541228ea3854a357c670867900e6195c0734753805e046c01281d5091a126c1b083c38d8e196431e81f100820a4c03980e686bb030c1c383c31a0633ec67b8cff19ea14e41be849d07ba0e441ae83c08787030c1c383890ea600bc752853907863a7c758837f06fa1274200839106c241bc8ca43c381860f741e183c120de415a3a9c7531d46009474c8e9b1d2a123c2be811b1d7b133c7f94ea39eb638323a9c1dd048a3a8c08d90810ea63af27adc0c3070e00bc752806d1c1e3d6c7094ea5805e3a9475a8f5b86fe0df41ee84010722463c1df406d81860d5c01281cd054a357c7ad806d0ce10d761ae86e2a1770a9479844119d4a104475c406b804a42947098ea700d63a52852c025023642047068e11005e0f7482b80c30d8e424632c863d01ca01cc020406b839a09145838357018600bc82e867100d6187a612cc250cf13a8e1c38eb1091e3a547098e9f04320df48bd8391213d0f0e75b8ea31d3210441be837f005e3aac1c8840101860f748c783c2a103123c0128245160e086433c90cf0cae18ec0398045001203921aec2b906b941ee852855a9f7f15ac7df505d843242ea7f6c4671fd9416e03c9090a04f0c547934ff38a72030c82e4f6b863e0a42642c195034604ba641c603027a10cc848472d812629ca2e8c4730e5a103218cc5d1063131c61018201090a3daa632c3011e01314e3c4801c987f30fc87e88e0987f0bdc18188a4982306d47f9407b804e07ac82d807a97fb0c048404ad992060bfc56c4beba04e29142778b32979f07648a34bab86922e0e13483b104d52d7e0da81b910311d660e7915e846b08d40f78bce899f0a4c0f84235a33201f43ac823508c611a41da8b5f015a133c87947598eb2124c03e47598a3a466403e823501c612e4392867b160e2d7a364c46308d21b72267c02f187d09fe03e823b87ba415a11ac23517fa090411f919a846b32141dd8c53175608d45c1824500a2320c26782a5005231948cb81cd04761cfc03e90bd18e108ee1dd8c5306aa1a4c30f823b0eb22fac0168b5e84770c5c18e827f182108d66428bab054a31941dd8c5306aa465c24c8059046a304411d907b0d9108ee152864f18ca2d7c3b28c70846b016415280290776314c1aa91970932073418e823b046a130412c8beb20f619bc33881e904162d7a83dc0e300f9155e24c855722a12eae5d58031170601640ba907aa3372e0c3b08c8298cb030c0608c64a33301f410c8b5ea32f14ec29c8c6598222c4463251958a720f0a7f2c49304322c1c7f2909a9ea745bc7a99112a32715a41f34519869214642fc4153993632ac14d8c94829f054c0a75191821606fc0974a85878a0f620a7c14f00391096186813286ef0f14876902107d2179c2b88199021e12341bb84248b63055454245af8b5e16c4246518fa0de0d7a20ec4cb099a10728c0d187077910f61e28ade80a7118422e8053098e0dd21b6c36d230210f28b9c61722e5186630c9172a163117c22d90b0a31b016c043518b854a164a1b7c46108ba0dba8c4c24f04d90ef629c845d08be0ef221ec45d08b616e421e51878dc21bba8c2c6f30d850db6230845d09860db2834c46108be41a28c1c6f307f10dbe028836ea3031af437f517f8c42415a8bec02f06bd0dce2618372a2f71b1c310867b0e3a2c1c2769072a2f3186454a5177868e15ac2fc50a380c6428a6b4c019010d308e6a5829b1ad1135e19284d6972b1514145454789322e522a1c5470a8617e22c3c1b90c12161c1a74c218b5a0ca2287cc23184206a21a1c50f03ea0d0a7dbc60d037a3eda8bac5670aca1232123c1b9048d) (q (ReplayFast.packedGroup 6 0x5400c81d70f5202340ea81d90d110b5e00a801903ae006c3d4852f03aa37aa00dc08d002a09bc00d80190ffe076c0eb88070a1209c405e87a9088e06d43c6848b01da0b7c17382d70fa9122e00c8015100e13b43f84447802a09bc00d80190ffe142404681d503ae07643448f2a811b00543db80198eee09bc046809f179e140c05e826700321ee43d781bd1e9a3cac22383890f6100663bb808d04de075c13381d5091600643f187db09fa149e2768dea803309bc046809f179e02f4133801921ea1c5a00cc26f011a3f1435a87371e9a183c3bb809f179e140c05e826700361de4293801909160df43fa8429086e10d440287a121ae20223bcc1d503ae076410982190d1243d46fb477784de023404f8bcf0a06099c3d587a30f4a06f479584ed0f4d1dd61078df08edf12d4293476d8216011a046c271011a1e940ea81d703b214bc3d78deb1ad21a22046c2711f8a1adc3258f4d0c1e06f413781d703b2145c2978265011a35a43b680b30eea1dda3b6c76d0ede1dd438b47778f463f3c3d3477583aa075c0ec8d951bd60e2434487b08ee7308419947718c063c2a3b5c1b91d51091e04982468ed306f44ec473d836a0bfc754471783aa07642cd466581263e6230ac1b92225063e0ed81d703b206640cd8fd8802b09bc00a83ad031d111e0ea81d7088b365464b8c94876714246d142dd837244fa0c7c3af0916006c00c837d1ad213f416e818f0766113c22386150f2a01d42224615803601cc0d684450f661ed4284809306ce3dea223c76f0ed601e4222c4ed0036360c22283670eee1f740dc873d14e5111600d87fd0ef21cb43ef43b38c2a11142d585ca831f1854245801906fa076c0ec877b10021ee47a58fdb0f42063c86e8c210fc620143ec84310cc90b7600d83b300360b7438b876900ea360c22388030e5a1f92223c075003617fc3b887dd0a12024c2238ffb0f311dc67f881b90e7b02347958503179d111e284809306ce1cb432687df03664454223873d0f051da63bb87730efa14245328f771e561dac3bc81b5222a111c3b4873d8bba2a5238bc2dd00361dbc3d987bb0bfe40cc39e86b91e161eba1d9c77b10021f8c3dc880901263fc216ec4ed09d21eea00ac3af0eea09bc00a82dd0f3a09bc00d87e901261ec40388a730fb5005600d845100290b8617f9170802b005416ec3ad0fe9006e055851b179d00563ba801909160df43f484610a12024c1708015179e17847d9401583b6075c1ae87eb0036005400c81d90336068416e855d0bbe179c2b58a95222a0ca43fc8c530fda1f5c30280ff03660cfc2d281410e2d0b863f4850908c2070c3ba81db03ae07643e982e104ca066c23b844f208217ec2ee87fb0ff21f6c194856103720bac1a790fb0fad0b862f08f4a84df0ecc13782e1075e1f2a170c7c30f8a075c0de83191f8a1e5c35991251e9a1a7421a84290f9e1f24198832f08a61ef43e087c705c20fc41f782750f7d0ece3e287c31fba0ecc3b881b9075a1f2c8928f4d084e10dc21a84290f2e1f3c3e4845302961f1c4fd83f10efd0ece7df83b30f953efe3e287c30032122c7a68437086a10a47df87969fbb1f0c6b483b30f963d348978d6907661f2c3e28019091610d42148fbf8f9e1f241d5837d21ad3ee6284911e9f63122c85547cd8a1206f479542e18f86075c17a82f705c21efe3bf87cd1f7e1efa18cc4371e99048e0d9803f02450b0618c82c09f3318241234f2f896a3cba7adc1c31f613d4674185910ad60c3a7a1c5e717453cbe0de85091d513c4610982191be13af612c826a8977127c249820d09753ae630782469d6310e43af4def842637ba68cd1551a06150468c475989421d62756c1b1035e06b44244eab887216fa754c60d1f713a9e70d8ec5048239ba048c1bb01213a0e30b858a99df0b7c2c8459b9d0633ba2ccc59b0b321c4a752c02f00813a8e09e843120b53a860da91129d3b1cfc8a84e6d9cda0a6c7434e9b847e35ba74cc2f9060a02d2238c1b708e13a5e0dd8f50908b1b7c3568367226e2112171c2e321fd39d61fd83dd019215048c383c09c47109c7a6473986ce1ce26bbce231cea08fc6bb434d8c060d3274ac19f0bf13a4e1228d6e9d2314bc1384e8f839a009c0288fdc8673115c2d883389ce73a3c14d8ec69cd706ec70acf1108e538462758e0f8a122762706c2cd040d36568ae821922c1308e6118d949bf7142489440978da21a1c36c870b012e0e626e2c70b1b83192481e4dbd82160fa23aec6150eb9095681e8f2f04a91a0e05586829b7713a44ec4db9860a0c0446a4cf9887206c47a144c98992132c2fc4cf785fa267267acddb1b4a0a6c6de4ad3a262286a52ac8d11ce62b4a2bfce3d0afe3902462d05f113122061a480a300c206a23a9c91b123e0fd442f46e391023e62315c9c910fa0fd44e644e395720fbc55a44d987ea221a240ce1f0afa388a209c1b1085a11ca208c4ed086e27621e1c2ef14a90ee60dd90ea873f0424716435d8aea43a21add0b320ad08e603184d9047101b68c186c280bb01741cf837a80d7104c4a5402580d600940368dc11b7a123c1ad8dbb001637121adc02507120f446df406d80d60e241eb8eb91d6e3abc24a800b07aa3aa2005c3dd093a0d4c2be853906b6002c00483630d86188415c872f0e3a1c4c1dc855280d700941c48db907ae) (ReplayFast.packedGroup 6 0x2540c6466188c611945788141036a0cf42338ae901fe11a457084590cc2024c335c26710990be6233823d08c60bf457480ff08ca2bc406f813d00620be48704369822a119c23185f11d06179204cc33f013219ac7e642fd85fa0da231bd11112a90bf631b823d08ca200417e86c90dba0bfc20642fd900218dc11e8331101230fc55e88c905fa296a404c80105be178c2f8858c900318dc4008331047a119442986c907e22022400c637047a118c233846510021794422885307e21b22422c5f11745200611e8801206a296a400c23d206a281c0f888011365202681a86dc900b40d44d9463786d203cc31b46dd956e10ac55f440d939e10ac4e34131834a065c098436986d2056c11e840d12d21b744aa87b58602244a36ec369047a056c4aa8971047a10344b483ef206910362f88e8286d3056c11e85f108ca10b45a28ab706d23a0c57a436988ca0fbc81a8301138d056e11e846502b60da40ac87fb0dba10342168ab70be2119489383ef17462bd236ec0db08c61194578813d15f22ae443c81af0d6e199c018815e89e70a6c5df42f988c60be44e4436982b6036c11e846506d21b7407988050ef61b2427980f70f6913ce11e885301fe0fc423284f3157e0bd481a44f3836e10ac2798ab6900b140406d8463026e05d40188b8c8dbb0da40ad80f3084e08f40ad836901ee201407885eb0bc607c42e58c7d179a13742fa832f0dba0a3c403c29b181d201611e846308ce17c45d185e48d932dcc46d4369847a109c1b487fb12ce142436489549003077c5e646c988c625942f585e3037a3cac26e85ca82b708f42138197033e1b240be880102b6259c2f587fb0bc6109c1b485090b96137411e88051e562552402c23d037a2552401c1b705fa268a0adc427033e065c364817d06d2119411e8801085a2bcc284869102b61fec2f585e30b9613747958ab69003109c0cf81970d9205f43488369047a118c57c89650a12056c40084dd1e562ae2400c427033e065c364817d10e21fee11e846308ca1fb457e8af1086625923f6c7e112d610ac4b147e1885a10e457b47b5847a118c23287e114e91e3e63682a517911d8630f8bb317260a6c5cd46dd88c611a45388a6f14d21f3452d461f9716305414c8bda8beb122427e4369847a118c232846915be2b84216895e847b17d43c786dd070a08f43b08b78847b17d43c786dd070a08f43b08b38847b17d43c786dd070a01f411e85e308c617c423483690d2207bc1ea858b076a02b430f87b50432008c576876107ba2df23dac46708ca2f6c5e4857d0806288a1b4c5f50f1e1b741c2823d06d2187e3b08b8086d3008406d807d005e0d5421381a50bc6118c23381970be2119408d858b025e2c7483683d90afa12d458887b5182a18cc0e980c10c42187c1b4909e8beb17d43c7d0c30f1d1b762fa8427034a118c0cb819f08ca2d4c628876116f600c40ae80db023604bc0be886b085221a22fac23d08c611a436e87fa847b1194234851d0bea0de43f6807d0a5e316c2478c5118662d4c11e821903de2f1211ec02f00fa038c25c871d0e46188431d823b0f6a08f462646bb805a00bc35d47ed8a5e01f41c18b670fda086440147ed8706311c5b38c7900fa038c21385eb0bc607bc2e58c9117ae20042be802318d63f9c1ea8b110fd9200e0f78bd68beb14bc2fa480188c6119c232840307ba2c5421a8b0e8fff12442498bda8beb17d42f5878f09b61fec3fec3b11f3d1fee3fd8b8d070a316a3fdc38907062dea3c7c46508d21e3c7b287fb07122de45c88b7d092a01f40058b808ff7109c5c680310da3036c1ec440d968a25c21ccc13d06ce0e2c36886d90dee0e642e9840c8ff310a47b947f58bfe13ac75547f18ac642da3f6d10f054a442a3f5cd9b047e3a323f4c0f508491f9621a875e8fc7020447483ef11c902061f8808081530294054900e8adb15b408683e88b633d1c2d847e194da29bc2178a7e8fbf10d47a647dd848639323edc78d0bbe1eea3ecc4e9039105fe219817e8faf0f141f447d58c1626823e9c5ff0aa20bdc2dd8fd121a51f3e21a8f728ed70bdc3b547cb80e21c6a3e4c14502f91f1e04981b900ea3f3c1b380b10b9a3fbc32247c59f7a3c8a3e1c50909da3caa3e0c2cd0aed1efe054801c8f7b0c1c7d547bb878a0fac22490f882ff04f47ba817f1961174609e81b10ba11ee60dd8f548adb0f9c61b856d05190eae02d8087099a0eac27e43619eba0d823dbc42f0a122112208c1b1082112fe221847703220faa25ec4351b7511e625f847909791ed6010908c85831acc357869d0d4a0b023d9c89303be1ec645480b4809301246a847af805209ba3d5c5690b1d1ea612082451aa51e9e69e82431bc9058e21681628f4b030429d908884d7394411f8d5884d30054127826904d51e8e7278cd71981197e0da865e8f430d7418947998ad2216a0cec19d1d291e5e1808f2e8e7310bc39c478d8b56446a13bc1bd1ea5040608082768f0703547b5477f837a2d7a3bec56517451dee307910c814f093c00a80a68ef308648794777822a3c7238bc219135119360d588be8a8f09046744269802a093c1d88268891701d4276864c8123182c04844478ad22e8a16bc56b174509be14d853b0a8d023630d8f4a8037005412782688033052c22589fa802b005400c87e104de006c1338d6905ae))) (q (ReplayFast.packedGroup 6 0x5e6339862320e5056e5ad81ef179a00c40568c3b0e2e01f2070c0e101d32dac0f78b430932026411a83d707a22cf45ab80290a72030c07483c107ba2d42074c031013208d423184650dd21b8432c873f1e4a0d648a840e181c22c640ad817901d20adc58c8179032e119c0d288f302362eca0d2c099034a08d2074c0e102b6026411a80e9034b0f4463683dd189503a658c8179032e118c23380e911de046c15b8bb281d307bc0188099046a0fd41eb83d118da2f6c5d980c3004603a4327862104fe312a0cbc1a5032e453a0bcc031013208d40d2846308ce065c0bc415b963200c404c8235034a118c233819702b605e605a90db1151056e07082b703de056c0bb84631632119c0d28197025e05e40fd86e282f300c45c98bc90042046c06182970c9e1b8414a83c082b72c640f78031013208d40d2819708f6056c29d8539034e04bc112811b02f20f446068be7058a0c4a112c46708ca19020d3c099046a0f4c1578c0c833f008c7f3413187de02d2070c197034a03845a681ef177e069c0cf82250262143a112c0230062089431c865502ee3fdc60f42258046306c5f981fb843201f20bcc023041628920bbc09907a208d2071c581056202d2018c1ef00622f0c0c080310d220a946254031813208d401883d705f900c60bc803101c6026411a807d04762dac15283d71679038e0c086c30de618a4363865902f20f7401881cd06a608f404c846308ce11a43b080e317662dac061811b00420394017800f07820efc47788e507f60dac29f86070ba1038e0718293054a126429c8b3d02ee43345cb4177805e008c363867b0c621b140e683530942082c33481fb03ce13041278225166a2e62018c17902ee026411a8bdb02b62f241ee80310d8618a41e080c307ae2e4a018c17902ee2f240188bbb047a038c149833f219a2eda11ec099046a06940cb90da82f305e40c08ba882f331f41528bcc818f008c016820b0089031659b8539013211645e1829f005e0fec1e0835f07f201042bd80c5018e024c0dd894282ef026411a83b707a60bf2071c177185e0a4c07082a503e22efa070c099046a0f5c5cf40318062036c13984cf0ec1020e40c881707de206a018c69102ee07bc01884f3185d00c6018827301c6038404c823502f20a4c2f5819f0666020c19440e3813208d403e81ef0ffe038c1e981d317922f6c1ab8541179a15f413385b70b92154c5eb873f047a19ba0bbc1ef02ed0a7e5e4829587ba2f0a0c0c09907ae08d20bbc17703022f6c1518b9283030a7c1508bb282ef0b7c0d2829501b60a4c0cb803102ee0a845c88c15026a06020bbc0db0062026411a82df034a065c5b78bbb02ee04d46404395856606021c9c023042a155a14bcbc91fee2e4a14ac297052a2f6a1b4c3dd067e41bc5f7434d8c7e0e02133c6910062099a19fc3dd1e810bf623284670ec23d9c3c78ba685f3126414d915284cf2c4c5b7415b8a7214ec0ad8bc8847b130c2628bc507762ee20adcb11177504c608d811d1699049619e80930ee206e484940e197220a6c5ba4099847a069423181970be211940ad82fd14362bc404c8a6f024a0edc5888131065a0cc40708aa912ca2ae413382df05f20b6457d8a9b20aa0ba446e4267835e118c2328af10b4a0cfc2f185f1069a2bec2c6846308ca2bc42348ae108ce2ba422c830d11ba03fc1b4826706950d360d7846308ca2bc42d2833f08d22b842338ae908b2157c30490870d6e1abc35686a50e2a103c80a8397149e1f2c335413185fa118c11e809914de049458883b708ca2bc42348ae108ce2ba40ad81a5032e11643fd8afd01ee0cac2ce8ab91552180c0a0839511ba415457d855f05f204c41838a9b069a040c35986b70d5e1bac356859f07ca0e4c20742f9834a118c2f882df05d60be21cac33d08c61194578859d08d22b842338ae9034a11642f880ff06d206d4133875505be0ba417cc2d91535099e35986b70dd61ab40c683e1072a103a092c26705fa118c11e809914de1194578846715d2056c0d285f101c20cc44b28ab905f2036c07a82b7056600c446e82d901fe0da409282e915350be621383d884cf0bf4231823d013229bc21387fb01bb03dc1ec409988ca119c06e8f6701320a4c231823d05fa2bc450d84270bd6178c23485cb15fa07c41338f6509be16e462f840318d9037604c85e30bd6109c2e587fb052607c406e426785f2099c1dd8c0317ae090c5dc426789be091413342f9971a2dbc5be82410806176a133cbc508062f2206ec463047a0bf40ad82670ec20da407988dc813308f417e846308ca11a486080990ff603744e44267979a201c63e40dd88c6119411e82fd15e2286c0ad81df03de2f142018bc916221d8407988dd06d22f3204cc463047a0bf423284692182037404c803113920a4c2318465047a0bf45788a1b02b617ac0cf81df03e22f145b78403011602245e480591622099c5dc832920190266231823d05fa037404c88dd0526286c0f889c903be03cc5c940e1827a05044b2832f1551037617e8463047a119423490c105262bc450d8467139207c40ef861f178a3d9c201878e813316dc149846308ca08f417e8af10fe61fbc2348ae11436119c574815b08b203fc1b482f912ca07c41978ab915520cf40da82f50b4a050404c8a4f0cc2038406e861f04e611047a786ff0d52) (q (ReplayFast.packedGroup 6 0x23022f5c5eb05d92b5e44c82ff13212b3656b8887159a26f256bcbfd15b125c64b8888e9363179c2ee858a934b449c488495d92ba2692355c91f13ca27b435589b0959b0c0c4f44ab192ce12d44b444f9891213e254bc2290a7d23164628a448fc31d2478a9066833f08640cf439385420e4a092c461024914661d8851889ef10dc3f0448d89ee0ec400d848c82ef07cc0bb4a7586aa3a3a005c49100151da6284876894e718147cb4a71837e453233ec2130cf929b650d9035140d23ce479899294d3287c50d83ef142d136e1d8801b09b529962718abc94a31e0c15e495d9e8a257204bc09707151fb63f68a50840b004410247ed8fda0bfc1828ad494a326ec4f283031109292e88b8ef88c872c9c5868a510c862ac2402c8051391289606a80d294472af42a88abe92bb232417388b68eb314ec3ac494d81320b62177c95d05de2532176c2ed11a917ae2f5888a940735241c38e2e8e73296c533873914bd14467778e3b1da2417468d44db8a22136a1f2c38707c927f60db88c888db10d423649fb8c760002236c6011ed211b2446c88d113643f450849f58c263e742d38fec8ba3174407049cfa2ea2e8a1bec39f038a00d41be8204936f0af4196829085e70bec1798a10935b01841bd49a9806a08124d1ca13086a281a131c3210556098a0d3c33b034e0cd24d0c2df20690bce17983010169266e17f903492ef40d45204971a06a225a44ec89d086a22424b5cde91e22398c1058e3c8ee7286c8938a06841f1dcc19d4209844e25ac1078209167d25b64fe8a1105ce280a4b5c2271696082c5de49639c363b0c10c8d04928721cc479c3f5131d23b610a820919b905de1138176826327dc09889f491cb224450b83f1143522fe21484371231214e21a885285db27041768a969153341c440cec904323872438c88513760ba44d348699cd22ae2334c6691375215e4ed888b07e2279a16cc9dd0862246a140c33b066e0b6414048538876246a422ce711ae608fc70f48139d32204c17982fb11a5204e40980b48cd739bc74d8e1a821b043433544a7a1da12342b884a6902f39fc8908d8890270c1418088a2828b01940a28151066d0b961a280d2853f0b9414f4809923e243c175891084d709ac6fb428185020ca2403c241048a358a400ce5519911ffe18282ff12b91fee19d8337055616ca3acc3530eb11fb66f988ce8f1f185c02fc56b0b1500760ec812b0196034c01c805f00391dc610d821522561d866a682431c0d1d564f3912713811d1607a81f085ef21dc43d82f711111cc6666824519451bfe71e821b19991b1668f8ef51c7e1c5c76a43c39392449c4d9429f853e02d418083c2846f08dc36282431bf91b166a082411ab51aee7628e931c351aa643e89c9139a40a44d945a583fa0072089c569022516362d2858c8d233cd419d44db89b61232320c33b0c820cda335c3c907d119a643d83f1136d1986302858887db17cc0d183ec8adf179c2b7464185560ca22b7c4db0add16ce2d990788a9705c42a54089847a022231fc0d3059e0382318c0350401187e0e0817c8b2b170c2ca42d98bce0c8416c45f98c2208ea2f8d07d01f117ae17489ac8bc705dc10345db859a03822b6cf470ad90e6621883988b8f171c56b45d19fda15c4246429999ea0a648788e408b8f23541f88acc8b5306dc4094119823232ec08e8d1e8b4b34cc649811d1945167e6ba8d6d070635c22cac5c701c116366998c9c8ae713bc811456f8ae615bc246422d849e00541a4822d06463c3c069408390ae020a2abc14f0845152e8428087022608f22a2c4d501c113162bb80e0835306a40b781690989150e19183328a7f17042e280e08a3308a438c40eb92da03aa287c061215113ce2bb827e89bf12947064119824204646ec43ab87563022264c9bf07de26da262c11301a5128e067840e88d302ec05b80d288cf119c6a7848f1a99119e24984971b2d11962d385ca88c7053c2104459893200a48634441821e0fa220dd18507ed01f6122807c881f07ec146438188360e021f0c3e1081e35f411f8e78881f09041228d5c870313541c043fb8b56055a1f2c05100f9031606283d8853333d415282991d690f866a18e2b048637fa1dfce051a96090c72243bb80c20dfa050c44b01410e5e1a3810901a5069e0e081a686fb071404f80d286d70fbc1fa88ec86b3029c132403784b208e201ac037006a034a06cc0d90a9642621abc29d1ef10cfe1be837b09aa108217ec0d3028a0a5a151c2a305a30b44090811b1b410b46662811d19590a8e8998ccc853f0b944cd80b505d62672018c03117290a5e0188fe8852b00c4440427f80621322133c0310a31098e0188be4847b00c4880423b806245da11ac03117e10896018859483f700c42a241a98062404a0d3c031202d069601882d0832f00c41314181806216a20bbc0310945056e0188f1681d300c439840cb8062032a066c0310199038601885f881a700c40d440c58062150c069409992ee1fb203ecf29004e418a018c03101d22d6a018c0e10062026411a815b024203141eb8bb3149601f2062c0e10062413435d807c806307bc0188181172500c60f78b4300422f340708121006205dc5e487450c9e194431086e10c6a1bc40628bda81c303845ad815b83de2f340ad803108c611a461d807d076a08642c984930a3a) (ReplayFast.packedGroup 6 0xbde05e827085e33b2c68582191c410b5610b8cb882330464818411f8ab611ec2aa40cd813e164451a84d9023e0b5431580cd09da10dc20880790faa1424285870710fe0bc443a42d58b22047c4448a3509b2222c2758501205d047e51a859109b2027c1fa82fb13da0b54275862b0a020bdc08f811885f718ac17b8331123d0bde2768437082201e43ea85090a161c1c4e9899905e31b4c3418365071d0b5651a81b707ea164426c809f13da13ac31585010f9e12f468587070ba6046c3a18dcb0fea047e07b891e819b0cc442f409f8b22033444682d516721644066888d05aa047c682809f0a3a3b0c58384930ce6188c8398ebe85ab1644066888d013e0ec44498f13074a2b4c17882f705f607bc10883e9078a0b5444a42fb87ea00fc51580931d72284217bc83d07ea203a178c09f074a16440668f13111a0ec452088971076289c01f80931a12160c1708a0c819b164417d80cd05ee2ce2066c2fb019a027c2c88889110a181c1d8880d03760e9423a887d05e221fa17dc59105ee07bc2c8809f019a0e941ca85510c0e0ec4252821105f606ec24081df0f66229445383e900ea40f41e2864911561c2c21484728903164404f80cd074a12041ca42fb85f620422a8c591013e0ec406683a5072a1294456881911ce024c0f883b11032237403a81df1c3e160c38d88ce894b2034442862b10fe01d481e86490d6a3c0443d4395876223fc40d88e111d201d481e86490d6a3c0446940cd8b220bdc0664351a0b20bc603a8dc4819b033404f83b1023e14bc7628245048235bc7cf8e6e819b164417b81ef05e2033404f83b106a200fc684857d1a190d461fa884305f7077c24042f1819a0fcc1fa809f0762006c2c886e317f220c41d2862b13a201d404980b10c8e1914324869d0db21ad417d8c37134e0ddc17889dd191a1a0217dc3b11062024c1cd85cd069e26ea066c591016a0bec0ef81ef013e0ec42c880cd04220a8c1ea83e885f7164404f83b1106627945fc83a50c56274c03a80930162192435a8f01137d033637180830f663e8a04fc1ef0b22027c44680cd10e6226c44c84b51d86027c066889910e6164444d84b5112e2234449821107d20f1444a8ad308520f4476442d588522cfa066c591013e223406688c512c62642066c591013e22340668d05023e3b0c4b18b07132626144c786710c420b5482b8ebe85ab181407f9049054a200a066c591013e223444988f304220fa406683f507d20f1451d8a1f08521d7c5084209885640fc3dc8705030e1bdc7ba40cd948212d40668d08813f07c42c882f7013d059610a8d1c813f164404f80b502ca082445784b5115a3b0c10887b107d20f1445588a509da10a47658f2d1d9108262c8809f016a059474c820915060fd459c420983e2164404f80b502ca12d474c8ec3042234243d883e9019b046c1ea8dc8813f05942c8809f019a3a6417d8902819b07bc04f859102ca077c08f80cd0902240a066c16503be047c240816503be331401f82a30412027c2c8811f163a2cb442e82d515fe033422a84531c3a10a459440cd819a25fc03c8d4085ab027c2c8816503be2cb408f8b1d1666129470e843515fd027e2c882f703de05940ef809f096a387a04fc16503be047c04f859104e2234c5ee88e10f860e9c474411f83e2386a04fc1f1013e059425a81df1c3d033605b80cc813f05940ef839502ca077c0f88cc5023e0d442c8855104e21fe404f8e2109da179455e84531e022bd43578175065e1a946a08aab048622c204fc2711706027c0e081f10412084413081690b8a170429f80d3006a0b542f147f995aa0e9c57d87c3161515460b281f1041209c45c1809f017e0a5a1a8c35102c90e560f782d086a307c413880bd0422140459b41658b220bdc2c88165016a267c43b9029133905960b281f11c363b1c73982a51b8e0e546b7823f048a39bc8568ec482cb164417b8591146a13640b283f510f609c40de862b0f860e9c43f416586a2164451a84d9110e1b8c44489bf02ca06dc78084530d6e277c38687f90c550d462c88a3509b2221c2808551111227b44df81b706a21adc38687cf0c5528d62c8888513c626ec0da82710c561f0c1d389d082cb222448f81b70c5610dc7b98f6102c9221e05a899f07ea21da26cc4d913d115461fa8887111615442758ecc89a7097426948ed89d2262a3bac8ed0ee90b961f882e509d228d2251ccc51a1a0a6c1528cf3094632ca5a6c509144d0b961728a3e8ee31dc42cd4b4b89d6238a5a2ce2d008d2d0e05e8236967f1d7c44744a585a208441e983e99e420f9c1f484a51c592cf62b5885a967307c44b14b379d7a08da2c7cb190b1d2cd64cf912713391dd63ba8ccc9633185c138428f81a20a3a58ad0771f092c4e1d783ad04e12c4681a8a0e829f053c4d645419c6a15047094a2589323bfa47cc815109a0fc44254813858e0c7c069424b80f2092a1b5c36b11f105b60b9816d01a505c60b8816b01a515162f7856e81a3034451244d18296112c30f42e587e228c2133c26706f1035606a80d105ca0a2a133c4d10a89065e133904f032d0bde40982f716220c0c87e4b1199ee26fa587c5f9061d2c3611d85e29583232c1f88ac095ef45644e44af384760c3a56fcba30a012b6625a8b0a8fff3f543f687e30dc614244ec84370ffe21ba460c2ff05ce))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc81a883a85a316b419942bd879a302a159c989224e263a14fc8f512020fbc48342919f1612e2140c9c91366244c4e38237885a1d7a118c4971e6607aa0abc01302ad08464c888ed1329068e29782f6826b0bb446085ea812f08b419a406780ce025c045409f82ee26a204bc3ad00cd022e1d7827080cf16440458067026a027c2e280971f0e042408581a2812f025c13841a3876217d427e848509e5027e04b85010115025e297808b80ce3f2c2c880970116019c1388f870212042c04f898f132626444c48987131a0bac1f78fb6813f019c04b82711f0e042409990c5013e02f4148409f9706019c04b8271038a04cc14f809e812f1644033813301e6019c09987451706084404582b30a2e019c14f8265012e0ec400d81331efa08dc118810903fe0a042d381a2842314c41088b828567263c4c489090632262a108c51700ce04d409982b301c20c9410842b380ce04cc2f381a381ea0f5c34841959de238ec1228d88812f019c09980f3012d04d60ca81a302690a8e2f3856509b50a7e0c98f6c842303d4199409f81ea08b4199408b8b2208440eb8bab00ce04cc7be8b8304b2022c7c3837d090a02f41d3911d07ae03d407983d506f2411c199408b84e214bc0f78b8304220a7c08c825900ce04cc04584d9186e29a407a83d702620bcc17882a3013d022e782808a853f019c09980f304e20844298852f17060e9408c825900ce04cc04584d912da0bc404f829f1f2a0f5c53482a3871222a214fc2111706096426c896d00ce09845d5820700220a7a04fc09f19390a7e178813302323df41eb80f507aa36f419f813114d2128c2cf83891101084603381330e8a0842148c231046d09567008d47048638da118c0f5053d04761188264813f35cc10c8d4080cf164412a8591023a019c4498f1304e207bc5d5811d013e08441f483c9078e02fc1ea82bd186e0a444db87830642187401a85e2823b164408e825584aa07bc08c425580ce05964c78873132640a44c4411d8b2207bc03383b111263c4c5d5809f04220fa41e383d5057a14c461b906514a20c8419585e3039600d2040cf4d140d019e2c88067023a07bc04f8255082219ac0408165023209c42808331159a1fb479d8fd5074e3f248938509136909560b28081013e09c428c90ad05a908ce6fd8914834b42b487a826482d701e403a881e82cb07bc0408067013e0a4c08e87d10d7610445668b83049e120477a8d1f1cca38fc2c9867f18e9047605e808104e1021e28d8086810316440f78080812f0ec4045408180ce020420880970a5e1f4208cc96301571bfc10b8164812f02042088b8304be14bc28b83b100ce027c753875720c2022c0b58175034a0af2043c0ab04c902061d88067013e0a4c04087750fda0e943549127137e21ec41683511369020628e8d051c36394c8a58ec30926164c24f89ee80cf07bc2c8808102321b8c108806708221542033c0810a5e02041d8859102321b8c108808b013e021c2988b83074a14b407b805b0822019c2f280831756006c11981ff0ade03842d385af04aa04743f6836b0fc606ec21483670126025a12ac08305e20acc27785c711f61f1c475423381020ec408c808b010e00445d5854a8233164404082a304660fa412a852f09b20f5408c862a84ab30dc0664233810214bc2c88211013e0b4407b83d707aa0b6c1518081094a0e9431583b10036088429684a706ee11041f38231046626ac12a86ab129a0fd481784ef0c850b4610885910c560a8c040852f02330ec400d83a502322214406887f037601d40498377110610a41b380968233163408c824505a1154629784d98ee208da252c757046d0a8e04082a307d20f5404082a307d230dc04f808107620af4832832b01150a8e1d8809f05b6022c07b82bd06563fac151441184b22e0a169c03f10990ace08c8ce704820b4212ac80d10ea221443f807504a90a8e83283d8819b09646384081819a02040f78210810307bc04041578022055c01a408184e202f404085910eae03345c1826104e2027c5d58ebd05460acc15e82d30ee214fc28042b38eae2b341598f2701ee3cec1d384ed1faa1f8c3ff85090f860fbc2088956890313b479d44699aa21f74705408183de0bdc0668bab04223af404084a5046d0e565a588de857730dc5a24081857603341088ebd0102032c11b40818196027c06682111d7a164404082a3108a35dc2be8395066214021cac86f11c20c6446940cb82ea423a05dd07f157502060f780cd0422020416880bb05e2090475e8ce68177020404f80cd0a0208445d58468810309c41d380cd05460fc42c88211036e0fd41ea83e9163a1ddc56587c3010102de05b80bb01950b56138848117050a8e2c887ed03de0a8a15dc2bb013d0a8e066821105463af45a18270854716443f68394823b048408e82d505450e560f780cd072a08445d584a5813e140415e85c9065a0f64138906505a62a5a1cac0cd04220e5447e859111fe12d404f83d71d9203dc1ea886b07d2179427e8431083a23da1cac1ef0729120605c8264872b03341088bab013e0e542808469857a0a8c2e285c102ee3af41388ce704522a5c11f81fb05a616347168a5108d10e5604f80cd0b22084426e80f707aa0fa458e8ce304e23f5475083a70d6a1cdc0e485230a122b621c7c0bd1fd50bee59883f31635) (q (ReplayFast.packedGroup 6 0x403c01c83e90af207640c78773070a3a7c14d8ee483b338bc71e8e251c82150471a849d092218b20c7c23f004e077c0f28e8119d23e3473b41318fa204c43b9409b868a076c18f809b02b505360e2810682773abc779829b1c75041e5d58b8318c60ccc07485ad02a2041c8b68310812b1f4404a413187120e147714107831e0cec1998ba5045a05342d28264818f13244dd89e313a21dc489e409593e204c481a89f680ff264c4c687a522c901f63b888050eaa40d427489bc80c744ac04a8760800308d415582b5061a0a4c16f8001017a0b7c149830d056a0aac03181c5025e041c7e08f7f072e3f5c6428115076202b41d38f0316262e0c13484c5049e447409d85b704520b5426f859500fa031c7258e491a9a381c7218495071201fa063cf03012a031c24c81eb0cee1cbc0ec82f919fd07666708009005e3b746bd8f311b9d031e6cc8e8b1dfd0256403912a80fb3c0c1d880ad00fa031c04a859a818f031c0e784b50afa160a0e7ca111272287c18c8a40818f35446d58e4d1c8e0e2480e40958fa20f84234857d005e047c891804080fb3c0c10c84930b3607ac03e8677012a1cbc063413b8c821fec4a540c785f2047c2be8cfa812b32ac3a68cf080fb32ec6808d2b0eee1eba031c1c5025e03ec7e08f7f072e3f5c08a83b1015a07648568fc30096016403183a71e062c4c5c180cd045a37ac4b58445066e16dc04a807d1c9638a44008da71c2e37d424a84c301821d6203ecf2900fa0f9433c90cb018e397a04ac66b039e20041b58355070e15f454e896915c61fdc5328aab15f6047c1a086fd037a04ec16082790e7e1abc04a862e839f086410683e519b500060e780bd1f8207147bf83971fae321408a83b1015a3c0c58982b3098a166c3e883e100020da4895802f0c7244d432a8da72142385a1b4c3e10e2e0da2262c57709890ace4c9898d131e0fbc15943698fa20f845f48468839f071409781051f823dfc1cb8fd7022a0ec405681d9215a3f0c02c80631e062c4c5c180cd049e08b419b836909ea392c6688e491c5237d47188e17092a00041a984a1039e130c29d90e689eb13d433c863b0002345469483e5194d0da678185330ab2109c1e891670e061ec46668cc319960da466347b1968e0002381cded1bee0e1c69e45599f5e0a0416c8ccf1c76391c5f48e268a6716dc2ac87030a660f447d783ce8f4b0fbc4c744f583d213d451247038e06156433c89fb1a31156624987030cf219dc31d872f000215646818bb519791e0e7768d871e0e38e23bbcd1f0afa34aa38cc57d0aa508d60e28fc11efe0e5c64283b106220cec19986110b5a08d45c19071045a0b52321c1671d4a196a211c9b10845131638c8c1d09890426084812e8863190c2188a7e894f11ac2538bae8c6f18dc56289608c6f10dc214896e8b1b11ac31b84370b1911063bf84408e0f1dfc38381b310911dd645e87f111e11dc64f189c909d2279a3abc52d081d1d164ce8f4d133d1c6e1208d64894b129405a47078efe110446747058c0211d208ec34704ce0dec1bc82cd02391bfe20c837a8dbb40d44d146d999be11141c48dea8adb30dc2b64577982e17d487a85770a7d0d461a88d508da7227444b45cd885228f22d4c6dd086a1732220c1bb0b51103e220840e8d7737bc66546ab9b22329410c8d4a88af1fec22b45b38b660b247a44691999e349c14d8cfc8cff363c6b3829b1a9119ae22d845f08c22c122f4d00b0bd22c0a323c84d07de212a032c065008d190e25189468bd72b3c2178ab88b9b1b742148ad08a331464530432790a617344904099864e02644b2897d085e25ca264c75f099117a68058983086e2cc22e8ca5b0ebe29ba2e6c43713cd16c66d6820b1969167e45d8e568b1b256c21489588ae31c0c24989ee808b18ec004804489ef013c0288e7a8407080c5ce432789ee0c9a131c5dd04c50f9612283e489f715c41f342bd88960af208ec0a302390e060308380828b00440a244f986a60d8214ec29d0f49098e2f48262898b13e427d861d098908266fd8a8c834306ec1044065833206840324583962228fa269c4d301c115be21889348ab71334052455580e6262a136c3b50d0609b22a8c7f1158d0ece4f889f9124a0ecc4f9454b885223ea101c5df040514660dd884089e725ec2188b2489b306ec41144a7886e10a44ba4327a20a0c9a251c4a30f21129653783ef14d5128e21484371289120648d891f07de245a0bfc3b702fd029600d80a50769100e20183dd06b511061a28288864f2bf42188b26851716c414540f9923e01cc41940b781f202dc7d2419d858e0b24193819d01a50fa61f487c0814b0e8405287be818f18ec063443f87de271220fc6a90bca25aa16cc8bf05b10fee8b190c0879b04ac069410f9c2e379c1098cc280cb019408743c99a22082c72e432781a60c9c14743c7896a148a1ddc14b083d0a36784828d020a04ba1bec0d71b190dae66a8e4b042637e21a8c57d1a99080e2f385ef0be61742100c4cd0775035606a828c82ef080c0bb85ad03e6089c10182010c6205dc008801307f50cfe10a821b1c850bbe1778808852300b424f829086032444039882c85df0bbc18082e712a10c8641d807312690bde426807112c90bce5c1852d04c90bc62dc843e85db284c81a8a428547159c151416b82d6244c038882e85b7) (ReplayFast.packedGroup 6 0x89c49882df0f31089e14a893507e2089a159c3b11042242414a893503ea24ec30083f5036e11d43858649007e0c148008fc685531c2c0c48fba83eb0a5449a81f5044f24244cd892a83eb242414a893503fa0fd41f88939126218447a18569047603844938349044e07d449140eb8a760304075429985fe0d3a14ac3af1ede09761d68936843b14243ec41fd852a07f4000825d126e0eb410e893484bb07f412e892f0bc2140c14a8605053224d454a892d0eba110c49d893309d21edc8024299852a07f4000821c83fb0a6449b829510c207f41d1892f0a060ebc49688210366024c4958303221202c60e486b70c961b7c82580b0853321841d681fc84bb17bc7fc825c83fb07f414ad071127107f649a81fd043b087441041fd836e0ec40fe8937127224241fa8295074e24ba14ac60b1f6a29ca12ec9310722145428d83a3126a24dc14a855f07de0974410800110c2416438489090e9612d41828660852b24e479b8821000207f4430425d852a06cc497851b1246145449b860504ba416214ac92f074624d4430892f0a36248c28a89370c0a17bc0dd8ff912620fbc1dc825d9eb2242210ec25d07ea0874430425d87721c4435c892b18ca242210ec5ef07de3fe44984211885224b20fec3b1126e06dc49685030bde12f45d1893a83b3135c26941cf9a6234e41208d2c831f063c55c81b511b9063e0de89fc82db110c1e284bf08ee179c872403181c20b24018414f804e079a0a6c02317d902ee05d84ef063d034e01a84de81a310444b540c58c620664023407b962a084200ac0d302b20a4c16f8001076202b415a833106560c4c05e8b8301720ebc30e8015084e05b408882cf0596031406884451bd60e1c0a6825d1f06038440084d7092e0914025807a829b000413286890a06087444982c081a30b7c06283b10c3a00040c782b30dc62c543aa80d104ba03842cb85bf08da1d6c8a189ba81a3000437187d0818b00041d886a901a237aa00ac0d306620ec41d7861d01722e0c0e08001062602f4155861f02960054208825d06ba031200acc07049e00540e0800106263f640fe87c881a70aac15a829305be0004056814d065a0c4c05e81d901a610447c1835d083e053c14a81c50082073a14ac00107621b8c2938b1c839f1b1415482451405053e00080ad043a073c4499165096a0712069c1d9029a08a405c8b83179e02fc05e800106260ad414982df076202b413282cb03fa0b340ff80d30b2a0e9c61b829500c6166c1f087d10e2e1b8c2f28b1d077e12d42d3814f0aae0a0214ac001015a08740e7889322ca12d40e283d9052a1bfa0eccfa7029b0ad4149800107622e0c05c80bf06260cdc1d7861d029a097419183250c7d05361d880bd05be000405687fb08ae026461b814d03b204dc06888930ef60a6205bc175016d010e0218f8921350da61e28098869b05d415b85f08683334408d8da6863f13b456d41c59dea07146c54319a24e24aa160c2ed09d20b045b180ed14190b0607686dd14190aa66aa8ca322763522153c97714210a6627784ed15b626047518b2a851b00041d8857300020ec41ca428985ca04da140c4a709e509e621b8076846b00041d88a5481a304dc3af80d0843f326c0128d00843b00041d88899147e07965229029141d05a60b483cc812f025c5c141d9876202b436287d1026e0bb43b9875f09d2283a0e2c1c51c79059e0b38bf70432084c6ce836a838b0f94770418fa1de27a430589e48113125c0444177a12e3c7a0a8ccbb043236a20a6cd251c8a3b6438b8efa828b09842ed413b93563fe2074c4151359035e4e683c3087e2722068c0bb140d031e06b806108320d32000c00100cd01f65d580d2800302f400080f3038a134403e81db190a3f047bf812f01a20e5c155828d0512122418e83a706f2447203ec00101e613447bf8a711eb60f4422a83a7219207147e084271efe0e5c0978fd705be0ec4796807d04d22e0c063896b1bd604dc3af80e9061a29945f583ef1592041e2768a0a81d30cd4188822d1362310a063cf0f073e3af42428379028901f60e28fd705be04541d880ad00fa041c07480c68263441c79e41079e06059c5fb865b0c862fa4576863507ba19cc3c1407d85be0ec4056829900fa1b12074c30d0e89026e24c8f3e812b124438c4039858a00e2044c0411c9212547254041892612442478e4c800300041eb83af01ea07c41ea812b05be07141d88333068a411c04483a70172010409d85d1020e13741d987450d5601e44a08949127a1da44a34041876203d407783330136071409583450112318c05c80e902a20c8c82389ad012a36f418b85b701b60b7c08a80ad029a13742fa84fd1f62171460b827f0982403c015803903e60b340bb83e9049e15e4098818f008201dc31b858d1e021acc34e9039124e10dc4ff4077946e15bc50d404183be01046a38d4d02a635446a18d450a72100a020c1df015a01dc2c68f010d661a1434b821f043a0a9c154801f0a76124402091230aa501de1d880ad07fe1bd431e81d900ee0e140208cc883b32ae457c913d15c1063e16c828082631a4461184f7003e01043198007045639b470240959b7a03d4199904718c616b41a282df0262025426e83b3102e04ee25184310f2102568b68094826304ac08a867f027604c42fa84fd1f62171460b827f0982))) (q (ReplayFast.packedGroup 6 0x142484e8ca683ab125c1a28d8a838714ec6cc405786a6125c0ee805509ba139c0318f8304720c5c18e82591ad6355c250829d1b31015602a838700ae032c07783d707a2362c69b8d851b32070c6bd40458052116480180450cf1070e1ee82a5092e030c29c834507821c3c37084ef1d3903be1c780cb80aa0e0c7778055070603bc1c380cb1b2103be02a83831dfa01541c18ddd07b203bc02a83831bba01541c18057092e0e1c6c882a51a4600a40e180b71d6e07740ea82a919be036615580d883ab125c15280bd005207a433c86572106039a0e1c057054a01541c383831b2213bc38786790cae03bc14080e681df046c691405780aa0e0c02b81ef1c8502de060853b14f1015e02a8387071e015a034c2ad03e1015e6a683d107ae329c6c28d371b1635ec06183dd14f6193c267876480ab01546c083891dce0f5c02a8d8107123b9c6ea8d1507a23b7c77080691d9d015662a81c31baa0f5c1ea8eeb1dce3b7c2dc81d51c6202dc00080f301ea03bc0428d1500ae01541c9815b1d8102de1ea8edf07ae3b9c7758d150b7231541c98ec1056e02da0eac1c31baa0f5c7738eeb0b720f5476f8ee104a60ebc68a8ecf07ba075409081ed1d81075600084dd03aa240447789ab07cd075600081d5086e0d741b583488387036c847815902f63b9c1a88e3103aa34547708ecf023600bc77585b906d60df41b181c312020fbc19189070296108a0e1c3ad0746070c1d79149120a23ac40e88d5120e160486c436386ba23d41fc89010dde1bd41d683a3075e18643108659120a23ac40e890711aa0d8c073850d0ed50df6864813286d70cc40f8435d86460ddc47a4351a11e05641a88eeb054a1c3c33c865701ce3b8408d8d1486a309043938e7c86930ec4000886d09da029a1a2c6770e5e19e401482a50a721b9c128428d851a00041d8902481a717cc06942e38bde0b8a19fc70708d61102131c5ed04c50cde1d890ac837b06f42358fd500021362172c46b05c90076096801c85530cfc4404231838e110c23b4215804e08c20bcc2a9203505ae0b580a70aaa20aa0b4d13f13a105360df87c8814b056c0df8168805b32f4016802f1ba100b66f081ef1b56124c0528d3b066e378c0168d3b02f242b46db823f042a376a016c349092600b40bc8dd1029a08fc75e8db6866f37841a28dcd03de0cdc6d543459bc2029469d848f003e37446ed821b0b0a04847c643379ba2123c19b40a59bc207bc6d58179017a46347cf80a51bae36dc6f18241160e19c400391890e9105e66f0852f1bc605e469d81ef1b5609141a2417982f21ff46db41798a5e378c65e851d1bc207bc6d5824102f10d260f78daa868b32f428e817982f2374219bc2df005a0cdc0a6c219005e008c0a681e71e7e3f940bc81b30ce218143a7917e842b048410a814c866f09042088db68653016c79c402d9b5e0ca4249802d1bb50ca61948d3b048a08fc6f182951b6d0ca605e81a31bc609047cf8db6805b008c10581e70ce6188c3388621005a05346f084bb093e0fcc1b18dd0864b0e1c6e94279893e15c203bc0a700ee09e450c43238d9210d42a5425384a607c2179c2f304e109ee23e847b043641d209fc5a304f604fa13fc0970b21035612d8b82812f03cc7e0830d037e0d140009071012e2c6406a4149829227744dc89e10fbe271a0a4c14913ce10bc4e441498852103204bc32f01e63f041868149037e26c404b83288423000418a41fd80ce00045ef83b10bea17142e484fd21ea42b4266827f1f5e07f415b83d9064615a41084323879e004c26f82d483fb17140fe431f80020b3418941fb86a2352206ac1fb01a907de26684fc83a714ec0e981f70cda1a5413e431988aa0f62175c0011e96186c13842e38bbe0b2420742c18c1a0cf417585610a921852159c2df00cd0ac615881f08533126401182a1042a07a2052c52f211e14041d590850a56113c05242958a5e42b2140c159211d05e6249821902f22c1a12ec493043200bc0a6422da0e63e245f942278efe0d3a108c575062508065068ab900f2256a0fec001062a017c18741f585022eba0cec2b702f903560ce80d482773d1c8239008822708ec08940a9800209c2053c13b127207d443080a9126a1d7449d892b0c06000441081b9014e04cc16f8909069e1ad41d68737125a24dc27483c6827707d44308001104224ac0dc80a9126a1d7449d9179088624b4499901909d20972054c1f510c2029c09982df015224c409d89390616109448489271256249478086b30d3a3ffc81c827303e643240b340a7815224c40fa886103fa03d4077892500ce0b7c0968295126a04ec49c830b1212249c4958f010d661a7417182752072248c49481f3014e08b4132413b87de0c62054c1f510c236f41ea81f510c23fe42f3810b0fae0fb40548937075a24d47c8813312560b7c0fe87950ebe109c81689f51e6902a611389390532179c2f98575124e08440fa88611fae3e047af8f090152000428e8dbd07a6414c1da40a983ea218407a810b03fa1e5405487d7074236f435f83d3214608041be813b188508460fa88610216071c495893505d61d7c3eb821112650a660fa8ff910c1089e0fa876d10c107d61138937052a24d40fa893b0c0206dc484892b05321adc38687cf1259089e1138295126a07d449d892d0fca24aa113c2b31272) (q (ReplayFast.packedGroup 6 0x273a0d3c001034d057619b80b907622e0c00087a304c205740d3c315061e15ac165829b034d05767968ceb19320adc1558cf1195e33940ae872b01d5094e05e8cd1194e091411f8d29066e33b211eca3f224e283a0d1c52f0c2e0ec42c58f9f231a0a8a0c6c60906a1062e29680e0830b12342e5416d85561e82094ca031c7d045e0dd8607007e0fd41828a33203604a42ec8189030a045a05bc2d5016e2e0a010c02105810486010818c8187008438a4035806a081a05bc145062502562d485ea810b0564073406d8642286a029c16d0bbe1774140402780ea029a010c0950042009c5bf8b7702422e22010c053004e00841e8806d18ee31bc0d18329189d01b601083d100da02140138121016e2e8401390b10de21d0437a867b231615f437987210242014c61e8c451782095c864827b183102de013806d02422d3a036c085175a31cc6208b6108be116c08d806d06d50086042802708ba062c05b8bad18e6319c010811b01860a4c15281f117a102de013845d08be02dc630853906b502de05b802683172d5401383bd0dc21cfc0138539010a2d845ac8b3b217a0a4c15281f11681021605e80db004e094c14a835f03160ef4374867b0532309c0ba834d010a04ac096823c86bf094c14a80270a72117422f835f06b70d6c61c435f876e02da14ac0270a72014c5b08b5916ca15f41de86e10e7e0f5c12b8b5c84a7094c31083d508be2d5463390571869094e129802708be116c33886ef07aa31845aa8c67178e15f42c983fd052604547d441a387060db20c5cbad04a62f420c1c3c515dd02de230845f016e1b0c0c183631881060e22f845b0afa41a41fb9181186902de22f845b0c521bcc1de83f70afa319a04ac053004e025463b8c45190e2d9483484910afa188438e909b043207bc5ea4095804e118422f80b718822d84017835f0d8618a41de8c6707a202541c48c7e816f009c05b857d08be116c0c183f70dde1b841de8c3507a202541c48c3c830702dc090c57d08be116c09040b798722d6483486c70cf607bc5e58245160d025622f845b012a0e9c1d283a303060f14574409588c2117422f843d15b9014e0d1802700a602dc0c5405388c2117422f845b052a30e45bb8c4100a215f41fb86ef0de21af43a0805306ea2fd423f84ff0b6e025214ac46108be0a54834836386be00bc5b042958d861b0437986cb00a60d8c858829517fd0d8e14a8bfa8317117c22d8c571862313c2be8121883641a2013c121191e009c05b8c5c804f009c5c781210346323a013c1ef17b2117c0138b691892322c10c906915da1b1c360867b0d962c1c03a836e8307175c22e81830316173c22d8af1146e21642458b22824331245b4846108be00bc1af86c30de60d8c5ec845b18f60fe409090c918590dae230845f22f90d8e5b48023092e0dc45c78c8b04320dac33881e7017a0d8a1b5cc8b08c20daa1b8cc8b048a2da42308b070ce20dae310909f18910d8e1208f9f18090d8616f8f3b167a25721aec0111f8509766938e4704ba3b6a1a8c1b922810d260798a70868f0edc205434581c216ac1334317806a0a1a17ec4eb13b1090e0e78243048a367a163c2c719290b4e6ec8d35048a3692163c15d199d0ac62c9802318490ab64df903513c902965d580a483b32eac0ec4031975600c2154cbab102503165d580c4828b2eac0a2409f9756027a147cbab051d055e5d5815682e32eac0b842679756099a150cbab16190a765d589f485372eac29f429797562a5a00ecbab00390a1e5d585e2806b2eac01a428397560a5a11ecbab047903865d580e082c704f40b1428187d60f147c9427f84fe0cd2131c56b061600042c740b18372142404980b10c2908e6464803f136508c63988d1e83b706dc0d5896483ab09cc81341d3898601440e941c38ad20faa0d4c61b0461025e14380970621060616989c882ef0adc18a416f81de3922065c0cb1dfd056e6088be282771264022c2a50089038e1aa805106e1033e0fb83a521510326260849d06a6120a00ac001002a0d1c18940c3818605da05bc4cd2155010e0178042814b0b2c318406997a613ac2ff873280c3254c55383b1155e000446381ab15521f0c1d38aac80af18143b74039868e15d40c04037890e0a0c1034033892a0d146af40058066361401c8d6b000a0f5c69b902b1b1635ec0648b6d0dd219643b28ca6800b00146a680391ad6070c0198d851b2235ec6c58b6d0dc21cfc6cc83d9006e095a01cc0050562353201bc58103da35ca019c0051a9a0f541e88d371b22362c6cc85b9092a329c010811b0066133c0348d8b1b3235cc2c880e28067366469b8d6b205602da002cb8700aa35ec02b8d371b3200cc002829305360a846b58d7303b6033c2b6826307ae0f5401b848900c23d5c09d84630332066c01c4061819e076c02e837f002201840ad80a502de06a416382fc806f033c1318ffd216a3004210805d02b605bc40940059af6362c01b8d99092e0f5c1ea8d911b0a16e429c91510e7e1d1c370867b078200140f5403787ba0f546c2403386a6125c0ee81cd00aa13742738063006e1c7c7c18d5707220c7425080331ad614ec1b04037806e018a02bcd7b092e015c6cc82a50e1e19c433b86750c421cbc39481d51b0a0f446c88d8b0b721d8c08f847f08fa14dc29a857b09e235ec5c28b890dca) (ReplayFast.packedGroup 6 0x238a113c0bd0417091c13841b1836210e427582fd0ba633e20edc8c9048e237c0b188e3112213ac1d7881505ba0e8c46b41d58ad21eea0b1c163075e22441238163089e008440a80710746076a0b1c26d1122091c46f88c90c1a23740c7820b102a075401088790f9601c454091270d6e061c0b184270bca199c46d815f078a1b42105c8dd04da091c46f88c90c1a09cc01088790d6e1c3411385e5074e082c20984dd0fb6236a113c8dd224e23220eac8c9048e113c46e82b3102a237c13688e10c0a089c13b86af0bca1a9422988db06620cbc45288c3200e3d3c0ea88b684e72324227826d11c20e9c46e824711be235c3cb887c84db07847a1916d084e098658988dd1e9a232212bc31505ae0c3a123c36111920eb446e9035075a091c2f2806704a730dc1894247875a23744648617048e2e8c3be8f430ace388c0c24247875a23744648f010d6e45cc83888d90c2e1b7c359869d048e109c80f832314fa26c402f86d5057a29dc45b83651f1e40e41d281f311ae0d64828889e849b3d2419a42478d6e1c3446483ad11ba183c1d88815037211ca121c4eb1121042618a8311038e042211fc647109d08f61718c588417237c46b88c90f9a2372104c01700b20d62096cd93047e3a12095c12b025a01f2102c5170a261454102910283ef046c0ab402780e6009a0f1c1bd1d5a256a0f0c52f019103be0778dde83b7232446f88150e5a235a029c44300a5074e0df80f31fad073e0858fde83931a1c1c5415d8c221e320abc243039e36a411f8db482870aa4147410d80aa3bea07ec4fd076a133434140c983de07dc589826d0192019c27e84cb0a0214ac00080f1961e0c52064c0671d221404295829b0aba000458983311faa0adc2e280bd074e02b416f84fd0996305c8568f2d09ba0f641db8b8305aa02dc0f982bb028a032408680f101fa1442078c0a711ca03c421b8a0d227a289a086c1c9047903260008fd505be032440b80fd021a1a8434c86ed0d5e1dd41a5906b07c62b22086c15702ba40d454940fd9faa043407e8143206a0822086c6a10d321c3437686af21be0d2c2a88a90819300047ea82df021a07240e9869b0d3e1a6434687370d5e148c1a5866910d2032410c824d0cc6080443183f112ad074e0e980fd858640e407e886711b210dc47741d38286074c1f888b50f9a22e20e9ca8f0f9a2a7a0a1c143227a2a420e4c001046a0d2c359869d02ae057455183f111790576161903920d623c20abcaa51fc623f2086c00101e208d47a6897913c62be403c86aa81e33f54078810d22260724359869d0a12050e5509039160904364dd82010d5503c63af89d90a122b02072c4350b99015e0ab820680a31ea4135404d84fe0cea01ecdb911160c0c4e0403b8b3e21c2010c03d004200ec026896480770eb4028402180a200844b0803b07de03c2028c913007a00844b0803b0af2259c558805107e60fbc4328965000220944aa90d903a5014601d857912262ac44b3803d004225842af86610ea21ae44aa803d0c2a3a840ed8824807b25543da803a804300ec010896512aa0434814886480430eb44aa803d021a202c01d860910ca0c0c1a786b50e6e1adc36f88250746257c04983db0f361e7c4b381e10a1240cc52c90d917620d4426184a9095e415c0288c370d820ae44a786cb0e261684010403d80760ec44b3800110ca15e401e83af12ca4164384874b1226057402b403d8002219401d873b0e1a41641d78964807725a40f1846b0076039401e886507e225843ce856905be2e8c0a1875f12a9076e0008864809b40d44aa403b81ca255401e88650076259c0f1804d129e0ba475086b70e1a11ac0ed860b12d21e741f889610ad241142398143884e026414083c5020313ec2d7404d809a039601e886503c6255481a82ff122501360f1803d10ca0fc461b8960807b02a401dc03b074a257a01dc3b1104a024c0f1839112aa183c19e81bb12d21e6c3cf891305c221940868961048e00ec01e82531e021d7c1a886b30d6e1a743f4893f0b220c2c4a781030ac640e47ff8275020204840f98213041609cc09c804d0c4a189c0a18655041e1014072871f1baa4314400425385be0b9c42d856b129d091e4b4809303c633bc75c41e392ca0eb4045896483c320944b3860d048e257a0e9c3a312bd069e2e98f2a82bb25a4182851d15621754284866112be0fd41d18964821b04343b68968821b25543da8609000220940dc834f0d6e1c340ae89651f2a006c0858ff90bde04343eb81a712ce3eb421380991356156c10141a79b7a0f541d6896502663dfc16f89550ebe069c2f78ff8834f0eb47ca810b0f3a109c7ef8099053a0696309846482bb0eb405440f1875a2592075c60901260d42022c49104320112064c0c90b360aac15b8293065a3e0c78183b10b363af41298deb088a123c1228cbf19aa32b46618cc9093e03041aa81d28193094c06480eb09223352075cb83017e02e4078800101d60a4c18a830f0ad60ec405c80bf0a0217d42e285c1053605142fb819903f903c619b800107623c0c15b828301e243d40d3835881d70ec428083b11e5a02e45c185b719aa43d40d281a7056e0aac6568cc3058e03aa064c25303c2078c0ef815d047e0ec40e68b83017209a42228261034e0aac6558c9b0a7614042db829705f20c7c3978c9f0192)))) (q (q (ReplayFast.packedGroup 6 0x114437590f707b1012e50780a90122291c1598a1d1132014c518915b0ebe1acc21486eb1472012c81b40918152226450e809108e1014e02980a91131016e7a68a0e80a7283c029809d00b6291204ec569013a1eac16f8ba3148e014c51f8a0f01631f9450e409d8ad22e8c5238053147e02742ee8c13141e28e42158cef0ebd014e04e8a0f036a410c5228303210e1adc356844f148e014c51c859d1e96177c1d18a29143a0d9c2178409076e0f9a04ec0a7035602745238a0f016228041748eb1147e033c54386b70d5a320c2198fd314ae0e1c50e40b1813a291c0538a0f150e1adc356811101be29140e180b081bf027452380a7141e2a1c35b870d0c9a0c0c51f80531e4205fc51c40cf80a628e2058cf21068e28e204ec0a7013a283c30880b1147e07543d58a3905be08da058cfa704e102760f28b13147d024638886b922b6283a02dd029147d00f610d8213058500ee01d803d00b6019c198800104ad016e033803b007a0cc412b803b007a0cc401d805b04e203cc0d187c480b700ec02cc427069100f602c803d086a016c13889bb10620e944e880931fe2263a043c0f70051016e02c8271011a00ea01ec059007620d404382eb208603e44e0803d00b602344f5405b8162016a043c0590076109c0a4883513ce27047b789eb010e033c04e80911116279c42b83f51fea03e41878798813b279c07b809d150a215a067c88b13820b7c1818135167a03e204ec88b013a0b7c18180cb8b2203e204ec835012306ec7f0408793ce1d540cb89db00320fbc0d180f880b300ec00083af029201643d6875510ae0f140808c1280b30ebc21a83b113c600044428771137606d41d38168807700ec19383af00760c9c2138087124210bc02c8918810f00ec193843b106a01cc0434059903e2444048885f0196027417a82e9121a0164487409d903e0eb404e891c8197207c07c80cb075a2472065c303013b02c404e4091922206e48bc81c7035203e448e84e9012203d43de82ef043a02761d189148123244448681a70fa5021e4e088350746275439683ad13d5016e1d189d48077024402d8b13084e0b6401d82710a5e16ac79a403b800222140d583b113c626ec4c7887900f213b43e186b30d6e1ac44e886eb0d3a199c36b868d04960884065813902aa057c4d780df0446267c4cb8229010e07cc01d80f9013a42bc1b2838c807716ac30881d50476275c01d9039134d032e1d889e310f21acc3758001110a3c6404e80f903fa057204ec3b7078a40dc4eb409180b62c4c48d405b884e11ac21b88bf0b56016c048916d0ea62692048c52f10be02442d5809d122e0f1421090af074e143a04ec91d09ba06dc1f883a70465024648e84dd08d6207c0b5809101fa242a02dc42708d622fc21b805b013a0f14065409d88d6016c04e89ab0d4e032e4888481224d02768578f9b019d016e3c985ab22da016c85783fb083a45d41d28ade80b716ac000861107962e8c2b3818504e101662b583090139012e1db8c68808b0adc00a40378666045c19d402d8a5e0a8a014c001003606fc0cc8331029a1ef41758159052604548c8812f026610947e1810505be0ad4155804b00b601640e080a5040e00dc127849b185609c428e83d9079e100409d8029005a039c32786bd008a047c0658d2b04323932065c0ef0195047e71982191a2d03be1c1837281973a1c12e82411c8d01160658eff06e63baa014c11500520114073864f0ca6196435e870101de3a2476e8ee91d7639240e88353098e14ec24c866c81df01541b982f11dcd01166d38db31bbe375407782410fc100a60208029008a15f425b87210e5e2f8408f8dc30b7236fa022ccb704323692014c001022a039c32786510caa188c33b8f710afa05bc0148e131c4a380c29d83530a7900a601480450a8e07aa0b7ceb31a3e2d2471f413b81f201fc06b81cf027601042be84b90eaa1c8c277865701ce376209dc0ef02de015409d8d28839f032c01680410972434407341c18002006c0df8199029a3f0c02c8fc105e50666000801b06b9065e0a581ce825b0efc0968241048a35820c3c5e70479045e4d5822480733e5401c8202813f034c04f4113896a045a052c1990149038608980e0823b44b408e409f832e027a0bec0010625058e013883d00f220a207cc9cd030e20cc4df816313ca05f407c89e913da13a416e81c0830f058c1d789e481f326fc0b189e5089e05f44f48187106603e439681c18746274a0c3c1631f4e27920bec163075a27920b1c9bf1e9a273421b891f00ce11ac16f89cd137e0ab43f2875f13da10a44ef84530dc603cc19887c48143058c0ed88dd1192028480f8f4c81430984050822111920cf40ed88dd048e237c0b188e30bfe109c191817d0722142438f8a77077614a42cb83c5118623647e291270d6e1abc36f86a501860c6c1ef8187073505f60b188e3048e237c12181db048e235c1d3881502c6238c46e8323084e028411088c911be17fc3c3878b1f8a451489386b10d6a174c28385050d1a1d0c39b85bb0a4615f424888e1136229dc4488f8304920cac452854f03be2dc2050c1db031e232446e824711be058c4718789044e09b410581c104c2109c191814b1f8a05f435a80f70e6e02844528fb900fa235c79585d30a161f4c44f88e1010e1644165830e84db091c46f81630486) (q (ReplayFast.packedGroup 6 0x12c2cd806301b20adc10c8e1902ae2284726401580a6002400680110b22432416f89b1074e0ebc00083b1005637ac05e8b831d7a093c02b804f002a012c021859b07c2018c3f28219162e23f41ee811b04aa0f546d4404f875e000400788e501da007e1d78509169a1f94516400f817a166c1f08063043200bc1a984b10956434c0768d4f1c121abc2848505003e074402786a5213e13e4363868b001e04fc11540579bd607cc05f80b9017a0ebc0008869046a171c02b859b00c608646a7805b0a122b04561405b8bfe0b7c2928f770e6a1a7402d8ac704022b3c81c8a7d0896052c548819d01b5016e25e8435036e0404096844b1199015e11a8001141a223c02b81b70979015e11a80010a122b045a6404380020ec44828b1f07e22cba015c3a7075e00041d880b115ee19a442b803b0ebe221409a89d08023003400483a700a6000403e859120e226c422385f9174643248b68011084e0b7c1d7800107620c3c198802b016219a489e875f13a100ae2b383b11bd63af40ae805a801b00241d780010762003401580b10c5613b44c780011ccd00ae0068009075e00041d880b100562bdc2768fa0805700341d8844700f50036006802b008616448c990c900ae02f4222838907a2337a02bc02b0086011c0c891930b220e9c0eb82bb014a121405e8259078a0de40324043808600ae0068009075e00041d8802b0209011614f8b2105f500ae2c882df136200341d38053075e00041d8802b022e45b421384551faa04e43af88d109da223a015c00d00120ebc1d8802b013604dc27684ef01c100ae2c890c905be26c4838800d005600241d38053075e00045d1916d02ba1574213845507ae0d04008804507e21d7c0838234808b0ebc1d8804509da01845848b2312f20d9c644807903921bea022c3b10096289c51b8a050a42147c37c4011865a03c2006c02b00120e9c02983af00020ec4050806703de0b7c05f818f008a1794472886920e226c4006833d002a183428f84eb22261adc357870d011217e45d1916d0c2205740788331065a15742b3842707a2004402b80c308e61aec400840715e1022609b83f115dd011605e806705be002402983af07620f6c02189b1008e111c8c98015026e02ac27580bb03060f541e8875f180e0262006c00900a626c400680148057014c1d783b10056086410b80bd008a02540448047088e464c04f80ab826e28845038eb10ebe029c21383d5180d027e0228089088e014c0158219017a02541348217075e0ec4025813709d2284c1bb80e50ebd0226029802b043202f404a8045136241c42c880bf041a00241d383af0002239404483870136184407885f922da057436a8331065a004402b8cda8137000447283b1025d02260048001075e014c0158219017a02544728045136207741d88cab01120f44355916d026e0b94369409583ba09142cd8411192d022664f800b1941011600483af00020ec402181050bc9010e61b817d00cd00ae0048053076202f403e859113620b7c0068015000a09140254015875e00041d880a115762be43af83f1084e2bac8b69193078a2c02006c59105be26c400483a700a60ebc000800d0142005439e850915c21d7c2138a1522da13ac572401580020ebc0c783a710d22ae455984472326142455f8161078a0252006c591017a002402983af000213b4274800507120034506888f14260fc42238a0a801b0b7c1d383af00021d7c5a6873d112d002602981ef005615e400480450231002602981ef0056027c2bc83af00020ec4004857f01621aa427691648013014c0f7802b013e02b40048d1d1dee3b4c017809b048a02f46c54009839a014c0f7802b013e02242bc83af00020ec40048d0f1a4212740338043016202f40be82110d52328c15f801509da13840a782af0ce2003410f400980a607bc015809f0af20ebc00080ad004602ac89c8717226a3b5c72c800900ce02f40be86a91af20afc16281f9004902ae01585790086019a04fc579015a019c362804385260842015c1ef00a602b40158ef51a3e3b5471f86c500823f9401181df008500ae02981ef075e0ec405e802b0fa210444b580b109da0f0a015c07d00a60e9c0f780ab075e29b41d883af22ca25ac75e8b83049e012c4d89071017e02f40338001015a13a4176861101e245b405b809f052600ac07480ff038a1de450140ab85be02ac065413980020ec444b88cf11fa1f0c47340e187e22c7a03ec06703c201160228210802301ac074837b073a017403e8011002e038209ac1b50439014613580510f4d04be144828c822f000414680a0822300fc4c54105963a13b4449410191aa223c0d8886281ff333468f916b194503f65c18333045e083a07bc2b5062903be30084351c29037e6c58d4904f2355206dc14318b102de16a82a1016d0036349827d0a76003433740cf8a5e11544d88f3481931d7c48d403584be0e5c01a40b184e226f403382df075e278c4e5803b0ebd02760d7842d2129024623482450e35022e24b8cd880b702fc02b82d480a70ec40644005800a365a025c08b0096287451f843700b5012e50780a915ae012c52280a700a602445234053814e02a444c80531462113c51f83f1206902460589043147d012e0538053146202a444c80ff07e6012c51f844f148e17f450781b50606421c0ad86b301b6) (ReplayFast.packedGroup 6 0x432458983a50b362e0c12780630a6214b428e8579019e0a4c15b830d02ae015c02091730cfa01441f0849d033e12dc39187210cae1cbc1288255018e1f4474180d30236021405640cf874a02cc18780cb823a08ec2d985ab066902ce02680ab800202aa04fc3a50e3d020604f875f0101023e04780b2818732541c38cc8817f34d41928dd880ff166c03dc0ef00cd01c61ea8d4680d3015c2be87d0807b344c65183871a3d00e602a8005021a0e1477440179626005c55c8071157a181c03d89b300960e9455980690376019c16f83071516158401c8ab509c6040c45980c30d9a1a8c01e403980f6005c07a8f7f00d22ae40258071157a181c1d28ab30126042c0e98021007202fc7354039884e3f7c2c6401780ce01c403d808300422ae455e804b074a2acc034801709c6030c3858649017e40f200bc04b00e20c4400b807b157200e47fa80ca80e301ec033830d00fe01ec4d9804b00ce0c3406781f3140e01a40d1807103e21112067c07b0096098c5458a0700d22ae41d28ab300ce0b7c18680cf156a40e4350864b207a01c403fc02100fe0132067d1730095032e55f8a230b7a2ada061c06915720ee40658abc80ff1154074834880f701fc0508069157206ec0618ab31b6219243859059157a032c734807b014241648b98abc819701a455c81bb03c21c142378abf084e013a061cab900d226cc05083a51576044c55e807f0376030c86f80ff0e12062432e8cef024d030e03489b301420e9455d8113157a01fc734856923260edc8108ab703422e8c55f40ab83c2013e7a1916c802f012c06580ab002e013c5334017802e033c0614017802e228c05580db007e2672027c09314b60eb453080ab002e228c0d9804f13e1036e1d68a61002e228c05a90590e16192405581b31b61030e1d68a61018602d449e8017114602ac1d28a5d20b2296c38580731b81030e1d68a610a5e030c74189ab089203ea061c3ad14c224f406d89f0802f030c00b83a914b9005e05580c305d624f407e8a5b002e191437b81a90e7103f63ae80c394c2030c07e846b018624f405583a514b629740398437012639aa07ec1e10bf61804533878d01f702ac52d893d00e6297c07d83a514ba024c1cc40fb927a297c09e80ab14b610dc0398a4d14c5030e06180e981e603bc09940c394c2030c1a4845514ce006452f8a5b1e3613bc4f840e5889a446206dc0ab14ce01c4544901114c6032e1d28a5c817f01c4503406d804e02fc0364017835a005a04bc285012d02a60f080da810703cc3e2407f847201a2014c2190561004605480f3005205ec00c80f3005205ec19583a506623c8c07d8fc1037e06648c8830d060e0ad414982df05d6056408a83d100220e7c2da8531050d004628e84270022020c03f871f0195020e78181e101f2006c06b807508ce07ec04180df000a09e4529857d1cc101fe21381e112d637ac222824510020e1c0748a650ebe018442a812515c100460f0807f01fa00444b58deb088a032c1c3871f00aa15f408f40b18a62062a02dc05b0fa101f605881bd00fa039207fce9722dd03b60768021143e01c4044407980f202fa07eca11148229243ef8a1e8107324c69782911a6d011604185e50dc60114449807509de003a078c0a10222019203ec1b900f903be025908f02f605d40d180ef00521f12077c04b034614c45c1908f062603bc0518f3881df012c5c1851702e20b2c16780cb04120762023c0551de9002600480468037002400d403984d200e2076c00902c503a6004823e81cb00240f140e18012060206dc269034901b6004806c81b300240b540cd80123dc2065c00905e50316004833e8187002428c40bf80120bda05ec009060102ee00482da8173002447c40b784d21512041c009010502c60048eac815b00240e540ab80122102052c009105d027e004882c8137002441f4099801220ea048c009106d022e004884c811300244274081801220c203ec009104d01ee00483b480d300244234065801220e2030caf102822aa202dc0630afa015e23480910fd5014e0bc9058809f01d4077404b801209c2007c00f1951011e57e903b10a100c60dd86db1b61006e4168f4d1061005e0398146800302a402389b10036185c2c8830d20e200c40f0858b0ace159400982a1002e0e94000837b063a136a000c591061a006c1eb8fc106160004145871f05e5011e30b801b0b220c2c186875680370f5c02180010b220c347bf801b07a20c6407e89ce80871644186804c80571264045401f95de3ebc5734015884e2c0c7d781f48023020450d400f9a9e08646cb400d82a2377a004c07d002200340048053000216448648015186e011c8c9830f032200ac0078053074e02f4000830f07b60ebc1d8801f1bd60aec75e849b0086028444788d5119e1e0446587850b360f8403184350a12415c258806905721662021c043141a28244d181b71c1d010e2cd82b703ed007e4e089b310f626ec4da8989007606dc708400f80a6002400685912192005461b9193000200441878047032200ac1d380010b220c3c1ed82df001e03b4284801f1429003e05e82930af202b45c1824f001e03346f580432172012c77f8d29093204c2025d0d522ae396a021ce2b0d0237da007c0bd05be02b42cd83e100c6003c15b8f0315d900ae2c883b1016237ac05e80c504b2))) (q (q (ReplayFast.packedGroup 6 0x459c049860f084e0d441a480d88003019c004800101060c44589801903de000c03d852f001600c4865801b003a008c0098025870e34aa011c00300f614bc86580090afa03b200ecc9719560b142be81530169006e03d80030a5e432c004806705be03e401a857d1955002e00d806700020c4415f8019022a07bc001807b0a5e002c02a86cf00723bfc6f582c51d761d9c1eb800c8017006c03380090002020c188801903de000c03d852f0426086438182c5001603b42be8013001f0e1c726400b83de002403d852f001e07ec6a88d43016a002c03880488037019c004800101062c4c00c811503de0b7c03d852f0a3a03e401a800508ce07ec2be8023045a35fa000c07b00020d242979071006d00661d6807b00320d240008082803302cc03381ef0012000c2978311186e129406b801905920b3405b816701aa007200cc52d000614bc0588019006e170c19c401987a214b429780368027047c7754009804a045403390c90012000c29780470026009c10c8019052600a400880d900f635e200cc0090a5e000c03d8a4b0a5e000c004807b00ce43240098047004a006401380830432006c05f8109054a2cd200dc009007601ec58983d70035009603390c900320024001807b0a5e0c54189817705260aac15f80470026009c05f8a4b0b2619c434983571ace0094759401b8036362200cc0090a5e000c023806700f6432400984930af214740138023043200ec23c87250cf6079c0f48195052600047a8401380f614bc09440098026002405580428013019c00b82df075a002481a808a8013019c16f8013002e0e941d680190082272457080090126042c0c68f2300d9006681a8afa8013019c00b81b9075a0b7c30490870d6e1c34004903b15d10026033801703720b7c84386b70e1a1acc3a58609075a0e942c3855f0b1212b42598019001200f4010804115c2013604980170f96286a01ec013075a0e9401e8067002e0b7c001807b21ae0cbc02986af0d4a1adc0dc833d15c22bc45548061012642fc0908a6f02060c1c54d401980ce004c00b81b905be421c359874b0c12157c2c48587075a00f408a807b21161534026802101ce00641a4864f084e30a43f787f315e219bc7e984e514350136357868f0d6e192c359869d00260eb41d28067002e0b7c28e90e315c229bc0498307009a2a6c1278a6d207219f4057405380b230a2026c08b1392293c54d8343074a2b82020c0671342005a01ec013007a0eb4020804d00ce2e0c03d852f03da1f4415b825b0a8604aa026c03d0082019c00b80211706145c16f807b0a5e0b4c69a82b500f228bc01b4041807a019c009807b0a5e03cc16982b5010500f603382df075a29b2009c013007a023401040138142019c16f8017009a005c06280a100ce0b7c009403d80ce000c01e8293056a014c03d852f0081014e00b80a100ce0b7c029403d807a019c187856b02b202c4168833a80a70eb4026d03501c100f60ac806700f614bc28e80f7062a0a4c01e87d102ee10440688f0301b2037a01ec067062a0a4c07b800301e200f2020c231007b01ec297851d1a3e328c6898ccd09860852018c07b0a5e030c669402780f614bc01e4003874a000a00dc0bd0076006c89380731235004e1a586b70c9640d432f90010115001e03d852f0db1000e0338013008201ec1d680310006001c0138427086e0d240534007861a0b7c04c8a271482283404980070319009e18682df0ebe28240488a110126181c73580078022009a001c0410026019c1d6803105be01340038003009f00ec8b440078a5e225c447875f084e013c3694003809a01040098067075a00c416f852f00060264048875f0fca109c027809a8007004c0268b83049e15e4020829303de1c7c03d852f007e014c6538ca908ce326464a8c9f093a033438e8725000e19ec00181ea80a72e0c127801300ce0134184857900820eb4018829303de1c7c03d852f004e01bc02980dd0656419410f805d19a609bc695405d871233ac3a68cce80a72e0c38f852d00f6004c0338f6300a6099402683090c2e01ac0b9831680a7064c02e844b033901361d680c500ce0b7c0208165009a0a9c05d8971007e014c5138665141901360338313075a010461b889280630b7c02680f10061013650d82df061a29b400b8a1f0ebe0fbc2138a1701ea021c0858f7f1fbe01da018ca1b002e01940188a14806b00ec04080bd00e60322009c0671706145c38f80131e1a135405885df00d20994051837b033600d402683110592083a026c71f1706145c0098f0d09aa0994051837b0162177c034852f02ba0132034caf3062900d603d80e518b20cd404b81868027081438f8b8300260c5418786170195004e102852f002626b420a8f63006d004e034831117061c7c042856709be159401a80132132083a042c0690622185c1028267068a0932034cb830e3e0b3416281ff006a02c41c0820e806b3d8c0df803480a308646968d471a7e350c08d8e748083019c04f807b170614c429683a5010a01041888315023a16cc19980e50669010604f852f00f643241d2859b1706093c03185310a3a0adc020867d00a201a408e814500d6105c1ec4069813e14bc03d90c900c6166c15b815705560a4c0428313022a00441f0802900af14bc03d80570fa201a445080ed1a7d021604f852f00f6) (ReplayFast.packedGroup 4 0x8640078d50803301ec29780251955002e0338001000e0c3416f80f9074a0eb4005803b0102006403a804e8033020400c89d101d626ea00cc6070ebe39ac04989b48017002c003c3ad074a0074033801b018a006400482df22e6001c01d866901021d7c1a5807513a21adc3258146800f006c30b858b003600640018006803b019c00d861700320b7c001804f0b16001e00384110059006e0338001056a002403d852f075a006c07c8943003a104402d401d8002019c00483ad003605b4371401b8032001c03383ad0012104400d82531125006e03d852f00ce000415a83ad0012166c03182ab056e08641898157186e015c1988044800f019c00082b50012000c03d852f000e37ac22283d107ae01541c3811f10020f2401985b08033002400c83ad15a60eb400c800922e6239200cc0a1001200641d6801b22e62bdc01f80b880330eb4000852f00ce0ad403f8411001200640b685e480330e9400b806705be02840da807b0a5e000415a834b0d6e192c359865d056e3c0c03f841105560024001917315ee02e400c8deb088a2004087917300ce0b7c298808f1b621f9c07180c100be2a64091401b814203841fa862b007e0222000c00100ce0c543c7830e803301ec297859b012a10446f5400b814a019c00b82df00f60e941d689c31392)) (q (ReplayFast.packedGroup 3 0x2c3af8eb1013a109c00a83d907de007c7ca80a906d1002e0338001000e001400b83ad002200841d2830d15f62b840458609009900160338001000e0c34006801101da000403380070022003418683ad001e17a403d852f00160ad415b82ab022a002400280130d55003e00383ad001a019c000830d0a6201ec297800b056a0adc1558011022a00240768005001e172c009c3d100a2328464d8e75193d003e2e185ab03ea1aaa006c00b00ce000415a8293000601ec29782ab056e003c8658055000a3b7475d8deb001a3ba4724802f01821044015806314e9003e005806700020ad4004800300f614bc2be80130032) (ReplayFast.packedGroup 1 0x258067000e001400b82df075a0004008807d06961adc386802100120adc7bf830d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23510 : (runProg 6 (evenMask 217) (s23510,get4 s23510 0) p23510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h84 h86 h88 h94 h96 h98 h100 h102 h104 h106 h108 h122
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u98 Z1845 98) 100) 104)
  have u116 := (R u104 (R u100 (R u98 Z1856 98) 100) 104)
  have u68 := (R u104 (R u100 (R u98 Z1857 98) 100) 104)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4638,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R Z5349 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2295,(R Z6340 u116 116),Z2295,Z2295⟩,⟨(R u63 Z3267 63),Z7196,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z272,(R Z4931 u84 84),Z272,Z272⟩,⟨Z1262,Z5579,Z1262,Z1262⟩,⟨(R u49 Z2522 49),(R Z6692 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3505,(R (R Z7480 u108 108) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z524 15),Z5053,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1412,(R Z5815 u102 102),Z1412,Z1412⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),(R Z6816 u68 68),(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩,Z3745⟩,⟨⟨(R u15 Z728 15),Z5191,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1923 u97 97),(R Z6084 u108 108),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3087,(R Z7013 u116 116),Z3087,Z3087⟩,(R Z4077 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4752 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5389 u86 86) u102 102),Z1023,Z1023⟩,⟨Z2344,(R Z6474 u108 108),Z2344,Z2344⟩,⟨Z3318,Z7236,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z335 79),Z4960,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1303,Z5628,Z1303,Z1303⟩,⟨(R u49 Z2610 49),(R Z6725 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,Z7608,Z3578,Z3578⟩⟩,⟨⟨Z585,(R Z5072 u84 84),Z585,Z585⟩,⟨(R u94 Z1480 94),Z5862,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2870,(R (R (R Z6877 u68 68) u108 108) u122 122),Z2870,Z2870⟩,Z3797⟩,⟨⟨(R u79 Z751 79),(R Z5233 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2029 u99 99),(R Z6135 u99 99),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u63 Z3136 63),Z7041,(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4178⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4815 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1083,(R Z5413 u86 86),Z1083,Z1083⟩,⟨(R Z2374 u42 42),(R (R Z6591 u99 99) u116 116),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3378,(R (R Z7286 u108 108) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z414 1),Z4990,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,(R Z5726 u96 96),Z1364,Z1364⟩,⟨Z2700,(R Z6749 u68 68),Z2700,Z2700⟩,⟨Z3645,(R Z7664 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z634 15),Z5107,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5963 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2932 49),Z6905,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3843⟩,⟨⟨(R u79 Z786 79),(R (R Z5267 u84 84) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2107 u42 42),(R Z6199 u99 99),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u94 Z3212 94),(R Z7104 u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4905 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z5538 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6655 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3445,(R Z7387 u122 122),Z3445,Z3445⟩⟩,⟨⟨Z473,(R Z5027 u102 102),Z473,Z473⟩,⟨Z1395,(R Z5792 u102 102),Z1395,Z1395⟩,⟨Z2756,(R (R Z6776 u68 68) u116 116),Z2756,Z2756⟩,⟨Z3697,(R (R Z7809 u108 108) u116 116),Z3697,Z3697⟩⟩,⟨⟨Z693,(R Z5159 u102 102),Z693,Z693⟩,⟨(R Z1788 u36 36),(R (R Z6019 u68 68) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z3025 63),Z6942,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3882⟩,⟨⟨Z876,(R Z5306 u84 84),Z876,Z876⟩,⟨Z2211,Z6246,Z2211,Z2211⟩,⟨(R u127 Z3250 127),(R (R Z7171 u116 116) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4538 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4726,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,(R (R Z5365 u86 86) u96 96),Z972,Z972⟩,⟨Z2316,Z6402,Z2316,Z2316⟩,⟨(R u63 Z3271 63),Z7200,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R Z4935 u84 84),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨Z1282,Z5586,Z1282,Z1282⟩,⟨(R u113 Z2534 113),(R Z6704 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,(R Z7486 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5057 u84 84) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1424,Z5832,Z1424,Z1424⟩,⟨(R u63 Z2814 63),(R (R Z6826 u68 68) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1944,(R Z6091 u116 116),Z1944,Z1944⟩,⟨Z3096,(R Z7027 u108 108),Z3096,Z3096⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4766,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5394 u86 86),Z1046,Z1046⟩,⟨Z2350,(R Z6484 u116 116),Z2350,Z2350⟩,⟨Z3324,(R (R Z7262 u99 99) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z344 79),Z4973,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1314 u30 30),(R Z5676 u102 102),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2652,(R Z6729 u68 68),Z2652,Z2652⟩,⟨Z3595,Z7619,Z3595,Z3595⟩⟩,⟨⟨Z591,(R Z5076 u86 86),Z591,Z591⟩,⟨Z1499,Z5866,Z1499,Z1499⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6881 u68 68) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3813⟩,⟨⟨(R u79 Z757 79),(R Z5244 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2064 104),(R Z6152 u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3152 127),Z7051,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4855 u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5417 u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u106 Z2380 106),(R (R Z6599 u99 99) u122 122),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3395,(R Z7290 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5003 u96 96) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R Z5740 u96 96),Z1371,Z1371⟩,⟨(R u113 Z2727 113),(R Z6756 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,(R Z7682 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z647 79),Z5112,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5972 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2956 113),(R Z6912 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩,⟨⟨(R u79 Z793 79),(R (R Z5281 u84 84) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2113 106),Z6212,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u94 Z3223 94),(R Z7115 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩,Z4350⟩⟩,⟨⟨⟨Z249,Z4916,Z249,Z249⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5551 u102 102),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6664 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3460,(R Z7395 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z483 u42 42),Z5034,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1400,(R Z5803 u102 102),Z1400,Z1400⟩,⟨Z2767,(R (R Z6788 u68 68) u108 108),Z2767,Z2767⟩,⟨Z3706,(R Z7815 u116 116),Z3706,Z3706⟩⟩,⟨⟨(R u94 Z703 94),(R Z5163 u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1875,(R (R Z6027 u68 68) u122 122),Z1875,Z1875⟩,⟨(R u127 Z3050 127),Z6967,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3974⟩,⟨⟨Z888,(R Z5310 u84 84),Z888,Z888⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6274 u108 108),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u127 Z3254 127),Z7176,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4590 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R (R Z5371 u86 86) u96 96),Z979,Z979⟩,⟨Z2326,Z6436,Z2326,Z2326⟩,⟨(R u127 Z3291 127),Z7221,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4943 u86 86) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R Z5604 u96 96),Z1287,Z1287⟩,⟨(R u49 Z2543 49),(R Z6712 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3540,Z7574,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5062 u84 84) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5854,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u127 Z2834 127),(R Z6857 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩,⟨⟨(R u79 Z743 79),(R (R Z5205 u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,(R Z6100 u122 122),Z1977,Z1977⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7031 u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4780 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1065,(R Z5405 u86 86),Z1065,Z1065⟩,⟨Z2357,(R Z6571 u99 99),Z2357,Z2357⟩,⟨Z3328,(R Z7269 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4977,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1319 94),Z5704,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2660,(R Z6735 u68 68),Z2660,Z2660⟩,⟨Z3615,(R (R Z7624 u108 108) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z614 u108 108),(R Z5082 u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 Z1545 94),Z5871,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6886,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3826⟩,⟨⟨(R u15 Z762 15),(R Z5256 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6164,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3164 127),Z7070,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4278 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4875 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1141,Z5505,Z1141,Z1141⟩,⟨(R u106 Z2387 106),(R Z6612 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3413,Z7305,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z446 65),(R Z5009 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R Z5746 u96 96),Z1381,Z1381⟩,⟨(R u113 Z2738 113),(R (R Z6761 u68 68) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3671,(R (R Z7787 u99 99) u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u79 Z658 79),Z5125,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5996 u68 68) u99 99),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2978,(R Z6916 u122 122),Z2978,Z2978⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5288 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6223 u116 116),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u63 Z3237 63),(R (R Z7144 u99 99) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4414⟩⟩,⟨⟨⟨Z261,Z4920,Z261,Z261⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5556 u102 102),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2477,(R Z6676 u108 108),Z2477,Z2477⟩,⟨Z3488,(R Z7431 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u106 Z492 106),Z5044,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1404,(R Z5807 u102 102),Z1404,Z1404⟩,⟨Z2775,(R (R Z6792 u68 68) u122 122),Z2775,Z2775⟩,⟨Z3726,(R Z7844 u108 108),Z3726,Z3726⟩⟩,⟨⟨(R u94 Z711 94),Z5179,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1894,Z6038,Z1894,Z1894⟩,⟨(R u127 Z3061 127),Z6978,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3990⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u114 114),(R (R Z5329 u86 86) u96 96),(R (R (R Z915 u66 66) u86 86) u114 114),(R (R (R Z915 u66 66) u86 86) u114 114)⟩,⟨Z2249,(R Z6290 u122 122),Z2249,Z2249⟩,⟨(R u127 Z3258 127),(R Z7183 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4606 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4747,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R (R Z5385 u86 86) u102 102),Z986,Z986⟩,⟨Z2339,(R Z6459 u99 99),Z2339,Z2339⟩,⟨(R u127 Z3296 127),Z7225,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4949 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1296,(R Z5619 u102 102),Z1296,Z1296⟩,⟨(R u49 Z2550 49),(R Z6716 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,(R (R Z7602 u99 99) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z579,(R Z5068 u84 84),Z579,Z579⟩,⟨(R Z1470 u30 30),Z5858,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2850 127),(R (R Z6873 u68 68) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩,⟨⟨(R u79 Z747 79),(R Z5220 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2001 u40 40),Z6112,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3125 63),(R (R Z7035 u116 116) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z4790 u86 86) u102 102),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z1072 u86 86),(R Z5409 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2364,(R (R Z6583 u99 99) u108 108),Z2364,Z2364⟩,⟨Z3355,(R Z7282 u122 122),Z3355,Z3355⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4983,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1328,(R (R Z5721 u96 96) u102 102),Z1328,Z1328⟩,⟨(R Z2670 u36 36),(R (R Z6745 u68 68) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3619,(R Z7629 u122 122),Z3619,Z3619⟩⟩,⟨⟨Z618,(R Z5086 u86 86),Z618,Z618⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5956 u68 68),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2920 49),Z6899,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩,⟨⟨(R u15 Z766 15),(R (R Z5263 u84 84) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2095,Z6176,Z2095,Z2095⟩,⟨Z3194,(R Z7098 u99 99),Z3194,Z3194⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4894,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),Z5530,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2401,(R Z6620 u116 116),Z2401,Z2401⟩,⟨Z3420,(R (R Z7365 u99 99) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z452 65),(R Z5023 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R Z5750 u96 96),Z1390,Z1390⟩,⟨(R u113 Z2745 113),(R Z6767 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,(R Z7792 u99 99),Z3680,Z3680⟩⟩,⟨⟨Z671,(R Z5143 u96 96),Z671,Z671⟩,⟨Z1783,(R (R Z6011 u68 68) u108 108),Z1783,Z1783⟩,⟨(R Z2990 u42 42),Z6930,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5301 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z6231 u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u63 Z3245 63),(R Z7165 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩,Z4502⟩⟩,⟨⟨⟨Z267,(R Z4924 u84 84),Z267,Z267⟩,⟨Z1247,Z5572,Z1247,Z1247⟩,⟨(R u49 Z2509 49),(R Z6684 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,(R Z7459 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R Z506 u66 66),Z5049,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1408,(R Z5811 u102 102),Z1408,Z1408⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6812 u68 68),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3735,(R (R Z7848 u108 108) u122 122),Z3735,Z3735⟩⟩,⟨⟨(R u94 Z716 94),Z5187,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6068 u99 99),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z3071,(R (R Z7004 u99 99) u108 108),Z3071,Z3071⟩,Z4030⟩,⟨⟨Z926,(R Z5337 u86 86),Z926,Z926⟩,⟨(R (R Z2264 u36 36) u42 42),Z6328,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3263 127),(R Z7187 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4614 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4646,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),(R Z5350 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2300,Z6344,Z2300,Z2300⟩,⟨(R u63 Z3268 63),(R Z7197 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R Z4932 u84 84),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1265,Z5581,Z1265,Z1265⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7481 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z531 15),Z5054,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,(R Z5816 u102 102),Z1413,Z1413⟩,⟨Z2806,(R (R Z6817 u68 68) u122 122),Z2806,Z2806⟩,Z3756⟩,⟨⟨(R u15 Z730 15),Z5192,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1932,Z6088,Z1932,Z1932⟩,⟨Z3088,Z7014,Z3088,Z3088⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4757 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R Z5391 u86 86),Z1025,Z1025⟩,⟨Z2345,(R Z6476 u108 108),Z2345,Z2345⟩,⟨Z3320,(R Z7237 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z340 79),(R Z4968 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1304,Z5640,Z1304,Z1304⟩,⟨(R u113 Z2633 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,(R Z7609 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z586,(R Z5073 u86 86),Z586,Z586⟩,⟨(R u94 Z1481 94),Z5863,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6878 u68 68) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3799⟩,⟨⟨(R u79 Z752 79),(R (R Z5236 u84 84) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6136 u99 99),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3137 63),(R Z7044 u99 99),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4822,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1086,(R Z5414 u86 86),Z1086,Z1086⟩,⟨(R u106 Z2375 106),(R (R Z6592 u99 99) u116 116),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3380,(R Z7287 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z415 1),(R Z4993 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,(R Z5728 u96 96),Z1366,Z1366⟩,⟨(R u49 Z2706 49),(R Z6751 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3647,(R (R Z7679 u108 108) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z643,Z5109,Z643,Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5964 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2952 113),(R Z6908 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩,⟨⟨(R u79 Z788 79),(R (R Z5277 u84 84) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2108 u42 42),(R Z6200 u99 99),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u94 Z3213 94),Z7105,(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4910 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1174,(R Z5539 u96 96),Z1174,Z1174⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6656 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3452,(R (R Z7389 u108 108) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z480,(R Z5028 u102 102),Z480,Z480⟩,⟨Z1396,(R Z5794 u102 102),Z1396,Z1396⟩,⟨Z2761,(R Z6777 u68 68),Z2761,Z2761⟩,⟨Z3699,(R Z7810 u108 108),Z3699,Z3699⟩⟩,⟨⟨(R Z695 u30 30),(R Z5160 u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1789 u36 36),(R (R Z6020 u68 68) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3037 63),(R Z6943 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3884⟩,⟨⟨Z877,(R Z5307 u84 84),Z877,Z877⟩,⟨Z2212,(R Z6260 u99 99),Z2212,Z2212⟩,⟨(R u127 Z3251 127),(R Z7172 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4542 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R (R Z5367 u86 86) u96 96),Z973,Z973⟩,⟨Z2318,(R Z6416 u99 99),Z2318,Z2318⟩,⟨(R u63 Z3272 63),(R Z7201 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),(R Z4936 u84 84),(R (R (R Z299 u66 66) u86 86) u102 102),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨Z1283,(R (R Z5599 u96 96) u102 102),Z1283,Z1283⟩,⟨(R u113 Z2536 113),(R (R Z6707 u116 116) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3525,(R (R Z7487 u116 116) u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z545 79),(R Z5058 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1430,Z5833,Z1430,Z1430⟩,⟨(R u63 Z2815 63),(R Z6827 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z6092 u116 116),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7028 u108 108) u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,(R Z4087 u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z4768 u84 84) u86 86),Z88,Z88⟩,⟨Z1049,(R Z5395 u86 86),Z1049,Z1049⟩,⟨Z2351,(R Z6490 u122 122),Z2351,Z2351⟩,⟨Z3325,(R Z7263 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z346 79),Z4974,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1315 94),(R Z5678 u102 102),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2654,(R (R Z6730 u68 68) u122 122),Z2654,Z2654⟩,⟨Z3596,(R Z7620 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z594,(R (R Z5077 u86 86) u96 96),Z594,Z594⟩,⟨(R u94 Z1532 94),Z5867,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u104 Z2888 104),(R (R Z6883 u68 68) u122 122),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3814⟩,⟨⟨(R u15 Z759 15),(R Z5245 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2066 104),Z6156,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3153 127),(R Z7052 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4870 u102 102),Z194,Z194⟩,⟨(R (R Z1100 u24 24) u30 30),Z5418,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u106 Z2381 106),(R (R Z6600 u99 99) u122 122),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3397,(R (R Z7291 u116 116) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z434 65),(R Z5004 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R Z5741 u96 96),Z1375,Z1375⟩,⟨(R u113 Z2731 113),(R Z6758 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3665,(R Z7685 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z648 79),Z5113,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5982 u68 68),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2958 113),Z6913,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3860⟩,⟨⟨(R Z810 u96 96),(R (R Z5282 u84 84) u102 102),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u106 Z2115 106),(R Z6215 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3224 u122 122),Z7116,(R Z3224 u122 122),(R Z3224 u122 122)⟩,Z4354⟩⟩,⟨⟨⟨Z251,Z4917,Z251,Z251⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5553 u102 102),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2454,Z6668,Z2454,Z2454⟩,⟨Z3462,(R Z7418 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R Z484 u42 42),Z5035,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1401,(R Z5804 u102 102),Z1401,Z1401⟩,⟨Z2768,(R Z6789 u68 68),Z2768,Z2768⟩,⟨Z3719,(R (R Z7816 u116 116) u122 122),Z3719,Z3719⟩⟩,⟨⟨(R u94 Z705 94),(R Z5164 u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1886,(R (R Z6028 u68 68) u122 122),Z1886,Z1886⟩,⟨(R u127 Z3051 127),(R Z6968 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3978⟩,⟨⟨Z889,(R Z5311 u84 84),Z889,Z889⟩,⟨(R Z2238 u108 108),Z6280,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3255 127),(R Z7179 u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4598 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4740 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5372 u86 86) u96 96),Z980,Z980⟩,⟨Z2329,(R Z6440 u116 116),Z2329,Z2329⟩,⟨(R u127 Z3292 127),(R Z7222 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4946 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1288,(R Z5605 u96 96),Z1288,Z1288⟩,⟨(R u49 Z2545 49),(R Z6713 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3553,(R Z7599 u99 99),Z3553,Z3553⟩⟩,⟨⟨Z562,(R (R Z5064 u84 84) u102 102),Z562,Z562⟩,⟨(R (R Z1445 u84 84) u96 96),Z5855,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u127 Z2837 127),(R (R Z6858 u68 68) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩,⟨⟨(R u79 Z744 79),(R (R Z5206 u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,Z6104,Z1989,Z1989⟩,⟨(R (R Z3122 u108 108) u116 116),Z7032,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4782 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,(R Z5406 u86 86),Z1069,Z1069⟩,⟨Z2358,(R Z6572 u99 99),Z2358,Z2358⟩,⟨Z3351,(R Z7271 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4978,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1320 94),(R (R Z5717 u96 96) u102 102),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2662,(R Z6736 u68 68),Z2662,Z2662⟩,⟨Z3616,(R Z7625 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z5083 u86 86),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5872,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨Z2912,Z6889,Z2912,Z2912⟩,Z3827⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5259 u84 84) u96 96) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2076 104),(R Z6168 u122 122),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3166 127),(R Z7079 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4889,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,Z5509,Z1142,Z1142⟩,⟨Z2390,Z6616,Z2390,Z2390⟩,⟨Z3415,(R Z7338 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z447 65),(R Z5010 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z5747 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2739 113),(R Z6762 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3672,(R (R (R Z7788 u99 99) u108 108) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z659 79),Z5134,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6000 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2986 u42 42),Z6917,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2169 106),(R Z6224 u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3238 63),(R Z7147 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4434 u102 102)⟩⟩,⟨⟨⟨Z262,(R (R Z4921 u84 84) u86 86),Z262,Z262⟩,⟨Z1235,(R Z5557 u102 102),Z1235,Z1235⟩,⟨(R Z2478 u40 40),(R (R Z6679 u108 108) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3489,Z7432,Z3489,Z3489⟩⟩,⟨⟨(R u106 Z498 106),Z5045,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1405,(R Z5808 u102 102),Z1405,Z1405⟩,⟨Z2776,(R Z6806 u68 68),Z2776,Z2776⟩,⟨Z3729,(R (R Z7845 u108 108) u122 122),Z3729,Z3729⟩⟩,⟨⟨(R u94 Z713 94),Z5183,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1896,Z6044,Z1896,Z1896⟩,⟨(R u127 Z3062 127),(R Z6979 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4006 u96 96)⟩,⟨⟨Z917,(R Z5332 u86 86),Z917,Z917⟩,⟨Z2252,Z6302,Z2252,Z2252⟩,⟨(R u127 Z3259 127),Z7184,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4607 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R (R Z5386 u86 86) u102 102),Z990,Z990⟩,⟨Z2341,(R Z6460 u99 99),Z2341,Z2341⟩,⟨(R u127 Z3298 127),(R Z7233 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4950 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1297,(R Z5621 u102 102),Z1297,Z1297⟩,⟨Z2594,(R Z6718 u68 68),Z2594,Z2594⟩,⟨Z3574,(R (R Z7604 u99 99) u122 122),Z3574,Z3574⟩⟩,⟨⟨Z580,(R Z5069 u84 84),Z580,Z580⟩,⟨(R Z1471 u30 30),Z5859,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 Z2852 127),(R (R Z6874 u68 68) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩,⟨⟨(R u79 Z748 79),(R Z5222 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2002 u40 40),Z6120,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3126 63),(R Z7036 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4153 u102 102)⟩⟩,⟨⟨⟨Z147,(R Z4795 u86 86),Z147,Z147⟩,⟨(R Z1074 u86 86),(R Z5410 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2368,(R (R Z6584 u99 99) u108 108),Z2368,Z2368⟩,⟨Z3357,(R Z7283 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u88 Z393 88),Z4987,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 Z1331 94),(R (R Z5722 u96 96) u102 102),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2671 u36 36),(R Z6746 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3620,(R Z7630 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z621 15),(R Z5087 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5959 u68 68),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2921 49),(R Z6900 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩,⟨⟨(R u15 Z767 15),(R (R Z5264 u84 84) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2096,Z6184,Z2096,Z2096⟩,⟨(R Z3199 u30 30),Z7101,(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4899,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),(R (R Z5533 u96 96) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6624,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3433,(R Z7368 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z459,(R Z5024 u102 102),Z459,Z459⟩,⟨Z1392,(R Z5751 u96 96),Z1392,Z1392⟩,⟨Z2750,(R Z6771 u68 68),Z2750,Z2750⟩,⟨Z3682,(R (R Z7793 u99 99) u122 122),Z3682,Z3682⟩⟩,⟨⟨Z684,(R Z5144 u96 96),Z684,Z684⟩,⟨Z1785,(R (R Z6012 u68 68) u108 108),Z1785,Z1785⟩,⟨(R Z2991 u42 42),Z6934,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5302 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2189,(R Z6232 u122 122),Z2189,Z2189⟩,⟨(R u63 Z3247 63),(R (R Z7166 u108 108) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4518 u96 96) u102 102)⟩⟩,⟨⟨⟨Z268,(R (R Z4926 u84 84) u96 96),Z268,Z268⟩,⟨Z1254,Z5573,Z1254,Z1254⟩,⟨(R u49 Z2511 49),(R (R Z6687 u108 108) u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3496,Z7464,Z3496,Z3496⟩⟩,⟨⟨Z512,Z5050,Z512,Z512⟩,⟨Z1409,(R Z5812 u102 102),Z1409,Z1409⟩,⟨(R (R Z2801 u86 86) u114 114),(R (R Z6813 u68 68) u108 108),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3738,(R Z7849 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u94 Z717 94),Z5188,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6072,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z3083,(R (R Z7006 u99 99) u116 116),Z3083,Z3083⟩,Z4038⟩,⟨⟨Z940,(R Z5338 u86 86),Z940,Z940⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6331 u108 108),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3264,Z7189,Z3264,Z3264⟩,(R Z4618 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4698,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5359 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2304,(R Z6347 u122 122),Z2304,Z2304⟩,⟨(R u63 Z3269 63),Z7198,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R Z4933 u84 84),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1267,Z5582,Z1267,Z1267⟩,⟨(R u113 Z2530 113),(R Z6700 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3510,Z7484,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z539 79),Z5055,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1414,Z5824,Z1414,Z1414⟩,⟨(R u63 Z2808 63),(R (R Z6824 u68 68) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3758⟩,⟨⟨(R u15 Z731 15),(R (R Z5194 u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1933,(R Z6089 u116 116),Z1933,Z1933⟩,⟨Z3091,(R Z7024 u116 116),Z3091,Z3091⟩,(R Z4079 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4759 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R Z5392 u86 86),Z1027,Z1027⟩,⟨Z2347,(R Z6482 u116 116),Z2347,Z2347⟩,⟨Z3321,(R (R Z7260 u99 99) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z341 79),(R Z4970 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1308,Z5647,Z1308,Z1308⟩,⟨(R u113 Z2635 113),(R Z6727 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R Z7611 u122 122),Z3589,Z3589⟩⟩,⟨⟨Z588,(R Z5074 u86 86),Z588,Z588⟩,⟨(R u94 Z1482 94),Z5864,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6879 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3800⟩,⟨⟨(R u79 Z753 79),(R (R Z5238 u84 84) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6140,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3140 63),(R Z7048 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4824,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1095,(R Z5415 u86 86),Z1095,Z1095⟩,⟨Z2377,(R Z6595 u99 99),Z2377,Z2377⟩,⟨Z3392,Z7288,Z3392,Z3392⟩⟩,⟨⟨(R u1 Z421 1),Z4996,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1369,(R Z5738 u96 96),Z1369,Z1369⟩,⟨(R u49 Z2707 49),(R Z6752 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,(R Z7680 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z645 79),Z5110,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5966 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2953 113),Z6909,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3848⟩,⟨⟨(R u79 Z789 79),(R (R Z5279 u84 84) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u106 Z2110 106),Z6204,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u94 Z3218 94),(R Z7106 u122 122),(R u94 Z3218 94),(R u94 Z3218 94)⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨Z244,(R Z4912 u102 102),Z244,Z244⟩,⟨Z1181,(R Z5540 u96 96),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6660,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3455,(R Z7390 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R Z481 u42 42),Z5030,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1398,(R Z5795 u102 102),Z1398,Z1398⟩,⟨Z2762,(R Z6780 u68 68),Z2762,Z2762⟩,⟨Z3703,(R (R Z7811 u108 108) u122 122),Z3703,Z3703⟩⟩,⟨⟨(R Z696 u30 30),(R Z5161 u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1871,(R Z6023 u68 68),Z1871,Z1871⟩,⟨(R u127 Z3045 127),(R Z6945 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3885⟩,⟨⟨Z882,(R Z5308 u84 84),Z882,Z882⟩,⟨Z2215,Z6270,Z2215,Z2215⟩,⟨(R u127 Z3252 127),Z7173,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4734 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z974,(R (R Z5369 u86 86) u96 96),Z974,Z974⟩,⟨Z2319,Z6428,Z2319,Z2319⟩,⟨(R u63 Z3273 63),(R Z7218 u99 99),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z300,(R Z4938 u86 86),Z300,Z300⟩,⟨Z1285,(R Z5600 u96 96),Z1285,Z1285⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R Z6708 u116 116) u122 122),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨Z3528,(R Z7488 u122 122),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z551 79),(R Z5059 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1436,Z5834,Z1436,Z1436⟩,⟨(R u63 Z2823 63),(R (R Z6828 u68 68) u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3762⟩,⟨⟨(R u15 Z741 15),(R (R Z5202 u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1947 u34 34) u40 40),Z6096,(R (R Z1947 u34 34) u40 40),(R (R Z1947 u34 34) u40 40)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7029 u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4773 u84 84) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,(R Z5396 u86 86),Z1063,Z1063⟩,⟨Z2352,(R Z6491 u122 122),Z2352,Z2352⟩,⟨Z3326,(R (R Z7264 u99 99) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z353,Z4975,Z353,Z353⟩,⟨Z1316,Z5683,Z1316,Z1316⟩,⟨Z2656,(R Z6731 u68 68),Z2656,Z2656⟩,⟨Z3613,(R Z7622 u122 122),Z3613,Z3613⟩⟩,⟨⟨Z603,(R (R Z5079 u86 86) u102 102),Z603,Z603⟩,⟨(R u94 Z1533 94),Z5869,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6884,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3817⟩,⟨⟨(R u15 Z760 15),(R Z5246 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6159 u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3154 127),Z7060,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4872 u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5429,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2384,Z6608,Z2384,Z2384⟩,⟨Z3399,(R Z7292 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z437 65),(R Z5007 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R Z5742 u96 96),Z1376,Z1376⟩,⟨(R u113 Z2732 113),(R (R Z6759 u68 68) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3666,(R Z7687 u122 122),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z656 79),(R Z5116 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5984 u68 68),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2966,(R Z6914 u116 116),Z2966,Z2966⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5283 u84 84) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2116 106),(R Z6216 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3234 63),(R Z7117 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4362⟩⟩,⟨⟨⟨Z256,Z4918,Z256,Z256⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5554 u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2475 u40 40),(R Z6672 u122 122),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3463,Z7419,Z3463,Z3463⟩⟩,⟨⟨(R Z485 u42 42),Z5042,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1402,(R Z5805 u102 102),Z1402,Z1402⟩,⟨Z2769,(R (R Z6790 u68 68) u116 116),Z2769,Z2769⟩,⟨Z3722,(R Z7842 u122 122),Z3722,Z3722⟩⟩,⟨⟨(R u94 Z707 94),Z5166,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1892,Z6032,Z1892,Z1892⟩,⟨(R u127 Z3056 127),Z6974,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3982 u84 84)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u86 86),(R Z5312 u84 84),(R (R (R Z911 u66 66) u84 84) u86 86),(R (R (R Z911 u66 66) u84 84) u86 86)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6282 u116 116),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u127 Z3256 127),Z7180,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4602 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4742 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R (R Z5382 u86 86) u102 102),Z984,Z984⟩,⟨Z2330,(R Z6448 u122 122),Z2330,Z2330⟩,⟨(R u127 Z3293 127),Z7223,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4947 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1290,(R Z5606 u96 96),Z1290,Z1290⟩,⟨(R u49 Z2546 49),(R Z6714 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3561,(R (R Z7600 u99 99) u108 108),Z3561,Z3561⟩⟩,⟨⟨Z565,(R Z5065 u84 84),Z565,Z565⟩,⟨(R (R Z1446 u84 84) u96 96),Z5856,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u127 Z2840 127),(R (R Z6860 u68 68) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3767⟩,⟨⟨(R u79 Z745 79),(R (R Z5207 u84 84) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1990,Z6106,Z1990,Z1990⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7033 u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4783 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R Z5407 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2362,(R Z6579 u99 99),Z2362,Z2362⟩,⟨Z3352,(R Z7278 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4980 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1325 94),(R (R Z5719 u96 96) u102 102),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2665,(R Z6740 u68 68),Z2665,Z2665⟩,⟨Z3617,(R (R Z7626 u108 108) u122 122),Z3617,Z3617⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z5084 u86 86),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z5882,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u49 Z2914 49),(R Z6896 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3828⟩,⟨⟨(R u15 Z764 15),(R (R Z5260 u84 84) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6170,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3175,Z7080,Z3175,Z3175⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4890,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R Z5510 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2393 106),(R Z6618 u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3417,(R Z7340 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z449 65),(R Z5011 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R Z5748 u96 96),Z1387,Z1387⟩,⟨(R u113 Z2743 113),(R (R Z6763 u68 68) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3675,(R (R Z7789 u99 99) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5139 u96 96) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6007 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2988 u42 42),(R Z6927 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5291 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6227,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u63 Z3241 63),(R Z7149 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4454⟩⟩,⟨⟨⟨Z263,(R Z4922 u84 84),Z263,Z263⟩,⟨Z1236,(R Z5558 u102 102),Z1236,Z1236⟩,⟨(R Z2479 u40 40),(R (R Z6680 u108 108) u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3491,(R Z7433 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u106 Z501 106),Z5046,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1406,(R Z5809 u102 102),Z1406,Z1406⟩,⟨Z2778,(R (R Z6809 u68 68) u99 99),Z2778,Z2778⟩,⟨Z3732,(R (R Z7846 u108 108) u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u94 Z714 94),Z5185,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1897,Z6052,Z1897,Z1897⟩,⟨(R u127 Z3063 127),Z6980,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4014 u102 102)⟩,⟨⟨Z922,(R Z5334 u86 86),Z922,Z922⟩,⟨Z2261,(R Z6315 u99 99),Z2261,Z2261⟩,⟨(R u127 Z3260 127),(R Z7185 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4610 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4750,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z991 u24 24),(R (R Z5387 u86 86) u102 102),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2342,Z6470,Z2342,Z2342⟩,⟨(R Z3316 u96 96),Z7234,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4951 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1298,(R Z5623 u102 102),Z1298,Z1298⟩,⟨(R u49 Z2597 49),(R Z6719 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,Z7606,Z3575,Z3575⟩⟩,⟨⟨Z581,(R Z5070 u84 84),Z581,Z581⟩,⟨(R u94 Z1478 94),Z5860,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2859,(R (R (R Z6875 u68 68) u108 108) u116 116),Z2859,Z2859⟩,Z3793⟩,⟨⟨(R u79 Z749 79),(R (R Z5224 u84 84) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2006 104),Z6122,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3127 63),Z7037,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨Z153,(R Z4797 u86 86),Z153,Z153⟩,⟨Z1075,(R Z5411 u86 86),Z1075,Z1075⟩,⟨(R Z2369 u42 42),(R Z6587 u99 99),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3359,(R (R Z7284 u108 108) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4988,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1338 u122 122),(R (R Z5723 u96 96) u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2672 u36 36),(R (R Z6747 u68 68) u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3642,(R (R Z7631 u116 116) u122 122),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z622 15),(R Z5104 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5960 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2926 49),Z6901,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3832⟩,⟨⟨(R u15 Z768 15),(R (R Z5265 u84 84) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2104 u42 42),Z6186,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3200 u30 30),(R Z7102 u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4901,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R Z5534 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6627 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,Z7371,Z3434,Z3434⟩⟩,⟨⟨Z462,(R Z5025 u102 102),Z462,Z462⟩,⟨Z1393,(R Z5790 u102 102),Z1393,Z1393⟩,⟨Z2753,(R (R Z6774 u68 68) u108 108),Z2753,Z2753⟩,⟨Z3684,(R (R Z7794 u99 99) u116 116),Z3684,Z3684⟩⟩,⟨⟨Z689,(R Z5146 u96 96),Z689,Z689⟩,⟨(R Z1786 u36 36),(R Z6015 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3018,(R Z6937 u99 99),Z3018,Z3018⟩,Z3880⟩,⟨⟨Z864,(R Z5303 u84 84),Z864,Z864⟩,⟨Z2191,Z6234,Z2191,Z2191⟩,⟨(R u127 Z3248 127),(R Z7167 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4522 u96 96)⟩⟩,⟨⟨⟨Z269,(R (R Z4928 u84 84) u102 102),Z269,Z269⟩,⟨Z1259,Z5575,Z1259,Z1259⟩,⟨(R u49 Z2515 49),(R (R Z6688 u108 108) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,(R Z7465 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z518 15),Z5051,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1410,(R Z5813 u102 102),Z1410,Z1410⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),(R Z6814 u68 68),(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,⟨Z3739,(R (R Z7850 u116 116) u122 122),Z3739,Z3739⟩⟩,⟨⟨Z719,Z5189,Z719,Z719⟩,⟨(R (R Z1920 u97 97) u102 102),Z6080,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z3085,(R Z7007 u99 99),Z3085,Z3085⟩,Z4046⟩,⟨⟨Z960,(R (R Z5341 u86 86) u96 96),Z960,Z960⟩,⟨(R Z2267 u36 36),Z6336,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3265 63),Z7190,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4630⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4710,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5364 u86 86) u96 96) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2312,(R Z6348 u122 122),Z2312,Z2312⟩,⟨(R u63 Z3270 63),(R Z7199 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R Z4934 u84 84),(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨Z1273,Z5584,Z1273,Z1273⟩,⟨(R u113 Z2531 113),(R Z6703 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R Z7485 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z543 79),Z5056,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1423,Z5826,Z1423,Z1423⟩,⟨(R u63 Z2811 63),(R Z6825 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3759⟩,⟨⟨(R u15 Z732 15),(R (R Z5195 u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,(R Z6090 u116 116),Z1934,Z1934⟩,⟨Z3094,(R Z7026 u122 122),Z3094,Z3094⟩,(R Z4085 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1037,(R Z5393 u86 86),Z1037,Z1037⟩,⟨Z2348,(R Z6483 u116 116),Z2348,Z2348⟩,⟨Z3323,(R Z7261 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z343 79),Z4971,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1309 u30 30),(R Z5659 u96 96),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6728 u68 68) u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3591,(R Z7618 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z590,(R Z5075 u86 86),Z590,Z590⟩,⟨Z1492,Z5865,Z1492,Z1492⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6880 u68 68) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3810⟩,⟨⟨(R u79 Z755 79),(R Z5243 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6148,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3151 127),(R Z7050 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4218 u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4850 u96 96) u102 102),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5416 u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2378,(R Z6596 u99 99),Z2378,Z2378⟩,⟨Z3394,(R Z7289 u122 122),Z3394,Z3394⟩⟩,⟨⟨(R u1 Z424 1),Z4998,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1370,(R Z5739 u96 96),Z1370,Z1370⟩,⟨(R u49 Z2719 49),(R (R Z6755 u68 68) u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R (R Z7681 u108 108) u122 122),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z646 79),Z5111,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5968 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2955 113),Z6911,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3849⟩,⟨⟨(R u79 Z791 79),(R (R Z5280 u84 84) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2112 106),Z6211,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u94 Z3219 94),(R Z7113 u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩,Z4346⟩⟩,⟨⟨⟨Z247,Z4915,Z247,Z247⟩,⟨(R u88 Z1218 88),(R Z5541 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6663 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3456,(R Z7392 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z482 u42 42),Z5032,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1399,(R Z5802 u102 102),Z1399,Z1399⟩,⟨Z2763,(R Z6781 u68 68),Z2763,Z2763⟩,⟨Z3704,(R Z7812 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R Z697 u30 30),(R Z5162 u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1873,(R Z6024 u68 68),Z1873,Z1873⟩,⟨(R u127 Z3049 127),(R Z6966 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3886⟩,⟨⟨Z887,(R Z5309 u84 84),Z887,Z887⟩,⟨(R (R Z2236 u99 99) u108 108),Z6272,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u127 Z3253 127),Z7175,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4589 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4735 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,(R (R Z5370 u86 86) u96 96),Z978,Z978⟩,⟨Z2321,(R Z6432 u108 108),Z2321,Z2321⟩,⟨(R u63 Z3274 63),Z7219,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4941 u86 86) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1286,(R Z5602 u96 96),Z1286,Z1286⟩,⟨(R u49 Z2542 49),(R Z6711 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,(R Z7573 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z556 79),(R Z5060 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5853,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u63 Z2826 63),(R (R (R Z6851 u68 68) u99 99) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩,⟨⟨(R u79 Z742 79),(R (R Z5204 u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1948 u40 40),(R Z6099 u122 122),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7030 u108 108) u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,Z4117⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4775 u84 84) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,(R Z5404 u86 86),Z1064,Z1064⟩,⟨Z2356,(R Z6492 u122 122),Z2356,Z2356⟩,⟨Z3327,(R Z7267 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z374 u24 24),Z4976,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1317,Z5702,Z1317,Z1317⟩,⟨Z2658,(R Z6733 u68 68),Z2658,Z2658⟩,⟨Z3614,(R Z7623 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z5080 u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u94 Z1536 94),Z5870,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6885,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3823⟩,⟨⟨(R u15 Z761 15),(R Z5254 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6160 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3162 127),(R Z7067 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4270 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4874 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z5477 u102 102),Z1129,Z1129⟩,⟨(R u106 Z2386 106),(R Z6611 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3412,(R Z7304 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z440 65),(R Z5008 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R Z5743 u96 96),Z1377,Z1377⟩,⟨(R u113 Z2733 113),(R Z6760 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,(R (R Z7773 u99 99) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z657 79),(R Z5118 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1629 u30 30),(R (R Z5995 u68 68) u99 99),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2972,Z6915,Z2972,Z2972⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5284 u84 84) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2135 u97 97),Z6220,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3235 63),(R (R Z7142 u99 99) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4366⟩⟩,⟨⟨⟨Z260,Z4919,Z260,Z260⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5555 u102 102),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2476 u40 40),(R Z6675 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3465,(R Z7429 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u106 Z489 106),Z5043,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1403,(R Z5806 u102 102),Z1403,Z1403⟩,⟨Z2773,(R Z6791 u68 68),Z2773,Z2773⟩,⟨Z3725,(R (R Z7843 u108 108) u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u94 Z709 94),Z5178,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1893,Z6036,Z1893,Z1893⟩,⟨(R u127 Z3057 127),(R Z6977 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3986 u86 86)⟩,⟨⟨(R (R (R (R Z913 u66 66) u84 84) u86 86) u114 114),(R Z5327 u86 86),(R (R (R (R Z913 u66 66) u84 84) u86 86) u114 114),(R (R (R (R Z913 u66 66) u84 84) u86 86) u114 114)⟩,⟨Z2248,Z6286,Z2248,Z2248⟩,⟨(R u127 Z3257 127),Z7182,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4605 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,(R (R Z5384 u86 86) u102 102),Z985,Z985⟩,⟨Z2338,(R Z6458 u99 99),Z2338,Z2338⟩,⟨(R u127 Z3295 127),(R Z7224 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4948 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1292,(R Z5607 u96 96),Z1292,Z1292⟩,⟨(R u49 Z2548 49),(R Z6715 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R Z7601 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z569,(R Z5067 u84 84),Z569,Z569⟩,⟨Z1447,Z5857,Z1447,Z1447⟩,⟨(R u127 Z2841 127),(R (R Z6862 u68 68) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3771⟩,⟨⟨(R u79 Z746 79),(R Z5218 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1993,Z6108,Z1993,Z1993⟩,⟨Z3124,(R Z7034 u116 116),Z3124,Z3124⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4788 u86 86) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R Z5408 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2363,(R Z6580 u99 99),Z2363,Z2363⟩,⟨Z3353,Z7281,Z3353,Z3353⟩⟩,⟨⟨(R u88 Z382 88),(R Z4982 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1326 94),(R (R Z5720 u96 96) u102 102),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2668 u36 36),(R (R Z6743 u68 68) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3618,(R Z7627 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z5085 u86 86),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z5886,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u49 Z2917 49),(R Z6898 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3829⟩,⟨⟨(R u15 Z765 15),(R (R Z5262 u84 84) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨Z3177,(R Z7081 u122 122),Z3177,Z3177⟩,(R Z4298 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4892,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),Z5519,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2398 u102 102),(R Z6619 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3418,Z7341,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z450 65),(R Z5021 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z5749 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2744 113),(R Z6764 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3677,(R (R (R Z7790 u99 99) u108 108) u122 122),Z3677,Z3677⟩⟩,⟨⟨Z669,(R Z5142 u96 96),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6008 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2989 u42 42),(R Z6929 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5299 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6228,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u63 Z3244 63),(R Z7151 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4478 u102 102)⟩⟩,⟨⟨⟨Z266,(R Z4923 u84 84),Z266,Z266⟩,⟨Z1238,Z5564,Z1238,Z1238⟩,⟨(R Z2503 u108 108),(R Z6683 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3493,(R (R Z7456 u99 99) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u106 Z504 106),Z5047,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1407,(R Z5810 u102 102),Z1407,Z1407⟩,⟨Z2781,(R Z6810 u68 68),Z2781,Z2781⟩,⟨Z3733,(R (R (R Z7847 u108 108) u116 116) u122 122),Z3733,Z3733⟩⟩,⟨⟨Z715,Z5186,Z715,Z715⟩,⟨Z1917,(R Z6067 u99 99),Z1917,Z1917⟩,⟨Z3068,(R Z6981 u122 122),Z3068,Z3068⟩,Z4018⟩,⟨⟨Z925,(R Z5336 u86 86),Z925,Z925⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6316 u99 99),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3261 127),Z7186,(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4613 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4751 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z992 u24 24),(R (R Z5388 u86 86) u102 102),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2343,Z6472,Z2343,Z2343⟩,⟨Z3317,(R Z7235 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z334 79),(R Z4957 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1302,Z5626,Z1302,Z1302⟩,⟨(R u49 Z2598 49),(R (R Z6722 u68 68) u99 99),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3577,(R Z7607 u108 108),Z3577,Z3577⟩⟩,⟨⟨Z583,(R Z5071 u84 84),Z583,Z583⟩,⟨(R u94 Z1479 94),Z5861,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2860,(R (R Z6876 u68 68) u108 108),Z2860,Z2860⟩,Z3794⟩,⟨⟨(R u79 Z750 79),(R Z5231 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2007 104),Z6124,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3128 63),Z7038,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨Z158,(R Z4798 u86 86),Z158,Z158⟩,⟨Z1082,(R Z5412 u86 86),Z1082,Z1082⟩,⟨(R Z2373 u42 42),(R Z6588 u99 99),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3375,(R Z7285 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4989,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1341,(R (R Z5724 u96 96) u102 102),Z1341,Z1341⟩,⟨(R Z2673 u36 36),(R Z6748 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3644,(R (R Z7655 u99 99) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z630 15),(R Z5106 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5962 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2929 49),Z6904,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3842⟩,⟨⟨(R u79 Z785 79),(R (R Z5266 u84 84) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2105 u42 42),Z6188,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3201 u30 30),Z7103,(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4904 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R Z5537 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6628 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3437,(R Z7374 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z471,(R Z5026 u102 102),Z471,Z471⟩,⟨Z1394,(R Z5791 u102 102),Z1394,Z1394⟩,⟨Z2755,(R Z6775 u68 68),Z2755,Z2755⟩,⟨Z3686,(R Z7805 u116 116),Z3686,Z3686⟩⟩,⟨⟨(R Z692 u30 30),(R Z5157 u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1787 u36 36),(R Z6016 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z3024 63),(R Z6941 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3881⟩,⟨⟨Z875,(R Z5305 u84 84),Z875,Z875⟩,⟨Z2197,Z6242,Z2197,Z2197⟩,⟨(R u127 Z3249 127),(R Z7170 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4534 u96 96)⟩⟩,⟨⟨⟨Z270,(R Z4929 u84 84),Z270,Z270⟩,⟨Z1260,Z5577,Z1260,Z1260⟩,⟨(R u49 Z2518 49),(R Z6691 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,(R Z7479 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z519 15),Z5052,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,(R Z5814 u102 102),Z1411,Z1411⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R Z6815 u68 68) u116 116),(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,⟨Z3742,(R (R Z7852 u116 116) u122 122),Z3742,Z3742⟩⟩,⟨⟨(R u15 Z726 15),Z5190,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6083 u108 108),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z3086,(R (R Z7008 u99 99) u122 122),Z3086,Z3086⟩,Z4062⟩,⟨⟨Z961,(R (R Z5343 u86 86) u102 102),Z961,Z961⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6339 u116 116),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3266 63),(R Z7193 u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4634⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23510 ok23510)

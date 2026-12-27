import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s33819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 134155988795496) (lf 57349)) (node (lf 33538124898317) (lf 8265006115321614434320) (lf 33538124898317) (lf 33538124898317)) (node (lf 1777753) (lf 123159932829786) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 990910671653404760) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944059559941) (lf 13087408144) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953558569) (lf 131948912214044) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890961569) (lf 1004413776705437704) (lf 123709890961569) (lf 123709890961569)) (node (lf 114852675792889672658419804) (lf 7969759128750899150860) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 13087653934) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 7084333445201925619756) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1004413778718703654) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249018081) (lf 129749620293668) (lf 17249018081) (lf 17249018081))) (node (node (lf 10773096719422698307588) (lf 963883583041880142) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113813078204559) (lf 113261912113206) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 122609640030264) (lf 7584210991) (lf 7584210991)) (node (lf 3506479) (lf 9003074050948594499626) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 1044946171204288568) (lf 2483134469)) (node (lf 1062952877763674252) (lf 9150548910053085855760) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 67626072694859) (lf 9150593980134220103758) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781975) (lf 9127100424) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 105564055535644) (lf 3154239495) (lf 3154239495)) (node (lf 138001394393259) (lf 7895981175048344272936) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 105012756152332) (lf 1876163) (lf 1876163)) (node (lf 139104127525053) (lf 846753699786588172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10478164998020038606860) (lf 1135007172595253302) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027736550504854511682) (lf 105564659515436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117024664621465768) (lf 990885382885965866) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178761) (lf 1099005860212703268) (lf 3178761) (lf 3178761))) (node (node (lf 8486322024707362447522) (lf 131954482479188) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 63227757764691) (lf 123157785346106) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129722695761) (lf 1004413780731969604) (lf 62129722695761) (lf 62129722695761)) (node (lf 3408193) (lf 16375513144) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 8560262131081817030716) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1008900880973791260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057755) (lf 9150593984532266614870) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456473) (lf 9127460872) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10035172900632860393480) (lf 138551552344092) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311917) (lf 9150404808059149271080) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 1099000914021089292) (lf 7047258149) (lf 7047258149)) (node (lf 115457138689183988937637950) (lf 8707908114877520871436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 1135014320964337722) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 1135001672419541036) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 13556768842) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375389) (lf 127554489745446) (lf 3375389) (lf 3375389))) (node (node (lf 128104447402121) (lf 1135030262339436640) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933972369477) (lf 136352327729216) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679251) (lf 1004418178912763974) (lf 7852679251) (lf 7852679251)) (node (lf 3342663) (lf 120959433146436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 3506559) (lf 9002956972751445442630) (lf 1138699)) (node (lf 31339772796967) (lf 981890277923356700) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 74773166325768) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 76971182948364) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 864785697394393132) (lf 3691175955) (lf 3691175955)) (node (lf 516151) (lf 119858042454056) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 122609640030244) (lf 7047274535) (lf 7047274535)) (node (lf 2105473) (lf 1062942977795899428) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 1597524) (lf 6509830161) (lf 6509830161)) (node (lf 15906463885) (lf 11677630510) (lf 15906463885) (lf 15906463885)) (node (lf 139104127639725) (lf 15571083368) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211559) (lf 111062083518506) (lf 3211559) (lf 3211559))) (node (node (lf 96218878664843) (lf 9150341744470226436112) (lf 96218878664843) (lf 96218878664843)) (node (lf 65426780905495) (lf 119860592590926) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 1062972121162809418) (lf 2007157) (lf 2007157)) (node (lf 3391829) (lf 14764703824) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548869) (lf 3490145) (lf 882808885621522488) (lf 548869)) (node (lf 59927477723173) (lf 119856431841296) (lf 59927477723173) (lf 59927477723173)) (node (lf 66526963769429) (lf 131956428636256) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 1099000919121363032) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887652997285959254020) (lf 963859940119330832) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1405189058262908968) (lf 1008926169741606940) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1153045214564941984) (lf 1004423672310235144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852565098911132447113276) (lf 97865930522636) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3959644179) (lf 864791194952532022) (lf 3959644179) (lf 3959644179)) (node (lf 680003) (lf 9150368781461153497132) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 1062972118746890278) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17248821441) (lf 990895278289027108) (lf 17248821441) (lf 17248821441))) (node (node (lf 10773348923200854310916) (lf 1008919579315667022) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998050958) (lf 123157516910646) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 129757338239032) (lf 16175194347) (lf 16175194347)) (node (lf 3277107) (lf 111062620389426) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1098997064119550008) (lf 1543577607)) (node (lf 25841409253391) (lf 774711497837576220) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733439179) (lf 1008923970718318676) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 990866690986508296) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 113262784528412) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150620029098) (lf 9150359772062875484200) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 891789698409218060) (lf 1892547) (lf 1892547)) (node (lf 9445872513899808129212) (lf 7969840193544191967244) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778273) (lf 927843788759089210) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 9298023798844391161900) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 1564728) (lf 7315742795) (lf 7315742795)) (node (lf 3326217) (lf 765703199876530214) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 1008923977362178134) (lf 1384489) (lf 1384489)) (node (lf 50033618214931) (lf 1008908577555513402) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242064) (lf 1004418178778546244) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3522881) (lf 12617121852) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541129293829) (lf 3539321) (lf 9002902928456405270596) (lf 22541129293829)) (node (lf 11289920813158002606098) (lf 11677319196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605853) (lf 9298167939321234718810) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185305) (lf 127552476479496) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10035389081661512712200) (lf 864783498371137576) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 106115557187757) (lf 9297996775047603634216) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564549) (lf 1826852) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 846767993437601828) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 13087801408) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 8855419034664868462636) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 778320) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522845) (lf 7453331373773036159014) (lf 3522845) (lf 3522845))) (node (node (lf 127554691580040) (lf 1135043456478969976) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327135158341) (lf 1116998268757901376) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332403) (lf 1044943972181205062) (lf 8255332403) (lf 8255332403)) (node (lf 3293515) (lf 13288210502) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5033517067) (lf 105564055560256) (lf 8117540285406610391122) (lf 5033517067)) (node (lf 30239992635415) (lf 688156) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 12818907144) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 1044912086343516172) (lf 16980598971) (lf 16980598971))) (node (node (lf 1761431) (lf 94568939421740) (lf 1761431) (lf 1761431)) (node (lf 1564855) (lf 138549740404776) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 122610311200804) (lf 16040927463) (lf 16040927463)) (node (lf 8658067521) (lf 12616957988) (lf 8658067521) (lf 8658067521))) (node (node (lf 1843361) (lf 15033720928) (lf 1843361) (lf 1843361)) (node (lf 15906611341) (lf 136351119769646) (lf 15906611341) (lf 15906611341)) (node (lf 16980517101) (lf 16376127604) (lf 16980517101) (lf 16980517101)) (node (lf 3424553) (lf 129753781469226) (lf 3424553) (lf 3424553))) (node (node (lf 129204227498123) (lf 7084324422609508073488) (lf 129204227498123) (lf 129204227498123)) (node (lf 119311441748167) (lf 138552290541646) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867093) (lf 120959097602128) (lf 68727597867093) (lf 68727597867093)) (node (lf 3424599) (lf 118761349382226) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 990895278289027128) (lf 1335431)) (node (lf 11068532865973856010252) (lf 138548129792016) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15101272279) (lf 138554572243056) (lf 15101272279) (lf 15101272279)) (node (lf 7986896951) (lf 1099008066416705644) (lf 7986896951) (lf 7986896951))) (node (node (lf 11611021453) (lf 1134996725959720976) (lf 11611021453) (lf 11611021453)) (node (lf 67623924949035) (lf 1135043453861691420) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 76972189581324) (lf 942181) (lf 942181)) (node (lf 139105067180253) (lf 108861046964236) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 927848737836482614) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 819749695819005996) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 14966669354) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195139) (lf 1098986069003108388) (lf 3195139) (lf 3195139))) (node (node (lf 100617059377319) (lf 1135020368882270286) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 1116992771199762486) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 1004413780195098684) (lf 16040943823) (lf 16040943823)) (node (lf 3277113) (lf 13153894456) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 1099008059235991608) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 11274616860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410684874907) (lf 1135026961187029076) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528305946681) (lf 8707610875103090622472) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222791) (lf 119857706909724) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 7895990182247599030312) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 105012756348940) (lf 1925283) (lf 1925283)) (node (lf 1056879) (lf 8707745985290935238668) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 981886984287633466) (lf 188431) (lf 188431)) (node (lf 1035941177349128326) (lf 119858310889516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 14966816828) (lf 16846266603) (lf 16846266603)) (node (lf 3293453) (lf 11140530214) (lf 3293453) (lf 3293453))) (node (node (lf 31338833174537) (lf 1008926174237950042) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020455122562727954) (lf 9298167921729048674362) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347177) (lf 1004423676336767044) (lf 141303419347177) (lf 141303419347177)) (node (lf 3227973) (lf 127555966140476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188972292462395396) (lf 3391869) (lf 7969939303522319876164) (lf 1188972292462395396)) (node (lf 133603213631667) (lf 12214255644) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 115461539487826) (lf 68725718556701) (lf 68725718556701)) (node (lf 1121531563521933528) (lf 9002956938666584981512) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 720655664502898824) (lf 981877088682983464) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 139100906021037) (lf 8043645199630836695080) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443580645) (lf 122608163455012) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 846770192460890148) (lf 2056415) (lf 2056415))) (node (node (lf 1564815) (lf 981890282822516800) (lf 1564815) (lf 1564815)) (node (lf 15772246155) (lf 8855256906177794457646) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630956) (lf 14497079384) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490079) (lf 8707745999584586399782) (lf 3490079) (lf 3490079))) (node (node (lf 32438747504683) (lf 79170474573840) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045637) (lf 8265123235300205346880) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 111063492853834) (lf 16443662547) (lf 16443662547)) (node (lf 3539279) (lf 129755660517446) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13624254603) (lf 89619861569552) (lf 8707908156658962727000) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 16107044892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 105012487716872) (lf 1827023) (lf 1827023)) (node (lf 16846250171) (lf 747674507715854348) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237129) (lf 1008913530458210348) (lf 1237129) (lf 1237129)) (node (lf 11806492703664705601592) (lf 8265123222106065813544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 129757338239012) (lf 16040911047) (lf 16040911047)) (node (lf 8657969249) (lf 655396) (lf 8657969249) (lf 8657969249))) (node (node (lf 1335331) (lf 16644595832) (lf 1335331) (lf 1335331)) (node (lf 129757137682572) (lf 8265105211006091182126) (lf 129757137682572) (lf 129757137682572)) (node (lf 139104127590573) (lf 1004413779524010034) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326251) (lf 846770193803214890) (lf 3326251) (lf 3326251))) (node (node (lf 8633913991695816810658) (lf 9297933711458680799248) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311441649815) (lf 16107044948) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101522781798484) (lf 972892974609006674) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3391835) (lf 120960775323736) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 106663500660870) (lf 3260777) (lf 945863679390810168) (lf 106663500660870)) (node (lf 130304812884109) (lf 981863889644453904) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794139) (lf 8265105228598277226574) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 630578718380752904) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 100066497314844) (lf 1140973575) (lf 1140973575)) (node (lf 94905178124558541550600218) (lf 7084324435803647606824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 765688908842614796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653533) (lf 120955675049996) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478020867438799962124) (lf 981884785264377910) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940565910645915652) (lf 837764094328520748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621465828) (lf 891817740988891178) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293443) (lf 990907372917112868) (lf 3293443) (lf 3293443))) (node (node (lf 127005875314855) (lf 119857706909780) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513262256791076880) (lf 864793388674187322) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040714415) (lf 891820491177246788) (lf 16040714415) (lf 16040714415)) (node (lf 3506491) (lf 14496235576) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 8117450201319434911804) (lf 13355786375)) (node (lf 131403384971407) (lf 1134999473395925020) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029609626) (lf 8265123247394833252438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950812216) (lf 97865662087176) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187857) (lf 131952334995484) (lf 1187857) (lf 1187857)) (node (lf 33539064438813) (lf 100066832859176) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 972854491702034444) (lf 1876069) (lf 1876069)) (node (lf 1007711) (lf 7969939272735994298380) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 1080966176089964602) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 138550008840236) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 13289119814) (lf 16040943787) (lf 16040943787)) (node (lf 3440913) (lf 111061815083046) (lf 3440913) (lf 3440913))) (node (node (lf 57728185999397) (lf 1135026965952036954) (lf 57728185999397) (lf 57728185999397)) (node (lf 133055269986498) (lf 117660629778496) (lf 133055269986498) (lf 133055269986498)) (node (lf 140753663541484) (lf 1099000917779185732) (lf 140753663541484) (lf 140753663541484)) (node (lf 3162439) (lf 111063828348996) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92918464454791) (lf 3539325) (lf 9002983993249698086980) (lf 92918464454791)) (node (lf 2007219) (lf 1008908577555300380) (lf 2007219) (lf 2007219)) (node (lf 139103322218715) (lf 860264503768612872) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615723) (lf 76969572335628) (lf 8389615723) (lf 8389615723))) (node (node (lf 87970662154376) (lf 783720897659125804) (lf 87970662154376) (lf 87970662154376)) (node (lf 16980091053) (lf 9298023796645367906344) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 111057050353700) (lf 16443547845) (lf 16443547845)) (node (lf 2023615) (lf 93463857414180) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 1135012670153392192) (lf 2214830097) (lf 2214830097)) (node (lf 15906463941) (lf 864786791604420654) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314358828) (lf 14764728412) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260709) (lf 11408965674) (lf 3260709) (lf 3260709))) (node (node (lf 58827831894059) (lf 92368640737296) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106587207) (lf 9298239982621621616704) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 990902975072010314) (lf 16846315731) (lf 16846315731)) (node (lf 3342673) (lf 129755928952906) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13624369291) (lf 837759150552727568) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974220161190) (lf 981897974504865820) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106389051217826615441096736) (lf 891817738707189768) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 68727329366109) (lf 6936741460621285212172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1777825) (lf 1135001675037114412) (lf 1777825) (lf 1777825)) (node (lf 106115624304800) (lf 9150666016837537234984) (lf 106115624304800) (lf 106115624304800)) (node (lf 15503777959) (lf 14966636582) (lf 15503777959) (lf 15503777959)) (node (lf 17249050865) (lf 15570108452) (lf 17249050865) (lf 17249050865))) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 102266795671606) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 122608834625592) (lf 1957999) (lf 1957999)) (node (lf 3359023) (lf 7453367404769078444074) (lf 3359023) (lf 3359023))) (node (node (lf 1417261) (lf 100065222246416) (lf 1417261) (lf 1417261)) (node (lf 8191327264458147414166) (lf 123159664394326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549875) (lf 1044950569250971730) (lf 16980549875) (lf 16980549875)) (node (lf 3178845) (lf 127558113624156) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 134156257230956) (lf 90117)) (node (lf 59927477723179) (lf 113259361976336) (lf 59927477723179) (lf 59927477723179)) (node (lf 53332287348821) (lf 131956025983066) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982863588) (lf 1004423677678944344) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 24740957921293) (lf 927831143100301328) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524816023607) (lf 138546787287068) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564942040) (lf 105012487913480) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 114852675792889672658419772) (lf 8560054939110678544396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378251) (lf 107214061338670) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 95669054717996) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 1004418176765280294) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018049) (lf 134148203675684) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773348923201055662114) (lf 981897979403911246) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 131405532684431) (lf 12214501430) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449960527) (lf 118760074313784) (lf 7449960527) (lf 7449960527)) (node (lf 3522863) (lf 11945836594) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 1098989367538040888) (lf 4630618117)) (node (lf 1062952877763674252) (lf 9150593946049359642640) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 104576584825608357357961242) (lf 9298167932724164952142) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 74770549080072) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 1335324) (lf 5301985295) (lf 5301985295)) (node (lf 102816351084699) (lf 8043555127638289121320) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 882810539720867852) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345131228) (lf 882782497342423052) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020239958028) (lf 864793393975787578) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12027664488512300269574) (lf 864785692092792876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621449384) (lf 1044928579018416170) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3211529) (lf 1099008059235991588) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 138549404860500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026200147) (lf 131953878499386) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991999184976) (lf 107764957970500) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3440961) (lf 107764756545596) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 9002983988851651575868) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1116987273641295900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555816989) (lf 9298167937122211463254) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283625) (lf 115457848393736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10035389073414974177288) (lf 774711505823563816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 68723839311901) (lf 7084387486198430908456) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 122606686879780) (lf 7852630117) (lf 7852630117)) (node (lf 2105595) (lf 9003074034455920082956) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 12885426211) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 8265105209906579554348) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 14966931530) (lf 1941613) (lf 1941613)) (node (lf 3391773) (lf 129753513033766) (lf 3391773) (lf 3391773))) (node (node (lf 11342758024) (lf 1135030264486920288) (lf 11342758024) (lf 11342758024)) (node (lf 64327403610195) (lf 138551351017536) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679219) (lf 1004421477447696454) (lf 7852679219) (lf 7852679219)) (node (lf 3162443) (lf 127556503011396) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2885787659) (lf 3539327) (lf 9003002008747719229510) (lf 2885787659)) (node (lf 31339772796951) (lf 1008911876090232860) (lf 31339772796951) (lf 31339772796951)) (node (lf 794719) (lf 122604673597448) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 945832893064970252) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 11544059948) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 123156577386536) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 118753631862820) (lf 7986798663) (lf 7986798663)) (node (lf 8658067577) (lf 1098971775351734308) (lf 8658067577) (lf 8658067577))) (node (node (lf 6510092321) (lf 14362894422) (lf 6510092321) (lf 6510092321)) (node (lf 15906611397) (lf 117659421818926) (lf 15906611397) (lf 15906611397)) (node (lf 15906726061) (lf 15839256684) (lf 15906726061) (lf 15906726061)) (node (lf 3227943) (lf 11409162282) (lf 3227943) (lf 3227943))) (node (node (lf 129204361732267) (lf 9297915697060171284496) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511432038939215151174) (lf 123159127523406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867123) (lf 1099000918181838922) (lf 68727597867123) (lf 68727597867123)) (node (lf 3424597) (lf 15570108496) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 891816085010481208) (lf 90119)) (node (lf 59926403915789) (lf 123154966773776) (lf 59926403915789) (lf 59926403915789)) (node (lf 12691900407449987498068) (lf 136354475212896) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8121147479) (lf 1044956066809110620) (lf 8121147479) (lf 8121147479))) (node (node (lf 95117487743115) (lf 981874338628845584) (lf 95117487743115) (lf 95117487743115)) (node (lf 1531963) (lf 1135026961187029020) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909216) (lf 1062954524547579912) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 114852675792886373586534460) (lf 9395699724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 12215148598) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 9297942734051098345516) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1099000915765919782) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482761497348356702400) (lf 1062952873400696868) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1368103) (lf 1080977171206242382) (lf 1368103) (lf 1368103)) (node (lf 1071978770998018190) (lf 131953610063926) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194343) (lf 134155384815672) (lf 16175194343) (lf 16175194343)) (node (lf 3309875) (lf 11946033202) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 1062970465587003448) (lf 2617319431)) (node (lf 61026049810471) (lf 819747494782369820) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139091) (lf 1008926169741606996) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440295513) (lf 1062924286098178056) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892722831) (lf 10939432988) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029082) (lf 9297933724652820332584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 1004411577950584844) (lf 1892515) (lf 1892515)) (node (lf 9335178535360133824700) (lf 8707709956493916209164) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221207) (lf 927848738104918074) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 113261241024556) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 1826872) (lf 7315742763) (lf 7315742763)) (node (lf 3178765) (lf 6936741474914936373286) (lf 3178765) (lf 3178765))) (node (node (lf 31338833174565) (lf 1080981569252753494) (lf 31338833174565) (lf 31338833174565)) (node (lf 63227757748243) (lf 1135009369000935482) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132323209296) (lf 972885278027612228) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3547567) (lf 115461338054716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9002920942854914785348) (lf 9740061023700435124228)) (node (lf 12550856883) (lf 1080959575597105180) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057749) (lf 9298240000213807661152) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360920) (lf 129751499767816) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 79724190736521) (lf 11275624488) (lf 79724190736521) (lf 79724190736521)) (node (lf 139101174472891) (lf 105564391079976) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 122607492284452) (lf 7852564517) (lf 7852564517)) (node (lf 2105535) (lf 1062940778772611108) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 927847087293972544) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 9298140892434703007788) (lf 13893197963) (lf 13893197963)) (node (lf 62129722662957) (lf 1826896) (lf 62129722662957) (lf 62129722662957)) (node (lf 3359007) (lf 846767994779959334) (lf 3359007) (lf 3359007))) (node (node (lf 127554691580040) (lf 756683904920027152) (lf 127554691580040) (lf 127554691580040)) (node (lf 51133264076869) (lf 1135012667535818816) (lf 51133264076869) (lf 51133264076869)) (node (lf 7718199347) (lf 1062958370959122502) (lf 7718199347) (lf 7718199347)) (node (lf 3342667) (lf 115462009143366) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597722763) (lf 13086916643) (lf 9002984000946279481426) (lf 9597722763)) (node (lf 65424633258023) (lf 14362001436) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 9127583752) (lf 1843423) (lf 1843423)) (node (lf 16846315739) (lf 1098955282677268492) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 963864889196724268) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 8265069178910537269288) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 127556167467044) (lf 16577798375) (lf 16577798375)) (node (lf 8658034801) (lf 13153894436) (lf 8658034801) (lf 8658034801))) (node (node (lf 12953329809) (lf 15033983072) (lf 12953329809) (lf 12953329809)) (node (lf 129757137682628) (lf 138550143057966) (lf 129757137682628) (lf 129757137682628)) (node (lf 139104396091565) (lf 16375513183) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162411) (lf 134151828045866) (lf 3162411) (lf 3162411))) (node (node (lf 102816082649227) (lf 94567664025616) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804250415315) (lf 14362001492) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936103172250681444) (lf 129757338239056) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3211609) (lf 120960372670546) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1044938474622779448) (lf 1597575)) (node (lf 103915460059277) (lf 927820693713305616) (lf 103915460059277) (lf 103915460059277)) (node (lf 16711885015) (lf 138555109113976) (lf 16711885015) (lf 16711885015)) (node (lf 7986667575) (lf 630578717038575624) (lf 7986667575) (lf 7986667575))) (node (node (lf 94567664820362) (lf 92369915805724) (lf 94567664820362) (lf 94567664820362)) (node (lf 94902964506261946789871642) (lf 6420241649148895789096) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876647) (lf 122604942032908) (lf 876647) (lf 876647)) (node (lf 139105067180221) (lf 111060070252556) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 119859250946186) (lf 100066497560630) (lf 119859250946186) (lf 119859250946186)) (node (lf 1613893) (lf 9150404810258172526636) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 801734198536060970) (lf 132506789388457) (lf 132506789388457)) (node (lf 3219847) (lf 1062958370958917668) (lf 3219847) (lf 3219847))) (node (node (lf 96218610196615) (lf 117653516222499) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 8043744286519220420662) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 945859282216828988) (lf 16040943791) (lf 16040943791)) (node (lf 3359035) (lf 13288128568) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 882808886426894396) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 1008898681950502940) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675210) (lf 1080987063388209236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66527500640313) (lf 93467615510536) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892706439) (lf 119859854393372) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026797) (lf 8264925063722461151272) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 122604942393356) (lf 1990851) (lf 1990851)) (node (lf 1056863) (lf 8707754992490189996044) (lf 1056863) (lf 1056863))) (node (node (lf 778263) (lf 981891933633462330) (lf 778263) (lf 778263)) (node (lf 1035945575395639430) (lf 123156845821996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 13154902084) (lf 15906726091) (lf 15906726091)) (node (lf 3326221) (lf 103365233573926) (lf 3326221) (lf 3326221))) (node (node (lf 57728185999399) (lf 1008926176385433690) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 9298276008120105762874) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 1044942872669577284) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3260741) (lf 129754989428796) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188972292932182022) (lf 3416479) (lf 8117513256112264724548) (lf 1188972292932182022)) (node (lf 1089973376620322978) (lf 1116992771199516700) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12839492374438441861204) (lf 120959097626716) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315186392) (lf 747674506507878412) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 79724123619464) (lf 1008898686447255592) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953559213) (lf 8265006128515753967656) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 122608700391460) (lf 15638241477) (lf 15638241477)) (node (lf 2056383) (lf 882798990016725028) (lf 2056383) (lf 2056383))) (node (node (lf 1826959) (lf 1008911880586788928) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 102266258800686) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144620) (lf 14496292952) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178789) (lf 8707773021182350671910) (lf 3178789) (lf 3178789))) (node (node (lf 25841543503883) (lf 6346436645261274316816) (lf 25841543503883) (lf 25841543503883)) (node (lf 12544308438262711230546) (lf 8855446067257749012544) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16443662515) (lf 945866978798223434) (lf 16443662515) (lf 16443662515)) (node (lf 3178833) (lf 13556645962) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11476787339) (lf 756694357259911184) (lf 9003074076237361938520) (lf 11476787339)) (node (lf 93696104730988573316399126) (lf 16643981340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843297) (lf 122604673761288) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099))) (node (node (lf 1777815) (lf 1080958479508570156) (lf 1777815) (lf 1777815)) (node (lf 96718788228421268288241696) (lf 8855446054063609479208) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 134155384815652) (lf 16040911015) (lf 16040911015)) (node (lf 8657969217) (lf 14093533220) (lf 8657969217) (lf 8657969217))) (node (node (lf 303139) (lf 16912449571) (lf 303139) (lf 303139)) (node (lf 1062970471896088716) (lf 9150566940944269787182) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906676909) (lf 1004423675128807474) (lf 15906676909) (lf 15906676909)) (node (lf 3375405) (lf 7969840210036866383914) (lf 3375405) (lf 3375405))) (node (node (lf 8633859947400709554314) (lf 95667175669776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804116164807) (lf 16643981396) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250566740) (lf 1004421478253002834) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3440987) (lf 127557845188696) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 872488965) (lf 3309929) (lf 972885277557686328) (lf 872488965)) (node (lf 103365704237196) (lf 1008885487811330064) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133398278219) (lf 8265123242996786741326) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 7231754255613330292744) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 107214597963804) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648939) (lf 94569274638376) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 12818939916) (lf 1892581) (lf 1892581)) (node (lf 141304224653501) (lf 127552744914956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478164982626875817996) (lf 981891933365026870) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953940565910645915652) (lf 8264979109117012951084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150666052579048063144) (lf 909820589593149482) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3318163) (lf 1062964968028782628) (lf 3318163) (lf 3318163))) (node (node (lf 100617059360903) (lf 123156241842260) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271052884099088) (lf 8265006138411358617658) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8855513644349823500462) (lf 1004411581708681284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522875) (lf 14764703800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 9002893916859104002108) (lf 11208351879)) (node (lf 855780147877691534) (lf 11543085084) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 9150566962934502342742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445145505848) (lf 9127264264) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361898505) (lf 131954482479132) (lf 44531361898505) (lf 44531361898505)) (node (lf 68723570860077) (lf 819747496795750440) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 990868890211549196) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 8117513225325939146764) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 1080971125435793466) (lf 1319063) (lf 1319063)) (node (lf 50033081278475) (lf 981879282807242796) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250187) (lf 13288333382) (lf 16846250187) (lf 16846250187)) (node (lf 3457297) (lf 11140726822) (lf 3457297) (lf 3457297))) (node (node (lf 57727112224777) (lf 1080987066810892384) (lf 57727112224777) (lf 57727112224777)) (node (lf 133055538421954) (lf 119859653066816) (lf 133055538421954) (lf 133055538421954)) (node (lf 140753663541480) (lf 909835982755938374) (lf 140753663541480) (lf 140753663541480)) (node (lf 3211591) (lf 13153992772) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342520455) (lf 3359103) (lf 9003002007648207601732) (lf 11342520455)) (node (lf 2007229) (lf 1116994970222805020) (lf 2007229) (lf 2007229)) (node (lf 16980353243) (lf 630578720997998600) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 846753699786424332) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422740499) (lf 819749701120606252) (lf 3422740499) (lf 3422740499)) (node (lf 1135012671898730668) (lf 113260972589096) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1099008067021611204) (lf 122609103093796) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1958111) (lf 945849385739436068) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 13825761358) (lf 4362346525) (lf 4362346525)) (node (lf 13624713357) (lf 8855301942174068244526) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091627) (lf 14967079004) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309861) (lf 103365502009386) (lf 3309861) (lf 3309861))) (node (node (lf 90068884478223274941366282) (lf 7600815242275805528080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426915254343) (lf 9298276011418640646208) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315699) (lf 1004423676739420234) (lf 16846315699) (lf 16846315699)) (node (lf 3162451) (lf 134153975529546) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13624500363) (lf 878304191582781456) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161174) (lf 1008919572671741980) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106390194929471084095537184) (lf 1004411577682149384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68727329366077) (lf 7231889365801174908940) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1777801) (lf 878301994572759086) (lf 1777801) (lf 1777801)) (node (lf 1153027620231151776) (lf 9298239969427482083368) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 122606687027238) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050849) (lf 15838576676) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368227) (lf 113260637093966) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 105565330604086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211051) (lf 122609103093816) (lf 7584211051) (lf 7584211051)) (node (lf 3408175) (lf 8707746001783609655338) (lf 3408175) (lf 3408175))) (node (node (lf 33538124898341) (lf 102264245534736) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798002144061571222) (lf 131955757547606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028069) (lf 1062964968028889170) (lf 139104933028069) (lf 139104933028069)) (node (lf 3244381) (lf 129757136912476) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 846774591849726002) (lf 155653)) (node (lf 59926403964941) (lf 9664364560) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882133) (lf 136354072559706) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 1062968266563772504) (lf 2023543) (lf 2023543))) (node (node (lf 24740957888517) (lf 89619862028304) (lf 24740957888517) (lf 24740957888517)) (node (lf 66524279136297) (lf 981902372551442460) (lf 66524279136297) (lf 66524279136297)) (node (lf 1013431976714764448) (lf 945830694914506760) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 114852675792889672658288700) (lf 8707628891700623392780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 783720898799976492) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 1004421475300212774) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 17248952545) (lf 103359462211620) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274378863047984037892) (lf 981897981551394894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1071978770998051014) (lf 117659958689846) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449927759) (lf 122610042732600) (lf 7449927759) (lf 7449927759)) (node (lf 3162419) (lf 103366038880306) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 972892974139195448) (lf 4630814725)) (node (lf 129754989961356) (lf 9298167898639304491024) (lf 129754989961356) (lf 129754989961356)) (node (lf 104576584825608357357895706) (lf 9298239990318203011150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 891787497707962376) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 1597468) (lf 9731956875) (lf 9731956875)) (node (lf 138001260044443) (lf 8264916056523206393896) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 1004410478438940684) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131196) (lf 1044912086343680012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270363) (lf 12483584058) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 8265006130714777223212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1062972119015325738) (lf 1925227) (lf 1925227)) (node (lf 3227913) (lf 93469628776486) (lf 3227913) (lf 3227913))) (node (node (lf 8486322021408760414342) (lf 981902379597906006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033483997203) (lf 136351925076026) (lf 50033483997203) (lf 50033483997203)) (node (lf 13577380161132323242088) (lf 122608700489796) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473729) (lf 108864268189756) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 9003056046445689634876) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1135001672419213340) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 9298276023513268551766) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283609) (lf 118756383326216) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10035389081661512728588) (lf 819747502097350696) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 68723570745373) (lf 102265856147496) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 1564708) (lf 7315693637) (lf 7315693637)) (node (lf 2105591) (lf 765703198936973348) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 12886237248) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 8855401020266358947884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930667) (lf 655423) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473693) (lf 1062940778772758566) (lf 3473693) (lf 3473693))) (node (node (lf 15570641062) (lf 1117024662070427760) (lf 15570641062) (lf 15570641062)) (node (lf 51132995625029) (lf 981890277923520576) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896947) (lf 990900776048754758) (lf 7986896947) (lf 7986896947)) (node (lf 3195211) (lf 129755526299716) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5033271307) (lf 89619861889040) (lf 1098993765584617552) (lf 5033271307)) (node (lf 31339772698647) (lf 1116998268757737500) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 1004393985495842824) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 972854491231846412) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237127) (lf 13087637548) (lf 1237127) (lf 1237127)) (node (lf 1581247) (lf 131952670539816) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 122610042732580) (lf 7986798631) (lf 7986798631)) (node (lf 8658067569) (lf 11945787428) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319057) (lf 14631067738) (lf 1319057) (lf 1319057)) (node (lf 14832672909) (lf 119858445107246) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091621) (lf 15838576735) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309863) (lf 118758665027626) (lf 3309863) (lf 3309863))) (node (node (lf 102815948431499) (lf 6420241635954756255760) (lf 102815948431499) (lf 102815948431499)) (node (lf 103366625961301253300994070) (lf 131955220676686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415253) (lf 122609640030288) (lf 68727329415253) (lf 68727329415253)) (node (lf 3359063) (lf 15838576720) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 909830483788398648) (lf 77978150488493595035746308)) (node (lf 59927477723149) (lf 131951059927056) (lf 59927477723149) (lf 59927477723149)) (node (lf 1549291054346977364) (lf 138553498501216) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8121147447) (lf 1062970465587028060) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940491) (lf 1008895936393117712) (lf 9731940491) (lf 9731940491)) (node (lf 33539064487979) (lf 1080987063388209180) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1062924286098661384) (lf 843877) (lf 843877)) (node (lf 139105067245805) (lf 103363488743436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 13087719478) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 7084369473998944649260) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 12819185706) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162371) (lf 990899676335603748) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 1080977173353726030) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 136351656640566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 882808887433527356) (lf 16175194319) (lf 16175194319)) (node (lf 3326259) (lf 118759201898546) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 1098999263142838328) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 837761893560287260) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510733439131) (lf 1080983764853276756) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077785) (lf 1098953083654012936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222795) (lf 13086916636) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150619963546) (lf 7084333443002902364200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 909832137485139980) (lf 1990891) (lf 1990891)) (node (lf 9445872510601273245884) (lf 882782498147827724) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221199) (lf 102265520816186) (lf 221199) (lf 221199)) (node (lf 1035945575865442498) (lf 11543412780) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 12819333180) (lf 7181262891) (lf 7181262891)) (node (lf 3195149) (lf 8707628905994274553894) (lf 3195149) (lf 3195149))) (node (node (lf 22542605918217) (lf 1135024764781297750) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222141603906) (lf 8265105217603160948794) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132188991568) (lf 1004421477313478724) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3178821) (lf 118759872987196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 972885277557784644) (lf 1188959098322862084)) (node (lf 16308953267) (lf 1116988373152940060) (lf 16308953267) (lf 16308953267)) (node (lf 53332555767837) (lf 107764958093380) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284712) (lf 134149546344456) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88520417976457) (lf 13087604776) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685107373) (lf 864783493069537320) (lf 12685107373) (lf 12685107373)) (node (lf 6778560549) (lf 12818251812) (lf 6778560549) (lf 6778560549)) (node (lf 2056439) (lf 11408850980) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 105564055699520) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 9298167914032467279916) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930605) (lf 14093639762) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408159) (lf 8117414160427787976742) (lf 3408159) (lf 3408159))) (node (node (lf 15570641032) (lf 783705503086903312) (lf 15570641032) (lf 15570641032)) (node (lf 64327672078421) (lf 8043744292016778559552) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896691) (lf 1062972120894373958) (lf 16577896691) (lf 16577896691)) (node (lf 3359055) (lf 118760544075846) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10403029131) (lf 117658683621443) (lf 9003002015344788996178) (lf 10403029131)) (node (lf 65424633258007) (lf 14630469660) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827035) (lf 14966390792) (lf 1827035) (lf 1827035)) (node (lf 16846315707) (lf 6272640659568023879692) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 981879287706239020) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 8855364989270316662824) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 127550328922148) (lf 15638257863) (lf 15638257863)) (node (lf 8658034785) (lf 13288128548) (lf 8658034785) (lf 8658034785))) (node (node (lf 15100813457) (lf 16107462768) (lf 15100813457) (lf 15100813457)) (node (lf 120959836651660) (lf 9150512897748741242926) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175177901) (lf 1004406082942500914) (lf 16175177901) (lf 16175177901)) (node (lf 3244331) (lf 801734195918815274) (lf 3244331) (lf 3244331))) (node (node (lf 129205167022219) (lf 774698306382430224) (lf 129205167022219) (lf 129205167022219)) (node (lf 119311441748119) (lf 14630469716) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936103172250681428) (lf 134153237332048) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3277145) (lf 129756465823826) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1062952873400696888) (lf 1335435)) (node (lf 130304812884139) (lf 9298086833846011674640) (lf 130304812884139) (lf 130304812884139)) (node (lf 16711950553) (lf 981897974504915022) (lf 16711950553) (lf 16711950553)) (node (lf 16712130803) (lf 6272523563778688778248) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 94568939094044) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665770) (lf 6715389554328785485864) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 1004393985764278284) (lf 942183) (lf 942183)) (node (lf 141304224719085) (lf 9395896332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237069837) (lf 107214598209590) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221260487139394) (lf 7084387488397454164012) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835899561) (lf 93464864161834) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227907) (lf 1098987168514752548) (lf 3227907) (lf 3227907))) (node (node (lf 127005338443943) (lf 117658683621460) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192721) (lf 9150593966940080570422) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 1004418178241675324) (lf 16040911055) (lf 16040911055)) (node (lf 3391803) (lf 13556596792) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 7748515319844572790844) (lf 10134560903)) (node (lf 96218744414351) (lf 1080956277062172700) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191345281055680184474) (lf 1117015860944044116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955258445950943320) (lf 765686707202113544) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13892968591) (lf 123156241842204) (lf 13892968591) (lf 13892968591)) (node (lf 35738222026781) (lf 6863008542915004121128) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 945832893937762316) (lf 1990819) (lf 1990819)) (node (lf 1007735) (lf 945832893065330700) (lf 1007735) (lf 1007735))) (node (node (lf 516111) (lf 1008908582051905594) (lf 516111) (lf 516111)) (node (lf 8486466157489704943750) (lf 131952938975276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 13154115652) (lf 15906726059) (lf 15906726059)) (node (lf 3375377) (lf 107763280150566) (lf 3375377) (lf 3375377))) (node (node (lf 57727112241161) (lf 1080983768276009050) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970954113218) (lf 113262583201856) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153054011731837160) (lf 1062957271447494724) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3293509) (lf 134153036005436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972292932182020) (lf 3441021) (lf 9002956971651933814852) (lf 1188972292932182020)) (node (lf 1548467) (lf 12482723868) (lf 1548467) (lf 1548467)) (node (lf 12839492372788973043740) (lf 127556167467103) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410180968664) (lf 9395535884) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 87970662170764) (lf 1116985077504344104) (lf 87970662170764) (lf 87970662170764)) (node (lf 16980123837) (lf 8855301938875533361192) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 108858027065380) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 891806189405683748) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 1080969474624847936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 8855274920576303972398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314407980) (lf 14967046232) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195173) (lf 8707854085975643488294) (lf 3195173) (lf 3195173))) (node (node (lf 58827026571307) (lf 6715371526736136437776) (lf 58827026571307) (lf 58827026571307)) (node (lf 12544308438262711230532) (lf 9150593972437638709312) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16577880275) (lf 1004418179181199434) (lf 16577880275) (lf 16577880275)) (node (lf 3211601) (lf 120959835799626) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13624270987) (lf 774708755769425936) (lf 9003074085033454960744) (lf 13624270987)) (node (lf 135801968418983) (lf 16912449564) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555800657) (lf 882810539452432392) (lf 53332555800657) (lf 53332555800657)) (node (lf 2072701) (lf 6567806579146423091212) (lf 2072701) (lf 2072701))) (node (node (lf 14563860617) (lf 1116987276527599660) (lf 14563860617) (lf 14563860617)) (node (lf 11806492703664705601568) (lf 9150593959243499175976) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 765703202493775910) (lf 16577781959) (lf 16577781959)) (node (lf 8657838145) (lf 14496235556) (lf 8657838145) (lf 8657838145))) (node (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (node (lf 129757137633420) (lf 9150666020136072118318) (lf 129757137633420) (lf 129757137633420)) (node (lf 16980484269) (lf 1062972119552196658) (lf 16980484269) (lf 16980484269)) (node (lf 3391789) (lf 8117414162626811232298) (lf 3391789) (lf 3391789))) (node (node (lf 8633913990596238000266) (lf 783705505637187600) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804116066455) (lf 16912449620) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 990907373118521426) (lf 139104933028083) (lf 139104933028083)) (node (lf 3490139) (lf 129756868477016) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 2483101701) (lf 3342697) (lf 1098986069003108408) (lf 2483101701)) (node (lf 129754989961386) (lf 1116971880478834704) (lf 129754989961386) (lf 129754989961386)) (node (lf 67626206978123) (lf 9150566958536455831630) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880279) (lf 8707493781512778776584) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 102265520603164) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393267) (lf 7600833269868454576168) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 9396019212) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 129751768203276) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164998020239958042) (lf 1008906383028650038) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15302435010) (lf 9150422824656682041388) (lf 15302435010) (lf 15302435010)) (node (lf 1080992019110461608) (lf 105014769614890) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326211) (lf 1098997064119549988) (lf 3326211) (lf 3326211))) (node (node (lf 127005875298439) (lf 123158389325908) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728595) (lf 9150449853951027707962) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 909834889686761540) (lf 1974385) (lf 1974385)) (node (lf 3350935) (lf 15570108472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 7969939299124273365052) (lf 13355835527)) (node (lf 1071961176664260774) (lf 94563637493788) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 9298140915524447191126) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 103363220307976) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44531361882121) (lf 136350381572124) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723570860061) (lf 8264961092519480180776) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 1044912086343999500) (lf 7852597349) (lf 7852597349)) (node (lf 974943) (lf 9002956940865608237068) (lf 974943) (lf 974943))) (node (node (lf 1319055) (lf 1116994973108994106) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 1008900880974118956) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 14966898758) (lf 16846250155) (lf 16846250155)) (node (lf 3490065) (lf 118758396592166) (lf 3490065) (lf 3490065))) (node (node (lf 57728185999369) (lf 1080987068958376032) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970954113218) (lf 123158187999296) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663525096) (lf 1004413780866187334) (lf 140753663525096) (lf 140753663525096)) (node (lf 3227975) (lf 115461874925636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11342585993) (lf 3383707) (lf 9003074065242245660740) (lf 11342585993)) (node (lf 16376103090) (lf 12885426204) (lf 16376103090) (lf 16376103090)) (node (lf 16980386013) (lf 1004379691844468744) (lf 16980386013) (lf 16980386013)) (node (lf 8389615675) (lf 882782497342259212) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 837764099630121004) (lf 5570453523) (lf 5570453523)) (node (lf 532543) (lf 11274977320) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 12818448420) (lf 1892455) (lf 1892455)) (node (lf 1958079) (lf 972870983906312228) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 13826023502) (lf 6509830173) (lf 6509830173)) (node (lf 15906611403) (lf 9298023799943902789678) (lf 15906611403) (lf 15906611403)) (node (lf 16175177963) (lf 15570821224) (lf 16175177963) (lf 16175177963)) (node (lf 3326245) (lf 107763548586026) (lf 3326245) (lf 3326245))) (node (node (lf 90068884532266470469812234) (lf 8264898028930557345808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106488855) (lf 13825114190) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 1044946171204460618) (lf 16309182643) (lf 16309182643)) (node (lf 3227987) (lf 14093533264) (lf 3227987) (lf 3227987)))) (node (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220062870) (lf 119852807913500) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106390194929471084095471648) (lf 909832137216704520) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727329235005) (lf 7305676342096147333132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14563942537) (lf 878304193596047406) (lf 14563942537) (lf 14563942537)) (node (lf 1153027620231151776) (lf 9298275998224501112872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1908841) (lf 1004410480183771174) (lf 1908841) (lf 1908841)) (node (lf 17249050817) (lf 16375513124) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400995) (lf 113262784577614) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 864791189650931766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 14965932088) (lf 7584211047) (lf 7584211047)) (node (lf 3440943) (lf 8707755008982864412714) (lf 3440943) (lf 3440943))) (node (node (lf 24741897609229) (lf 105562780467216) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061472918) (lf 136353804124246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980582645) (lf 1098993765584617535) (lf 16980582645) (lf 16980582645)) (node (lf 3277149) (lf 134155183489116) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 8117414167024857743410) (lf 286725)) (node (lf 33538124849165) (lf 117657408552976) (lf 33538124849165) (lf 33538124849165)) (node (lf 66526963769431) (lf 138553095848026) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147507) (lf 1062972122102333528) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887652990688889487364) (lf 107212048072720) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524816023593) (lf 1008923970718318620) (lf 66524816023593) (lf 66524816023593)) (node (lf 9445746397716005191840) (lf 990866691188293640) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 114852675792889672121417788) (lf 9002776796880513089548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 8264925065921484406828) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 1004423674323501094) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17248952513) (lf 972880879511109668) (lf 17248952513) (lf 17248952513))) (node (node (lf 10773348921001831055364) (lf 1008919577168183374) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 999912930287337614) (lf 119858981978166) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 127556167467064) (lf 7449731119) (lf 7449731119)) (node (lf 3195187) (lf 107764085456946) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3342701) (lf 1098993765584617528) (lf 1105927)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 104576584825607806998102042) (lf 981902372551442516) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9150697582724241866934) (lf 909801896485879816) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956871) (lf 113260637044764) (lf 9731956871) (lf 9731956871)) (node (lf 7010609527555859234970) (lf 8855211866882985787432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 891817738975625228) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345000124) (lf 1062926485121597452) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270351) (lf 13087752250) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 9150449846254446313516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 12819251250) (lf 8255283307) (lf 8255283307)) (node (lf 3293449) (lf 6567806593440074252326) (lf 3293449) (lf 3293449))) (node (node (lf 8486322024707295297670) (lf 1008923975214694486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026216531) (lf 138550948364346) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577312605488510992464) (lf 945863680263340100) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3506497) (lf 111063291478076) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3449251) (lf 8117459212916736180292) (lf 1122313)) (node (lf 32439284424723) (lf 864786790262095900) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398294557) (lf 8855446081551400173658) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905641238745) (lf 120955406614536) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10035389081661512728584) (lf 837761900606865448) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12953559227) (lf 8264979106917989695528) (lf 12953559227) (lf 12953559227)) (node (lf 7315693605) (lf 778276) (lf 7315693605) (lf 7315693605)) (node (lf 2105583) (lf 11140382756) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 12885450816) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 8265123224305089069100) (lf 14698537163) (lf 14698537163)) (node (lf 62129722712109) (lf 1564752) (lf 62129722712109) (lf 62129722712109)) (node (lf 3490077) (lf 7231970444888118886438) (lf 3490077) (lf 3490077))) (node (node (lf 127554691580040) (lf 1135039058432458864) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045651) (lf 1008911876090396736) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332435) (lf 1004423676470984774) (lf 8255332435) (lf 8255332435)) (node (lf 3244363) (lf 134153572876356) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2885902347) (lf 92369916026920) (lf 1044956066809086032) (lf 2885902347)) (node (lf 65424767508519) (lf 13825064988) (lf 65424767508519) (lf 65424767508519)) (node (lf 778327) (lf 860280996443275272) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 990868890009763852) (lf 16980599003) (lf 16980599003))) (node (node (lf 1499287) (lf 927836092177694764) (lf 1499287) (lf 1499287)) (node (lf 1564859) (lf 136350717116456) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 120952655151140) (lf 6912794663) (lf 6912794663)) (node (lf 8658067553) (lf 458788) (lf 8658067553) (lf 8658067553))) (node (node (lf 1581217) (lf 14631329882) (lf 1581217) (lf 1581217)) (node (lf 15906414733) (lf 123156980039726) (lf 15906414733) (lf 15906414733)) (node (lf 16175177957) (lf 15839518828) (lf 16175177957) (lf 16175177957)) (node (lf 3326247) (lf 127554758180906) (lf 3326247) (lf 3326247))) (node (node (lf 129205167038635) (lf 6862963493724590800912) (lf 129205167038635) (lf 129205167038635)) (node (lf 103367511432038939215151126) (lf 136353267253326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 122610042732624) (lf 68727597867109) (lf 68727597867109)) (node (lf 3408215) (lf 16375513168) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 972880879511109688) (lf 1138823)) (node (lf 11068532865973856059404) (lf 136349106503696) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 136904298930391) (lf 136355548954736) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986896983) (lf 1062977062656868447) (lf 7986896983) (lf 7986896983))) (node (node (lf 11610988683) (lf 1080953530431176720) (lf 11610988683) (lf 11610988683)) (node (lf 32439015923739) (lf 1135030259721961500) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 1062972116733624328) (lf 876645) (lf 876645)) (node (lf 139105067245789) (lf 107761535320076) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 927841589735833654) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 100067101294636) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 11409285162) (lf 136904835915945) (lf 136904835915945)) (node (lf 3187075) (lf 1062957271447273508) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 1135020366734786638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 138550679928886) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 1004410481660166204) (lf 16175194287) (lf 16175194287)) (node (lf 3424567) (lf 12616958008) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 1062977062656868408) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 864783491727163420) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 138003542139083) (lf 1117012562409111636) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077753) (lf 91268592222216) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 117658683621404) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 95668786282536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 909804096918732812) (lf 1925315) (lf 1925315)) (node (lf 1056891) (lf 8117450174931155845132) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 963872585778118714) (lf 778267) (lf 778267)) (node (lf 963883583311200390) (lf 117659287601196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 12617244732) (lf 16040960235) (lf 16040960235)) (node (lf 3244301) (lf 97867675353126) (lf 3244301) (lf 3244301))) (node (node (lf 57727112241189) (lf 1135024766928781398) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438002440724053245970) (lf 9150548933142830039098) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 990899676537126980) (lf 132507192107241) (lf 132507192107241)) (node (lf 3195205) (lf 120958896275516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 1098986069003206724) (lf 9740061023700435124228)) (node (lf 16308986035) (lf 864791188308672540) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057693) (lf 122609103093823) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284696) (lf 1062924286098341896) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 720655664502898824) (lf 92369916166184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16980091067) (lf 7896071247040891846696) (lf 16980091067) (lf 16980091067)) (node (lf 15906709733) (lf 14965735460) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 93462246801444) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 963875884313002048) (lf 1826967) (lf 1826967)) (node (lf 14698504331) (lf 100067235512366) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 14966997074) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473695) (lf 8707709970787567370278) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 9663905808) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 8265105220901695832128) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 1099000917913403462) (lf 16846332147) (lf 16846332147)) (node (lf 3490127) (lf 120959567364166) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11476770955) (lf 119857706909763) (lf 9003002018643323879512) (lf 11476770955)) (node (lf 65424633159703) (lf 15033171996) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827031) (lf 1004400582565707784) (lf 1827031) (lf 1827031)) (node (lf 16846250203) (lf 91268860657676) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 1008900885470511148) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779568160) (lf 1116985074618368040) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 129749620613156) (lf 15638257831) (lf 15638257831)) (node (lf 8658034753) (lf 13556596772) (lf 8658034753) (lf 8658034753))) (node (node (lf 15101075617) (lf 16107724912) (lf 15101075617) (lf 15101075617)) (node (lf 129755929673868) (lf 1008901980485746734) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 1004410480989077554) (lf 16980484325) (lf 16980484325)) (node (lf 3309867) (lf 1062942977796014122) (lf 3309867) (lf 3309867))) (node (node (lf 6862972516324592599178) (lf 8264916043329066860560) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 135804250415303) (lf 15033172052) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724918087124272316500) (lf 134155384815696) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3359067) (lf 134154512400466) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 1098981670956531768) (lf 1597579)) (node (lf 130303739125901) (lf 963849490866536464) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007638) (lf 1008919572671791182) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130791) (lf 76974940848136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973579) (lf 107213926793244) (lf 1140973579) (lf 1140973579)) (node (lf 94905178124558541550665754) (lf 6862963506918730334248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 860280996711710732) (lf 942187) (lf 942187)) (node (lf 141304224719069) (lf 118756651761676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 963870386754863158) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 102266124582956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803241) (lf 1004410480452206634) (lf 136905372803241) (lf 136905372803241)) (node (lf 3285391) (lf 118753162035236) (lf 3285391) (lf 3285391))) (node (node (lf 100616656707719) (lf 117660831105108) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756686) (lf 105565599039546) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040911023) (lf 1004423675799896124) (lf 16040911023) (lf 16040911023)) (node (lf 3473723) (lf 655416) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 7969876248729490063420) (lf 11208302727)) (node (lf 131403384971431) (lf 1116985074618007580) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675162) (lf 1135030259721961556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 8707628889501600137224) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7600842263877932630150) (lf 123158389325852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311931) (lf 7084369471799921393704) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 1004418175020449804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007727) (lf 1098955282677628940) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 1008913531397734458) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 136350985551916) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 14966882372) (lf 16040943819) (lf 16040943819)) (node (lf 3408145) (lf 108862791794726) (lf 3408145) (lf 3408145))) (node (node (lf 31338833158153) (lf 1135026963804553306) (lf 31338833158153) (lf 31338833158153)) (node (lf 119861130453186) (lf 12885590080) (lf 119861130453186) (lf 119861130453186)) (node (lf 132507124990184) (lf 1062972120760156228) (lf 132507124990184) (lf 132507124990184)) (node (lf 3342661) (lf 108864805060676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9731907719) (lf 3506557) (lf 8117540277710028996676) (lf 9731907719)) (node (lf 16443220147) (lf 102260219002908) (lf 16443220147) (lf 16443220147)) (node (lf 15101305051) (lf 129755190755423) (lf 15101305051) (lf 15101305051)) (node (lf 2056315) (lf 801717702841630732) (lf 2056315) (lf 2056315))) (node (node (lf 87970662170760) (lf 1134999476013858856) (lf 87970662170760) (lf 87970662170760)) (node (lf 139101174472877) (lf 9150449844055423057960) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676933) (lf 122608834625572) (lf 15906676933) (lf 15906676933)) (node (lf 2023647) (lf 909820588183601188) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 1116998271643877440) (lf 1318945) (lf 1318945)) (node (lf 14832722117) (lf 105564793733166) (lf 14832722117) (lf 14832722117)) (node (lf 13429788191944845590572) (lf 14765514844) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227941) (lf 97867943788586) (lf 3227941) (lf 3227941))) (node (node (lf 32438747488267) (lf 7084306408210998558736) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 972888576562495562) (lf 16577880243) (lf 16577880243)) (node (lf 3244369) (lf 127556905664586) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11476885643) (lf 819744752043212816) (lf 11476885643) (lf 11476885643)) (node (lf 855784546461073558) (lf 113255335444508) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106390194929471084095537232) (lf 1004410478170505224) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 68727732019293) (lf 765688906225369100) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319049) (lf 1116999921515298860) (lf 1319049) (lf 1319049)) (node (lf 11806492703664705568800) (lf 9298167911833444024360) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 12819152934) (lf 16577781927) (lf 16577781927)) (node (lf 17249050873) (lf 14764703780) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 16912449603) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 9298276001523035996206) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 122608700391480) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3457325) (lf 8707709972986590625834) (lf 3457325) (lf 3457325))) (node (node (lf 8633913991695749628042) (lf 9150368766067990708240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571270) (lf 119861129461846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114419) (lf 1004423677276291154) (lf 16712114419) (lf 16712114419)) (node (lf 3539291) (lf 134154915053656) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 4630585349) (lf 3178861) (lf 972888576092618808) (lf 4630585349)) (node (lf 129753983303820) (lf 8265105194513416765456) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133398212635) (lf 9298140911126400680014) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577880247) (lf 765686706262540296) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239499) (lf 107214866432028) (lf 3154239499) (lf 3154239499)) (node (lf 103916399583387) (lf 774711500521963560) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 14966423564) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 134149814779916) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 9297996777246626889772) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 93464864358442) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 1062977062656868388) (lf 3350935) (lf 3350935))) (node (node (lf 6715398561535624495238) (lf 131952334995540) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033618231379) (lf 113262180548666) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 909834883244310596) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375425) (lf 15838576696) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3342709) (lf 9002956967253887303740) (lf 11208417415)) (node (lf 1071961176664260750) (lf 981879282806915100) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555817045) (lf 8855446079352376918102) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554777) (lf 107761266884616) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 44532435656717) (lf 138549404860444) (lf 44532435656717) (lf 44532435656717)) (node (lf 35738221912093) (lf 8855256902879259574312) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 1062926485121916940) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 9002983962463372509196) (lf 909407) (lf 909407))) (node (node (lf 1564833) (lf 1135009371618508858) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 1080958476085788716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 13557555274) (lf 15772246187) (lf 15772246187)) (node (lf 3522833) (lf 120957419880486) (lf 3522833) (lf 3522833))) (node (node (lf 10920940896786378440712) (lf 1117015865977405536) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51133264076883) (lf 131954281152576) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255348851) (lf 122608834707526) (lf 8255348851) (lf 8255348851)) (node (lf 3293511) (lf 118760409858116) (lf 3293511) (lf 3293511)))) (node (node (node (lf 92368641532038) (lf 3408255) (lf 8117513257211776352326) (lf 92368641532038)) (node (lf 1499191) (lf 105558753935388) (lf 1499191) (lf 1499191)) (node (lf 138553499295962) (lf 105012487553032) (lf 138553499295962) (lf 138553499295962)) (node (lf 8255332443) (lf 891789696731217932) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 878304193461829676) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 117659019165736) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 115455096930340) (lf 7047274567) (lf 7047274567)) (node (lf 9445859000902036996286) (lf 1044928579017981988) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 1335380) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 113261375242286) (lf 14832722061) (lf 14832722061)) (node (lf 16980484331) (lf 15570108511) (lf 16980484331) (lf 16980484331)) (node (lf 3162407) (lf 108863060230186) (lf 3162407) (lf 3162407))) (node (node (lf 102816082665643) (lf 8855193839290336739344) (lf 102816082665643) (lf 102816082665643)) (node (lf 65426781003847) (lf 117661569302606) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 1062960569982378058) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277139) (lf 14496235600) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1155085) (lf 10939924496) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 123151745450012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471083827036192) (lf 909801897895477256) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 68726792364093) (lf 765688907835981836) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 118757994446984) (lf 11678277678) (lf 118757994446984) (lf 118757994446984)) (node (lf 140750441922720) (lf 6862972516317008347180) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528037642343) (lf 1004411579695415334) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249018097) (lf 127550328602660) (lf 17249018097) (lf 17249018097))) (node (node (lf 1466531) (lf 963883580894396494) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 8265006136212335362102) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 115461539381304) (lf 7584211023) (lf 7584211023)) (node (lf 3457327) (lf 8707908131370195288106) (lf 3457327) (lf 3457327))) (node (node (lf 59926403964965) (lf 864770298930003984) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798001593970114710) (lf 138552827412566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 1099000918718709842) (lf 16712114405) (lf 16712114405)) (node (lf 3318163) (lf 129757942218856) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p33819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121e2358486a37f1634847443b88da10ea21bc46d086d10d62368434887311b421c448588d61212241c46b090512262358488a3530c348d443b586220ed28aec17d22b9432e23790caa1b30ba486c51bd8b1e16ea8ddc0d70076068a11fc19f034a13cc11f474d8e9a04da3b4c8470ed11e3e423878ea37300ec0aa51b78b1e16d28dac16501ad46ce2f7831923631ed441e51af82ce0bf28d6c03b234e068a8d5c4f709de19322b2c55b0aca12da8d4c04309f20cd28d3c0b1015a006218cc3030631469625480130345468e174861b01ce09ea8d0c4630dea11ea8cfc2b523350ee618883b8a33b0afc8cdc44d22f5466617580a9217d465e0ad82b5232b041408e5193821e02940aa5191899e147a8c7c15d101a04743a4c7ab0e9145ee0b1917aa31b042c330839f0845462e33482a8a313444c08d447f88c611fa8c3c46f08d6105a8c2c4ef0a3d460e2c58589096d460617480e704ed45fe4028845908e2112568c46302ba113423d4acf959a2b3c1cf8ad0963b1b1436686a2877317741dc4a43963a299452d82b3148545f637c856b0d4945ee23186f508f6443417a516f861e14fc25b4b1da2de2c9c15a8b1c85570b9c15551798a56018c24c81db102a1dc63ce8770a2ef45cc8bac03703490ed6236846f076945ce27b84f30dbd45c60ef82a8849305e4124516f85720afc5ce516d841a39528b5c6690555440e37c9102a2d30c441dc516789be00b4284805122cb206c393c7ff0e4d458e0b280fea09f039c13e504b861a13b41985049a092412c1bc904ea16b05ec27781a085f70b940b382d505f51de685a8778a2c3026c11945c589ca17141358499031e1c7c40a42ad85ce0ab28afc2e70cd20ab28aec53f00f607d2120c2eb0481456e7398e8d04063a728acc4bf0a11455e11e91558b2e164c25b515382ee018c0ee42ff8e120bfa8a8ce3b017a3a2a8a7c6e50d09453607483faa14b0c1c29690a5212305dc03481dc8637131418d47b58ffe1ed23b6c139028603fa3b1c4f921211cee204847a81c30e540b086f108c61604171809b05162004403885d10621d2c3bc885b0e7620bc8a48233018a031c2d485ab039e13840158063003614ac25d81dd0ede1db43ff88410e3220443b1800d0932063c0708611026e1b0408086570559452e384816f05f945262c082e3013608c28a3c85110a620b28a2c0a901a9450e37e82fca28316042a685a8a27f1ba4179513d88c61bc41ca847ca27705ac17e51398606131418b50f189860074878513780c643a2857c4c3215d44d68588752a0bb447c37b86de89171c24245478580d2076a06cc84b0f09034e06c813d01a5122e235816f09153c4678884cb098e4172788cf0f09863c42899c01f062e0134898c7230f5d442616e9108a25f007c18b512d8f3e44ae42e8778a253200c3a1c8530e85449e0b3912581d203fa891c6f108c615fc1be85ab224342d43e6511f8cca198c25b511d82d6446e05480d6a2333bc479d81ad1c81068e0bd81a2a12305ec848511785ca1c0c17f511585ca0bfa889c12d018944462c085aa871311c405a8388a21f118c0b1910908fa44363d3880990162022885c2e1050244260b182f6a20f19840858296a20b0b9c33891038b121b7a880c16f05fd43fe054816b019d438e24c90e30aad43f62608186a1f7139c0188326a1f306b487bc185009e43d63aa8723909a1c8a879c58f0b7143c60b982090311195633486de8ca319543628650a1df1be435150ed90461d5a875c1bb030943a600d80bd010d439e38787aca1cb1264871c81f1096203a86dc1730042436a870c5290aa5437e14f8154a1bb0c5c2ab90d78f62208e42088228ed7435c3b550db8416062286cc62501de09ea3e1c7c321af212c3d650d58f86212c3a950d380d6434607b90cf81e20552866c5b10b5e1b7a865c62501de0fea864c15d026e11ec3a5885d1001431e04487c310961caa862c63d0c861b7a861c58d0b71430609e813b04821b5413e50bf8b1e090285ec667086d16f603780928ab311ac24545558c82192436f448f8ab2123c2aa45b78b6e1b1c2de50bb8a52155a85cc671055142ce2498506800f001c00290b8817702ec85943898b320e22854c2eb047d1ab6238859907191aae35586c30d5900260048003215142e62e182488ecf11c41c4471f8e3e1d9a3dfc7ff0f7d42de36085ab10b642d642e882a8f73212c3e1470f8e1e1ee2859c01d1de13b5e29585291dad42c6425876a8f771eec3e250a78a56429a857c67b0aad3de607481548fbf14ac2948f788e2f1c5c3ef50ad8012000426f8324902f1424389c713102d1e2638b87888f771c4c3dd50ab8c5a3a7a854c5290681429e40f8556a14b0d04851c71b0edd42863e1884b103d1f2637285aa8ec321343b0423b85d608ea38dc71b0f911d7e425875e863b0c2c18e509f900e4276418873aa13703b400c509981d6006284bc0e500310bf617282fca12b026c06350938b72133c2dd509180860692847c46d068e0e2209ac135025a197414c8687211b1e4c42e884e85eb0b7417a405980b20062845c08301814226739820b1ed1421e72a8efb040a3b32842c20b1d3d420e50e8a1b080e285a840c17b002612a40d3418582e6061283fcfb30b423ec283ec03b007e055283dc20d040639ca83cc20304123b3283bc16305e5) (ReplayFast.packedGroup 6 0x20ec3d0526b83a20a62934c41122491cb604485090e261cb28f4d1e90b51499e2a18372a38b1bc48e2913ca4cb0cdc1bd52578106495a91dc6f32475498e37d845d23d9498611d82410b2607d292fc4cd24bb009418a925b830e49663ae87b6a4af026c0e880c5229249568958734a4a7426413e525181460df2927c44f24114936339843aa41305741ca8083227a4824403812d213a0312045c08b0031492e2b685b6a4930414227918ea48f0174067c165019d49161ca91fea487039c13d51fb8afe47ea920c09b241b0bd490680c4a47f160491d523d83be42a291dd21323de16a291cc7430e9948de34392358e92216273fc20b1cfd48ce0858661053148c60d680c0a45f047c8e880c4a45b00dc0d1522ba38a11f2889d113023d48a627781a2a44f483417a522588ba1222911c57f06f548860838449243f196c212521d868e10e290dc4c70416436c8768556a41305749045219868e0e228f3c65d214a16040e8882b22561e4c8f38230826b19743438135109e44ac1185217906616aa90ac3470d63044433984388b5b1b541fe45a78b5a1ac42d3521382b6484637982f4a41f02ac06a520d8e7a1e9a108c2f504221ddc3d2520b8dea0bd2904d13d240f44a408f520590121e02901c107023d480605491daa3ff1bd417a91fda21a11f28fdc09d06f547e605591bea3ef134428f51f5905e16aa8f9c105023d47c635782f4a3df1ea441a51ed82da12228f5cf99079e3e428f4d1dd08fd479e0968298a3cb00d402f51e3820e196c8f0c39f0845477e23e91dd901220ca8edc58f215147662cc90a8a3af161c11951d59c8a38fc1e78e4ca3a7031c8b0d1610b55474684e8744a39f1c5c3d951cd8cb6108a8e5d1470d0d47260a580fea38f11ec8e2c687236720ec40151ada27a464e84f80c68ee306d477c42ff85ca0bfa3a8c7710ea146364088800806b00cc01a8154a2f3133c28d517782ce44528b8c137102545b606285a922c31cfc41a51578b1a0e2a8a0c4c9236544fe2c685b2a26f027406351339dd6132477e512f8dce113c23d51238ada43ca887c82f0b51442e2c7823c8f371e6c40650dd8d0a130c34340e185ce0382864c17722f1413e23190c886070c0c86e423f82f608fa2e2c2e9209d05d60ba85c4a2070bac8ab510182f645da87ec303226543e600e90f8a1a701b486950c182f646b239dc6ed0e7542963729140a12b0b74887508b871e448a83bc1592115218e236919290c311948c6485f8cca440a42ec0692149216e104916c90a70b8c8b0485185d645c2426c2dd227d0c6e181831a90970c0c89747858a5a1e12423c205226d210609f90c090631c14880480b82e643f23ffc6f5221506060b9818085ef0b7417b423185c608c20eec17703b9076e0bb81da868b0c1c1a247f582be425223ec46308f90c861828320864f0c14193427185c209c20c7c175031d08ce1718232845b0b8c1164341860e0d02139c2e104e50a5616f8294845f0b8c117418782e6061a0c1c173030506260b981888f570b7483b42f385ba0bca178c2dd05e10bbe16e82ee862f0c0c18b431586060c521d7c309075d0c8e1828322864b0c1419243ad86120eb2212c46508490dee234837a8f531eac3d4479b8f561e6a3c1c7ab0f051cfe3d5873e826f202c09b474790161d1a3e7c80b0f9d1e7640587f48e7b202c39e400d8f3a00323aec79d0eb91cce3ce87328e531e74394478d8f3a1e3238cc7ff0e311cc63ff8730905f20c4417477f90621dfa3bbc8310eed1f8e42387e28fd3211c3f4483b90a621423f8c8530fe11f8642987e08f2b214c3ca477590a61dd2408c85d10211c7642e871c8fdf21743f747e590ba1f923e6c85d0f991e4e42e8792905320a441d47fd90521ff23f6c8290fd91e4641487908ff721043fd47d790821f5a3e3c8410f8d1cbe420872e8fd721343f547d5909a1f52407c84b101d1c36425870c8fb7212c3ed46c190c61b0240ac85f0d81204e43086c09023216c360449990221262407c80f09311d4640a84988e9f204c24c41378ea204da3a5c74f026d1c763a58136801b1c7400647198e32003238ac71500191c46388800c8e1b1c34006429385be0a4a14bc2df052d0a6616f8298884f1194213442388ca108a1f1c46707c50f9e23383e687cb119c1f2437d88d20df219fc307067d0d0e1838342867b0c1c19e43b186120ec223dc46308f511de231847688f3118c23c51a182c646828c5c2e7231542f623690bc85ff05bc17f517582f645d28a6c46f229945be0be916ea2d70b9c8b5513d82c244f2884c6f5221142462969090877b17741de50db898e436a883c2df220d43ee18290faa17f0bac85f51c389a60c7285cc2e7217108f6175823c84870bac121438d88e20e320f7c17d03dd07ce0be81f283e305f40f8443388da10ca1aac30f06a90e1e2388386870b11c41c2438b88e20e2a13cc2e904f109f6174827c84ff0ba413f42af85ce0aba154c2e705510a9e17382a6834b05ec0d241a182f606820d3c17b034d07d60be81f4a3830c441de43b786220eda0cfc17b033d0cce186833287ff11bc1ff43fd88de0ff21fdc46f07f509de174827684f70ba413d425382fe094a0fbc17d03ed0cd6186833486630c34198432d861a0cb2197c30d065d0eee18883ba87ef11bc1fb43f988de0fe217cc2e505f1)) (q (ReplayFast.packedGroup 6 0x4f4e03781f6a7a3018c04353cfa7760ba417584dd09be069c01b8c78a79b1b4c17386dd05d20bac0fc93cd094a15040d3800f03dd4f3617382eb03f207fc0f88d0ca7971d6c3da884aa7931edc3ae880aa78f14fc03d81f6a78b007440553c38a5a0d029e0c0bd1a8d4a46260929110154efe2658186a1eb43d40c253bd88d2028c09b53bb85d20bac9dcc4f90086069a9dbc4a5001e069a9dac4c7031243b485d53b38ea61d6c3ab87b90e62208c1a080870726154a9d3c4cd004a4e9a9d8d2b102394ab695681888643137c19053af8b42154a9d6c3e9275700e419953a980d214b41a153a783124e963ad87b5062d17ae3ac88290bd54e8e2e88602a7430b9c174939f8bba094a2a8c8230aa14e5e0c09397010d4e763c186c0a72b0b9c1759394a7370b9c1759276a733018c04453978e5e1d5a9cac06f03dd4e4e26f802d064d4e4626f9158a71f0fa48b4538d87d213b419943af8b9603741d7538b90521d629c4c5c30bdd4e1e2e883baa70b0ba41759383806e067a9c0c5810b514dfe16f865d10214df6379920d82be4832501d37d14062f8c1c98a0a94070e541c78a02a6fb28345f2839118114dee012831524b206129bcc17d02f608f29bbc70722ed4dd637f85170b69175e2ed85d6a6e7197434352d78032469c96b537182b2047a9b7c70523d90656854824103c6065425b536d82da1c142ac536b827a1d9a9b4c14308754a660519298a6cf1b1436a85b4a6cb059c17c5363803a06dc265936180a24d7e87a8186a6bb04443398436a5f31b9c97c535b8e02193a95bc0a5256d4d6602b8018a6af05a4912c6fb24494d56082865d052d4d4e22e9352a5c705bc97153538df615d416886a8a6a31b9c220847ca55f05841c892aea697184c0718270a66705ac88b527d858a074493e4a4582d602a45229332a4c3113c08f511d82d60be2522c16b01522914037926102fa0be416382d303ea12bc9a5911ca69f06dc77c5343a6864d029a6c4cd06314d2e01b8018a6934d0c7cf5237857a48da9a3c2c705f14d0e77d81b91ffd4d0671d8f9d03763b9a930c2410d8e0bf416382d324c14c8e037817d0031491e2248447186d481e60590ffa646303a867d20708f52916054924702d602a487f933305ca4cd436186c70d92090417c82c705a6291401b93412686433a9a2ce9b04163be283ace8b04163b9a817d345205e18c483a53458c5a18cc8184a4585ca05ac3648311006e05f416393450032218c07480e7148a45a29a2d34302aa03a407391c1148b129c8ba4a3f947e2d2c2218a44947f11042278a3ea68701dc0895341a2ba05f421d807703ea12bc00c533f9dea3fd41058e96a67b1534345533b81de0ffa99cc65b2455421677e908520054cde12a9242a66b05ac88a5333a1524cc63639114a65f05ac996c70722294cae16a9142a653196c222914ea64f283c607839317cd4c96361866d0ce2424c25b5323871e2f9a905c1630f3e482a990c599016a0e2a98fca0f26334c64607531d83fa331298dcee91d1a07f47ad5233856607449195319872a302a98bc29926260bd298ac29926271e543d0531180de1dda965d2cb062d1dde29a81f28ee7160415981d1041e1dcc3bb912b0f4a08c40939210a61f44b4118530d82c6482a985cc0b141e0e445f352d981063952952c66125b1148e40892a48a43148424d8522a227056439e874722254c269429307a13e0312955c6f102c24aaa982c0b1033609023a5c74b01894bd62cc92f4a60708ec0a5827ea603196c34352ffa5b6047297ec0ef07f94bee07483fca5f311ec8d98684826b074409a522b8dce48aa97bd1a704814bd605a8240a5b307448a492d905314bce0e89148a5e30e248ae91d8a5df0d3c0878438a5db0d1c97052eb8dca05642a692e9810645b2973c0e30c2645c2972c047018d4b8e3848488a5c31b0c363843925bf05143b352d3a22a1b1436392d2a5bb48d408f52db8e8e1e6296cc7950ef548de082865d246e047a887c54d072a1b9c89e91c5100e1adc88752d783c242a296ac14508711c6e1be837b09be1c6c1a152d3832209040a5827ca5a313e40218332a59f077c8ecc0b523b14b3604387330f6d4b2e28492c98e261eba94bc2e7252d4b1e01a8018a58b46cc23d52c3828a035a960c2bf25654afe27a8332a43b199c90e52bd8ad616e28ffc16323fd4aee05280d4a573035c95bc0a700314ad63f88802a5670bd408f92b18e8e1e9a957c09d01894ab692c8318a55715fc04e916ca5533f941048ef0a2471c1489152a78df215ac879513b8e0e44ea93dc105057a49ea8a1c16b22851d2e84e874aa54b20ac2d452938b02026c3e887cd0e7e1e0c4159292a547160404d8801100e44ac84e882f2527452494980c4a5431b1436686a8904f1ccc413529f8dd20adc906529d83a23d6a94dc61d0dbd4a662c3837aa52f19b415585d78bae1b7a94ac58704614a4e10285a8a52314243a7c7130ea91c6e38d874ea51f199c22c86a8a51b026c2c0916ca5170b0c37482f4a5130564924d285057a4922943c09b01894a1622786e708f94a0e37e91aea223201c417909d100244ac04d85812222214c0da80c6a503073c8a4527f8d9e0ab293ec10524f7197414c52798e0a122293bc53503e149d626c831c9ef311bc7bc52738dd249ba938c7070b7549be17a868724db) (q (ReplayFast.packedGroup 6 0x1ee43ae87131ae60d0c1d183a5101e1c3426f8d711b8d35ce26a84930a4a33a40dd81850a0e07e4103859d0aee1a7c6cb43a99ac249d46188a7d1b62008c25f83b51bee019418c87ad0fb60ea46d18d72875335b41da8df7060e0ea49874d7384b235ca1d4c3a90e1a35c46e383d9005a380c07d8c889ae3009c2378471065d35b60b98ce894fb29f466883c51a6d33461da8d4e94fb30c41da8a7d0836353a59dc5350aed29f62368a7d08d611b4615807f06e60ed408b8b3b089e30dc34f8d6d19a130c61da8dd51bb6368425f8023078a0c643d687db186236446d18d709b23376c1da8dd5078a37846c8846b17dd36466ed844108862a0c2ba869f1b22336c1038a3c986301fc93340d18836054c235814108da11c460a8c2b186211d41bc83911b86034450c4c3188d611b4615846f184e1b2436b8de7080e194c6174b3b88d611b4a178c2b1676113c2ba8c30a85f11ac236844d08a22d1c2ba8c48a85b13040108188901706e44054d7184b235c26cac41b0f5a1f6c6d18d8f84b2332a6b6c0210982081c12d8d8f1b2e36546c8841b06321eb43ed8da304b235b2a14c03109ce0c92863d0c706850346a1480d0a8574d7c9eb542988de11c4a055427871e30b2a12c64d230d30de235846d150630c42218c36a84711b4238942180f614fc1aa541f801e024a1dec46f08da0ef2a0ec46f08da11c4196832f094a003c1aa541b84f609f41269419833212da94ac0a32529505e0ae941108f94c3e2378bea8fd71fac3d7472f8146161c98747258e5e1c92a0ac6f30afe057c1c991f505ed504e3788395227a50468ee85aaa3eb47d43d2526da4da1a12a07c72927ad5036237846d076d0ed62e883b4877b0c441de4cab8d42117a64accab23523252a05c039065d5026373868aa80f110453e54058ce60444156526f8dd2196c937540382f607129ffc2cf22d54ff637f86528cab1be432a53f7a592141a9f6c6330366142271bc1fd1c6d4ece86d80650a524eca9d7d0e5275d4f9e1bb839aa7cb087c11282cd03ed4f3603293cca79f137c0168324a79b14a41a04c5989be31628a9c52b040a454a9e4c4df0a114f0636686c527771804352533b8c4a4cea70dc021003a386a9b0c1e5021a0a9a9a6c42907754ace012934ca55b1bbc94fc2f3109218e2856c24901b21d4a840d28b0e3a1e7a6f6c15b2565368e06e8da29bd3133401281889ba3133401292ac9b47172c1d84d9d899a009418b4d998a56155a424c7a91091206e40d87b506293476377863910921ea417b4d198dde0bda58fc2c3163d33de2a1821c99631274656c4ad0c05329e0af929e994712541244a438c5e290a650c02b035a4d82638c087035606b46384c97879217ba641c62f0bdd31e6105818498eb060c62fd0ed0aa531660169402810f331462f84c118b231e463a808706b60d949fe8c83030a1d5c3aa88230e26325c6348dd11bd242ec33c92751bd9325e63c93ff010f33dc9dd8c83010e34e2641cc5f198a33dc0d481bb1905021e62f808718ea316466284c1030a1d543898d4718d3137c633c5a10a0d021e6b18c9b02a231e41ac8c7518b2331462f84c119ee0ba4175908102f6051c0439385006e06a40d38185094a1d6c3988c6700fa0062633cc7906c631d462c8cf705ce0bac9f3821503ee01840448d57022e34b2043cc7518b2331462f84c105ce0bac63481bb278206143ad873127a2021c633806127d9319e63a8c59198a317c2608cf72776325c68c8c671a3a00b40dd80bd21ed31d663a8c789917013c8b2850698eb0c4c6628cf7194231d46514c7998f2322c64d8ca199ee07e49f38cc503fa3432645cc59198a317c260818918b2331462f84c10eb61ed418b8d3298f331e46994c7da7ca1d6a63ccc7918b231f2641d38518d131f66628c5f09824e946628c5f0982062263ccc5919ee34cc63c93850352331462f84c127920c5a63ccc591a6633dc0fc93e7198a317c26093bb062e1eb43dc8ca118f2319c0ff8c8b06c231f464180690a5a0de41a04ca18f6e1d7462c8cc518be06ec4054c59998a00940108c59194632846994ca399ee07e49f38cc5192e07fc9fb4ca1998a009467b8c7586ce0d6c9e693f698b3331400e8021004a317c2608cf718b2328c3e0875d030606a40dc938519420d9c63a4ca399ee317c662801d279e008401280012776329c6cc8ca306c23674a018da2994f33dc62f8cc5003a4f3c010800127760d9c1ac8ca71962500c6564c5999ee331401282e905d6316401b81a709360c746994c59998a0074010802518be33dc9dd8c7518b231e4645835b190642b463e540386f20c92856c37900121eec85654019a664ffe1b38d62a7fb33dc9dd8d38a7f7137c28348278112209c85d53f98f760d023b7c76f0e624e6262fcc5f1ab94fde67b81f927ce34cc6b18d0d06ce07f464d53f589a20c729f9c72700a1317e8e18d33198a13341748cf705d642d40e08c5f0352496e92d831698bf009400f8c5ea7e312b40fb53ef8c8e14629f6c53503ed4fae9d28184a7d306f400f87b70e5201423b5c76b062d4f9e17382e905d64ede0f893b703dd4f9639393d6a7c74e043bc885297230a045c853e189aa1a7430153df885247029edc02527b6061a9eec5d122d114163a78504a7b71d543899390a7b34f2c0c353d7805a01429eac1f70439) (ReplayFast.packedGroup 6 0x49026d8d385220133e62748cf88ff705743fd4c6f82c231ba1d1c443074531e60108c788cab0b9c32a4da380460c626d0c2e32779365e22192469b2b057c9434d8f858a493a6c4c1612489361e22391e28e77118c39d4cdb81d6336a6bec2bf242535c600e8d709af7009470d4d79857a4d526bac66926a535be0ad928a9acf05749424d4f88b648726a5c16924d11e160bb878490630b9441847ab8dea1eaa6a1c217262134f6055915685f71bf417d4d378272051406a4d319a6234dc49f82b5117d34de15b82c3113934c64918959057a2282695c4bf109534461a580af070d342e31292fc9a0f13a427586de9a0b113c8e24d0383be5012680cc0114120e445f04cff8952128428c4cfd80820cba67dc53706a933e629784cf096d33c6278833099cb00f40aa4cdb832e09f266bc1bd269d33467ef8e45017a3a5a664c087035e06ac6c34cb788e202ac0aa47fb888611ea3eec7fb0fb9310623184671881323e16b91429913164425b4c8188ae0d1c63dd2ed091204e409e84390d9e1d9a637c09b072a4c1c89e4c6982ba1bd49604c658dea425262ec54d0dca16a21bec09d072615fc1be416f82de1c242434c318ba6180a567c06f03e929f637b864a90c70594431935890871c0c8bb483782da03523f2c57f28250e8e08383a288f3100c43092b508f113760ae811c892b05841c893508747057408f43a1901a1ea48844179a4ea13f4a06817907460e8469b43af87b20eba1d0c3a107611236037821301250e8636b84fd0d92194c25f83a119ca381c6c280250372379c246913887431b6c364846b08de11c427e85b3074218cc5fe8c0b21fe0f646f243a18db61b2427e85b308de36046c48d7d07b216845fd417982f249d469b417989fa05e4695849503720e8224ac17909ba03ec24a44dd897e13f400f80d127b2324a24ac4fd01a231721d0c0d119250c163f2884282f333440bc83b1060a06a425f84fd074633c401281870eb61c9c07d93d7191d0c160bc83b1097e1b24237814108da13f41d1825b04b233c46c482fd1aea00940dc8acf0b9603740c393db050642b20bcc1791a5606e46644179876205e425f925d0742007c182448d8f5e1c4c63443a1897e0c643db872901f64f5c6314179876205e400f8025060b03ec6314179897e0c14002848d092a1c3c1d0880f02e605e46c743a1800a0e842e58327005a096407d8c6e892b1eb418b448d897e14942948cd719b6061c9e580fb19010ec623784711a7a46a467c43a588de11c4683400589be138427e84dd1a0a034464a940d14fa00141df83c1074a0d94685400589c2137ca068a7d196e13f464481b901a23254246849524ba342c1ad8d0124ea30c46328837107e1f6c3ae8187000a0ec420d8365074929f623784711a0646a46e044dd94fa096426e4a7d89fa29f2632c48d092a320a26ec14f0dae09ec27084df196e123426e84fd191206e407d8c65003a061c3ad872719d233fc0288027039a0692632c46f08e231ec8d48c6499d311bc238832c996f11bc2388d79235233ea64fc1bb27893256237847119293226237847119110e8e0688d61281a0e8c6708c9306c20d9c1b48cdb19a633a425f83c51b2a0c523c4c06f03e50e8e69883a31a2213546b0831d098250346858da919fa35dc12c8d6f0b96037413082490f0e1e243b08759031e00040c343a3a81a034469883a3196e0d9c6d443a388e211bc8d48d3101a2327c1b083671b42366c1b48db11b4a106c1d14d319a2235842608d25804a496a688cd61037234aa66bc46d08e201c41aa40d181a23322655c11701112d26224844f1855141e3a486c0874f4b248ac40d181a235846988d11074e141c237847109c2137c66b450788e21304a118d25004211ac5a481850eb61d54398871327a2141c05c859d19552d260dc8d88968b00ac87c43a79a220344a118d311a4a358403f86db0d9216d410f8d4f02e613041d3941d1a790e9e29584df1a960c24237846d0b424ebc5a283a71691344606894231a21349610581fd1a4934c606894231a6207f46884d31804235842608d430f6e0c5c6984d439ac21d74a164d3181a20d6469b4cab940637aa068c0d1199232ac6b084c11a86359c10590db0a5235ea655c0211ac213041b18d37062e1edc3ae8cab1b2e34c2655c46b08da32aa6cbc207285936461bc94289af711ac23687571046155c6b9c67508bd35c626090ea9a1311bc238802d0056335e6e691a91a11330e29a81f49913138426f8cc32352335a61ac1630dea0bdc88691a0874711b4238837917c103461d18d5b1ae2034453e940d0d921b5c236864b191230d420d83bf185d30d62358dff079a30d423a8de4991311b46f9841b180903466ad83a31ae250346b9846b08de11b40688e091bfe0efc64440d180fe35843168df3078e03426b9c629230d35c66b08de31ae635c43178d7a9ae71b2436b864c9ae3378ca068dd5078e2fca680c46f08e2138426f8d01235236f26a7d40d1a9d35b603f836c9a1711bc23884e109be341e67e91a91b35341623784711a0a46a46e14c89883630ac2038c26986311bc2388d0b2352373a53ec6c90dae50921d4c4d706390e96237847109c2137c68391a91b8d0e8e03f8d61076a49d4618830700ca29f46fb8db1097e008c1b98d6d07520f0470180fb19120c5c3d687b70f5e)))) (q (q (ReplayFast.packedGroup 6 0x38d62628f10964b2c945314e239c6a07fc71155039de2082c74a54f7a0f253daa80c60109b553fe77c8f6703fe3ffaa7ecf5d03fe3baa7afceed03fe3d7aa7dd4f514ba2c8415c8b96a0f341e47b481fb1df553e6100907b1ed153de7ad8fb303fe3ba28fac6f128212e6e37991f524252c965cd82b916492e2e6078283171553d6a7a82bf056a2c5aa7aca3b05662952a79c1051bd952ae2ca948900e203a4a5554f1859e0ab2785c7970efe4a52755ceab1eee07f478554ef8daa13c4a1a9496a9bb2ef4a6e8bbea9db02a48da54eb88862592a74c6f305ed539e7df92cb1de9539674d862f1d3d538e37985a894873ea47f38fe314863e5aa70d1dd0b4d537e7cc8ff30c5e3fdaa6ec38f1769536e167945329b605fc64454db859e093ca2951e98de247a2a6cc16316371bd423f910d261929663a3811894832c6c52c82b31481535e36386d529ab17f432654d38bfa193aa68c347070d533e37985a5299b47bc9084b1b857e0ad458d541ba88a506aa0cd44501de4bf4a179418a8a7462ca29916aa997182c1f14bb197620adc1618a5897632ec415a8a8e952319740828a90a46b077c168821c9767196c083844908452a4691a86868f37359c3cd927a94b72a4415b82c314b52a4654882b5176553260b486c7298f10442ac54c587222ed2a61c2d9044953062b69492a97f05f410d54bd8062063aa39d47324f552ee16682aca973058c23f45718ae212daa51c1cd038a016c0d351b98dba1b6ca5191b9034d525636794950ad652c48c154b785a646baa5ac0e7294552ce22f836aa8f71b3c36a82cd049651ec15542f38c1a0a0c17954b185b242b2965c4cd259552be1958044a95b18345a7548b8b5e522a87ad0f500a131d62958c74a6c30b341259360a9570ccc1c3459b895612c42cd544b861a512a5ebca6317360af45eb54a9856e2952a25c30f2896529e055838697a71bb43778bd285e71bbc17954a5814e011287bc01d21ed528e01f947ea9430c3436a81c3293e010ca3f549f99b60062a4ec53903ed526e221844d17d92f462238bd0a9331344a1e549789e20cb2a4ac2d90bf245f2a0ed4332839514609d9450a92705f410f549197722f042028bb6a91f101c5b1548d8122034a8acc15d22b1522e267943ca3cf13148f3544b8952512aa3fc6dd0d9e1b6c363947ea9131b7436d948780da01ac0aa50df8dba1b6ca3593eb21bd521601e8330a90714e40f9548180ee0552a3fd173034d51f627484f303954b0e09c92c2a7ff092c9ff947b828609eaa3cc145055d51de0be817f12a249a44915475a88a2422a27c13b289d51ce8469372a8e3037c13f546f86224d744dc546d827609eaa35c53903e14c0e0be817b02fe4c0aa34c41526d9519e47288e3096d519605591b4a8c713a428e546180220cc2a2fc17b038551761d985dea8b705841c8847e909b056c161884d109250e2a2cc4a7095a166aa2bccf107fd515613d827901d6068aa29c10d03e551460a580d6a89f052c06a544d8ad21a8a9edc45127b5512e257859aa89314bc2bb544784960aaaa22c17b02fe09e2a21c5390f1151064278684a87f119c6c3865b0fe22052a1ec4e90a3132262ca8c88a877093c15554398dc617a431c543788be0dcaa1ac3fb07ee03b4198543386220c341fb52d382fe0c442ee84b690834b4c0c88840a8632ccc1c78b2a91ef23d447b84b691e323bc47884b6a85f093413d542d849a490aa12c6610216108a8f1c17d02f6478aa0ed09b07f950261638a96a80b1b1c36a85ff0c994fee15b865d27ef17a434253eb80e607ca9f1c65b020e4f6e3429235a46a04729ecc18b03890a5632e8294a37748b48dd53d18f2649f29e5c73d0f314f16376847ea77b092c86c53bb81de09fa962d2c528114ebe07183e6a31f463c23e537b80720e1a9afc6e7089611ea9aac45709054d4e36a86c70c99491622782c324894d3e41b836923d94cf612593fe8e47050c13f47118e461c428f9c15d057247ca8fed16908651eae37a91fd0f554ce6378847ea64b4d7c025531189be4a42920c02d24824fea2d1c6f10b4611fa987c67f0cf640b2983c11107754bf6077827ca5af00940c352cb804a4faa2a8c5510ead4b260ad82c310994b063f887a0a3530e3c55250d5820e4b749804123a1aa0d0a090c121024a048a283c4630a0e37328acc44f1ace44a40914ad5866202c411d4abfa4ce010c8d4481b903645624efcad505062afa4edc9df13b64ad61c789dca55700fc0d2528b80da024a942c45b0d4549a608882aea4cf010c0d142f385e64986424863a8607007c181525d8f461e3c9a5525b88224bea927c25521b11efe3b287bf21f5491e14f81f4a48b468488687aaa483459402750738c5e41ca91fc1910b89479e00f91e6a43b00e482551e7809e44c6898884aa3c702a411d45a3900e20bc2d151c580720cc28d4c59919e144069fb8316a1ff2b641628a2ea1f314a418150eb801e07ca864c23703e142b636786c72775425625f92ca98eb131c63a4e1ba6f24b5a0cad1550329382636793249c0f08148644303898a0c0a641c4bd190511e621f84789c0712fc92e4c678976319a6fbc023062d37ce22093389bd713349bd4de78b024f8a6f0c4bf27b5376e9a28ffe9bab1b9499e4dcf87264aaa6e6c15d24c1371e379923e9b870aec8f34dc182be) (ReplayFast.packedGroup 6 0x13b428e507b8de2505a516c2b714592f5e169914a95b30c348434ac3945e2b6415e8ac297632ec45eb4bd98de21b9c5ec4a61889a10fc5304f67981a2ef41618a6e92bf3a6c0fe8f668ee71dcc83d895f298541ee048877290c7425c4314df7897e37da0f2c1e52a7d38d62a18e3497a71bac5e94ff38c3e50ba7bfc58724a13dbe29c90c898f3131c63c4e7b8c3e50b273cc62525f936c627c9266996f1b3c36384e924b23dbc352495f8aea1dce4af91b91efe534c3b984e90a3e12842518cb7011a4d6265bc165256e035255fce791cf6302c2018bfc8ee736c41858165157e1dcc4af86dd0db616dca278d3701aa32dc05280a90b364b1a6d8c7731efe3fcca69932b2372396c6d84ff38d9e1b1c36a9243266e09643524db1957e1dcc83d4abf8ee61b3c3638abf06ca548c18e4abf92be015c7bf87730b6e534c99591b90daa0234a808db1157d3dbe300952c9e8347d499c4ed39e8206ac77c4db19b62171472dcf6f119f233c142828716f536c636786db0d8e1b540bd8db109e648b4a84942d0032164ca33950f119a25c428194fe8ee7498c3b948cf971a0a045e047738ad246e4995925929ae0ea472d81650daa3b4c2e29145241e46e44af932b24b2535c7bf85430752396c76986d50b8a45142cc944b00ae059429786dd0db615e403f80cb2956434408080190ade536c46787731fe545167b792072a793b4e4af805702ca535c99591b90d9e1b6c3638db1228a546c07394889cb746e492c895f00ae059455f8e5b014a52ac037807119e23b4a903d207050e5372a8dc17b003225c44668287129149662d7951e9eff03ec4af4e5ba5763b9c7ce8e8b1f2213040108f7f1cb61edca84875d1eb207f40c45089835e3cc255fce5b02f613cc55f950900320c3c769508789e212da83dcf9f1f223a2c77384c51efe496486d4ecf84163b3a7bfc3171b3a008c72c454f8a9e435c18a4e5b9f3a3b9c7988e5b1f213c7ea6f86310c664002769cf911f263b9c7ac8f971f2a3674296806906f25192755cc691d553b0684394e3211207f474e4e7b9cf21024a8d4e7997de2fcc2038bea9cbb397410582051da5397673d81ff1cb91da63b487a29cb706bc6924c69a0f631a271bcf1f1c6e3b02634c20d1cb607fc73c420d841608323b9d4fb0ee654f47bf88e3128a228c23a8c6899e300e467855499de237447dd4ff39dea3fcc0d78f3c978b2f1c52f84431789551e2218bbaaa8b13c41bf91c4aa8700dca99554180f210c40894d25899a34928d4d1a9154d45168a29532aa7f0434a5d553baa763ec2a9ecef11fc606bc79d553b9dd206bc7994f019e023a9a5cac2d922f92aee1418aba96ff2dfc1408287172950c627981a08ea314b43a88784a3bf1bc48ef85a8956b2ad415a8a2a9edf2b2c573828315713d1671d8f9d036a3cc2780cecf040a3962742d17b15c5257e4af80d29cff50c459a4e619cc207fc73f4e619cc2081476c4e4f840e3a12718ca9915520a0c54a4e2b9c623c047b78e2a9c63393c7b781ab1c61393e72781ad1e893dbe0db81b11d953a9e7808ea703fa3dbaa71d08703fe4222106c205041a3b42709ce13040a082c70f51a9a3522a72592cadb15c60e3c5724a4194822c927b9cacb15360afc5184bd59ee648425bfcbd5050a2dfa55ecad3157a0a0c57a53c382c6057451751ef82c6057452e4f73a3de538a783c06927852c665918a3d056a2c62754cea91e0e07f47b9553982fa0872586c287050a2c32717c1b71c5d54de1e49140aa6b0d94351553389e6068aa93c4e1035e4a42a92c01f228144ce89984cb099a3f1aa86c1ad2a1954862d08e4aa9633d940ff8ff48ee31dc472494b11c411dc6a9087711d8d54860dd81ad1e814d069a08cd799ae39240dc8e20a9e31eb43dc8342a96306ec0d78e2e8be317042f854658f860d024afc6cf2a4e5194961858f23725484a58944329e21624274932b0d8e1b54a92851f0bfa1a9435194fb24c6116c327843d09d246e428f85fd26561b3c36a8401082609541db85df12be25ac8bd8948aa63392c710952f83fe38caa5ac1ad29695496a90952728ca1b3ca2886c70daa127c30085110d465494931845b22c60eeca8a5525aa4e13a436e9524a96313a436782d9296245f4a96c5fd0a3d54ae7988e3b035a3b9aa94cfe503fe3d8aa93d5210b6e5192a92c1652a2d548e30086a2aa4315a4a324773955e2b2c5728a9b0ee62b12a8fc4e92a3b133c28e5465811a51948da80a70152512c2cd8018aa3710145fc55199ece3ec40fd8ef8aa2f514496180d7196e52124afd46712be12daa8ac41701d20ffaa79c60129e5544e36786c70d4a42b4a79c5f92305277e15a94f291ab277c57c48cf919e234c46a8409119e234c4648893233e231aa88cae715c6101c56f550f92da25bc8aa4f7f977a302c6048a6f02b6140ca67495f92d2257c4a2919d114538565738add08122b8a709ce1503fe384a71bc1fd1efd387670e8e371c5554360159324a96b00aca5a51b980ba46e4a85d45122c5542611b9482a9a71b1c36a94d2a96b131c992c01d2649528684b80fea8fb05fc00c51b980ba034c02e94ed28fa023436a81cd038605eca50851728964b0ca4f8165237152860bd808d24c652840bd86d5082e0594a5a83ff06224adc06b55078bba0eea9cbc06303fa4e5aa82c4c7030d)) (q (ReplayFast.packedGroup 6 0x35ac26d84d319da135c25184a1093e12e465e80211c1e082c1a78357276637721a7ce0f1c160dc43ee8df918aa11a4230846322d20eec1a3834f08622f8cace8d4a89b701842698ced09ae383c25c8d6b08d2118c1b2835b1c16377433c87d90f8a1ee43ea881f073242ec05c81f903fe16f46914323841242ba030cd351ad60c8c26d80608e2f0dac1a387ea892f11a423195a280c312e4234846508c6315c3d687b70f5e1c3c3dc875d0faa0c841cb8717066e0cfc19e800300c201a424b8cc7191a321469d4c8d83f237a2642c4b92b62102c6a68d53093a0fa463086b103ea34841e88d250a064502630c46508ce2fda62bcd9d062a0f4467347179a7612e42058d411aa6315c6308f190e2e337a630c0252b62353262bc46508ce0fa43f5834717ed1fae234846717bd136e1918d6b093e12e426d87eb0046102cad883170f5a1c3c3dc8321081a337c66a8cd919c610a41f491c08fd735ac25c87eb07921c5e1d687170f660c523f5c4db19220da43f547ed8f7a1c3c3e387ad067e000c18b47eb9ad60c8c26d8c91087a12e463083210fda102e2338463079e18b418a87eb08151fb624f84b908d2118c3f683150f5e1f5462b4c61897211a423284630f7a1c3c3eb87c70f5a0e5c18b85a100060cfc65f47ed893e11a423187ed18af0e5c2d08dfb1c0a4e3c6e547ed893e12e423484650fa61f543dc87af062e000c19f87ed06be374c9c78dba89b70c8c27e84db18ae0da464e4c578972009418b87ad0f7210341ae8d40881b11a423295a4864735ac24f83231abe133c6ac87ad081a1ee462b8c8d18c21f6401295a918fe4d346424c578f5e1f543d687b908d2118c6b287d9073202f462b8c9106be336262bc7ad01721ee43ec84b9003e56c43db875d093e315c6f481f92b56024c038806f1a3556ae65a934d195d372665a8ca9271e32e262bc7b70eba315a6acc4b9109632346308025227110363d987fd081a323464383d11b9110363d6870f093e12e42348467003e56c420683cf07a238046fa938f2af63712206c7b30ffa35946e48d58864735ac25c83230f5a367418a83cf01f6338a191c7db06460f241d6432386461ee43ec849f097203ec3f68315081a1eca3f6c3cf07a256aa206c7fd0fda119c231840d1b9256ae7008df1269a375a6e4c46508c656aa62bc1ff1bd10c8ead78d9d0f5a1ee43878dc9099e0c8c62b84a3094211a423284610032018419f95b51bbd0c8e2348467004e00e41918dca9b9356bc6ce87ad0e1e11a423395b7004e00e41918dc8ab6f31546ce87ad0f72128c250846908ca118400c8061067e3774adac07900ea4342ad9c1a91a4956c61e495b0ab5f56bc67655b18632473c1d64cbf9c1a32fc1af8dde875b119423385c1075956be2678cee8f6311a423183990f620c523eec46508ce17041e395af0fba0eb2ad7c46508c619e41e38452ab5b01c400c55a988ca119c1e485c12b520c6aad5c67908a556a68e783acab4f01ac03887668fb311a423285290679013e02787290fb10c86234846706415696032833eab4716841cb55a188c611a45f1557b805a0c8a0eec46908c655ea033d0b100ce0774084870c8b97172c124559f885a0eec1db861d25f5567607b92c6ab3714a41a153e980564fa2accc41300a9565e22782c31b115656378847c8ea305dc3a847ab82c61eaaac9c2e90c361b7aac4c0432b1156460b48484ab1f144428584b6ab1b1864326558b8e0a1634244813d071541f683e81a6ab1313e41985587a26a0622ac2c62107f9560e252849d0a3d560608292ff24f555fe00780ad034a42fa2eac5d90baa1b7aabec61d0dbe17641ff4f1987a20f2478c557b9b3a1ec41cb5579a09613b4a428043217d55de27781a4a11b1b8c32e927b211a1a123d8c7d70f6155d62e785cd0dbd55ce0ac82c50106047aab8c65b088a1a02ab7c15f2adb0b0417a52e982b24ba2ab5c6ff21e5475e0af82b305e9361605191d69b0736146c18154aad3161c0c68852a053133c28c45718c2e185425b45618ac215c22b2c6ff0aca18542fa864ca04b15fc1c985a8a037409481483c92035559e30d91a304b24d6a8e9c15f013a1bcc2bf839323a505b60b68709222955962c695638e0a16eaab0c6f102c20e5423f40558c320ff2029c0550002014aaafcff71ffa0f2c7e3508996420a1c59b4ed3a1123b4c0dc81b31d8d55762998354aab70cb4a4b955989ea1b7aaabcd070a315556a878520aaa713bc0e1555186e20ea41b6554fa5a209042cc9496aa9b1c0420a8486aa974de400c91a7006e0902a9fc17b048554f6008805eaa5b057c5ea552382be0bd2a8fc445073e41b29cec46905c6161c9ce8232995b13546568576aa3752ac1c2550f838613bc28c5509894e1462a30c4ab28c1489e91380c891c7238c4728018a9bb129ca4254db893612942bb54d780be00cc01c838aa9a70e4c9be50899f3a422477354ab866600f43b3544b8072017a930d26105ed50be2ba86aaa85b0564162808321a9505e36786c30b6941fe83f8fa8a7ab0b643555337801e4f5298bc6cf0d8616e297ec5110a16447a092c2b303a21bcc2c081250462049c0969316824b1dec89587950f3e0a640929210a4cf4a5494c92518f9e1e02903c50d0a26447a0bcc1791ac147d60b4841523731c042ac51458a2e432637f85baa10f) (q (ReplayFast.packedGroup 6 0xd121bfc6d5062a052c1c183ff00060c4405980af028a353c24b431587e6423c18a83f329a20cac1f4800308621b3c1bf843b021e10d4186845b092f102c00c443188260c52205c4a3096a180a1f9c40b06290e662688602868b17fc25b4315862a11942318c01064305a42ac4315a11e0c841a383148643000c1a285d10daa50cc2c88595064212da18ac00309b213441cc81dd1b3e0c546d941dd87e61f646ee8cd90b4207721f9c7b90f5a1f143ea84971b3a33b21ccc00309aa35921a2c6d50fb610c2190c463190225a2001c321068a000c9aa83450006115c62a8321068a000c1f986c31ad611a4242813908720e645ee43f3800632041a2439987320f3c1e683c31b5e10a46d343999b560f241e88df1085238021a9c6f70c9d000e234846300062f8a030c3b30c3a50d2001c3450642000c0308d6b0d7e118409486b308c60e6418887c3076625a45f78c890e2e0fcc194842f096e0d4c1c4876716ce05140a880ab0dbe282c3e98c091a9e30342f48c0b0e062ef47b394cf2a46150c3cf854122564a023e9c46108c6217c37f8c0d0bd2302a38bcc89070a0e2c1a9814b2b0a12da1ccc345068e119c2318717068a0c846b587d3073210ec0a287670daa1b1c61485e90c9e31021ccc34508ce118c38b89a71352000c0308d6b0d9e10bc1c284ed073230a238bc345064210c438b86d50fb71b3c1bf936907f51c5e1a287170296423a38bc32108620d141fd86cd211e136e0a28381087510c61fc83f702961b541c54345872e0c846b58465068a120c3808430868b0d141cb832108ca119c5fb861926b50d161cb845d1ad611941a244318df60d12190c43108ca118c1908c00873337e41e4839888a70e141c386d502960ffa190c71708620c84030846708c6136c3ed83110fba1fb462189c108a51fb638b83210fda116c3d847ed88621f6c233846307d22fe23eec46708c61d9c1c2814507d2353c62147db8e2e0c8421884db086a118c22d8c0c8fa710d4233846308b6310a26dc43108ce118c5fc8d6b09b617a421884630826302a3e1c46708c62fe23d8c385070e1b3c96a4435886610d436792de8e2f11a4231843117c519ae088924c8a4b116c21944db8862135e2318bee88a70ecc6444431a3ea10446b5843108ae11942338c3b08ba309c2f48c3c88631044630832118f610443f5442f8cd619bc25b440d8b1a1d9a1d6c4cb078e19f42f8432188ce11a4206834717be10341a3846906420eb42078be6875b11a4231840d068e2f8a190c40d068e0c8400180611ad611a421783ad17b910be20683472b4210341a3832108d22f7423080610c5210bc6b584690bd22fa2217d2250df6199c09f944d2aad1036630840b88220e5a1d6ce0b07a20e6618e8db286431194233832117ee11a4233846308ae0d1c60c4349a87a1464276838a86430c846b5846506920c841cbc46508c630021a4c40f08ba0d165f68c070bd23012190c321000601846b58345085e10a4187846908c2118c1ae845708b60d1c4c38c1718460f242f48df91bf63144610833f0cf619246c98d0704aa177c25b4345885e10a4190830f000601846b5846908c2118c1ab835d08ae116c1a38db3189a36d44c38c17184619ec19f85e91b1a308412a86490bbe341c25b433f89d6187425b4321869a0c8219ec6f90b710c866b5846908ca118c1a48c1b081e117460a8c1d0bd2307a18ac5a10861000e62a8d6b000634d42d084bd092e10c420587d30faa1c3c3d78321062a44e442583c90046135c26d835f18ad000e6b584bd18aa000c6da840b1c0a0cf41e883c91c1a37ec1a283e91b960c84387833f0f5a377c18b802317c90d162338463076e115c5fc433d897a36d42058e0508ce118c18a87ad0e1e1f6c19083ad1b9637ec1f48c610e2e115c614400398aa000c63f8d3506c20da46a0846908c635ac25e8399062a1ebc3ea83970b3a1ecc3fe87ad0f72018423287dd067a0d142928c5b0aee348433a8452873312f41e883c91bb237d43ee833f064237149c784a7095a4eb462d8c871a42212c3e18344867f11a423287ec800731fc62a8d6b097a11a4232839906da2fac69a840d0f620c843de870f0f8e1eb418b800300460cfc657440d9ad612f41e48c6b080211a4231831f07d210342ce83970faa1ebc18b884b0046135a206cd6b097a0f2463580611a821f742068dc9095a0edc22d857698d732d42068dd297d7315469a839918fe35ac25e83150f5a1c3c3ed8321075a1ec464e8467081a2fac6e947b1995210346dd439998fe31546b584bd0732323418a87ad0e1e0c8469d8d6b193a12f43d880bd18d612f418a87ad0fb60eb46428d4c991b315469a4c8588ca119c1f4940b068e309a1ccc35d1a6a12f41e88cbb00460c5c3d787d501f60e6263fcd5318aa35ac25e840b1a690e6665d8c8708d2118c1cc4beb87d22faa62dc46908ca2b3c3c486b107122f8262ac06106391f5e3eb87bc873302f41cc4be5866e32fa3eec4bd0fba085c5f283170f5a1ee41a28d0e97cb009466347dd897a3274206c023081a1f0c18b44d7996a37246548c5b094e135a26dcc7f01f6375a1a2c46908ca01a4296834489af4eb465c443188d2118c3ec8397069f1f543e2406180c20d3c26984d709b616dc2d0843089b7135c6b2443188d211942318be518123204601434f80c2) (ReplayFast.packedGroup 6 0x4a26ebcec11535374e15b93729b9b113c0ae922a9b9713d430c93aa9b9316346784dc58a5e14c436f4dbb8ae6158c25b4db588be2d0a6d9d155096e14d485445cf8bd2173a6d7c42908bd2bb6576839115e536ae36a86c70ca517ee2fa85fb096d369e83990709b4740641e1901c950f2a1c75c83c91d7d367e00581da9b27186c13f4d8d8c320fea6b6c6ff03b9090629a82409ad70b4c9b24d65804612fc27091009abf1be42dd4d599dfe18b478149d593ae0a0c4ea4d53844a01bc10e4d4d8d8a1b542dd4241998607c403982409a833c1c85187849a7714d410b85769a6b3f9c7ef83cf1f75348e055840c9a4303a430c841307f5346e0ae844308f9343e29a8217159d340e0b093c499df1be48db4ceda28e1692673c0e72555338e15894f922b5216e42d8efb040e3a7266fc62527750e9e1d38d2a8edf1dbc8a94cd989c24fb266ac02b19a90eae01683090e1e1c341d5939299ab06c40284cc78a2215c265fc4a7093e146265ec1a5216a00ec8544cbb8e1e4f3a65cc61b0b8932d60af82bf0106489a657c2b5242532ae08282bd023d32a622490d4993b1634195838a992301946554c8d88524e1a643c023098a4e9486d4c858f4e1f3c1c9857f013a499404e83930f4e1e9439e882f018a409403f854306e131fe237929a98f7129c24f851e98d701fc6e64c618bae094a62dc7050ada16e241bc0a9106e1c149b783690b71315e1c98bd4824f3d647c1828d1f1d03261668d028187030c09380c88bcf179c2a4868098ab050c15547e188f60f543f0880298a71ba408384491bd9314604e94d2989b0ad490981052629310e2c685ba98831c0c8d74c3f8e0e46ba61ec66d287530ee16b92829873536c8bc4c21a86242d42dd4c1f872a538489e41ef83de01cca404c1d850e442260dc1ab035a38ea60cce2f1e612fe62fe865097d7186c3294be58b022f7e3789561072a50425e7c6f12ac20e549514bcd82b2495a542c4c715092eb6a83933a8b9703742e54b938982060a5b8c50f0a2a12da5a1c36d2aba0dd2205c40b04b92a46a83938704b92a1e1e083cf1d792a16010820b2765146e25584a30a3526a60be953e934f342c6d88e78909b145c9fe47fd8c3609ea3f8d1830b691fb672e8f7b1e1e07f475847eb898e317c63c47e78dfe16e23eec64723ed1f662b086a486a717f41a947d3850206347984709a22a1c1c29046bf88de11c41a243d986f20f645ef46bd8c8e545235cd2cd10951acea328d9c8be30f246d191b10be1173e37392c489b7113c0ae92f889b3558488694e889af111443043978fe21f9a0eed1830b7504a60ae90ce800704a40ee841100061faa1a2c4ed06590c562e8914c83bb000c234846517c204a40b4812908ae1212087c10f003104be96e868482535684001c003068a135426885b7072e0d1c1a284d7062a118c604800309aa13641cb85e10d7204bc09486b325c210f434b81dd181a0dbc3408a6f00fe215c3a3811a868b0c5426b8397068a1b1c001846325da0d1c34b87670c0605143818bef181a118c26b831514de1b0c00185e10d7204bc09486b304b2096c9ed82ab1761135e6408396886b07042904397862a0e5c1a28c610d8a10441dd914c868b10d426b80030bc20c542e983450e021bec384840108221b1435e846502521acc2338c3d179a30ec26d929f08ce11942e78bcc89af0d1426b8c608b9f0a0c9218b9289b7119423382c31509135e18a80030ba21b148a64435872e0d1600185d1062a1b1c3618347070a136c3b34315868a0c5426b437f8506213218ac3450d7e18a418a800308ce118c3e985cf150e119c2318c4308c2114462984350b1a55d41bf8602886b119c231846518721ae40978129187e310c2f08347242a10d45d685d1057a180c3ec84d91ad9173e18a846708c61f4c621846518721afc314800302521acc21e85cf0a864f842e88a87068e19ac5d687db857a2a422e7c31508ce118c3e98c4308ca30e400185e10d7204bc09485cf09b2134489f8c3f087a0d1c1b78a8700fe1f6415882bd175a1c5e088866b07721c5a3ecd2dd229d173e21e86bf0c52000c3e9831508ce118c62184651872178435c86030b9e17441a39219087619ac5b88a87028a2eb48df82bd187e42348a781d110b22d0c3d48d6f296e2f3a3e9c46508c6119c18a8c390006116c232846308ce30e4333834723fa174421a47c382221c5e33982aa8d7f0d14233831508c62a1c62080030bfa310c22886bf0e2e0b0c8d78bce8e2f0c541a28c4108c6119c54380030bfa310c22886bf135217dc4d385ff1912119461c85e10d721acc34288590f520d1c3b3813d01560bf450f9523179d1afe2338463000617f462185e10d7204bc35982b10d0a215c42788590e8e1e4c3d48d6f179e0b4c1638b43175a55cc93e8a1f148a2dc224bc85908631ea417a434599020d121f9c4ed27550d166308315868a1194231831518010dfe26a84d10b650c5618a813d298d0d1618a815108c2000c1a295750296051423183471902353c1c2830d06520fcc20986190dbe0fec337842b24ea0dfa1f9c0030c06135426885b30006134426a84d908c6302c60481dd1b6a383c67785031a49077600184d109b216840ee8db286ff0dac26a8969096d0d1618a814b0006118c36a85950b220e0c1fe83ff062217441bf840f12d2))))) (q (q (q (ReplayFast.packedGroup 6 0xc4445b858312f24074a8f89628f630c3418887b107a20f2482f47b1861a0c4483083c520c5178e229895c8837161425984a10c0625c4185830d061e0c442f187b1102a106c2f488c128de111c8299047073e0de44d784531321106e185831120b6415420d88b308a251ba40ac4b30942180c02689710616250449985e9088a416a3d8c4b30942180c026897106160c3418783110cd61ec44a0892b0bd241222f1c4b30942180c4b8830b0622178c26b90548bc712cc2508603009a0c2c186830f0622178c824849908be19ac4958937253e26cc388c87b072a24ea24cc04d0931178e0268971061e0c442f489410cd626e422f839f116e26ba2c2c4b30942180c1878fdb0b0725c426bc5e912f1126645b847792c60e7c80e4431883240721eac6ed08ed0e5e33482d122f90c0630682830c7105de18583111d5905b602682cf05b2237a099cdd323664682026c04d11490376996839709ad013675a8979009a11444b0404d809a03740ae815b02b226744a4816d110d037606e9057009a25f448a89710dc604cc48183a302ee15fc2c1858507aa01344d083a310d60af44b886e30cba041481f8301101a216423d868521ba3ae44ce85e3093220dc41188871d02154a1eac2bd086105de371865d05be05da099c2bd0cba041416f830b061e161c36088150e9220ec08f8eb900fe150c1b740dd809a24544b886e30cba041416f8eb1253e26cc48188871342056404d858101ba04cc0bbc6c10e92260206ed03f061a0c3c188904f133a32042298385134a15e48b8404d8966128475a8603020a19744b886e3057a17a48468685109e1e4c6bc88570e8e21543f1903f27b60f541e98121232e056406e83a3129240fc02680fb215e07f478e404d8046018c0bb8301061a3adc9cb8e2d1e2a00b4388804c9d6f06a48d292c50ee13ad696f9368922b25c4186831112293ab67568eb71d694b7e185830f08ba0db496f836aa6e70c2c187809106dd4da64b58961114a3d9c9add03f233d4d562ba94c2a65b0e7c9d749158c16183448a53158506442297cc3950b514b8630295149d6f0f2475b52df802e498c96ec57501250e861d094b8a5af22041c8839512ba26cc4b747fb8dda1fea96acf591dce07fc7cf4bcf82c22f3a966cf591dce07f474552c5894212a49bb8518a21b1b9cab7910d28b520b62bf882c934b119c23289a4a0e70b741719072a53f0c3418794a6a32b1c142dc4981857a4652488c30d0622244499d8980a53719ac4a05281a07e456c857526585fa252292bc44302ba1b9c9f14c578afe315a926c517039148de186830f071e529c4ae5223a5963b9a813cee725963e426d1cda3079e0f04813503fa07e25ac911840312c141c6186830f071e0e54838522b8de616aa81fd22312c210148fa8970a07740fc1e0903aa447488c4b15227a762548a911c40122f147f60ad8107023947de32d86e90d0947460d5925ea36306dc92f5179861a0c447814edda62635e2740c0831bd939968578e65040e07ec7404e65a15e39941008edca29f453c77a515ba9623bd28a7cf6503fa3a5a8a3c1490dbd44c677a81ab1e79325e26692d68f1b13242e185cb0f1a20fc64b47878c3609e23b0c2610b961e1c3b084e6a1ab15b428e50cf90862522070c0e1072a4442857d0af274e3bd2004c4c50a52154c40f88250f721ed40048316a15f0c2c7df50a3803a131c62f8184a0e70e8c4804c55849609e413b86cd18a941c64ae94a71101213630d884ca0df3bd4722830b061a41bc0d48fbf003e3f34266942aa0df233477a81b71f3101468988050a04b1b34361864e89cf139ca5e4f1980d214b4a784c5d8d9a1a92522c54329c5270e17082e311f526ce186830f1c1922ee0b0839523bd22de07490249153024410d48378b1e20da44fc9b3138623021d1c3a3148a252244bc0931d810e8e4a482fb074520b62819412874725241d18f19110210f475888a91182059c99688bb072615fc4168d6b112d20b63728c5d106620b4404883b227a22dc8a582b1058e26fc44f43a392923c647b383a2a0d301fc65543a39ad60e8a82bc30d0622118c2338469131226042088f02a04b0c34188841107f10e8e47282ff11023ac44b5895d02b225e41628083087a0e446b388030e8632ac1d1901d861e0c44493866b12cd4066163914a9ecf0bec4a449c5a3a20e8a4dfc54d26e526f64de89bf0de227124dec6eb0dda26f24e1cf6713853c664a48f19002e35ac0494f7b8e0652da7b3c44313713c66187830b06d93c3e2bf91e893673c3c224844f13653c3e45b8441116522b64568451089e2672456c8ad089622da390c70d0e420142781c0e907f11d46125825c8bcb0af4082865d05be1b942bf8393013a11a42288cab246e04bc3a085490f261f3440885e524f6488c1be84e30ea13bfe0b4954c9d7f186420794329d730af49b94525861e0c4433385249d631664186830f016a0e3272ec30b062238be8349057079241ba707c1d1132d38362c68384932f4abc92a92948d5b02d435645f1899217c248ac9152676265a705c61b04f604ec88b47f18936129c28587f09c0b196c6c386e30bd21fbca204e0185a630fa6fdc76325e90a564008793052937e634c86910dbd37d626a8db29be3092c3fe4ddf8bfe19426eec5b90b7613b48c84dd989ea18949d54129889a) (ReplayFast.packedGroup 6 0x23340098017095206942928053009a0c3448688811a7a46644ae89010146161c0c682330efa44ac3c7879f26961ffc4b18ebf12d5149602689490a4a2202257c0130172017c25780531c7512be257804d207e011c837841512d64b5c867859f80a640fc1d044af802e12ba292c6ff266912be4b7804d0dfe4cd44a48013095206948cc88cd121a1f4c48044a18f4a0bba1d0c6f5074111e62e0953688ef145c4b743a380a640fc7cc4017809a014c81f8013002e12bc8d18cb901ce25bc1d1906f215e213402f81f9234a059490080a903ea0a8c6c143a3809a10544b58961009a039c14a8df1124e4d6c452431183821472122c4152acd05de309932c82db186c26b405382da01340bb9333129206a402e8053074625ba029c04d207e41bc20a896b02c625841888d21017218a4185830d246e4ce4403882f048a390c7e58fbd00a611dc3948543103a4e442d34477861a0c447e5802d06163ef48f38fec848b40fc12284768747145c0e64177852a22040268177082a25ac0b092d712c20c446908963207e004c00b8b1b05620e8c47184a112f21bdc292857512ce11e449386690bfa1a92250c2c311490e8e81f919d114905de0bb8295a19e01320bbd03f20de011c026817723ea25aa0bbc88102be40fc96b86f508fe12cc403895d213a3ac43fa890082db05dc0b6804d207e004c02f841520dd05b60bb804d0622220483988cd12d634840b0846312c6258414a83a3129246944808c411972243407182fb05a60b1c4bc88a511ca249c225810502d90a56026903f12c20a0448691a30496249c122d19f114905de0bb804d119a2434140859e82ef013425084a90c3605dc3809469082a1474329417782ee013430d903f094212a44b591a31972058c12291a51d62092c4ae8961124e0a544b7851d071e135c58d82b712f10a56493903f002e12bc90081cf03ea0a549538978852b058c9af82b7052905de0bb89488bc71bfc28b864c8b3f4ccc4a443d58b020f5226bc6f729a912ce04e83912326516a24cc08308a7074473944319836306220dce131c390f560c58232867b0b740839080861f186c13e4177a66601320b6c09b247255ca028c01f00a101360b683d5114a01344b7856902ed013681f8971083625ac026901d0ff620343d483d5061a0c4418790af11ca105c647933b12924c54486430fa07e25c420d896b009a40743fd880d0f520f546be8f6682ef106c00b84af061a0c449b981770daa163ca8a81f3250105de19e83d482db229420d83d5207e005c0b68417215e07e404981770ad24cfa0bbd03f20de011c857841b137a05dc75883a3140632d44404177802e40fc85781f901260f5425781f32502399475486a1086105b626b8499083612cc00b830b061a0c3c1888453140605b4049836f27c2004c00b89611102238c041817682db45e424c843d09ae167c1ea85250aea05b22cfc41b12e2178c4b5888112de20b4466416d861a0c4467f80e907fe1b648bc933b002e12a40b681cd038a0874a5180fd046a077c0898f7889af0c3418880e907fe1b5436283d50ad216e20b6c1f902da0f5224cc3d50863005c185830f06d64b741b6441b916e106c026847712c1106e1ea804d0026005c188926308ba258480e8881124e35d404988a511c6111c0418eba87ab0f54218896a87ab25e41ea865b009a40721eac971207e25e420d896108960f5437684d7061a0c4424c933b100620ec23984b30942180c3428681082e167a24cd03f12e2106c4b0897908960f54403882f100a21140268499120e1834a1c82830746252447e9377127642946b588de893340fc4b8841b12c225e422583d5100a211424c860d28720a0c4a48585858e4d9224cc311061e19ac81f8971083625844bc844b07aa200c41d84d70dda246c32d868509320e8c161889a893312cc250860309ae25c4376897912c240fc20d844b07aa200c41d95710cb61a142cf880908e61264234830d0622270c47d858725c2204a26bc97109ae258224cc96112e2135c218896b12c2106c0268971207e1bb44bc844b09320f54401883b2ae2407224cc04d203a40fc4b8841b12c2112c1ea88031076201442286ed093210c425984a10c06196c34282b10b3e16144b0459fa07e42bc1048f1c8b0b25c481f830d061e0c44a8a84170c0a1b1436a933b28720e344868283027a499224cc43112c2106c0268971207e0c3c188899112562624371866b08c6112c1ea8985100a200440188090cb61fa442287ef107655c434282b1093224443058583873e0f9c09591cc89331b8c81f82e10c1a18d440994390b3e0a0c4c68c3f129110c645b8961083612cc2508603009a25c4188897908ee17a4832441b92c2160c24c841b009a10c422f45838b06106c2c284b30942180c026830d061e0c4483083790f62117c3358937125626cca5387108f6325c44bc86e3061a160c25984a10c060c44830858506f237f4026830f116e40744ae88a512c60e143058579287d106e20d858509661284301804d12e2005c185830d061e1ec41bc88150bd225044c8836d06d626cca538387070a34ec04981450d9e52ea40ac4b30942180c40a886b062220dc836486b809a0c3c188889f115a4a6a41bc41b0b0a12cc25086030f620de440a903f078a39742f1c30d061e0c442f18416902b12cc2508603009a)) (q (ReplayFast.packedGroup 6 0x254205817d110e23a43918901031a0c3416188e112a21124481821b02f624341b48f3e921b0a2c0bd817d1d963cb47aa835f1ea64244858875306ca37a47a8490388160b0c470817d19ed240648482c3113123a646482c31125221e205809511d224040c68887118523a60bf817d0552195c391830d1212236c48c889902b61124474490182f63b240bf817d1e560aa432b830d0516102c4808903110f0c3446488d111261ba40ad888691d3314c47492729207102c145830d02fe05f4153817b1e56040404a8903114222c4374828105e21e9c3cf879d22563614455885d243d22ae22288aa920705ec764817d1e560a2c4818f4f121a3d341ae83631e923d1c84891351bd124460ad9272921b05fc0be82a702720aa4361830d087a113c22484891361240e0bd840b05160c340bf817d0552195c7958ec919ee240647088c311da2254140844902b6314c2cf926f0042132cac3915291ff05fc0bd87868e4705fc0bd817d05520a9c366872291fb05f4a7b440b9882102a09dc17f02f609e413b86c502760bf247dcced260123a62a1807f0445237e44e808310f1230625184ab0a3922ce0ec8174912f024c44d488180fe2202205c17f05f6102a437c17f02f646023d5c0e92b311796378857f22c24aba16fc1f9002a05f444b4203808e13f40e4409591fe0b7c04a91e3116623f41c888df111d025616f88ff040605fc0bd817d23c64de4885823b0daa15e436386cf111e02540a2813d26060abc88a88790de205f443e81630bca21d41598f631de207fc5ea45e590fa058c43c887708c623042f282d9112221c432e816305c2118c0828d67089e20043d587930e3a098c14b45e585c205fc0bd817d200a3dc44748f4a840723fc101894526f205f40bd823b027a4cc2101c2df02c202e423188ff0bca05ec0be86f50406240448188b7261a21bc9bc823b0daa15e404a930311f6243a481c9030405241e0bf817b01be09a413b88da920705fc0be8f8b051a3d8a480c8df12d9080e47f82df040605fc0bd817d26f2442c11d86cf28f224e247ec5e502f605f4885898a84071bd40b085e5040647fc986886f12520c344c18443114d21be21e8c84840717940be82b110de24a410188dd297e087403f85431b9d080e0be88fd1b9e080c1048ed891fb05f410082071db10b7e16f88ff0bca261c46f89bb0afe11a40bf817b02fa478c9bc823b111a22cc36a86c70d9e02540a2813d26060abc48e893511f644544a948fb85c205fc0bd817d0de6057c7c58f631e7623a614788e5852209a4135917091bf05ec0be910a919b181413f48b385be23fc2f288cd11662232466c2df11fe17941ca8393130d230643e8879056a21c245bcd8923fe22ce1c78882915f22bc4d888b5088e266a457d4eb116210fc45548ad856e2372454c8a9112a0ad446e48a985660afc44e48a5933222ac474894d1346020c629486f82fe05f415382a9028a1b3c4d4486d81060b14629474982be315a309c2b72a45179605a859913510f8625a84a3096212aca3342df91fe4de40bd817d047604f4363848911fe478c9bc817b25ea05f4885823b012a04f436a930302fe051436782af02961b1c2bc84b50022005421e85590802489422b83bb114a22a445683e100fe024c1b481f9043a0ac416f8995135a24bc43688af0bca26aa16fc8ff26f205ec0be910b04761b54981817f028a1b3c157857905be24c4309889c85bf07e423488ff26f205ec0be910b0476025436a930305be1d2445f89c712420564082839301c61d2a3a4c2df08d223fc9bc86d5260605f40bd823b012a15e4885865d0e9226644cf88ab1226042c372815925cd1d2647f93790daa4c0c0bd817d22161d2443788b1136a17960ac85e48e93218406e810b0fee22643a49370915b224443b88791116221406e88889153263c487897b12fe24a406e898287c322a41f08899113a22c445580dd117d0f861f089310c2724144968939127e0b8430986e5287d0f8625184b102fa22b42a1857704360ac41f0891f136a271c06e899e87c3056462b83e117ae25621f0c10505be0564234865d0dca3ae442b884f0f9e04dc40883e106f922b60be8ec1292623b447c88db11d2037630980dc915305f44d6892f115e0af40ac88a91d82524c47548a99356128c25885430aee315c5eb894e914b1b54a2b489f9d2a07f4778489b82fa4c6a443c17d043a086c2a1807f195122062a1949290f705fc0be82d1231521ae22491f6909b0b64416483780fe524a416c17d0aea087240ec17d1151205637289be861b044418647fb82fe05f4167918a8f63164c121468b80da0352045c01302ca1a2c02b935901164aea345c01301a646d4053808a8d131a2c35786888efb1334a86471189de07048ba464587d24b4231fc63f0c8a1b7a340cc0d14de1124600466ba5a237642e245a78c2e13ea2cfc6e924da0bc2292c0130cda19c4ac744afa9d625a2181c52b060512a61e783c320a50efe1e683cb077e415223bc44708a2113462443a382ba056c0ac8a00861b05fc0be8673055d0c2e0ad815910f90a562278686809b004c05780b30031004e00983a3009a10544b54013852a004c838859e80a70e5494640178dfe46da009c01300a606a400b4053809a11dc009401780a60134314830b061a3e747c88f931bc23b9a009c96f095e) (q (ReplayFast.packedGroup 6 0xb1c44c8919128224224b0c4c521f9257672982051d8925260938905059e24824a0c15b08922454102926e927705f478049378046399a499c08719d606cc666492f8d9e16ea495c147228d04ce3748132924f05fc0bd8d928c271ba4309486b858621aa254c3cd0951246e2c0922a922b0b0c6294061894e018226cc16309b124366388cc4920702cc64e49018e0e43ca47ec15f29d123ee37a8bd891ef000c6a448eb8006347a462c013044e02548d348b382ba463a456c44927c522a629c90de913f1ba49fd443188623b1c77381b11c41226e0be8897aa523bc2416c89f1ec51e5e0bf817b19be23ac47784b5094612c4255840711ed1c8e7668f25035a017c71946b382164a92283c17d1d99102e73981fb1ca90a9e0bd8ed2827705fc0bd80df04ed049e09d812708ba049c09d82918df609b60b4848884571bec25a84830912103c09c896522d242f2114c6fb251d083698681d5a25a08ca0e9c923020a228209dc13b024e15d4a9c813b841a05fc0be8127231602540bd81d311ba2254477810502ba102c1368f33052208ac11482a711b6075409d88e0854f0254114822b08c60b8c47286f5054d102e0bf817d024e462c454840b11c10756231809505c605fc0bd86f5261a1e9c3cf8137120620420e9c20d02fe05f4093918b012a074449a817f02fa049c8c5809503a222740e981d5002a141c15f81fb0402248c99580931ca9141e0be94f702fe049c8c5889b1dd20d841b385691f4e3e8c49c8fa9071e1aca153c2fb11c108360939283054e05fc0be81272316141c10688e08a0f20b409342a782fe05f4093918b0a0e1c8c15389228e4707e40bf817d024e462c00a87230126237c739450782fa141c15c8f5a8e47450c09345078a0e049c39182b326562282283c1f902fa049c04a8015012631a428388b510e21de445c87970ad205f47278ee08f2f049c0be85691d551de62c086f122921de497c45078572226a153c1f902fe05f4093918b041b22a47ad4127802a049c0fc88ad112e083421e82a7024e0254283936f0f2e20560e889248f2f128c258812703f215dc15388ad12ea102c0be8f770a9a24e445c895524f64c4c6b74507841a0a9c4ba8127012a141c44e844f12691dfe450844f12a51c8e0be8f5a8a0f07440be88ad1eb5083615388ad024e02540be820d253a2272106c20d054e22b44ba812708160254283892303a2041493e87990f2e1e4c3a3877f109e55cc40a887d12aa47e494a894a8a0f049c04a89751ade1e7c89587a10eea1e4c93e85070f4e1d1c45988ad024e3c240fe81208a0f083415388ad024e07e404a84a3096205f47ba92951252141c7bb820f0aee47e446f4507854e25d409381f9002a05f42a68c691272024c1af8d22841b0a9c4568975024e102c04a817d0e46141c205812712ea22b41538723012a05f4106892303a23dd4459c8b306d22312391c095114222c444e865b03a248cc08581250f321e5c3c988b90f3a1dfc3cf8425252a0a3c19b8d23114d141e4a889310dd20744a3989df04163b42106c107115a25d4093817d0dd2056c1068dec854f22b44ba812702fa0c343918507054e246444c815b0892314c106c20d24dd0a9e480817f02fa0aa4361830d12ea0a9c21e91ed10b323f422788fa854f05fc0be82a7024e22cc03f850712ea1ba408082a90cae22b46f688590a8653da42cc6e924e61a1c0b18859116a1ea48fa82f1050622f2480c127115a07e400a889691fb22c422088b491f711244d845079166141c462c8fd024d141e0bf817d054e01fc20588a112ea0c344a884490e46242409c810105521b0c32b88ad012a0b8c0bd83690912401c7ba8f4d12a609ac11586e70a0d22ce456889b024d22b64ba812708160b0416288a0910f195c32d865d28ed20763cf912b0f4e0b8c04d815f10a60a5e1378136851f1ba4a918d6f10e10a3614b88b30531049e1f08127081605fc0bd817d297e08740e19403051a2074147805d110e145c698836105520a9c8fa86cf028a1d9c5018f96910f500c0be821d094612ac2b68518903b102c3918d30851f52fc0be821d051a0d9c0bf828f103a3b947c38de90ea642c40be817f1eae0a3410e94bf081634c41b0828b21223e2240ec28d02fa0874a5f817b06ce09847638f25103a3cd46f4875321624244486428f88162404490428d824e05f410e94bf02f60d9c0d4817f002212ac1368f8f1dd23ccc7d182611bd21d4c3af84e71f4a0ccc66f890a84db05fc7c24127881605fc0be888704da23244708923051e2074456828d024e3b32456c17f02fa3b94093c1ab024d20760bf817b02fa3c941468f2e851f52fc20588c901220a3a136c8c5103a02541368887081612d40bf84a3096205ec255817d11f2237445686e91e6634bc7748f5b031a08ac0d588db05e2337c3cf88eb26fe182c47bccb911ed23161368887081634c4147c01102f63ccc77481ad00be38f2136c887012a0b8c0bf817b02fa235c46188c711f61ba440e88731e6634bc7ad8f850136057c309822b051e1e9c3cf813726fe037c136860504fe2312489c7c71e0d23a604a895512a2160447448ad915a2382481c60528e123ee46b82b7118d23a637288fa910f221c46b872312420254205895902f61f4a443c723081602540bd888711d2240448187d3114124361b08f389207) (ReplayFast.packedGroup 6 0x22049be4495892a1f2c43d89748f97004400a88e3001a125427380950136049c158808326fa1fec163895889cf049c1588095002a05f444882d10596024c43a887d148a371a24ac30d001a049c24a82cd09cd125604a800d0b02026c975849507c1139e37281270562025444588750cb611242a691cb21490036093888f001a139c3e582cd12691f2e09387c10f960b4c09382cd12451f2e09382b123fe113c221844d125a0c3443d89b68f83049c158889d12e20c3416488bf114221648ff44e789ce003444787cb11de228c0b08127056202543e0883701064a1c84e88070f4a359c9868959124619a4a3b47c1824e0ac422187c123fe2382477c095024e0ac44778935116a020c1868159250e26c439b81070e8622bc08f47cb89ce00344478127012a1f2c4778935116a020c18682cb02b24a1c4d889c10e6e041c42c88c38e8655ca3e5c0150126139c0068127056205f40b087cb112a227418682cb116222fc5228df28f97058409380950f9620dc0419287213a201c6b388c305aa24fa461c127061a0b2c4db483791ba0c3447647cb824e1f0416388dc8f83058409382b1012a020c4e2928689cf0034447812710e2223443c830d1116110c1638127056247fc43e4495859a049a006c88f024e0ac400684e710e22234084887d092a47fa273c00d024e0b4c273800d12da1f2c41b856d0f8120de450928912b11f2e426800c8f83025409382b10dea20dc6e044e7911e25a2271c2d3024d0426176896e801b0054049888f012a138c0848089001a23bc45a81d11e1649f2006c095001a07449448894801b02543cd9295001a1e02271c88f024e0ac404a88711106223443a815d020a074494a87810ef620243ca926b0d5e11f424ac44d1109042644780950212261c47788b503a20564041929524aa4a1a084c09501360054049888f024e0ac40848495114e252c47386f51a61125609382b1012a125444a88e10dea536498691ff1b821e5c3d3879f0886020446d873d0f9e44ac48f87f4892b049c158809503a2265c94a80832256482c4504109824e025416a8089117e230c47c4089812a05f4453849911cd003604a85870cba1b9c0b0846301360b8c404873d0f9e1254a2d92af226e4a647bf801b005a003404483db0d821e0c2734089a1f60c9c271939c801b0c1c0328127056202540b887c10f7a1ccc00687c7011204249d48f0b24d5139e48f84e68e3f207448544e7808e02540bd92991efe4a546c293a90f961c7c88c84e6923f4a647bf92952ad24ea4a0787ca918f0254171817f02f6337c47f894f12ae101c305918d1a05230e0418e0e911f230c4c588c7138e223c45c8159012a049c1588ca7136a0c3449c865d020a247c4aa82d311e6020c93593cb250d247e44788b902b202542c38469024e0ac4171817f02f61ba414787a70f3e368440880df0c0a207413f891e994f223c45c8159012a026c09382b1020e196c2248ca712aa1ba448a92731a6201fc2a1949311e5329e09382b1012a0b4c16388f31272020c93591130f31231e461888f117205644c58127012a21344798083250e1cd4895929503a20b3c49c48c3a6ae05ec46188c72a7a446443948c79062230c65388c710e9329e438830b10fa224409382b1002a05f40fc809305b60c34445865b089239849394c75824e0b6c186809501360b8c25184b111da225447c88e711c2119432d810702b235bc2c386e9067a1e7c06f88110c0a20744dc88da9187230c4188015118e024c09382db061a025404d817f02f605f447b8f3b1ec63e2c7788e9503fa23b444a88f911c2241c0ac833c918f06a40be81f90ada3d8c7788c751fc9230e418812702f654f446182cd2232025404d88c711ae2324653807f2981230ea9e8015012605ec0be8f631de23a5488c81fd118535b60e388c299cb01046724d49889250b269dc1110ce60b34a234d3181064832697c07b0a7e07ca2b0c2cf0ac2079c9e084b69a3f4c1c8b54cff820e473496092c899f336c41c4958899ef0e540b091ac99db0e4c95a4ceb8956128c28f4ccd895613bc27680450031331e2888525085e044a654c6670d4912be09382b1114625142578dec993b4d4c2da4c8f880653623dfc7bf09cd3226277817b09a2190c86295750a7a12da188c4ef062113c627895588027004c6b648638026218a642c0131b6531c60098df48bf7004c2fd4c69802636ea2b0c0130ac11fc600987f098af004c97b4c538026331a5b8c01316e1312600995ac8fb3004c3ec442f802610ba19fc013067d043e009810e83bb004c0ee4c1b8026552a60cc013240d2f6600992fc8acb004c2b24571802615c258dc01324a52806009958e93bf004ca5049c3802651f24dfc01329e526f600995129373004ca0d49b3802650624d7c013292926b6009949e9357004c64449a9802633e24d2c01326b1268e0098e1a9343004c95b4195802606524cfc0132645267600991549337004c704499980264b1a4cac0132571264600990c0931b004c8c149898026440a4c2c01320b925fe009911e92fb004c84c497b8026425a4bcc0132135016600980588033004c00c44b7802612da247c679091d25c643d889c92df049c169887c92d71864209825b0c9d259e16a88f892c7049c4a482d910de24824a4c86f11b5250609382b1012a07444828949061a)))) (q (q (ReplayFast.packedGroup 6 0xa3c0828c5b0f4e1e7c6d086d526fe037c13f871e80cf025443f809b0002000c09382b105c6019c1668089114e24a44c7894b02b2184c08287a7026e1d1c06f81090ada316ca498c6b130d0426309879f0dd202540bf817b0daa15e413f937f103a243a044c97510fe02540938067128a0ac4147879f225615b42db8ceb119623fcab4890a80cf21fc0008011002a024c4718067024e0b6c18688a3002a12c41aa80950136000c0bf801102f612ac0be8159010639cc7448e6f1d260de4748833519be25040c682691192235c19e88d080cf049c16d830d11ce229c4c7894b10da260a029c87f001a0004093801505a60b1c0498053011224a2029c39112d220c44b64031824e0ac404a81d10e5e0bd2006c00110fe0e4c4ad4001824e0ac404a800d0b02042402981c70136019c000952d26fa4c3410687a70f3e1e9439e912b105e1fd48a4891b003600ac29582050061019e0b0809b0de216043e887cd25261e0c39f882b229208cc06380c5270216ac015801b0a5600c625d81b50aae4fcc4124001801a014c0e382990212058404a86f108c616048fd837d00620b5c00091df23d2107420f826e800302541ee833906760c1c04d8171000244f467b8c6f0fca200400d802d0976137c3f7855721c6207c32f80670756108a000c09507ba0584221841d083e00049578115213a201c99c4001860e058404a809b0de2118c2c0812705620b8c0008be5267212cc25d88012222006c016912b0f2620443b7828d0465000618f86f108c602542c082e302fe05ec20080010b5642dc419882b0c0a0f6c6d0912b01be05d4119400189fa12ec26f82a72176207c41288210e1e1cc438993990a120004203832687bb0cec0b0809b0de216048a489970f0244ac404873d1056346c06393810b56006c25d882685af04240e38161001a1bc4231809502fa2f3c951847d083a107c08a807f1cc209be200831f012a1604171817f02f6379c2d48523106618141ed8da101be05d6137827f07fa245a08ac161012a026c37884630b020b8c95785e50e961cd427e83dd22562044153823304de1efa018c1c7001a014c14c8109022a025404d85810f0208cc1be8031229247ec03486f110664e042d584bb060e05d46cc90a1275105d604a85810de220cc2d584bb09fa14ac3c0823308c60b8c0bf801502e207e410281ff01261c6c72b82a70b9205d44094299824e02544c7894b05ae0b2c47388a7179a24a208ac161012a026c093873d018a04544c7894b05ae239c04188a6822b058404d873d018a031c378880908fa558423182e323f60df4032829907ba100c09b811508aa1fe43dc959b27521de214cc09b0b020a64415912b229208cc9d487bb21f50a662c093810b56566c3dd9392838f014c0938891038e0b5443e41c780a6220c0848095001a160409382b1116e4c340b18bd50f4e1e7c3d287cf225620bc94c9295123612ec43884e7088621e49d481d10f72429a029c00d0212049c1588053038e22dc2258884838f02544388d67100e20bc852896f10e9014e00681090de202542c0859d024e0ac404d81610532071c2d480531be620cc415873d0f9e44ac063801b08d20fac0d482a71086146a234c095129621bc48f890887d704240b0800d0de202540e38053013616042d488330e7a031c00d882b22561f3c03f91df089e049c1588df323d219d42ce84a3096205f41f585771d8211cc04a88a70f2e247c46d43eb82c21bc404a81c700a6026c2c085a910661cf4063801b105644ac3e791df089e049c1588df323d2379c23984630f82229c9bf837d123e0f6c3df41c7838e15342a18095089e31bc03f809b19ee011c2c0941309fa05843788d67222205eca498d6c838f02542c0809b0de2229c1f59217012a026c2c0816107d61e0411991490a8a15242a686f108c605ec27e84950fa21cfc06380c5008e06d40158469038e219a24ac095013616041f58781046645242a285490a9a1bc423182e302e247ec1be830700d200c424a81b508d24abc6378735088219dc408871b0c22183c3df4495812a1e048a491fb00d20c1c04d85810466138427e85450a921bc423182e302e233dc2208677054e4ea438d88130f8a181c40b44698f32049c158809505c605c400d81b50ede4e6432e872b1026019c14643eb8a8a15340b088090e7a1f3c9a880c7018a006c8fd8065218d05be2a4854d0b02058404d86f108c60b8c3d3879f10121cf4895956108fa031c0629149046619dc00d81b500c613840b788108533025400685810212026c3788463024e0ac417195972a5a4df445b94d9261a08342a685490cee1e9c3cf87a510221cf4895882f09ca1fd48a4891b003606d4031816f8c561cb2084c8a3012a089c006859d0b36160424a88151106223443c816f10ea0a6444886e50212041404a80a308d2049c158817f02f60c2c43e82f50f4e1e7c6d0912b26fe037c119860504de09fc43b4299909a21d20b7c10508d602542c081270562370c0e8889124ce4a5437d83370ef644ac3ca879f10560a6465786af0cae198443e85a911160b942a1845908661b7c0b786a307d64f7240ac00d092a21ec0ac80950136220406287352256452404a881507c1220600880150106238a3e5c0950136160409382b10f9521ee09382d3128a049c00682b1012a026c2c087cbaa5a) (ReplayFast.packedGroup 6 0x24c0ba8203112a22740e8822b2a461e7c8958793046248cc35b88b124d604046a7422b8dde1bd445e91f51169080e08e83e11196003408e8127023e0b543fd8015012605d4101826904561e9a134c1270562548c98686ef126a47d449e422b812a026c39e9077008e517a101c083023a0054049809502fa114a0bac13b012a026c171817f02f605f408481d31142248c04181d102de326473a8e6d026e09a406f8277121104ee0af81591141047e006811f02b222fa08fc11d001a23e44658127094612c409d893f061a0b1c0ba89b7117e041c47c808312b2025404d81270562080c83b804704561e9c3a3811e8457049c158817b2a461bbc92689c8840726dc45f810711f2020c09382b10e6e1d0c08fc11f088e229209dc11d001a23e409d8105117d04ee04a81d1013605f40b788eb012a0b8c0bf817b026e037c09d8277124104ee0bd817d0276075613182691e5105be04a81d1024e0ac43c0879904621adc935413b824e0ac404a82e302fe05ec0be82931e4e1e6409ac13704ca3db208ec00d012a026c4658001024e0ac4171817f059a0b64085893f117e057c0828067138e163447b914513921bbca9187a7026e045408e82831f0504760bd826304d23cc208ac1f912c5019e082815f012a026c09382b105c605fc0bd85810de6484c3d3879f22561e4c429914900ce26dc23291070cc204dc472881101be23344904067812a160409382b1190227041ca80671b11042e09382d305b22562084c12712ce2382006c00d10fd00be000844f005d022632e8001024e0ac414a8eb9005f22342248c81111500364658001001a0424017858d0ada430c62d94930dc201fc4a28089012a026c09382b102f60bd43d3873d0182011c0e1402f821200340fc800106ee049c15882cd005e255445c893902be1ba417a81050f4e1d1c08589b5190226ec22784dc82171ba417a87a110761e9c3ce865d08922454910927321ba43848508134805f049c006800102120b340fc837705620254017889d1246484cacb87a70f3e24d43ce912b19024524498885d244100be37280950b02049c006810901360ac4171817f02f6197408a811d02be48443d3879f0f5244ac429802f11621194085813710220a5c06f860504fe2262017c0950b02049c158815f24221e7c89588530f521e9c32e86e50136041401788f7012a0b8c0bf817b026e204414b80df0c0a09fc48c402f820a049c15892110f4220ec3cf87930f4e1e7432e86e5012a1604171846508920cf4910881121ba00bc183828c823b22844a8815908ca112408e8747130104d678393cd28e5047632e86e5012a160417187810f32204c4298d790c0a09aca3a41158dca02542c0812700020ac46408089022a1e043cc87a72292214c9088953072a0c9a08ac1270002320404480950b02026c1588809023a484408a81d4823b254c3bf913c822b049c0008c810112197437280950b02026c15882e324221ea408e88b5020a04540018137052e04ec48e41158002320408a411d8f4a20bc3728581072a565c9c0816f0b550426271800d919600349bb8001024e025408482c7023a1b9447988b912720564041927d25b632aa08ec095023a08ac6408203026a22e449c89bb010649f496d91f2826b049c15880950b02153488781351269080e04a809b096a128c258817b095623cc47885812826080c67b411d812a026c09382b105c6119414c88f3112a23742c08159020e0b7c883811d22561c744838852823b049c158874102390b7e09382b125fd0a6604a82991a92041c2a6957312724f443a04299824e0ac404a88b90d662272115c127056202544da893111da16042a681348213005404986750002128c258843d25c621641a3837126ee15da006c22b001a228c093867505b60c341f080830212254c4a886e7020e12ba084c083061a0422006c59d00020ddc09382b1002a3204049800d11c22254476815f0dd20bd448a84490cb61e9c3d092730f3a20ec91090dd05310036640858d024e0ac400884ab05be221c450895102b2020c08384492ae61d043f79221066e00344ab86e3025e17a44a642df824e19d416d82b102fe05f40af86e905ea1e8441d82df11620cec74083ab0202195c15743ab948a1a1a19dc675024e0ac422888a485bf057c374812705620b7c9378d4911550b7e0be8a448457232c33a84a3096215dc16f88f311c2049c158815f24221e94417817b038a13f4115433981064c22033c0672a590c9e231809501360b8c09382d3059a2284443892303a6231c6bc88e512110b5e04a8873031a21da14cd3cd2142438214bc2970d8109be333928484571b9404a8581002200542d2854d11c5071e1028f2282eb15dc16f4115937622343e58952811305840ac88b480cf02543d2882f123625d4227816e80a7026c67b4031889233fa006c7010ece0e1409e8559081e0cca000c001001a25b2000c053024e019c3fd82d912b60f84492894510fe00041c8815f024e0ac404a803103a21abc37792950ef61e549359233020a22c445a88bd08b208aa033c8a312ea21fc029895b00ce049c1588089061a0b3408a87a7051e014c4a2411582b2049c1588747022a23844a880830892480a08acc750106042648a8964811321fc00080950b0e0e440ac8003024e0ac40bf817b05b6251449289690dd2)) (q (ReplayFast.packedGroup 6 0xcdc2a1856902a611ac0a0846d009230ac60a8c2d03a6035450c40498d921b4421e811f0d4615a42ba811d066e11c41b0812502a611ac0a08443182e2cf40ea8049026d07560a9846b028232cc041813781aa286a092c54302a611ac0a0847114fe29dc54081d301aa274208fc11f03ae30da08fc46b08da11dc08f843f088a2a3a08fc46d08d611dc545844b15110476235846d023a047c092813708ee11342b48c46826f11b45364125887e11142238a8f0ad22a3208fc11d08d611b408f8447089a300208fc11d023e11ac092838f14dd0496235846d08e229ec21f8a78823f047ca068de4823f0f1c6f7411d8a8610f436886c908d611b423881d7186e1a9c2b482b103aa047c53f8a7715020e3c2bf811d05aa2f1208fc6d10d9210f40eb8c370d4e0ac42b4854308d611b4238811f0886057460a8137185a15fc5ea8bc50de211b42378c27024a20cc404847f080e210c617412588da11c460a857f0de216a208fc54303ae30dc36886c9087a1a9c2358569186615d459e846d18561074238846b182e15fc15886db02a60b541678bc71752049491d8c4d16de0de40e7811e83ab1b44364843d03ae30dc35385690aea1b6c0a9846b08de11842368471189e075459e82d5059e29fc60b8c2b185230cc5e38ba9020e15fc6be86f30cc231343d3879f024a073c3ce881116de109c1ef811e83af11ac23681d7280e29fa0ebc46b08da2d220eac46d293629a20e9c57f071e1bc48fd912125f1074604e857f0a9a45b20bac46b08de2afa0b8c647230d05be1e88da88277112c21f8b4a826f11b42389427182904d6007805e823f090c0c583b0823b058c5ea411988122b4208ac6f92579042e36a86c70b2a1644084c02f0c9d036e6648932818352a452e40a190ae1e7442a87e90b05027e76181fd1f0102162ae8567096d019e2af856f0ae101261c88393186500be2ff85f7096d00a637c856b135e16e2006cf191b3900060068095024e05ec000802905a60b340174029805200340d4801102f605f439140298052003404a817b009207f4763818d10de2502024c029001a00540bd817d0126395473781ab259900be491886f0fa62412014c001005e021409382b111f2237441b82c7112a04ec4708449020e1ba4913400182fa0254006802f0052005400080930932049c042828b05b605ec024818d10863cc414288f4809305f404a802f00520054000809309322522014c001001a02540bd817d112a07447928ecd03563d62000c00d024e0b4c00088a1012a05ec43787d311310006017812705a604ec0068095013600041bb82b105c605c40bd810500ce042c434809f00fe0284655922f0e821d143a180030f261fbc84e874d24f635e406080db03ae00a402487150f8e21bc7838909244206344a883471e7102863bf84491902254204fc0672926150c09382d30216221c006802f00020ac40bd856d12aa34144a98c8112a21124474808989fa3b4a033c00d0352128c2558067292643541534067820a00bc09382d3027602540428001056201fc10c808900ce271c2c685b72186316c27e86e10dfe27046f68dc1139211d41798114811301fc082812705620a3c52c87a6805f021409382b11122027c4b782cd0dd20a3c43c88710f4e1e840ad8747107602242a1949300fe00bc655409f813e021444881270562025400a817d10ea074443c830d058e222c438809310fa196c2248a451221027e00681a902f605f404f4085909a0214006809502f605f43fd8895113a0744792818d10de2262042c00d024e0ac400a817b05b20b543fd80930616021408281d310f2237446f80a125b239bc84e81ab0941021600681a9024e02540bd817d05b21fec042887510f2074404fcf2510de0b5a042c675024e0b6416a87fb010a1cf400a8093001a02540bd817d0136028424c8109013e0464763409f824e0b6433a809f0f3e44ac04a809b02f60474116885303b2160490d88f30ad23d0a08ec095023306344a441099caa48c473740a1812a026c00a8093001a05ec46e88df25b241dc0d68e6e810b0054049800d024e0ac404a817b0f4e021404d809f25b2020c0b78e6f124606ac177409f824e0ac408482ef0502258a042c7a70f32049c158809510ea21f404f8878801b049c1588095001a047444882d50ff60b6443e887910e221d40ad8105010a1e643d3809fa3e249aa042c11d001a22443fd88790e8e027c042824710de21da04fc11d001a224409382d910ea02543fd887903a205fc0be8f56810b05c408e800d1122049c16c887510e205f41588865002a024c16a887d02b602543fd887903a2041408f80a1013e046404287190f161d94386875302f604d409b93bf030e124412481751d4e09847964175823a049c006889105b221d404a87fb10f207440be869f1ed504de08e8127001a224416c8875012a1fec43c81d10a0d04d60bd817d0a86082c762893b04c2328c0c7411f823a049c006889110e21fec43c810505aa0b6443a816f012a074443e815b05c605fc0bd817d023e21dc09b8f271a2604d209bc09505c605ec0be817503aa04da0bac17b02fa33d41308d14823f0474093800d112221c43fd8879020a0b5416c887502de21f40ad809505c605fc0bd8cdf04ee222406f8467026d047608e800d012a026c00081270562005408f82d50ff6) (q (ReplayFast.packedGroup 6 0x40bc6d34799885e51723cbc42928411e566d7836e8f17188c30f84b6853f089c04a82eb03d60a7c4bd81548a7714ec1344781853e01dc661477f853e05523bdc6930d3609a21facc190d51010602083f48ef304fc0a880d68e9b1d343bc90450c6241023bcc62f0c66410a3b9c6cb0dba16d23b7c5710c991da60418a5c8ecb03cc07c81548e9b405c809862d201d1d2e39786cd09ad1d16334872e8e7f4d4c9ba47378316021c179827507ba12da397c5fd0e5b1bdc352472b8d9a1b0c32646d18e461b4452e472385820afc53a42d7824e02a416b8c848e3f1c7c16082bf15050b5e2c7920125860b5c687471f97960b1452f4719a1fe0afc1608a388e2b1f5c1cd470d8b62133c29a84ef096e0bcc38881c12346147a370c57105291b7e127825c8db71a541b846d789be1b22368c2c517851b2625f91008d7f00ac2708c8a81ab059406a4677806e01bc33b46bd88ee562235cc02f26a51a1e14b81a68cff4ff432884d50ae103f607e80f502a919de09380188847159c2ae8a01002501b60a2813901aa01b42c692c30b6e470c1b58cfb0222051c3b9932f05b6049c43143e58cf219fc7da412b900a20043f487ef07c60f9435a812b084504be083865b025d197e019937a86a30d4403e46558afe2e6a273c42f09cd18fe5de8b890506302a315c2e7074e0062308c9f9141e0a0c4fe460faa063f92303d2fb0945175e7788e95040e3ea22eac13f02a203522e4c50d010916462c889ea8b531b1436a85b8861f039c187827d09d614622c8c5911655166e7af8fd08b230e445994583a0ea3e7a2abc6d90d96193a091c5290245155603c8075066114965da8393177d14260f985092b05146e3b982da8457162411545098eee07cca4184a50fce1472283d1311f3113c6008800f0a16331a257c4af09e23acc0fe8f7c89e307fc1058e7c89cf14ec1aa44e59972147c27585c489c727ec5cf8391174113764ec839115b5136e4fc8391170106fe140818d037d12d6a6289fc896728445f4839118190a9615281f6860f14a418384c30b82439487044b185ce149413444af9cbe3c4c1028ed489472cdc597840716651106227844114d912860868018892b1634a314487829e55ac8c243f587ea4afa23cd0c308ef0d84691447185665362237c2e901ce0552236c165015205520dfc1bf0ed24422235c33f283901861968061284111a68b7853506dd119e0f5810d24fe42a2232c4cf210d118e37d845d090d1186228824288b300fc01d815482df007c0b7411f85d60ba408f808688ab1864209864e859719a416586a688a701dc0aa44278cba0af426d441faa12180a20ec4c7030500160028ce487d7001464443e1800a13c21efc0050c7d0f760028dc487b700146fc43bd800a15520f7c00503dd0ed60028c6087630014abe43ab800a555a1d3c005290d0e9600285d486e30014aba4341800a556a19ec00520f90cee00291e4866b0014ac94331800a4342193c0051a0d0c2e002865485e700142eb42df800a266216bc005252d00d600280348533001442f4297800a45ca14ac00513090a4e00290c4851f0014866428d800a4412135c00521a509a600286de82ab00140aa42438dc64fda118c1050cba04ba116c0050baa4702101c5710c9d013e1bc802d009e0e6a0bac00519ca0cc20b8c00502f61a3434a855f22e612da0a9c4bd046217ba068c4930681012601b817b00de0062002c049000a11ac23784171aa9001600286c90dae034407d864e809301240ba414f806e07049144049880201246ad846b0dae11b41a9845e82930e545754141894e127c28e411f971206345b3411d880e523c0c68b8481a301246ad846b08da17f422f400598da052400281b71a4a04746d28005029206dc692811d01a236e426581410092356c05e811f06d232920a0d3252a1a00b41d2411f829200140db8d25023a369400e80d11b72132c0c3875b0e621c9c08f82691ac21afc9eb8d9a823f36dc652826b06dd047606880050092356c1b2836306ae080c1218005029206dc00e84cb030e1d6c393936304924f5c6848c951b7e2a146de40d1829200140db822d24ea03446928dac81a300140a4927501a205c46b0811d04d23692068c14924ea0ed423586d7023e04740688ca4823f1afc35e4005829e050407f828d0c52318c0a980051ac2191c8e18cf319a6047c1e49524851b11ac36b80051ac21afca069514800b318c0a481bd000a13f40248d5b01a2324c1b28cd3074e04743178cf284ff02f487e426ba846345c4238da484d300140248d5b18ee06ec64f87550e26319c1b48db6848737bc6f18cc1150a38420a9d40d19c105266678c7302a6053c235846f028205241168d830486105a124c01d1941090ea068d81003a18a412186472386362c23c8d76848700746b0800503764a42118c817107108b60a78141080203fa115c55d0b71080e674849b0639076610592ca83af07fc6cc41d589da0cd20e9c4ef0a3905e629a869f042a15da0b7c0bd0d7104962038bfe823f17042e18ce1077a332a060c0c114e901260248125023e11ac23785fd082d049609281751aa904de1438b90824b01242fe811e823b35840bc93e91a55012608f843d0da21b24237846d0d4604741ac83b7009204946ff83c51b7104961e3816e80931b24368843d023e1a8c08e847106c2) (ReplayFast.packedGroup 6 0x7e40b280d5241e470c05291f505b626841868db482d7013c42f816a904b3ce479b834f1e4905ae41281f90e2a21dc0b5945102ca1de41d391b5014e33ac00c416b82ca032c675816b011a0b6c4bd82e702a922067ac8f971e623e542968f9290bf16c499a482590ee035467589a08fcf3a3c77581fd1eb91c562b4804f809e16da35fc1270bf61a922eac413292d153e51b8a2b050628ba28dc2db0a13092c1574487804a138424344e783fe082c7414487835e1b220dac1b50d7d0e6e12a882482d7015c25082da80db126c2538602809f153c285804f02d6163467888e6809f34f42a7956b0a22142c0fc85d5009e01c4697816b0d9e162467d835f124253da027c04f0a9e55ac0fc85d50b3a02e40b594431dda3bbc766834f112d013e2a7956b0baa21dc05c804f00da36c4243835b02d655141cd44878a9e144418e806d1a4648742a7956b10ee36c402780b9073505ae3f3854e819b0f3c92f406d809e139c284806d1a7a153cab585110a161bfc0fc88770baa167405c93171fa241e47b485b91f664b0c2c4808d069e3f641ad8cfb06be0e6c21b816b11d901b669e854f0a221bfc0fc88770baa03342438f691ac63f447a190790b723ecc2968fd900e233ec1af806d006a4cbc4e1885e8a13153cab5851103f221dc2ea806f0a11139e7f2804f8a9e55ac2ea88770172013c37f90c32096003c013921d1b6207fc28881f9110238cc79281ad063a479c7ae404f83fe153cab585110a161bfc0fc88770baa34f438a804f124601c4697817b02d642d4273833519f6263496194f706be10dc28d85dd055d248e05c81f90baa07fc38a804f06b64664697892903f24664697952e809f07fc38a854f0dfe07e42ea859d017216e4ab594430b3638cc44b8f61003a013c0db92d48e2b34f42a785110a161bfc0fc88770baa167405c8487262e16e4ab585892886166c792889729ee1c547b0807119f60d7c490c06d086e4cbc476d2d310bf217c28d439b9f8a24b4725434f86f20e6c1a78f0690ff11b48dd478995a60afc51947159b220de438a454fa38621fc77d88770f12480447684ef02d6153c477416b82d646ea2a7c92311da1e2490088772452009c6d88d3d230a13440a785d510fe167405c89610a9d161e05185870419153e7128e1f1c5a388c295854f1c520d7c7138379176a2b6c1438be691db21fc4768efa8a5b14b4490454f898a0f4433c854e924301a41bc93f91b2123b63c488ef10fe3b1c05c89212a6200ac4b0487f91da1e2490088772452003c675887e91db24944768789017223bc496c77d1e8524963c489212a6123b63c4920110ee33ac4769229001e21fa476c59d0baa21dcac18ceb0f12480449188ed124a02e4494c1ff1e4a23bc01581ad23cd24963c4953091db07fc05c814f11da3c94477802522721eb43d7870f0faa0e6c1bb921d0b3636447b0807110c60d52491c8970f1321dc2ea958303f21e242ea806f0b1e306ca7649218baa21dc675891f80ae20da479c8f3083606dc0d8895d1c5522a617484b70f160bcca2a45d583f2513c76088b50baa1bfcab585b902ca22a22eac1f91d821754a278d3710ee11b448ed58327d6035248ccacb29b22b8a48bcacb07422b8a488c6410dfe05f49ca84b1077a14f4567447195962b8c2388ac4921f1bfc3f893670b6a1934484c589005d241e73482051dbd241656f8add08062b8a47ccc9b1ac6082c66248f59cb63e62479cea711e6081476748f39cb207fc73b48f199c63aaa477d4fd1f8923967748fb11c7a06ec47248ed9a1a358c0ff8cc491d701dc0f9858f18350aeeabf81f085670acc5e182bb172d23a637c86a485670b041598ba691cf52148da48e59dd23ec471e8fa50982007492048e3a2761b4246fcee91a4a3e8a46ecd0d03f63312466cee703f63d62205d31b0816081c1008ecc8bb7176c12e48b983f24e6c45c48c79f1e3a2c1038ee6916b216c7748e8d04163eca43bc877116922fe77a8d251f7d22f67738d251f2122e6686931d193522de13d88a70d8a1b5484948b580ba034a459c5330ecd22c61798a00915750d40a58766914f1e2c13d48a58f16490a450cd2f06d922762b482da913303ec0e14895820a22ca448c077248d223e12a8e0a911b0ecc67d488b88ae5082444c7050641221e2a084b690f721ec0e1488580ee07d2441c4cf10cd22063c4849d0a1121fe4d2887d934246d231dc6eb0c75133626484cd1c6a3c8a43dc4ef067921e6a2f801890ef059402e94510ef20e9ca2f89948d370a0c5a741798a6a2cec0bc85710d36193a349c4cf2052536c34d8693075521d636a86c70c9d21ce27695848f8b0b9c134828d851a1f12438c6d9029a0ff2436c541067d219633682ae8eff1b3443241ef8efe07ba3c0c7770f024e6c052815490d315c4325486787ba15da150c53d054121962a0878a90bf19cc93448598df216d242ac617034d21362b7855f0f1520de0468018905718bc9664827a1b24b42150c2a103e1209615782da90430d2c3b3481f8dfe327240ec6c3125d205e14e82ae902b0014199481388b2067a1bfc60d06fd1fe63c58268853b1b3414e827a8feb00ec0d247d7801e306a14dc2db0536490a3e8c6f706691f2e2c78227012a0bac37f857104d11f1e29887c58cda12da310cc7f0c4212da3e0c5fb26a51efe9ef85408f77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c10e408b82fe022c00848b18dfe05fc2d788b0915316bc2d884ef115123ae13b827d02fe1e2a473d445163523961d283fa91c72bbc55d8acc91c30b64397489383d2087a3f8c5fb0c9d0886110809100211dce46589de84431fc43b980111126049c41b822123860dbc03d89a48213142c37f8c530211236e04381ab1989224e3b991c3002220dc10f87730e22466444948d794622ba41618aca91a729941428a4e91a303a497d86d9076123264648ac305860ad456448c9947228b451748afa5620482451c11f15c5224e16693c706dd221ea4e800f28fd21fe5e08409176d07f60fe914c90fb0ad45d34877931a221a0c6cacb16ae06345bd486d97b223a208ec11d10d32da40c68b8c90c7004404894c0906f15b4008482594a20b0c5bd47f1a91a00423b9d24b00211cfe59b86a996420a0c587401190ee0042310d45f10f911de60c826885af145ca0182d728061be43b993670fe21cfc14c85fa88db10bc4c682688153188413440578dfe1fc2008c011153606a402b846d015213bc67384768b3f339c0b2887e8153015c0d4846d265e02a4008952b0a82039c13e84e51cf2458c36a84cf232a105a23bc18b010e0594961887e869f1be435440a982ca06a41a7846d0a1602a42c791ba8153015c0d4834f08da142c673916308ee48040548911019d11de236850b069e06a40b291ba88db015c9a0434f80ae24340088cb9108620941a7850b02ca015c06994512a2e0e9ca528018869f015c3b841fd8d9a188207ac57110d21a34134405780ae05940d4834f08da03d40a795832aee480405488eb08dd03d60d4834f02ca015c9c280f501ce05ec4d0801908de0e9c69b40f583520d3c0fe956302ca015c23b846d265e00440d28541106e13dc07a859f1f3111b60d4834f03fa4e1402b86ff2192142c0a7957719ce480423683350a7a23aa23bc4772b1120de0d4938500ae06940cf84a5240223ac236434f802246641a786d5106d0d3e1a780fb26d90d3e07d85071da6015c1a78863209606a4ac18ceb0022128c2cf86c521260cfa431c1a900ae05946758d231892483a41bd32f0b8a1f4a23bd20f08ee16da1a7d199008e06a400894691972210c76984fd069d1f4e5878b030fa62c82412c09511b61f4c47047d596222c8c3e98b048f5f3ba46e88fa28efb056c17b4715857a2c52086c10d1ef11c365968b3308122cda35ec2b5163d1ae633488e88d031be46af85690d9e1aa233bcb39058628ea178c6ef05e1181e366886c8b3f100430345658ba626322a0cb0d164e0a04589444186be1502211c401080e269c550434f96422a6c5818b33037e2c3a186cb2129b22cca16bc5650c2e135a15cc5890b161ae2157c18b03420a5e0438296836b17a42cf40b9888a2d1a027cb990572297a008c04f0ad20c34008913b009e06d415782d71a861b4405c42d78b62133c8cc84ef05ad02e600882af061a013c1b38fa31f523ba443b859d017248047ad834f1c7a02e46d8877d1e650abe1868011024e247a0dac30d009e0abc0da8d43084646641868011009e167405c86bd11c906d6157801110ee167405c92012a32108c7748e3d11ca130400e8db1036a3cca157c01122761b44186804f08820d9c0089201024e21dc2ce8d2d1f460abc01b95332ac602341b4886302863eba157cee9055e5462220c30d0022013c6a1867723310d3e1b08fa5069e3e9a186c0d30e2a0c34211c01111c50c360278569009e004420585351172049c43b81f90ace0c342d885af0e1a466412088ed12390c36008804f1a6e16747d8881d061a3e942118fa306b20d8c9b78faf0872050a211c4df1dd23a3401086c90372231a186c011009e21dc2ce80b91b92558c7d88fa91dd20c347d1835906c633e47d7953b01950c366ce84870f5e3ccc3ea93e72b110abe2438f3282871a0406ac44114ea110c60340cb95d22b8c2278a3080fb050c03e897c8147028c9ce401181aa1bfc99a8010802b113c534401181aa032c158804f0a8621dc0fc856928d2108c0bd80110ee2234c46b88c902c60b6c449830d089e49bc4684011809e15a4a3486ff12d6004400a84ab03f24eac69e82db061a5574027856910ee117c15795508847013c06580d50aba1bfc2b384228f031b9c8e344238ede17dc21140138dfe353400984d50c9903569bb80d48b0f0b6c1ecc24b248503561ec80d528a24b0c0fc804f0ad20b6c173836926de0d84691816510ee055405382ae8a1310048929510853b0b6c14e850888f30dc430143b18762561425b43d981aa015c027836926de0d84691887726ee0abe1588837012a21bc4b488cb1216256c4a2818d0b0d07f62c7954281ab513c02781651a6e22e423680cb1a9a21dc99781fd01aa204a0fec0cb1a9a17140fc944f009e059469b88b908da1e0443b8e5b259905ae74f8efd03fa3daa06ac04f0ad207e413d824b05b5032e158804f0a8621dc0fc859d0172133c2d885af02d6032c06992c328a20d841b485690aba11e4473936f11da05f40bd817f012a518449382af0cae25a4465890b114625d46e6818d1049032e0b5850b009e16bc2d884cf03f20354065871506c20da42ae8479269e471447382e70d6223b43d5822d01f622bc7f08ff11fd63f541ec8fce91db15c425848e7a66a0b6a42fcef11e7606ac7cb40d5809e16c499a871502d6) (ReplayFast.packedGroup 6 0x18646c68455027e1744236938683fb022c00885bd0a2255ac6978a4e83ab1b3430a87d28117148404582a1053a083400891db03aa269c21184cf053a2a2c27241d580221c24150808b041a07f40ea84238f5e54448a741d5853a476c85a80110b5e0d843b3941f03aa396c44041fd811616bc2d884cf01d24494439813f00220004042855d03f9022e29082a1053a08342ce91db0116167c7608aa51552108c7b28ff51dea256474b459f85420a748ed808b134e0044000820d01262a2c03885c50daa1dfc26895110b3d256629587ea921b24345528aa915322a545508283080e3e62486d51122b5022e150829d23b642d4384808a85430a8429048a982fa0a7406787ffa2c601bc4bd42a1853a083400885bd0ffe133c8c8939b0b62461427584ed064e42fc97d82a12a2224ec3d747ff802216f41068a9b1c2a4cfa3d7caa515522a844e9840719a107f61d281fc8e13059c384459f9e7a3bd47fb8f991c8a0ab60159362853b04f48e4429b93aa2782106d341151a10c40bd84ef19ce03fc09e820d099e496428e86ff0536476c52b85ad11510a6e29a8108841b10c42778ce701fe04f43b6890d0b3e062c5138a8d10862aec547851d09a2134c812829b2152295c91491a30fa2507c544829d055a0834541895885372a3421884ef15761474268902509a62a3c421876d121a167c31485bd0f5e28543ff861b0fa20a6a50aca27151228542c147af88622aec3b6890d09de167c67385bd151a147426884d3116a1ffc45a8a27108637c44c58a8316321eba3ffc43109de2a34421818b14361ffa55dc43109de339c07f813d151a1bfc55d91db03422b0e8d1861b04b2193a55dc76d121a10c4277859f151a2b0c55d8a8d158610c437f890d0316210c1f5902508aa0cd43ff4ac3886213bc67380ff027a2a2c2888a270c5224345448583234642d42c783eb063a285255dc58d0b2229ea3ffcb2116662c3c597828124ba1ffa547c87509a2518a546d3410a42289c21884ef230a339c8c884d109a603fc09e8a8b0e1a289c2c18a89210a18c450a4a8b8022507c2de91db2451083659f8b23160a27b459e8b19013616041064a8984aa22d2541d1d5036e3bf41e78eea95033b6c73182051e350d4673d801906a212da513ca271f3129fe1c580b3245129ee7788e41036e3e5a53cd1511f2d29de19384b689eb39e41968cfd09ea09f213ccae513b22b8c065910f15d1010613c804104ed299605e89d894af13bc65e4a4f863a0dba522c00f0226116251ec5f3005d28e626981d2945f515485a4a2d9c9638841058e16942b421448583cf129245042e18ee5036e38e20e3ce6b038e3b8a397c4d10c7a190c2fe88668be714e429e829282f305f40bc43538e5e1b341a945ed84b621d450a44918be612442f64a2b8a9a1b946a44a279c8a06dc77a4a2588b248a250dc7632556015250cc58123d128564b884cf0aee1474275877a93f326ac1c249db95ea0e544f041eb83d600624e0c9c1173a0af45ed4953895a254a4aacbc10a062efa2c5c58b12aa2f2c15e8b9893a32ba41618a3080630e7c01849c9976e2fd41618a688b17255416182b517550e3e2c5838f144a0e4c611438f871e0e5450a47b1894a45d43d849c7871e3c3a4e2c3cf078640d238fc71f16822c8c1618a3c9383296c53249bd929e2b9a244c3650911162e5138c4b0722309227dc58b09f526ee36c86cb0ca526de3808bea936b1b64365864c93672a6c59b8503166926c626a83dd0d1a15da4cccee91bd63e8a4cbc6f70c9926564b38d9c8a7714dc29d496583f22592214c429076d25a64b489ec8b5b0ba430d83dc876316b41d8498f8dee1dba3fcc2e90ff1262e7c88ee712b237424c4cdfb2641261e1518985a7e2094a356d1d922ba1ab24c1c61b12392526012894888d3129424e846892fb188c916497591923eb24b8c4a5093a14724b7c02f10e925ae226844b14e9192e36686c30c9525a659e8395167d259e873942892cb34bc760479786de1e5c1ba4963878a41aa4aec2c3172d256e0dc8ef692af557c4ab8fbf07a23fc24acd1eb1f4103d637b80f492af0f3c1e68fc092ab295c54182b714bd14b66868d390a5a34fa0d7cf3f1ff206bc77b4953893e15da4a8c6771641253e78f94df1f3a18b47d0494da09a4e9c78b414993b62bb44ed8ced0291252e4d5838a840f3a6c77c82071f6125260118e54928b4c144d149419dd24e9c7d14837906e4e9c7db8fb91e6a3eec2968f5c927f3e4449ed3a71dcd24ee77a8e97040e3eb2030c4a700c112c637f84b082e315bc0b84939857e34c2050c445014117961c785e4926b249c6424933924e31c22e4c8630b91075e26381d686031bbc1804931a6f2315a497c625136506564938194925b249c4c448db91b634a2233c15d225d02b6056846685971bf416541198dda0462042c863010924a61c991fa90c7218c0004927a3c6000214bc18b052d24960ac922692470afc7404921888e38122f3c6eb0bcd1fae10587ea923f0af4ac0491da88a0062488c1271379242e7758fc504163a3a453cef5274e3efa43bc5c31c0d20de7768eef1d8e3bc42968ecc8fa700440008876850b3cd40d58eea826f04dc5be8285179111a625684688117396c96a87d315350046008809101150886453817b04ed022e41b944f011608842d4827a91db)) (q (ReplayFast.packedGroup 6 0x3cf47fb8f8d1f7e3fa4130878c8acb079ca5d455184b611b410e45098022000426e80570a220a8421889051f310aae4328213055507ee2c58bb1081207ea26ec29d217e4ddc00d85091cb6560c8c08255043a1374112454192f63332284cf9908623852129c25304b913d628880110002015c37f956b0b5216e485a94550aca193a26ec21318aa4f4a203c58f12610c5672d89a7157d09e629490a2849352ac1a2420d8812100c51042078aa206120fdca5b1381033e810862d2045006e00d80cf26822a6a07fc5411c61006e00d80cf0eda0a740b480ff08de0394abb84311535033e06791f50035033e06781fb2682096c4de41fb80362224290416393b2020c518411795ca153457440cf8036452c3b6829d02d211bc08b80cf02c6231c9a0893b040e153c3198ad713c20afc0418e8c82c7006c0b481270bca22242318c38822f0a743b6801b02d211bc8a5812709ba396c4668f8e81eb562427a408da5a23152027d4f70b7a22d200dc20d0036045c2a18279009e19442f08407011a2a9454c86f502c62fe45558a290586113c92b87db154609643e18a96811b006c02786510bfa049c07a8011022e006c027865109aa2cec046840a81eb006c027865104b6045c00d804f0ca213546d5829503f600042af80f483f7045c00d804f0ca213543148279053a083438c8fb11c7a3ba400e84c122ce3e940fd94db12a624d46d882491e6507ee000855d0cfd013e027820d155209e454c8aa50eda28a454f844d0232200c40687430f52465c54b91091ade0a0c555933d1529013e0fd804f0a12045c00d829d041a1a8434f80cf06ce167a0fdc20d009e458c074951111523eb47b281fb1de902360b2808c809f045c284804f0d3e0ac413c801b041a0c544a78af5146e2b5c57789e10ee62be22cfc94f12ae2bba027c50904f2045c00d820d009e039c18a859f09aa09642af8220809f09e400d820d009e167c18ac5090ad2045a027c0010a1209e408b8295041a1db434a868d09aa1a7412c82ab0abe0c54a888f991fe23eb455e854f089a0afc027431581d202a41d886d5062a2b62284c279041a14248b180e701d2544447a45098b9e09e400d820d0e4a14222e7c279022e006c10687190a121d3426a93a30c0617348a695111f59142638c8af5146e278456b8afd0106113c457930c84f34d9400d8279080f096c328427985f64d941588167022e150c106850915ce2b8c0658a3115d22b740ae85ce822f006c203865104b6045c0b2829d019e049c046c08d13bd045e203801b0ca2096c2038843022e000400d820d0bca1d2c13c45e5a9ee137445a4407880e179445485ec8bcb179400d820d0dfa1c9455446fd880e045c00085e50562006c14e820d0eda1bf43bf846f02ae1e2457a8ad7146e2be44f089db0dea4c3449c80830f4e04b452c47898f1213746ed8633267d1e268ad863329fd1dfe15888d50a9e2af412d894f15ae27845778773889a362237ec5830b7a4b52203c5e5022e006c14e820d224e46d42034655a2b22aaa203c167222a1bf432a8aa515522a9c5148aa1080e274a32ac6550e4b096c4a74407880e558440187430e4a0bec555472582ba113c4c094088cab2bd451b8af913c2363c57e45e5822e08343b693650bca53dc5528aa914522a642f6827922be2a5c54f8409233d17b6106916301ce03a448645e5a6ca049c08b801b041a137445a8aa5155228a49e18bd3129e178454f8409089a1f847fa8e9703b23bd22cfc94f15ea27845778ad7146e2be422682bf1b1113763ff85bc83fb137457141d58b1a0044ad38092822f006c2db408b9ee6246200dc29d236a022c0ea801b022e210c14a820d0eda07f400086550a8613f42cf85ed0815167e5528aa713a628a413c8c1f0886353c55141fd853a0d845478766822f006c0ea808b052a0a7410681fd1086033c00086550292150c27e859f105a2a9c4e98a9d153217945148c1f022e1d2232ac4cf0a6a2cec2b886f70c9e26c419385fa83fb0a748da81d5003608340a4836706d23eec7f08ef11fbe0f2c92f401b83aa022c27e829d041a07f4421801b23b219540678ec1154a2a9c4e98a9915260e540b085811236504c41988350e7a1ea46ca9211022e28a232ac29d236a022c0ea801b01262a3cad3401b8116210c0fe81d509fa0a741068655019e3b040a48aa5154e274c54e8a990bca1bc40b0857f013a474c3f2801b0b56422c41988350f9e1ea4494921127ae1c946484655841a19540b2808d0ee5195610681d50292022c421807f03fa13f42cf88970bcb2a9c4e985e51539186626481c683fb0a7445485bd011607540fe820d0caa126c24e84d3151e18641c587098666553c87546198292186232ac8a90b7a075410686550e1234bc0e992f48e13083404581d511520a742de8655151e1474276838c8cab05243078a9a8c33183c77892cb1f75167e5528af314662b4c3c4865515d511b60be8a3c83fb0754045820d01d2449c30c887322c616f428e84d10c9e1bdc0fe8279954a2a6455389d31452565c55541fd90b609e20eac08b03aa0044000855d021107560458295041a07f40ea44238dfe2b0a0eac511084607546eb44238022000443a85f713190a5609f814d01fd075642180110002142c288809300e2075454d84b1052a0b6ca7b42a18022000437f80e9224a) (q (ReplayFast.packedGroup 6 0x2b842218a309507497c77d4a5b83fe3a1a1b5d54106d5257e4af8ef893e3237469649ef83224bd22f2c5e51d1d279e7df925f1de904ce4f889e913de04cc4f343c587a20f147f7423da3b61fd411e49e19c7e02f47474781858a1e024c3c4d508f10a7e14f88e28a5b021c2968d4692db34d4aa448f99fc63bc40dc8f9691731b5485447fb852e069a0cec19d12391f664f08fe08cdb3fac1e48ffc83a31b940e842ab8cda0aaa338c077130d159633885648a731ba4ab644ab917223e202bc4ab00ad08e629c82388c570004008896c81c31bc407046078daa181a009c0130b6d04be224812e82ff05fc315473782fe1cda0e8c39303a115863fd85608f17049c3ec46bf8dee1afa391cb7f157919de39186768af715ec2be880e80fb1e2c03e4935926a3e8a17cd1af05f21b1c9b54a599de234947dd4a53a06634947824a3d8be23f72031cf911d163d6471d8fa100c63e5a29ac53528a649da51bd18b0a6a514a4dccea324be396211cc23927d5187e0c88e78894f129c30f9454933b23144ce90a880fb01f44dc4a3399761eb220dc6c50835288e0738a218f1626e2067c0cf203d287e0a886dd0ecd16563b383870b2a0cca50dc03700bd24b61c48db1125928564e78a710726299a4f0ce47017a3a624edd0ab1d35269e0c989a69197064c4d1481b9346069a1e3cfe71fc20f1c7ee42a7854e232a25fc4bf10352756026838a8877043c21d482180320134410423b84764ee2197c3d124bd068e52281a28477476411d40b1aa9e02c405a832e84370d8410d423b8476562424d8ad493a70cfc97d49c590e6015481440b7807a02da4e0c68d0d2a0eaa3edc7db0031269e11b89a29333170c744498b938a40ea4b1cfa31f6a26641e78fac92bb2fcc56e850317e125667de8fc7078e3f024a8d3a71f8d24d61e48faa925b0e1c1c280b32a6524a61f483b8921b4b2c7db48f39dfa4b2c7e3423ba3b2562449694dd047523967788fe303763902471c8c5215123560a188d39dee4b2c7e048cd9dee3fe40dd8e468bab231411d40c1818217544ae828b057a0302457cbbf18220b0c53844c993b22b941ca8ae280c7132403148a9a7161242446c03b071521f6539840514d51e36632887e8db325fc353416f942230441c98be880c7018c0b744a997ea29a42248bec858f0b1c25445d590fa2f0a1dfcf09274e40e2163c3bf0baa0f4416345d5877e258c82c45cf81d20fec2a9c6c50aa512a671784a920b60f0483645538d9a1b54054422da3825164116441b8d9a1b5436c80a8858f0f1c82842a984960f6436682a881bb173c2a9402980520374150c01100020ae48644241858e310206ec2410ada0372120c0290a2e0a84323850b01ba14442a88431082a10049bb878c81bb0044014851708364ddc2d7801b0c8200042588241082a104c200850b197210c42b485d501ba22e454d40dd802200042d784b126ee144428585170dfe09a421780dd05b6102a2eac36104920e143ff441b911a00a428b801b0c8e1bfc2dc90c321e617541b78d2f0862106c54d447188e22a6a446c0290a2e006c20a86ff002210c42dc90c321e62a6c0fe9443112d10ee217843a8a9f22342a74137826e238a432cbe705062e0241ac00f1985121e537839114cd00a6014924b090d167e2728e5a890f00a400880010b6e159c2ae84e5005220d42cf802903964ddc41a80110b3a1dc44328e6f1d1e3a6c2438e54911b234c143828114a52206528828314e5219607f829b0106153a19cc1610671058e0b18a9a906b20d42b680290396006c008809301f203cca44877f0d9616ea41ac0290b6d1ffe5658ae915c6276454d910d15b507667cf8f911dce0764745417592fe1a92002c00502aa05d405780188fcb1be448885b88fc33a347d480bd1c790fd637c83f48fb725ec02244e58f161712014c1c309ca15b415084010b5217140088001005210c49bb87af95962b9c55c8ae914620dfc56e478d9596235c0658e8489cb070c21893770022006c07c80f3080e18643bf878d099e139472d88bc8f1b070c218836f0f1a259449f478da6ee16a41b785c512ca38c2394c44d1869114e03984528c3334cc6928cc48837106c3f684af11e6007c9eb87290f6e367430c831683df4fac0f7478981e61dfe1d380928ee70acc15bcb21162e0adc59c47698da22542340c45d0d010fd6008800107e9037654a8aab152e2a7c55180dd15411c963b489fc8e334c3c818867d20551b267da8fb30cf23eba0d8cf33036238f2076c0ed0d91176e2ed82528dfb14ac18a45e59a4a3952100ce8b1eb208047c7459f9e8a16742f2859e8d9302cca57460393ae272c16189e28bdb0044000888d131917967c88f311aca3e722cfc59f1d4912d625a8bbc8b9f435c18b407d829601f22cfce191d46007c73884e11d4a1b2475142a1854216da2c5c40515bd1546008800112fe2e52150c889054114265708a311596245457444f59b46406a211c873096e0cfc4724315898e317c0c442a1854213d48e1831483f707ec7c7420da106083450f840514450c569bb801b03f2108c26885091cb6137418a88a68a13006c0fc898a89bb163c4a24423a30a0a868e182a0876b410c81b83c920790a86008800109ba015c28882a10eda108c2848109095a45a421889050b121bfc3148295003615448128565076a) (ReplayFast.packedGroup 6 0x544365867d06ca50046a387671aae19e41c7413f8d9604fc24442958dba1b2c2dd8559023a0a522acc087031603ec175d1c300510a5636e86cb0b71036e6948719052a036c12d8259010e0b9c17482e51a4e34b41308ab5156d0a5617582950ab20bac38c8ac910e2354446d91f5120915661758d510e321b2c09f8295159221c446d85592a210bae38c86d30d960bac07d91c30c8e1a8c2904873810e062c44c47198e3206a48e186188e334f64043413b8e32405c8088679202902e609d80b9169921b60cc84e48ab713542ad89c0906b133ca6d852d0a31204e38291bc8f03017400082df13bd19be1c28239070d154e76087d48a5b19243208882821f043c1dd45078942457a23cc24d094d04ae201839f087e04ac8d044758dde0a1c9304423824e17f4436439b92b21d2a163d0db0ea61ee429480650686486c20c8d72823b15b408e414da5a24c84446411d858e0e6c08e85b10b5e133c00880010b9215741d2814d0aa6108c1fb414d873605341b18355835228a445f414d873616bc2d8811d0b920dc428b81a9029a470c4ab42c78736143408e85b10b5e133c00880010a6612dc1d282c722ba34bc03d899b015202c4990835d0cde0d52163c4cf073604742d785b1002200042868533096e0e941b883590a2e0d741b082c708ea173c0a64475a29e2cb21cdc56d002204742ae81470b6216bc000839b14020dc4812439b8022006c444811d0aba051c2b491c30b6216bc2678001230a31ec6ee847911a245a40a6828f0cae150c1cd88130a0e058a1cdcb2d140a2fd45f78a6902c2113c3c0428f826a024a0a6c889157d051e2d884cf00220004147832718a6147a08fd577106a295a08ec56d028e351c2d8813f0ab235442d78011023a142c08f814d143e228c23a835d1aad05368e28ad6823f351c9cd8151071607f408f814d08ea355a0a6c35d0a5904760a385b1027e15646a88087029a0ba4175919110e6544408e811e828f16c409f85591aa21b4c0a382e50a2e15b49cd870d11ba34b42b4839a884713b412488ab08452b5e2b6801a95ab14340e64ad381de08ea568c4d127dd2b3e290918500512b36265801d036e061a564c05d28952b0e0e08abd806e017a3c4c0f900ba1e2255dc73121d1037626280dc95734eac9d68d2081fb01e407e4aab8cba0af46e64a77a40a452213cc5a104f1256609386f70a1e14540ba46978d8a3172347c6970d1e0dc453b46378dde18da351c2e9055e00a20d6c02b035a26c2103c4c7040d19b63518aab0cca198c5b842a7854e05521e2c959078a19b2555c72b0d452aa6010801d1c2d17ae26585eb030d2a9e6ac86330c623c82552d169058d2a8e0e6801a8db71a744c3455b8df21344346855b0b5e1b6c53b4aa1a5ea55e254fc10723c128f67dd8fe7147a3a52292c52513f91f463e886630cca2dc40b64a8f981230d45df43af875e473c9594a8d9dba35ba543d4cd123529f610a8b3a8fe31bdc033855f0fe1279e778925f1f75107e268841e92af255c4f340c3a13e030a531c00f00bf017402f4a61899e1b8481448b9a1960fec45c93b8946f016c3b64a298a2e2afc2008888937700840c249b1803a43d24d2ca0f010629ca446d3b9111a069a4d0cb3513d60e54599497d9a4a3f0a460cbdd0726281243dc2e105ba2dea43cce551c2e06ec74d48698df611742b786d88e5b2ba456e844515c11c567bf925125291a2e3b48a3729f5192e0938a7d0c96019c396467d86ce54d232acbbd057e29ba2abca6114c50fb65398bc1180a245460943e5815a0062153c3ed22d106fe33e83e52005063e7fd867b1ff9063638a8b2882cb13840c740a58d8e1b3c352405d82ca004405282a70d9635442ac868b09fa1954023805d238605042908d330aae134484387ab22d2241404382e905d60b94451818d037e100c1e08b85050235fa345c165014a0a9c36585591aa2004432a804700ba26ec70a808705d20bac17288a310d2102443c42a78caa0044153805d118205944d289a10d1506fe5f78b61170606fc5db468b8d160cc2153c65500ba21ec1988165054e1a2c4d2495d84ee25f4921487b854e268243ccadd176e2d844ae8bef037e2e0a409ca871d1d1f563ea8a9e8ef319a437d86a48cab0294a85463b95be1014573433387c20cca152c42d08bd034e8bf863a814b029404880fb01a5045e5c18281176d01de03b892b0a7a0a9206bca3114e6140c53840ab8a56367a052c0fb0149029e5d690d8814b10040b28011022e105442180d70ef2446c96180a5014e02ac4e191a310f2204c2188a8e8c4321ec0e641178c42034c03f840102ca004454682e505fe4cac99a911d0d8a0ac406b911b2586029c05589b1102610c408b8a29154a46a432a4a8da586059488d86210ef2514406b80a5014e270c5468813086202ac20080110f5e4d5c5474a9da4ea097254ccbb717060a0c5f94a9798262f0c1418b8e938f2cb45878b21166e28ec1bf8b38899b1334788417b82f6010c00c4117822e28c45728adb15c605744e34a95977e53646044a3f9b2e28fc5a34a93967a53645914a6397a2298a1ffc41b07fd2a3e592808a8a6b14d459d4a8d84ee09ec27b91ba9363029448e46c38d9a1b0c4d84a8b95162b8a483d2d1039119be9ae915d03ea19bc21944e79c6e241c2738e36821b4e84086939e9517)))) (q (q (ReplayFast.packedGroup 6 0x193432785e3235626442888a0123861e243b2898d053214ec1ee892b085e50da066c0cd01f639ec02e8cb9019a05b4277814f031a00dc073800110ea03dc33788e2831b021c02e80010bfe00bc2f987f082db468c0b682590ca105b607d80cd819a01743b5861b07b2091400d840102da135c3b98f8f1f6238f40de84c908e105b6043876b2346033400d8413077232e4968840100ba186c1ec824501ce13bc3238a3912e21474a8e864901f21e244c88a8902aa22140b681a319521dcc7da89350d7905b635688e3140642b40b640cda3460964066416d8bae0adc7d440cd8c3606a465c876b07b239ec12f862902da0334328841325a21dcc7c78fb51f623e9414484bd0f22206444e80fb1c7903363b58e7b02da06a430d83d9238610ec0c682b31f5a3ba47da80cd1f45063651d818d12c510ee043876b197201740008e7b16e214540b681990c36336c12291a3082614b4324878922d22a2429d8b390876117c0c7476b84aa468a35ec9691525063635e818c8b2719a447044f78b2625ba0cec4f703391d3e4aa8aca85cf021c173428d8d9a0a3238fc08701ee0b7a36cc7070db919be04384530031182646589308bf748fc0c886d5126116ce18f94ca88ef15ac9b384768b5b4d8400c4477810e15ac37c84770b6905d6043850d0172004400086f9053205d2151c3572b2105fe151803502fd131604384cf0c8618f428783dd0bf6219a254c4ad021231ea183d3211a5e19ba171c58d264229fa14fc29f0e9e31e2124c4c50ed61e120b6c1270dee05b44ac85ad16e1081604386d880074d5c5fa8a690ef205a4254927908ae10f402e8003224628145db820517d9000e0b484a924f2115c5f68a690ef205a42549279087a2224208870523ea4d5c02e83070e3e000c12482058dd20812124c779176d081608389231659000e32d82e3000628744fa8a1713da27fc371860b02b635bc48a92730f4e1e7c10285430f3a44ac4089221252a15e419b8a13049216ca183c77905c629a40b484a924f210f444484110b3a47d402e800303f2316c2bc8609143a27fc0ad83068c13000c0ac8bb717e60c1e371865b058635bc93987a70f3e1e843ce8811107648845d9860b0c1221ac4c98306849309247064779a6ee12a625483f485c70b741718b58895347d49ab805d17ea29a45f98bf10dc6230464084a917da041c5158b2d17ae2edc4e4892487eb017450240d79366035c041816307ea269230cc2d10ef112ae02d84a085d3064c2ea42e5802239fa0d9c4c709823ffa06dc31d093e4e3a043cd29010e35748e18618810f13f40d98d270c32021c0c582e905ca036c12c8255038a12ac4da80ff075208920d9c61924ea021c13081b309fa062c1748d69136a18bc0e28ac091a3016c00c461991b61862295c52b01b922ae2778a2e91470c9c329477d8de61df244ec62f037a4f22443c04d070d17b62f694b287eb140c50642338b0208ca0bac3f50a261a3c0ba4883925a280a33fc11d0cfd1e662fe87988a0f049c283478981b61e22439c86f144521c62238a9e87eb02e41fa485580ba16f2135c0db04d520c638290c28feb08dc44340e182c203821d8c871076105e610a81788fe3249c4ce47eb823a27123bfc0db0efd17b62c685ec849313b41244175824e05d23e3c1110ce652ea3e2c45d285d1e6616c839a8e9b1c0432989b710a91cde2278d6715561e6c4018543039e1d0c834821e8e33065c00c46dd8b7602e42dc46db8a2e0ae236cc45303e51b4e2b783ab064e1fc2365c74d134a3a82364c3ef01611a8ea8781cc8d0f392405e8fe28cfb19f437686ef177919f660586f5178117265de8395177d120666c916519a90cfe0de863322cd0c960db89b085cf0ef400d429f8982168485987ea84ff1f5c02f41efa7ca07ca0d6c4c1035904ce0e28297294502e60998369017104ce08e88730b5e16c419285c9026616bc2d8851701721b6c12e41338022000408e85b10b5e143428b80b9095a1b6c26786a10266105c173845e826715b405c86a1023a145c2d785b10db60d8c200850d099e06a40088001090204cc17f87c70ff2226407980fb03de231414f41ef83de1a1c0139133138e29642f287e704fe349471042e78c3a1e62099c83105b502e68e18011000204742d885af0a2e19f4099800f104217240d480b9074a412c17386cd2a290b9e0d4867d026602e42ae8517099e16bc2d8811d00220004054841681730044000800f0b5e20842b4856d05ca0b9c3698d3327364bbc05c82db13e102e600885911fc2337405c925e826715742b68011012604cc00880010a1a133c33e85170b5e16c408e841722ee0cfc3e2889c82670044000850d099e12dc33e85170b5e16c408e8133085e105c19f83b3125610da099c01100021434267867d023a145c2d785b1082e0cfc3e281f50ad216c433e811d22ee10042a18011081628ec51f813301f61f6233ec5b104d915664d283ec897f436439b8e78864b0bcc2e440d18f721c3c016837901a20c92244c14b04f61fd21ffc97907fd08fe8ed823f15aa069a0dfc5170c92143c36c8834831f1b240df818e81d703ac13b42959e6638f40158294871f3e3c7d58fad1f463ccc7d883c109c218cc25f42959c7a3ecc7d18151898a014209fc6ff0c9d036e46d861900ba04fc14a80db06b635a418986d30dba) (ReplayFast.packedGroup 6 0x93e00880010b1226342c6958907fe15ac1d985ec830f03d407980f9067a144c008800108221e2462d81e7244a1b54367898d030e0edc2ef824f097a006211fc8e30a7503be0cb80ef21b20cf44e140f5a38603d428b8513038202e428681a9002200043b6829d26ee08fc10f8ec103b21cfc0cb8350847f4ddc8e180f50a2e02e411f933f0b0622d44858a29249e2a6412d83cf210908fe11f81c126ee145c14e876d238603d405c81a903b22cdc0d486a908de05a438694e6847f07049bb91c301ea145c05c850d035207e4112823f06aa2a6412d89a7099a069c8ea802711e601449b18eea86ab02e407a822503f2470c0d4924f1452539a11fc1a903b107560b4846e81eb0d540e080b907ee04f42d385cd00de08fc68590d901ea075412a8d528b9b00443b245a781720044000800f008615562d4941c87ef07048924355a3860d521ccc1f90b7a456a185c7050db9061e18581870b1a145c1cc85cd09a24e8c618850d035250d4a778a291f9a3fa479e8f8d0ec23e620c3c58d0a2e0e642e684d1274602e40d481c12b120c2c1fb8a291fea3bd472284c7003a061c3ad87b5238644e47df430ba7ea096c32383990b9a134461880b9035230fc45e924311be1b4439f8225002e08720bac11d02ea1a5c47486b90b8a176a0bac11d0846244409384d10bf209648c081750d9a4a84275862701d2169c18e802900b603dc00c855508a61f4a0bac6f900220c2c11781750cce0c7401480f7026a044c2f14487890e273a42bce3f1bd6388241ad2cb1df520660088001131920564d989a11fc5204647b91708a4723dc29147f191ee4dfa38ec8f70e391b0647b86c08fcb23dc40847c38bf218044d547c181f60732336c6f70cd906961df81a48f5f15a450144a78b1e129ca18802885cb0b942c84785927204b44914367802a3034537845117dd00564b5801517e9004e1b380130c8e0472009c0110002004c2fb83668f030b0425a436786ce1dee9a990c88913122485488aa86cf04742d786ff0c820e9400880010a1612c41f68d0f0a2e0d9c8d1823d184203ec014477989a20cc425b476b904e08ea3b2c001003105264d484d12052052425b4741957a3b4a1d5c4d50d2a157c1d584b68e5f1ea46b7432b86560062296c69d023a16c42d786470a590526298826881fb10b40a4407580ea03f22d3d58318f6049c1cc84d1196e169a23ac15f08e914163178505101504be0ac812e8c2b050430a813e8e3305a4231456185b239ec154856107b11b862aa80188da70b3462a93610e3115ae2b582d90fc91b0e16786be8d7b1f041ed46938a9a477a2adc69f024e156a347c1c30035135e58e84d68c4328ec0ad815913d117fe64f801d18f9021e04388a28be7021c36945e3810e1e0211fc087047d173e04388348ab7021c2ad41bf810e06fa2aac0870aa903f604380fc88a7021c22945a7810e1a3a0a3c087028d15060438a608667021c199422d810e08b229dc0870c4114b604389868a3b021c2e74005810e0012284c0870e5d13a60438a24897b021c522446d810e11b2238c0870be5116604388668877021c36143ed810e22c21f5c0870ef502a604380a887c3021c40a43df810e1d921eec0870d250f6e04386e0877f021c22c43bd810e0faa1d5c08707c10e9e04383de874b021c1ee438f810e0f6a1b8c08707790d0604383aa867b021c1d3433b810e0e92198c08706e10c9e043834085e7021c19e42df810e0cea15bc08706610aae0438326854f021c1794299810e0b7a01ac08700690a4e043829884d3021c149422f810e09a20aac08702a9085e1ca94d883cf1c1422b826c82fb2814596808314d1052604382a68093021c37c8667064d0116043823707d5005e42a821302fa01bc4bd805d002e0064024814903be079c462936524ea05b49a082b71a9605a405889df008a10040cd87ae83cf4d9407d8039006e1f5c93a816d0daa3b4c1fe88c927ba0e3a0a4c04902fa01bc00b80191962096442a821326ca01fc9e987c3029200dc0b68ed30a1105b663d8398829309643e1806d12f64d9403f814903423fcc1cc93410a11052603f84310a1101260be806f002e0064658825900ba2154109936500fe073c02d81cd03860e640c98043032e4f4c3e182ab020204e43b691c3073217442e681c3031606a40fc85e1083e545462d9279204e15e421e83ed0c22012452e807785062942024c15902361d043a3912b10ae08bc5b28b6b10d62d5a00bc0170092073402d899e8093021c0be85f30bee2dc200bc08704b201bc0be80170c8e17cc32184d10c7a042401781d309d224c403b87810e3e04f42a04017829201bc42a80170092084c9b281f902da23243e181e71dfe032c93a88d283cf47d422f416d877e3e3c1b2816c8293468c0378855002e0124109936502fa03ec9c18dab133e00e42fb85ff153a1eac2d39169096e079c464838e80933b4c9a080371306067a00bc8550426085c0ef801702923b4c024934082934d9402e807f11920efc1af838923ea41fc0a48a3515e6456457d43bf9dfe032c7d742b78196084c10b81f903be23241df845f243216dc0a48a5282ff021c0bf42b3889e05746b391291955068e0168050831b2cd40418a7082e3021c0b8416d9f6238f40de88de819b210c043861b019a1bfc8d18e7b048a32e402e800104b2)) (q (ReplayFast.packedGroup 6 0xec40e68acd1f761d643aa88290e26320c44e83c71f920d5c67c416581f623947f18fe71de2132c720801d02e617041848d4509c200ac7cb8acd0c5e14143a985eb0af61b943af880f02ca19642a282670a4515567ee851f1fce470c7dd83c90a8303ec53d89e68a3f3e5c7ee80fb1de229ec2a091c31f7609647c58c970ea603642e582610a3e3cea2a0c3b124ea3eea0dec0fb03790ec647c8d251de10d0647c8a58837b3e5c0de89e6866313b40fa42fd87760f12155c69f0d2a1a342b7855f06ee000418382fd0bf212dc0b8894b13f20aac0a2835906c2457ca7d8fa31f4a3a347d88f3312ce37da17ec69f0d2a000417e813d0f860e2a11cc33102e108b6362946c84030d9c5028bef176e36245f840a99da6220c47240a7899e07d2031c56f0abe1a4435081270d32018c3fc836906ba117422d85690aea017434e80a924b2263c40a80a7082e2afc49d40a7814e33e473c40a98ade157c031892f0cea1a74350805d0ad2116c22e835d06d20d8c03181270ade157c34c80a9109a336c100859502962882100ca03045a28f2054c9ef0c3e280c05440638d420d8c1b4845d08b615a42b7855f0aea017409386990d221a7433a855500c60aac2a08341082602a410089a1081608e4384830681533a547f38fbb0be20edc7ee40638aea1a84093855f0ade1a744c7928306c60da422d867500c6290c74a8fe71f7617c47ee83b12a0e347a031c5750d42049c34c855f0ade1a442aa845d0d3a263c20b80a925060da42b4805d00c6280c4d583b10c2253ec07d87e08aab1a84941836308ba15a42b7855f00ba018c09386990d221a742f982030aaa253c98c86108aab34d454c447b8de211ec8ee85a487631a8434e86de80c715d402e869d0d32018c2af86a1024e15bc3b7836906ba11742b48691087a150c94183b10802105c54780a90af23e3c2aa86551665155661a88bb13f90ec6093876f1f321c3455f80e9015214741d88ad90bba1b2c386868b0caa0e24501878c840315a409b40638d321a4415584cf03ea1a84093869d00ce21a42b4838f00c6166409b8f9680c71a442b486a1024e1a642f983690abe15d41b1869d01f603e407982050402018a2a7d1f51405101e20390288a7b13bc0fa451f89de143228ccad325a11296252849d03e913761b882ab03e9101eaa98520808b4ee4022823a87ef1634a6b429b8e0a44fa11ec20b07ed07ee26781cc83eb147c028851883c701740b7413780ba280a027c051047a1b1409b801b009e03a41fe921d25e20f644c4404f80a204dc00d823d0df21c1c362811d0022101c3888587009e04dc11e829b0e0a078c25141378b1e2514028823d0d8a1c1c0fa840705361be438281e30b1e1c8c52b876323de073c0ef92fb0a9e04dc2048403089a2ebc48f8c4483eb0a6c11e86f90e0e1c14362805103c6163c00884dd03ea0a7485f91db247a1d8c97d81fb042629e410641e183c2006214dcf99047a1be438386c50536101c388853d0b0e3eb41ec87728a7b23142c7829b0fae00448ed81e10ec90a6e11e86f90e0e01440f1858f0022006c14e91db247a078429e8cd10002289c14d9305003114f600d8213144e25d211ec11d21e507d6388840683c714f428581e30c3604fc23688c523b5078e29e85110a1601442c78011000208f423690250f96078c13f81f48a7b1bfc8db855d0022000433f453b882645a2295c0250a55145e02e8001093612944364513a5a6088214fc1bb053d143656880510fb912fe62c837912261ef2146c2cf0e8907d637f85110a160b9c11e828d0a7a07d21ffc1431ded0fde05e84c7137643dc3ad800b1575066673c8199097d0d562b683548733400c3178ffe86e7065c075435580a216da1a8cbd906e10cf62b7855f0d790cae37d8482837b3f8c0de8e40857701740009125007204d400c40c38186340a157c46d04b60872009c013103e0044000801300ae1bfc48485b4854b1934395861b055d07d615d81f483d300cc1c6406181e207a2028c051111201820f6c0110002208207ac6c5218502e6047889280c3018451480510172004403891c3114d01860288513017200440308071063a229a038c399267d0186030807101ea003c82580af081907a607b866e81eb01c402880f50b9a00e40e1407181d2018402885130a2e02e4008800107fa0fe4303841b0c3a0c74038806f03d207b41b983bb08b61c349bb82db116901c6008800100a203d400c805b0385018602880b90022000403080710aaa0184038801100020cac02880f5243a070a030c05101ea145c05c833d15422594152805101ea2a8428980b90a1a0044000916f0a7e0184697851d0b1a04548e1879506e90cf602885130022000419e853f13a50cf628b80b91d820a9610f870c849f400c0ff8f6a83474b440144051a38603ec0288028830f1c1413640ef84da105a028c0b901de145c028825b044a22d412c9377238606a42d49243166e1aa48134051830e562407791c3038202e40d484cd0346093c0288e3f145a4b2a028c02d00a2242c4d8424f9a4a3eda0d1ceeb1c42068c776418781de470c05c824f030e0dd2127c513017203bc1a38a4e830f20c486186f908bd03be28b851301ea061c8e180b90a1a03e420b80ef0f1216a420b80f301f20cf40d481f9049e045446593b905e654541b382a511a5) (q (ReplayFast.packedGroup 6 0xe946e5838d063515060fd884322ee1c1c35144a7894e05242a0454580ba14da253c703094d150638182028a6f1944006894f263d0526028853f0292143c29b806c8293029c2fb81488a7f0174000453780a2156c2ba869f024e1312265cee709963cc2296c6c50c3603ba291c2cd03be0aa2164c2c918810ce6227833888435484724437b86f6171c210871a8a1b000c006447780a226bc23b447580a2204a1e9c7a7065a1cf49724305859a1b7a0bbcbc1058629ca0b9d19722524682050c2ff0a3e47d402e8001014228445e18bff174e304c53a86ef0c161014083844712462ce40b982b1060a30440bb877d050e0a0c57486d3171d05de1cf87a30f4e1e7c3f4879d225605dc1f38871171e04c406f865704960ec4428818b04662daa182d1f51826182c5e182dd00ba28440af83550ada448c46b8b6b050e11d41828d1882e72f0c8fa8c1314ea01740b98a10860b026c3cf84fd0e3a4d9c1ec80e3171d05ce37780a3888e041c49240a18a3e47d402e84450142524443e82c30146281c5fe85e902e5028e6c3872f0fed028632d83d314ba29cc5358a550dd217a430580a104860ac433b80a314a205dc18283008147017400080e707b2092c1d8947b0d9a21440c58a490146275453343d380ba14346c383d30fee2f0450787a90dd20b0ca91451f8822496c362832087a7361c3f987e3073e17a41e9450d97722ff40ad82c30bd20592284cbfb1806248460744ad893a12b429989f88a0b114411844e180a236c417144cb9f2626547c843b593160ed2260c2d30e1905560e3820b14b5043e087815487ef13241fb81fc87d70fac3288ae6897f13b405344a98dee17f422a44a78ae2194a0eac76d053a075224bcd6f2582488224ac39d1a4110b625291850b3d10ae76989bc883b4ddc18d43f985e628dc0d343eba05e1eec7cc43e9803e0094710424f849e3bf211cc695047102e62b180b883db16340f642e380a20b8a043c617010d0f560418159231106fe26781be878f22e41fc43c381ce25721dbc05d051d0ec61258276875f0f7492c85cf0c820faa1a6d4e51d15068e9d581a286730ce46b3812d1186200a1a1d3ff0c4615820aec2c502ba113c2a686930d6e3732107c2bf0106083a1a0ce931d3612fc74842c193b63a5a108c2c104210bf65f2956109fa0bf4400432d8136057c3799523150e1e7c27e82fda2560f540e442bb88a22492134c8270f0d090612a88de811b4ef4166808c82a301440e6402d805a0542111c88f1881042600081350e3d01560a28298806b0174028813500be03dc01a832d23ea00dc65c803301f6512c0788055023a470c37f8001021212a4278853f0a6e0d343d882690226090411182cf08be0bf415d42238d4a23c4111845f154a1f52196c0fb023a470c1b7431b826e0032184c6170a1613ea163d4a70002221a15dc21f0aa507a60f48eaf00423c320f4c025126d06f637b8067045d01e6026801900f21d9a0bccbf5176e29a448a8bec82e7057c0b2407980f205520b2c6e9092e47da091cdb128620e2a06dcfad1f1e18cc7d8406589a207d202cc03903d1012607482bb07f9003606d83a9001a23e40328ef11fc613040248fdf1fca048c7f3862d02ca3e2c9c4883f10721d743898c79193e2e4c9e48e951c82226c95488971f922b247d4806f00b212320b2c0491fbe00347f181231fce18b47f288f900ca3bc412a8fa9255219ec454841c824749d406d406580ca036e006834080cb01247ef80651fc20f341e3406581b63f7400688f91de20d8c1ab831d093e0eec20c83651fa63f9474a8c7900ca048a06dc0491fbe0f0c1e3400d80923f7c0068fdd01b60f040b240db801a3f7477880491fbe3e5c06d8fe70b82132c31885ef107a470c3da817281b73bc47cb800d1fba01247ef84d104b23e2c9fa8fbb075e3f2427691b11c820fcc69081f4801b3bc40248fdf001a3f8406d8fe51f2e05e47f383cd0c6219e4248883d0f6a0594012831a82f300347f080491fbe13440de83cb02f106f62688ef101b6096c7d492a91ba205e618e8fba81b7470c0248fdf001a3f847dd83cb023a133c778925f0352074c42f400d8092003406d84cf06c604741b480491fbe3f9c7cb86311a6a25b45f985d702f220b206dc0db02cb470c7dd40db801a3f9c77880491fbe0f3c6e881f90c1e215444b400d9de201249c38c8d1fa6036c0b2800d1f7505967f28ef106ca115c1638e9481b74e1c21585d127c214b412d86430c7a1424093808718d100366468fd31fca14a49c38419001a36747b187ad0f720d0c0328e9508b6005a024c0db23863eec02495b31de100f61f483b7085a4e3401e83de828f1344aaa404981b6470c0b280db06120cb43d581bd1f76059406d80491fce0f447f080fb1c82007c63d8521094a0eec9a6859d08563f4c0a38fe50a5203740fc87890c1d0126323850d02da4e1c0248520865b05941dc80db01f645a42ec8c7b02820dc48e184a6861313b41f4832d22d2127c2ec8c7b092a0dc206dcfe302ca03ec7208ef111ca00747cb83b11f76036c7e483c704cf18bc98841bd84ce06f47f18ef11f2e0c241e3d2751fcd0c26260816501f63904566862f0eb21d544148713271222747c589291f91099e8e1854082e74acc7dd41659fba147c2aa81651e763f8c7f38ef10996170407d8e411f2e) (ReplayFast.packedGroup 6 0x35bc3d3880908ce282c041887880473a2c7c880230a7501d608f856700220004042870502f249e409c8075103a0c2c0ee84370ba20ecc9a980ee80eb02140bc9279027207a41b6833708ea079438281872b1615a408f82ff0ed200445a182e9001e01d4014881d0fc2146c3fd41798ad200340c3808505fe1da40088543087a0d7422b81cb017e05e2107c15902be29720e5c9cf13fa2844504815b24dd05e67068e9300220bfc0bc87691d1a3a4416d8379051602845f04085823e00340c38569080200442a18085087a0d7470684870b2212cc1629377096a0e8c29c917b0f4e1e845f18a0b0e7a1dd404e808320ee0d041074085a6ee00440e580010db602120e5c11f0db24324042c1e9023e10040e585171cf602120e5c569030e0db40d4859d0652050c0e540bf8ed202fc29780830a650ca62b4800d00220d1c24384a70b2212cc25a930b06fe0a0c9228a0b010626e214bcc07177629b41bf8b8683d3159c18e411f8ace16bc2d884dd01f6470c36680510b5e159c008800100522b3c25880cd023d072e0f481ca84a31a3414b41cb9ff23f3c36b8fc0830f0944ac4832900520d8c0088431039600340c381fc839701440e543338a2612ca194c0fb081909ee11783ef0665094620680fb04a201440e5804303d909462c68251081a133c2d884dd097e14c41f682690ec60c74014425184a236c41d4802884a3103436480b125ea0fc4194876304f6492c97882510109141e3b4850729f5144e3c0859087f74b4427c85190476144c1fd440d823a492c2068ac900351036206811d03891036008800100865624026840d0dc2054229dcf931f3a1b5c7c8443380a24612054c1cd01521322209ced3039600a426442e9939e27f45088497141106be5568ab31562323c5b0414da3860ba48d18433063a49d424d865108264d4c1f28eff00ba0004006854f13aa05349d581af03921322219c3e5075249d426b935307ca3bfc02e8001001a050c2a7804d211d0ba61f28eff00ba096418e91c30752154c24f8ddf0e56135c29d814308660d1c174455387ca3bfc02e8001063a470c6ef9405082603ec466800d0a9e132448389d487cb0f948e192750ca10f968e1841307ca0c7493a849b06ae4d4ca8d43e5801a01742a792750ef50ba62a7800c83bf077c16682e907c914f65cb8ba505062de2295cabf082e3e6225dc9ef16cd12163178ae6890723fc3e840fda67603f41dd4207897642cc103442b89a614f216fc1cd15cd088613d82210ffa4a84658422d890608b424241e59a862282089c66903ca2342075c05d0002003c02d829d0fb5021e07d80eb05be03ac07b80fb00ba000432890250dee021c4b8951d01ba116c361811285bf017c01b852105bd03ae17d805f006e03dc07d82590bfa03ac23185211da6385447a40dd8dee037216fc6510855044e16f813502250ee69ee83b904b9145633d8af6893b0174a6b44898c1a18dc4248d1887d32efc1c989fc872f0e5c028864709a203ecaaa4397a4ea03ec32384d1159d0b7608983de85a316a424442998b021bac2d54263836e34920edc1d30861045616c80a5899e1a5c052808d093e1274112821d1aa64f4c129930512390236267923505a2089427786ab0cd2127435f80a50c320e5c290808d06be0e1408a41838c9e186c85a408da7720e6c112821d094a02349e9414fa1da062209fd2cf0635037643a864f204a06f458e40d98a2a377a048c0630d4d00ae6b7879f02b60b74546810504c61c72012c6af0d6e16aa003c00704320b4c1098025005616748e181f904aa03ec1e180911cb63d647738f910a563e7a048c5a9027d00ae02e80011592017c29080331dfe0c6c07d810b0715009602e80010baa023c06e400786be0244000808f0432470c266821303f2003400380250056089c06c80dd806e006206cc3e9274e3bec76682491ddd00ae006814f1b620fa49d38e211d9a3bbc776831700d203443d64025804a2b2441b4025801a13341f493a71c423bec7668eef1d8e212c76b802b0f5a03743dc8f0707262582003c2192386133410981f91dd63f147ae8fb9000e1f7c37e806903121d4c85887b903b63c1c113837707260de47db921d1b6238fc5a28f34800f009410c91c3099a0b340fc8255053206a40c1875301b2154c0e08f871f8e3e4479a8261000d154e00e8025238638fa14cd1c30aa600740128e3f0802009402e8ac9000203dc04782990032044cacf803708ae3c0c48282851f21154e01291c30aa603ec7df4553803a009471f454189aa0c7229bcfb11c7a3e8c7d28a331a5514ce5908b3924de2cc2297ca5d14ea49bc536417982fa05e226dc9cb13ba113c4f1433380720cca253c4db17110cc62698330891719943318b710e5510761c99136874b1de43218064871b2b6c4ec839315c90cd68c290b50dfe11e440c8334822b045418d407380e601ec1c64123931201660cf803b0245015617d841d00aa01642c686d880b3059c88a86c500aa1504245841d1ad6129ca2485770a66016459d91d9074a029c3b380af123a528a02ac48b083a35ac00d805d02ce000409a91150d8a1b1c024852f00aa0e2a297d3ab0eda0f82245cd6b26ee536a20ec48b0839129e26a84cf0ace01742458536874b0e9426a85150ca10e9688b813d2666000438185410916129c299852f0aba))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec33592d100521714198936681771634051c05d00022752046d31f050e1322041c05301ce017403b8517010a280c04183d9277a092c1d886cd0daa4b441b981912a360e2c04c8d2f28f1020e03b805d010a4c7c029867d010602344fd805d141a273c65787a710120464502408d872a2e8c0469523056a29c2046c7a710120e545f8811914e1020e73d805d1406145c000867d14162e84604808313de2d9c2c080a30f3e44ac429818b0b8a023430286c50d9a1b5425283a50fe2303416c878a814732bc537408d80ba00042e281c91bb23444468408398122e845058a031342475c3cf912b25e612ea03bc05d26ae01dc0418a0e80ef014c9ab8077011a027615880c10ed2025e62a819701310236001808d0dde025c53a809d0146301a04ec05d03ce32040b74097800605a402e8097087a1144222927914da320450a4097800617a4377815f05ea1e8441d879f22561e8c422889f0486059434486b50d6e150c04b86c50c4a09b41908457080218d427e85a114da4d9c284409980ba00042d6409781ce48fc13e818b10a60f645a9408d80ba28444e782c31ade11442f4815b0f42059441d8a09113e115c4fd826d0d8a0f6203bc05d26ae014c03b8083050e2ba446b8a311ade1e8441d800308a2118444f865b158a2b841ec93bd0496115c296822c8107057c609817714e61ba417a87a70e8e000c228808323fa3012041c05d03ce3204993407793b20a1c50740539cb601743088053005601dc04193570c7d020e1ca83911716219401180510df244fa03bc02b26ae014c72d802b1102020c02e86110cfa18fc3c291ff0e7e0ad403b853c8107014c4408083017e18fa041d3570057014c54b88810056114454c402b952e027402e861100a6023404c809b012e18fc4408e5b000600ac0418b8b004601440f38889282e1c141aa829b0802104439f83270ab2028414b408380a6220402e8611011a026404d80970c7e0274001802b0a7a35bc3d0883b0f3e44ac3d3873d05861ba40af8393229208cc05d873f010615346ea9077055a084205dc1cf03f221743e38497170e0a0c602402b9ade1e8441d802b113e2e3204ec05d0c22014c0468099013622046b787a70e7a0b0c0af8e5b018e011c0a8832d1715026634d8b68812f014c4408d6f0f4e1d1c161805d0c22396c227959717160d5439f808302410236029808d17160174308815f001a0e541c9863f0006025c14185e914a22e041618451190205945c34097a64e29cc1c48c81066e125c6024081810215248b3408d810a396a029ce5b011a025c54b805316ae2f0402e86110002396c2ce820f14ba02645de800d07d22ed4640800307122eec2f48451066e041c32d8a2b084a2c843f781df109e030499440998b3a11cc1ca815d16421cdc09f8b96812f014c5ab8e5b012e2efc011805119dd025e077873f00ba014c5ab811317822dec3068611119e21ec2ce86eb0222027497a818b052218fc2e4887f14ba083c3068943128e340c06188051006201c3c78743213a03140968131012e026405d82730e42091c5cb811b242a551a04ec59d14ba083c4a1894700ba0c6c5da816908c615fc1f4809d0802104406292e917721ce439a873d0a8e152c07187e90f9a1f94419871d07ce0094081837a81df014c5ab805d0002396c23b82d901de0c6c0b484630f8a0e5c3e0411380fe1c949aa8b208223167422e863f063601743088e5b00a62d5c077873f087a29741ca913d1006201c3a1909d07a903be2cc8608817f113454c40539cb6014c046cbbf010b014403ac0230b6d014e2c08bc10dd616745bd860d1286251c02e861110f6083c52e8053172e01d459082cd010a2a5c0468bbb017e18fc2e480e11acd023632d8107011902fe3e381110ce6115c64081cf08722ed419b83e924cd01d652e805d0c22083c5e08075017e2a5c0e88a2b1b1e2ed45dd8c81177902fe02e861126ae18fc43f8bce80a7297402e8611041e16045e086eb0b3a2dec306887b020a023432e8bc300a61cfc5e693570b91014e43d805d0c222dec5e0860d0dd616041078a5d020a023432e8bc305b215d454c805d0c22026c2c08bc10dd62dec306887b1cb6083c52e8105011a19845dd82290c7e11342048053008e0bf2046c09b0d8220443c1826510a5021672d807780ee01740008477039a070c35184d1011901de02e8001022501d6392808300ed008e0c380231c1a0d841ae8075023a003401181870b1a5594706856d0b761be419b92710022150c1a3814305d202fc74c402380ea222403a811d001a35349fe856d002200042ae87af2616159c02a894f0666036c12b88a5010a06a4008800d0ada01d408e8d4d27fa4c2c4a785e10f5e015419984b509661b8c0c3859d0a86129c14182f10f4220ec34186890cb6197421e8d0109c61ac41ac83610045021600680110ada164403a811d1a9a4ff49858055096a061c00d81fd076e4bec1438f991d160834041848680eb15b42b3811f03d2021407d802901de00442b4818700ea0d847069377023e100404287ff01f64d02042c0fb02a101d608f800d03d21004008807501f6021417f870718864d040fe40858052061c2b485670ed22074077808506ee1634990838b060e016429b81450a3503be00880010e0a204c0ee8479184102160068011090e164425981fd096a) (ReplayFast.packedGroup 6 0x5d602e8a0a82df0174503416580ba27fa0b1c05d13b9057602e8a0e82b701744fb415980ba273a0a7c1ff029e075a0aad26f15c105467c88eeb036e38fa093d0b5054904361f992d103890016200812702a20fcc276840100ba049c078944b01ee01440e08e79021a363465f825309560012086c05d28960fcc0e08e79007203dc90e812700320134086825c82a3487401c80f102a203dc02685d1021d054627683f31b1a019209ac085018d02ce2d080c6813f01d4572403f8926319a008c1c702aa027a000c56b00ea008c008803f001a116c1af845d283e10f403f800100a2017c059858f12020e242c884b5090e340415f81071bda19f45ec82e681670044a0f805100be00fc1b29229005100fe01f802321de008c98b403f85f6180418e8011000226fc2fe8135010a1be4011815105b2023c1a792a10cce25fc0ad8c430d0205740149589033a067c01f81592b0a02ca0aecac9157a13ea0adc6010bfa0e5c219817482a3008c0a88acf10b104d637c8023026a46da0acd3872a290546008828e826b0e5c027410b80ba27645188ae306722a6a06ac0d5142102ce059852a81ab008c00880d50dfe00348fa90c3096503560af82ed010a02cc17b87a71012042c06a413188122fd2085ca751826079c606811917e903560af808505da02cc17b87a71012304c603810b181a035439d8bf481ab301c08580d51819042e382810b087a09b2085c00d02be021417680b305ee1e9c3ce87a30fd2304c0018889080210445ff8861073e16cc05040e78bd2182c20292ac81c70bc4177815f141d036e7e2867b1f8d031e06d91f5018d036e063884318122fc4538844d00ba28340b080c7177e1bd40718a0301b645ec17a840108061e9c5fd879d0c56031c690804d073a12a40858c11211e2ecc60140db977e29c407380c797e2303c53880c7177e04c46048409233a1ca48cd919f166a036c029413194e2031c5df815b181e2fc409a805301164d5c60888af0bd211446b781650f42300c41d8d3b026104d653880c7177e056c60786ef17e204d422e8457182222bc60185e9115904d60638a71181e2fc49ab8c11115e17a4228902d04b64042063ca71026a2f5c02e8a0d031a05648a582b105da303c5f882fb203230440638ba30bd2141209acbf1181e29c4604840905f630442f484270b0a2e8a098c0c5174504b637b876f0cda122cac6833b0f7d04ae2ab8bc4824349d41b7411f84be4ee208ec9cf072a29c2065cae31596032c46b91fe80c300040304113822607c2088c11f022204743bd411184b630fc08e811103f200440008023121e022a08fc11b022104760888101006a046e9bb80ba820300440fc8100822307e408880110b7a008c96a411385260b6a088c0230b05040e07d8888801300449bb800d096a07f4011859d03f2040c37f877b158600d465c8455243a142c28880070aa212cc0048281094d002609d835f08be1c5c06090152016403480483790011040e03a801126ee003425a81fd26160a1c63d852b002204d4011921d10c603ec38f8f032b3e4c1c1b5404981f603dc024410184d6024a07ac9d723fe2772077c0230b71038e02e800105da29c407180e7857e0ad44578b35174615d42c940e398120bb454a91ff080210f42278c110bfa037206dc8af06862e8a063c0c70dc60bfc5e040c785fe2f0a062c65d08c1022e02980e7011502560af809b07a60bd2045c08300a6022c0d4809502d203dc07c81cd038612942158197018a07c49de8abf117d031606294fb11be095445f90d9157d0256045808301760174029877f012a07340e184fd094a101c0cb82051d8203145818b3516421884a7d8077150d025602e877f035221bc468805b08a6031406394fb012a07048e182412301031e5b48b3714e62e9424c8a0e818b21bc12582a90942205a04ac0fb00b6253c12d850701b5022e04180bb00ba1484045934114363b4a045cae713b22b2c0b18f73155e1bbc03b8dc0810702ec02980c50a42017407380c7011605a46a580e301061dfc058809519ae2b9c4ec8acb02c628c43778cb51d363a442ff8e5481c7031402980c7118a022c0ea83df0202039c02e80e315ce27645658add0dde03bc16c87c508ba15d412c8601044103be5188acb11ae0aec57440e3818a031c04580950176148447240959a96017405d852100ee2b2c1f48771176a4b44990408b818a014c063805d01761484071808b0b32089c04a91d9260a0782045c01b19ae1004264808a81c702ec18d40c7818a01740298135018e066c3b240c7818a014c2e286d504fd03162fd8052813b0274029819108e602ec061d2f5063502760298b5716d201dc04e94d9017f10245b0409d96ae027452482bf056a2c0c1a18b5281770214059c59d0c56008c0088053001a01dc5e08075085a02cc05d84b509c203d42e240bb80ea1674315842d0936134c00680771782222420881a3111210445dc8bb714ba05a40f3922517762f0c05082bd124102ce05981691112104452e8bb71772079c9128bbb22462f0c3b489208167126c26980110b3a18ac25a93210712068c1a589030031020e8448a9a80ef01dc02e80010106023405d8c0b2616163405f8903016627545fe91bf063e30140958bf2817f01740f6930a817701dc02e8083011a014c14381fd0176240c0f640bb8046)) (q (ReplayFast.packedGroup 6 0x15426a944908760e9c551405580aa02a40158059039a4d0406e40a980aa00ec32883a9004602341998645015e0f141ae80a8815f031c1fa839517dd015601d865100560164011808d29b62ae201dc02b0046023401d805929b6521405a8381027a05141f0810b038a0bcc312805508b21c2c17c80af0eee09543b5405580aa00ec015802300b2536c0469485016a055c0854055807600ac011805929b60234a4280b502160e0c02a870b021213542a2403b811a00ac02c803b038a5624099814b09aa04720abc0fb03f5052e0118577289222ca099c0fb039a00ee01580590046254ca6d810b1266047407d9341007504760118544821700ac02c8023011a36c4769827d01bb042c574408d8056008c18d83a9011a3444049408d8046023418d802b00b2003418383290aee12e426a816b0fce257c96689490c5e0c5c19887b726a61d741c2880b068e0d741ff408d805628ec0158023054a2cd402c854316720634599831b02c2113c99091df0b022c0a02cc0230636023402c948b097e028a02cc11d00460c6c02c81c501ba0234015800d1a220c1c1528331012605ac415895e823b01640e281cd0abe15bc968827f008603ec03083fa81bb15bc01580230d3e05c411c85d30636166415585350ed5023602c86f7011a07142b7855f057e0944149408d80b200ac01182a905ee06f418d859900c603740df82b10af2100427e8543018e023488b82cb02ae04e46a781330b4611ec08e83950886061a099c17516ce30045d086b31665023604694cf019707b48f78a6e811b2c845ab81a3179e2ef2033c5c9034501660158023063615bc03180590dee019c046899701ba0ebc92c80fb03a6137462086690cce53ec7c78faf03622a2a046c5f50d1a0ae415540598046148402c8ed300560c6c063800d057624b419883610a063e7474d808d05f6099202cc023007709f4006402b8aea35ac06580591132008c01d85211da609f409984010056245a02cc13300b200ec06580230ae603ec35141338266008c2b18573045209340f484f309f2050e051831a8267171473d862303d104260e28199277100ee011803b0ae6032c07d800d04fa008c0ed93408077032c3e080cb1132008c18d80cb0212085410c850f0ae6158c0d485750076065c4c1834b00f900ee011831b23b20ea40fc888d04ae08ec01d82c729a20d7446a41098292158c0f283050c92097407d824d054e070c12b804d0fea010c10d83868197032c09981430212052402d887500460a4418d4143819619442a080cb1b56008c18d814306ba01343b341438196008c2b9856303be194c18d92ed0aea07e41b388d51ff2256c7cd41338aea032c421829d028636ac01181330635050e01180cb053a15d418d88430212052443a81338ece423c0a1833706ba0d843ec82e881d7475442b40cb8296008c07585210aea008c02c8ed304fa0154065405980461d8c18d932100b103ae2b98133038a12fc0758023197e0b4411041338296008c2ba80550e160a3c110932105c61b3ca1e813285c7008c2ba80550e16052c051828f8ac65624968804309f20a3c12b833b03d10b4612080af0031095e2cc947e8297158c2b988730ae6158c12b822902960b4412c894f26822b9a168c03714c6270a0ccc1c503324b420a5c023099e029c25284ef11d6052c0068349026d0886011831a8213133c011846502820c6c08482408397165c1a04109828a042414e417b9aa6270a09dcc3d0aca072a07ed1c3094a008c01490b524521d4499b40578046015c236821e81cf0b0c07340518f124ddc000808f06a2014407d91c3005213bc07c80f3072e0034252801902f626441df82e302760974476805118f60e5c25e81e7082e0bc40fe833905360a1c07e413b89de014412a82db0442476ca1882d081fb04ec07e825286a3014407d91c3005203e4324851121e613a491484f10669065611a8194869f20d47e2405d80ba14921a0c53f09ed035602e80d481c70174071412d8a7e04b208ec05d0239018602e806085d30174174433d80ba153a07ac05d01e9080602e820086730174259408d80ba0232199c05d082502a602e80a88663017498f407d8a7e01f20f5c53f03d50ca629f84ac816f017405b432780ba129a190c53f07490c2e02e838c85fb017426d40dd8a7e037217bc53f0915043e29f810e85eb01741fb417d80ba05f2178c05d261506f629f81bc85df14fc370410980ba042203cc53f00f1080e29f820285cf14fc4b742ab80ba0aaa16dc05d09190b1629f8350857f14fc19e407180ba01c215dc05d10290ae629f83aa855b14fc33642a98a7e1312152c05d1341035e02e80d68537017425a429780ba29920dfc53f037d0a4e29f898e80cf14fc03342918a7e2082147c53f0a3909fe29f841a84fb0174264427380ba1dfa132c05d0e49095e29f84e483fb01740fe424780ba180a121c05d283d090629f894a845b14fc15c42298a7e2292110c53f116d084629f83da841b017494541ff8a7e11aa017c53f005d07b602e83a2809b14fc02641e98a7e31a20f2c53f16e1078629f842e83bf14fc2b841dd8a7e277a0ebc53f137d074629f89ac803314fc00c409380ba024a0e5c53f096d072602e89cc838f01744f241a380ba27f20cfc05d1421067602e89d8831b01744f5418780ba28220bcc05d13e5) (q (ReplayFast.packedGroup 6 0xf3c77d80131c9600dc92f80238352017a009c0231ffe3bec00e80130052549c7a140139f3e008c0239343073249d40094029808e008c0e68f9f1df600749a18fff15ce00a47e884df016a42548018031a4ea3f12014c0311fea011c01181cd00523a749a180430ec636c4ac491d9046e268c1118a9b10b60a5c968840f123100c60238023039a3e7c77d81b3003a4d0c7ff8401090218cc19f8aa31e862b9c7e880431b6236ac4d140298046011c9a1801306b63f640068efb1ffe073401481f91ae206b43a98f430e1e24b462c95891fa100a63c48023008e4d0c014834f03f22a8a014c023008e4d0c0e6927507d5008e7cf91c31f8a098c77d40139df634947e2400180ea00a41758029006200040428023009e07e445a8ec10036004c25284ef00ae224407c81a4802700040098023210a160c0148031010a4d042428dda80af008c000804f1d8207e401884a500ae003c0cd81f280af013c0118001006210ac04281f91d8248a40f5915d06dd013e0278e01006202ec03a803100ad013e9bb8085005200c40278a9b2682015e215893e809f00c405d403592624f92014d377006202ec08880470229004e0188013000202140118035094a01941cb84ed09de13ac027802914c604449bb85c525f64f9425180ff1f3100a6018803500ca13bc93a8028806b000401180351a9a00c4042806d04b6096445a822515364d04769924322e900d60eb8d5e80631bfc0188133045a00c60188057010a004c00681fd0b1e1b3c00080350a220cd4218405780b2470c02b4059a386142c162851106e20784000801308be02a202bc001006a00a400080350dfe021400d804f0306000402b40318dfe04f2009c705027a1c14136843d03ce02148fa807518f6222420891c1068a040c9ab816d001a000c9bb8001023601640098031011217a45e080511809022672880bd1d7901666098bc30dde0352028c0a10516509406087f70f52038a018c03117760e7c5dc40318026083c0188c0517ee29b40738c06806302841cf828b0cc22ff45ff80c10369004e0d18159033e061c018816e801313b4252832080030004081801300b200340008085008e04049bb8051019e0c4c0048001010a004c006805926ee0144065829b05e20bd455e85e1021602242e28489064d004e042800115922af437f8309045600bc0008059010a47d400680130202470c00440598002021402f803300b1036e0c7836501de25049d380da81df3bec774867b1df9000600086ff01de000407e8511010a1b3c2c7833505d503f6009800080a30bc40fe82870535000604280010f12006a000c051010a000412a8075238600a408588aa800301440008023043a005c03a808501f90146011807500a2013a024c3a903f20124084c4cf021201540fa4049805604ac024835d2b21012601d81f9023a00ac1b684570ca2022c02483bb09e904ae015812786d2564208ac93d019f3e4471d811501f60034096812b019d040608082e4819f033c1b281272b220d6c090c05f0cbe04da067c127019e2b247cc82a3024203a41fe86d5093a04da090c629157d033e06783a90241033e7cc91c3154e0b0454280ce825b04540968e3a825704ac08a412d825a050e0d491c30e8104b693a91c30ca22b9c095d1c31f3a168409a4127a38601d208ac3a91f3d027e0e69341013d044e0fc93a681eb143c30b865281a72f7c99c86bb01a502be007816903b9023616c809080230044200809105aa0b64158812b080202341628d5e811b024416a82d9056204ac2c682e50019004604882d9059e00ac04682d7002202bc7608f6f018651aa057c09105b21e22008c08d0bfa0bdc37b822f0c2e0dc401582ad07ca5404108958d09060b5c05780f508820042057c27b120d0046057808d0bfa0bdc1b8802b055a0f94a80848305ae06a431480f5025a1fb400884e7095e0f246f08a8081eb024416c82cf038a4edc356831a811b024416c82cf05aa100401585fd0dee12a406681130636023409380f512e207c43c48ec081eb1bdc01585fd04de024415884d71da610f4572827d022a03d45e781ae822700ac37b8163022502be01580af02860594089c00101220b6416782d5054219040898ec082cb02bc37b81638b1e0b148de414381220b6459640af81220b5416c840100560ac42fe86f704de02ba095c2a5061904560b18af1158e1acc55940af97e22fbc08a812b015e5362095ca5f02ca04ac9044115854a2a4a048c1150bfa1bdc1cd82f70121045608a85fd0e564d4c0de874a822b05f42fe86f70c8232dc11786690286176c65c81150199050e2fe8171032e1aac65b908708ba050a0cbccb702fa1904015838f1dfd05f62fe86f7032e05c44b8817d06a5065e2fe864a82fb133c10140e181c211f209dc2cd0275031615e80c480ef0bb403b40a589a202920bac0230a4105c6011842282d7008c1ee4157804632b208ac4d10229052e0118a7c828b008c59d413d8046430a099c0230b69047601189528217008c2d441098046536a06ec2bd046102d60dc82668163185463d40a980460dd2046c0b10d590166564915680ab47d4015404997e605f4160403b85fe00ae015802300b200ec267831b009a052a01dc03b011a00ac011805929b60c6c02a84d5167647640548dcb27560334a518048815300ac02c803b0046) (ReplayFast.packedGroup 6 0x30201cd1f500ed00960308bc3002a303453a819f018e23f43d187e9004a012c8fa8c1300063204603844700722ffc202839f0c160f8c18f8050807305a407494c91a96147c01c8078804b01845e1819f018e23f43d2882f0f4e1e7400a8c0d14ea026ca0a891b004a2fa45b58c810712301c19b8bf5020e111c212409b802a303404d91f51825026e27e80c70a062ba404d80470399026e0308bc3033e031c3798a75019e32d49114061802a0bfc6064015802a067c0b080c7072a5654403909d10061d0c03086f114ea0f5459c809b059231045d382b11129026e59c80c70de2067c1ca816108e625dc4b98bc323fe0ac4060810101c22daa030cc1300c204c404d406180c204ac0294061971e304c0cf80c7072a058403085030262034a030cc1308e62ba40908b6b02662f0c00f80c323b2064c0b38061025a037c229801880c310040928061224904ce60980c7033e0e5409883a08243304c09880c70b02183417086f1033e0e540b0897712e6340c0698bcf1432201440084ff0a0221143f286390a4e16fc871409b833e031c1ca8c131a0620343d4880122560584090910901a62f0c27e850315d221045b5809b27b208ca090c19f018e0e546098d03101a1ea40908c1d178604ae6b58b39002a04ac53a4121833e031c1ca8c131a06201c417880122562ba4099809b0466048414c413396d6210404e412d8c1a067c06383951a0620143c7847304e2062c061412b833e031c90482b126ca1b42090c4fd27b1047607381c7072a2c1a014c1cd01fe001400680fd0b4200a477c40ffa68203fc08dc3a900560bfc08a88bc81ff07349a081f90aea00ac17f854301fe2b2c0ce8ae9087a115c0af89d102a903fe015800d0752234c07f8c810e59045602a808a8227015c063400180020482033c00100cd0176000805c822300040a340c78002031a087c001080d0436000814c8217000419e410380020802061c00101850406000813e81ff000418540fd80022b92073c0011669038e00082a481af000406b40d58002107a068c001197d02ee000874e816f00040a040b5800225c2059c001061d02a60008434813f000447d408980025262043c001026d02160008b5a80eb00045ba406f80022d52036c001149501660008b50809b2434776404b8002078a018c04b129e1944018836500020034ac883308063012c4a7865100620ea40a18ae700b603c407b801908a63b0410f8b36809703ec018c04b00da016402690010a8601bc74d835b06ca00c2037c54300fe002a02cc001268207345728059001901b63288069929e013a02cc3a900af1684002404b800200340258ef8809f4d0416f404d87520012025c3a90166001201ec0010a4100860008086803f000418d4013801a470c01f8397007a013402580211dd6388400f8ecd1dfa004c002804f227219e43d68ef721621ee41af8eef011e092403493a91e0e424411380d108320ddc1458eed016e0b72027c0051c423bac1818ecc809b1e2401e404b807a00fc8e18397009600843c4404b807e0e5c01e82db0096063c35591c31dfa3bac77b83d117e9012e01e806f05b600fc00291c3072e0d7c04981f90042388477580ef1dde007c87c403d807e001400691c3072e13340058e551c423bf477580bd10961eb43db837506de1c3c399884707ea3b341e48ef3007a10a43cb8eed07ae0ddcabd403f800200ac8fa8406804307e44a880fb004100a6006809f0b4225f2005c029001600a4002803f0096254472691c320020a7c006404b80020e5c9a081cd15ca0014006823d084100fe0148aa9000a131c70b8e9f072e21e40c2875b0f6a49d44258e8e80530014105802910f200fc84292750bc900fe0008029000a082c43c88b5155217841a687c115ca15342f58255133100a61cb91c300424212005c029001a00142618aa903121d543898757104600848e18357001616842478315119a00fa005c021001a00142618aa903121d6c39887272386392474d868721d2002c9a0804a8053003401091c3000a027c2d08e9b00523f5a018c0212386001400680130062391c4668ff904f23f52018c0050cf2003401091c3098600c4210809e806300740c493b50eaa3f5c38981bb0b42081a010c0050986008471f801d00623f0433c804d1f72053c9da8f5d0412242c16d8fa2809b001401080311f8219e471f801d09861784006814f1eba0dd416d8fa30d5643c43ac8829075a3ef41dc8a9108220d1c19c4031800a008471f80311d1e38fc0068151047900c600e800509860d7c00687891f7207e42948189062a1d4c3ab87b910460c8c7d182db04aa3d74783839306f252d47db876b1e69008601081130f1100860028c87004100a6542800c8043001470b8d25274e06dc83a401383f21e22002c0131c9603ec0098e4b1fea00147e291c300423f4401c8ac901e203dc0e2810d2b12006418e804d08a6127c08783c680433fd40028fc523863ffc01490031df600c41b28e9d004202d47cf40319fea00147e291c31ffe00a4801862d1ff60f343288bf280533fd401880059df6004c72580292006013c1e083cb1fda3fec00293491a4900169c393dd04b61344002845b0f564e8a027c0011f3e00a48018efb0026392c02784d1150606ac1888f42809f3bec7ff93491c0500a67cf80291e860f3c8e88efa8053)))) (q (q (ReplayFast.packedGroup 6 0x237a011c0fb1ad603dc0788001008e016c03882ef04d602e4229821f00aa15cc03e8d25004501260638d25009100ce20a804b0e99008e02980ce8003000401b8022800306a4008814300023b4c42f805d0066087c01e91f501c5017602a8174806711a442f837506de01ec0f792f51116021a000c00103522b2455e8ed3028600f402e800c800306a43a081a923862af41428ac9007a1eac02f8033016e00448e191f5001a042c000834704820d7c8e084d1078a374202ec10b06ee132a02cc011153500fe00a80fd08e600fc10b82fd22f500fe07e82b1048e08740e78092805300a417f805880532d9c01480a1017600fc02e82cd010901765b38029014201b405d403f96ce00fc03a8c4100b300a45ab403f96ce00a401f80bb00da2d7201fcc4101822d9a014c03f00522da402c8b66807f00fc9ab802916ee29341618066807f2d84040803f00ba17a41768179041e347403794ac807f017403c82ed080a05e41078b6311fa352c52487a7008e00fc39e841d00fe2d92040c02905da014c5b0805d00df02040e4806f1add02060088097155e02043098d6f16a628ec125837301310206524806f8f4220ec0088097155e03145a9824b06e602645814067a6ae00a403c809702b629345bb806716da32045b9844900dd019e37995230f4a20bc3d387cf0e7a057c1c9874918a20df489b808100cd00a604d862900f20044014409b96ce105404d8097155e027438080f501b204ec09c91b8813b01e404e802526ae2d9a036d3570056025c55782d90f320164036409d96a60044006817907262d7c6408b65149219746268d41092d02160128097155e04d405091ef16a605e41ca80852492291a042d597149101fe6408b5e80df35bc3d38747058647f2036c09116d10166060805900fe02ec036806280b30304061805900da02ec16c80bf01a501b605f81790192136202cc08500c602fc036847300564f5421e817300de0d0c02c828300163e6203fc0c301821bb4239802b0bc22d84204809d00da021408c8805108a0c0402c834300de02f403f94c2813b2d8420481790182025c557809d2ac220343d488fd16ad034e061847300561aac0fc8179072a002c06983651299034e239802b2986030a064c097155e030404e40c380ea0092060cd6b05f601d40088b0a817b0ad4082812916c101d603a8178817700445804079812e04d455740759492025c557813500ea565c5ab4075802235ac03a8167089e11cc073811d11b244f403c880110061e4c41d80bb268e2bfa05dc44f0dce197415e82b30f362aac6bc86850bce21da03ac0751b1e2c2204bc1a9012e02866b5809a813f004406d409b80222c0a04bc09716ce47d400a8aaf018e00f45b48503050e3e7204bc0c7002a00445578b61012e00a652481792b2e2c0c0148b68812f0a1c20484d90e520722033c57f0f9100fe6b787a70e8e0b0c22891fc8053023401240138ed6010c27c8269032a069a005c0fb0016004c9a081cd01fa019c006400b81f6002c0098ff900223be49a0802924ea4b2c7e14029806240041978fc2801703ec0148013007e4d040054029801a00fc089400b9df2002c1b28028802703ec009406789fa03fc02b405da6ae009200acbb70136068c04b805d00ce0054063843f080644f440087ef004a29745dc849517650056063809b00ce005404d81a3072a0584033809f15960044050880322221d0c5db844b02c22c845dd8a5d16ae03244c08b9681430e5489e8d670896297a02ec05d00cf019c0088b2080cf023404b405d81360174565801103462c840b0809f00ce031c23f911116ae200c3a1801514ba02840808b968143113c4c0409b80ba2ef204bcbc100ba032c0d180bb177a019c43f80c701a62f940418b5680bb47d400681a3041e2edc9ab8025018e1b9452e8451007a02ec04d8bbb178217a40088b21012e2b2c05e805d025e037406080a11da636c429181228137115c640805d20cd025e8fa8097007a1d045654097817600f4724409394ee5582035c78910aa024c035820d056e006c0b3846f047e1b1c8bb407989fe15f483d407180720062024c0490019018e00880e68093015c7e1402da4ea0142008c1f9002200b4015804908161e240934049802200b49b281f910aa0454463402d83f222d442a94f6802307e4008878905b6024c106806b056e2a8c347801b03520124002953100c60334086823b11de00b42cd406383f2004416d8789041a024c03582b71546012496a80710d1e0444215824f11de18c41e78bf2809301540b5401183f2012407d8011005610540b593410235004602480f901e607e40088ec100f200f42528063113101e602480fb00163954008800503f24d143e080d680c7224404b83de80c33efc3188fc68023012403c84150021012604d806300920014030806380c6030c06f890b0136014206fc0630186001404d908509864cfc33a83cf12920c643d988290922018c06180050136421499f863120e9030e01586a10655018e04d88b500560124031832a813707e412d88b5081600ac26a87190289025e11a820480f30014030c0250a9a031a028d1c3006100fe07d803f01fd012e0e58608804b005460691f5004900e6007805b03b9009600a8c0d00c22f0c0128039018e1bcc0cf8c1300a60a1c574808b01062dac04a82b1012e) (q (ReplayFast.packedGroup 5 0x17f423890b90ee500d600081cd038613bc007802304ba08742368064804700040e691c30016096c0114017802e002c0a491c30047004400e81a9000203aa010c01d002e470c0008d7b035200440c0875b0f6a00046ce8e3e803b008400b8149001e09740159357099e052c8e1801d0352004401f818080430014010801d035254143ad8727000200440e68035001e097402282270022008401182db008d008e0108023000200440d48d25031a2784006404580020734008800b004200740d495050eb61c9c01a8001038606a4692801d2a0a1d643c8875b0e4e004401b811f0089008e011800b009100d600081c3003a06a401a803680930004007825d0386005c2778111043a0ef423882e6808f06a4692801d2a0a1d4c85884c7204e3d7405583248047008c10981f9004200740d49505007f1d6c393803e808b409c0308288807f00040e1801d0352003c3b58037a7ae0132011c0010386087c4d3821f059a4f1c01481cf004200740d495050eb61c9c3a987b91a4a3a3c11e93d700463ee201ac00f25a2436400080450221008e38a93cc801f0964028800e8043470c00b400f8042008c00782550002002c462801b04b200f40588875128a48f4129402184b2095400780010386064c01080ad00310086008802304aa0084005800f0002070c0c8939f26ca2cb4a7d83b480430954005800f0002070c0c9817b0c12072c0104023801609643288022802f00040e6400f84aa4d94007800b04b2005c01e8023800201a200bc055001e002c12c8651016a09540488001053a006c014800502f6354c10e80e5015e07dc666801f0ea206840768431120a00fc14a85151fed003e12c8001039a070c27781a9002209540059365002e0fe40d381690056003c12181d901162c844a080910ced003e12a800b000207340e184ef002e0fe40b4802b034e003c112821d0046029404f8024802f4d940058001039a13f40e1801100521d440ea80170056032c6a98063019a160438680e31f5a3d0452040238ce204ec4c240218002043a003c011274e001a00bc27503a1001e0a88001805a001c0008059000e005c010802b26ae042200bc0070002005c02c802181e203dc139805b05de0dba00bc011000e03ec015935700aa055c4a78b36800f03dc0788023008e0174531802100be00f405a80b7006e32e40038225043a005c12e817f04a5001e07d825b10ea001c01a4047804603ec6b580f701e201c40e0826b08a6087c015814900aa12fc26787eb0a1a0344059916900a613d2011c0fb1ad607e400080231592011c57380490056143428f858b29cd01260008048808f0084328825b11ae) (ReplayFast.packedGroup 4 0x8c01084df079e054a003c25b001e001c005801d0006095400d81c3002e0984078863104ee2e32009c01309f24b440218255059a43643b587f51035004e001825505a6005c02080528007000c42180150026005c2fe802504b6096400c91a311ae0a044124013801619448e1808d004a031c0018f7b002a003c00b801d00420f3c5348add07ea045cacb824517dd000e009850f00060524157400380160074063808d004a1b9400991c300423dec0078875079e2edc1fa89c9005a025400181028027002c0e28dab002600bc051801e8027002c32885f7038a036412c80128067031c0ae8bc100ee0cb2017c169082a00e4019400d80ae0032000c00101dd00a60418028805b18240144027844e0f0a011c0011df100860008eea803b000477a401b80023b9200cc0011dd1005e0008ee6801f000477e400780023b1a002ceed0003003c002805d00024d0400580050056003c0008d4b00220ea402a8add0c76229a002c001000a4d048e18006800b003c000800b00360014263802d002e023c00880012596409c71f8325004e006200bc02d001e0004005801b000a131c0088225155206143ad87590e4e1e4412d81d9259601841448e3f19aa097c01b87631e69003e00b8001039a070c2778021003a003c01a802304ba38f40358065005e))) (q (ReplayFast.packedGroup 3 0x160028001000635ac00b802900a6096401340058006000401e800f0046002c00e862d15ce3b4c9a08abd0003000c005800126ae00ac00384a5000a022403284d104b630ec00484eb09de087400f807311ce07fc029852a800b00049ab802b000a1a5c61d8007238606a400181f9204e354c0e88052800f00049ab802b018e00340114001800a001c01280150026000200ac0030076029c267801700a613bc0594013800e000c06a40078016007400280190006008c01280170c6635ac0bb400584b6004c003800f0016007415881a900060954169801b002e170c3188005015200cc0144005801e005c31880050062) (q (ReplayFast.packedGroup 2 0x4c0088015005600640028007001a000422691ff051a003a000c0110002001c00480052b2e0092000c00101cd006600080e2802b000451d401380021c32007c00129e900360008b2c801300040c6400780022c82002c0011665000e04580018006000401e80230006000401e80050016007400b8633009d) (ReplayFast.packedGroup 1 0x305fe0002001c00300160072001c00100224d9442184c08003000400b91f500050006008800b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33819 : (runProg 6 (evenMask 217) (s33819,get4 s33819 0) p33819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h82 h88 h90 h92 h100 h102 h104
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z499 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R (R Z7565 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z1084,Z4855,Z1084,Z1084⟩,⟨Z2242,(R (R Z5779 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u90 Z3009 90),Z6675,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z258,(R (R Z4012 u36 36) u100 100),Z258,Z258⟩,⟨Z1399,(R (R Z5175 u78 78) u106 106),Z1399,Z1399⟩,⟨Z2493,Z6000,Z2493,Z2493⟩,⟨Z3198,Z6941,Z3198,Z3198⟩⟩,⟨⟨Z618,(R (R Z4332 u36 36) u100 100),Z618,Z618⟩,⟨Z1659,Z5316,Z1659,Z1659⟩,⟨Z2658,Z6264,Z2658,Z2658⟩,⟨(R u127 Z3296 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4628,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2016,(R (R Z5609 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6472 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3542,Z7488,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7664 u92 92),(R u1 Z41 1)⟩,⟨(R Z1126 u88 88),Z4892,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2312,Z5833,Z2312,Z2312⟩,⟨(R u127 Z3061 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4146 u78 78),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1482,Z5202,Z1482,Z1482⟩,⟨(R u113 Z2528 113),(R Z6054 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3223,(R Z6971 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R Z696 u10 10),Z4466,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R Z1786 u36 36),(R (R Z5363 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2698 u100 100),Z6335,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3351,(R Z7291 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z965,(R Z4664 u106 106),Z965,Z965⟩,⟨Z2086,(R (R Z5668 u36 36) u100 100),Z2086,Z2086⟩,⟨Z2871,Z6540,Z2871,Z2871⟩,⟨Z3615,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z7724,(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),(R Z5084 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2351,Z5858,Z2351,Z2351⟩,⟨Z3105,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z374 u24 24),(R Z4188 u78 78),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1515,Z5245,Z1515,Z1515⟩,⟨(R u49 Z2545 49),Z6100,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3247 63),Z7034,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4512,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R Z5402 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,(R (R Z6371 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3451,(R (R Z7317 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z1006,Z4718,Z1006,Z1006⟩,⟨Z2138,(R (R Z5715 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u49 Z2920 49),Z6580,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3651,(R (R Z7527 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z3885,Z7786,Z194⟩,⟨Z1343,(R Z5143 u78 78),Z1343,Z1343⟩,⟨Z2401,(R Z5963 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3140 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4270,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5272 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6212 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3264,(R Z7200 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2788,(R (R Z6392 u24 24) u88 88),Z2788,Z2788⟩,⟨Z3500,(R (R Z7403 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1052,Z4782,Z1052,Z1052⟩,⟨Z2209,(R (R Z5763 u36 36) u100 100),Z2209,Z2209⟩,⟨Z2965,Z6624,Z2965,Z2965⟩,⟨Z3708,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7633 u92 92),(R u1 Z7 1)⟩,⟨Z1094,(R (R Z4863 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2254,(R (R Z5783 u36 36) u100 100),Z2254,Z2254⟩,⟨(R u63 Z3023 63),Z6688,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z272 u38 38),Z4026,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5183 u78 78),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R Z2504 u104 104),Z6016,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3202,(R (R Z6946 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z630 15),Z4426,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5325,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),Z6288,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3300 127),(R Z7244 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z889 u26 26),Z4636,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2027 u104 104),(R (R Z5613 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6488 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3559,(R (R Z7493 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R Z7681 u92 92),(R u1 Z90 1)⟩,⟨Z1141,(R Z5057 u78 78),Z1141,Z1141⟩,⟨Z2326,(R Z5839 u106 106),Z2326,Z2326⟩,⟨Z3071,(R Z6760 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z334 79),(R Z4160 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1495,Z5206,Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z6067,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3227,Z6987,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z730 15),Z4482,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,Z5372,Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3359,(R Z7295 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z970,Z4680,Z970,Z970⟩,⟨Z2096,(R Z5689 u106 106),Z2096,Z2096⟩,⟨(R Z2883 u24 24),Z6548,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3619,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z153,Z3864,Z7740,Z153⟩,⟨(R Z1259 u26 26),(R (R (R Z5092 u36 36) u78 78) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2358,Z5865,Z2358,Z2358⟩,⟨Z3114,(R (R Z6803 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨(R Z379 u24 24),Z4210,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1528,Z5257,Z1528,Z1528⟩,⟨(R u49 Z2549 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),(R Z7177 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4516 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),Z5409,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2764,Z2764⟩,⟨Z3458,Z7345,Z3458,Z3458⟩⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z4730,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2144,(R Z5736 u106 106),Z2144,Z2144⟩,⟨(R u49 Z2930 49),Z6591,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3668,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3931,Z7833,(R u1 Z213 1)⟩,⟨Z1355,(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5974 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),(R Z6914 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4286 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5276 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6220 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4574 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1970 102),(R (R Z5471 u36 36) u100 100),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2793 102),(R (R Z6398 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3510,(R (R Z7409 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z1059,Z4788,Z1059,Z1059⟩,⟨Z2217,(R (R Z5767 u36 36) u100 100),Z2217,Z2217⟩,⟨Z2977,(R Z6638 u104 104),Z2977,Z2977⟩,⟨Z3719,(R (R Z7552 u24 24) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R Z7639 u92 92),(R u65 Z26 65)⟩,⟨(R Z1102 u24 24),(R (R Z4867 u36 36) u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u76 Z2275 76),(R (R Z5787 u36 36) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3031 63),Z6712,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4046,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1465,(R Z5192 u78 78),Z1465,Z1465⟩,⟨(R u49 Z2511 49),(R Z6035 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3211,(R (R Z6950 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),Z4440,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5345 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,(R (R Z6296 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3319,(R Z7256 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z948,Z4648,Z948,Z948⟩,⟨Z2039,(R Z5636 u106 106),Z2039,Z2039⟩,⟨(R u127 Z2846 127),Z6504,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3585,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z7687 u92 92),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5063 u36 36) u78 78) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2339,(R Z5846 u106 106),Z2339,Z2339⟩,⟨Z3087,Z6777,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z343 79),(R Z4170 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R u113 Z2536 113),(R Z6074 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3234 63),Z6999,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4494,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1814 u100 100),(R (R Z5377 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3378,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z978,Z4694,Z978,Z978⟩,⟨Z2108,Z5704,Z2108,Z2108⟩,⟨Z2896,Z6556,Z2896,Z2896⟩,⟨Z3635,(R (R Z7519 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3874,Z7754,(R (R Z165 u12 12) u36 36)⟩,⟨Z1274,(R (R (R Z5117 u36 36) u78 78) u100 100),Z1274,Z1274⟩,⟨Z2367,Z5931,Z2367,Z2367⟩,⟨(R Z3121 u92 92),Z6873,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z401 u104 104),Z4234,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1535,Z5263,Z1535,Z1535⟩,⟨(R u113 Z2569 113),(R Z6192 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),(R Z7191 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4534,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1907 102),Z5440,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2775,(R (R Z6382 u24 24) u88 88),Z2775,Z2775⟩,⟨Z3465,Z7360,Z3465,Z3465⟩⟩,⟨⟨Z1025,(R (R Z4761 u78 78) u106 106),Z1025,Z1025⟩,⟨Z2153,Z5743,Z2153,Z2153⟩,⟨(R u113 Z2946 113),(R Z6602 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3688,(R (R Z7537 u24 24) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3978 u78 78),Z7846,(R u65 Z227 65)⟩,⟨Z1366,(R (R (R Z5154 u36 36) u78 78) u100 100),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5982 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3165 127),(R Z6920 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4300,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1628 u24 24),Z5303,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6228 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3272 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z811,(R (R Z4584 u36 36) u100 100),Z811,Z811⟩,⟨(R (R u102 Z1974 102) u104 104),Z5495,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2797,Z6420,Z2797,Z2797⟩,⟨Z3525,(R Z7437 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z1071,Z4798,Z1071,Z1071⟩,⟨Z2224,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2224,Z2224⟩,⟨(R Z2990 u26 26),Z6655,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3735,(R (R Z7557 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3797,(R Z7646 u92 92),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1122,(R Z4884 u106 106),Z1122,Z1122⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,⟨(R u127 Z3050 127),(R Z6719 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4138 u78 78),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1471,Z5197,Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z6043,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3217,(R (R Z6955 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R Z692 u10 10),Z4450,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1736 u36 36),(R Z5356 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2694 u100 100),Z6314,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3325,(R Z7279 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z952,(R Z4654 u106 106),Z952,Z952⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5656 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),Z6534,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3595,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,Z7693,(R u65 Z118 65)⟩,⟨Z1171,(R Z5072 u78 78),Z1171,Z1171⟩,⟨Z2345,Z5853,Z2345,Z2345⟩,⟨Z3094,(R (R Z6793 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z353,(R Z4178 u78 78),Z353,Z353⟩,⟨Z1508,(R (R Z5237 u36 36) u100 100),Z1508,Z1508⟩,⟨Z2541,Z6083,Z2541,Z2541⟩,⟨(R u63 Z3239 63),Z7022,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4502,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,(R (R Z5381 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2739 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3394,(R (R Z7312 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨Z985,Z4708,Z985,Z985⟩,⟨(R (R Z2133 u73 73) u106 106),(R (R Z5711 u36 36) u100 100),(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6568,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3642,(R (R Z7523 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z173,Z3879,Z7762,Z173⟩,⟨(R u90 (R u74 Z1324 74) 90),(R Z5134 u78 78),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨Z2377,Z5954,Z2377,Z2377⟩,⟨(R u63 Z3126 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4255,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1544 90),Z5267,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2575 113),(R Z6203 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3259 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4550,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1956 102),(R Z5457 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2779 u38 38),(R (R Z6387 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3493,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z1038,(R (R Z4774 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2191,Z5751,Z2191,Z2191⟩,⟨(R u113 Z2955 113),Z6615,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3696,(R (R Z7544 u24 24) u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4002,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1389 u92 92),(R Z5167 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2476,Z5994,Z2476,Z2476⟩,⟨Z3194,Z6935,Z3194,Z3194⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4310,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5310,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2636 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4588 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,(R (R Z5588 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2806,(R Z6460 u92 92),Z2806,Z2806⟩,⟨Z3536,Z7445,Z3536,Z3536⟩⟩,⟨⟨Z1076,(R (R Z4828 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2237,(R (R Z5775 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u90 Z2998 90),Z6663,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3742,(R (R Z7561 u24 24) u88 88),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R (R Z7566 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z1085,(R (R Z4860 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2243,(R (R Z5780 u36 36) u100 100),Z2243,Z2243⟩,⟨(R Z3012 u106 106),Z6676,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z261,Z4018,Z261,Z261⟩,⟨Z1401,(R (R Z5177 u78 78) u106 106),Z1401,Z1401⟩,⟨(R Z2501 u104 104),(R Z6002 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3199,Z6943,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z620 15),(R Z4344 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5317 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,Z6272,Z2665,Z2665⟩,⟨(R u127 Z3297 127),(R (R Z7237 u82 82) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z886 u26 26),Z4630,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2022,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2022,Z2022⟩,⟨(R u63 Z2820 63),(R Z6474 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3543,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7666 u92 92),(R u1 Z42 1)⟩,⟨(R Z1127 u82 82),Z4899,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2318,Z5834,Z2318,Z2318⟩,⟨(R u127 Z3062 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4150 u36 36) u78 78) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1490,Z5203,Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6062,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3224,(R Z6972 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R Z697 u10 10),Z4470,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1787 u36 36),(R Z5366 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2699 u100 100),Z6339,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3352,(R Z7292 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z966,(R Z4670 u106 106),Z966,Z966⟩,⟨Z2089,(R (R Z5669 u36 36) u100 100),Z2089,Z2089⟩,⟨Z2880,(R Z6542 u104 104),Z2880,Z2880⟩,⟨Z3616,(R (R Z7512 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,Z7726,(R u65 Z130 65)⟩,⟨Z1181,(R Z5086 u78 78),Z1181,Z1181⟩,⟨Z2352,Z5859,Z2352,Z2352⟩,⟨Z3108,(R (R Z6800 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z376 u24 24),Z4190,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1516,Z5247,Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z6172 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3248 127),Z7036,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4513 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),Z5404,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,(R (R Z6372 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3452,(R (R Z7318 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4720,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2139,(R (R Z5716 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u49 Z2921 49),Z6584,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3661,(R (R Z7528 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3886,Z7793,(R u1 Z200 1)⟩,⟨Z1344,(R Z5144 u78 78),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),(R Z6911 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4274 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5273 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6215 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3265 63),(R Z7201 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4568 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1967 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2789 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3501,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z1053,Z4783,Z1053,Z1053⟩,⟨Z2210,(R (R Z5764 u36 36) u100 100),Z2210,Z2210⟩,⟨Z2966,Z6628,Z2966,Z2966⟩,⟨Z3710,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R Z7634 u92 92),(R u1 Z8 1)⟩,⟨Z1095,(R (R Z4864 u36 36) u100 100),Z1095,Z1095⟩,⟨(R Z2263 u36 36),(R (R Z5784 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3024 63),Z6691,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z276,Z4030,Z276,Z276⟩,⟨Z1447,(R Z5186 u78 78),Z1447,Z1447⟩,⟨(R Z2505 u104 104),Z6022,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3203,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4430 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5326,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6292,Z2678,Z2678⟩,⟨Z3316,(R Z7246 u82 82),Z3316,Z3316⟩⟩,⟨⟨Z917,Z4638,Z917,Z917⟩,⟨(R Z2028 u104 104),(R (R Z5614 u36 36) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6492 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3560,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R Z7683 u92 92),(R u1 Z91 1)⟩,⟨Z1142,(R Z5060 u78 78),Z1142,Z1142⟩,⟨Z2327,(R Z5843 u106 106),Z2327,Z2327⟩,⟨Z3079,(R Z6762 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4162 u78 78) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1496,Z5207,Z1496,Z1496⟩,⟨(R u113 Z2533 113),Z6068,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3228,Z6990,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z731 15),Z4484,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,(R (R Z5374 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3372,Z7296,Z3372,Z3372⟩⟩,⟨⟨Z972,Z4682,Z972,Z972⟩,⟨Z2099,(R Z5692 u106 106),Z2099,Z2099⟩,⟨(R Z2884 u24 24),Z6551,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3620,(R (R Z7516 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,Z7747,(R Z162 u12 12)⟩,⟨(R u90 Z1262 90),(R Z5099 u78 78),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2360,Z5870,Z2360,Z2360⟩,⟨Z3118,(R (R Z6804 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z380,(R (R Z4214 u36 36) u100 100),Z380,Z380⟩,⟨Z1530,(R (R Z5258 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2550 49),(R Z6184 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3252 127),(R Z7186 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4522,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),Z5411,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2766,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2766,Z2766⟩,⟨Z3460,(R Z7346 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z4751 u78 78),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2147,(R Z5737 u106 106),Z2147,Z2147⟩,⟨(R u49 Z2932 49),Z6595,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3670,(R (R Z7533 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3946 u106 106),Z7836,(R u65 Z221 65)⟩,⟨Z1356,(R (R (R Z5151 u36 36) u78 78) u100 100),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5975 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3162 127),(R Z6916 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4290,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5288,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6222 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4576 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5472 u36 36) u100 100),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2794,(R (R Z6399 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3517,(R (R Z7410 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1063,(R (R Z4789 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2218,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2218,Z2218⟩,⟨(R Z2987 u26 26),(R Z6648 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3726,(R (R Z7553 u24 24) u88 88),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R Z7640 u92 92),(R u65 Z27 65)⟩,⟨Z1110,(R Z4876 u106 106),Z1110,Z1110⟩,⟨(R u76 Z2278 76),(R (R Z5788 u36 36) u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3037 63),(R Z6714 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R Z4122 u78 78),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1468,Z5193,Z1468,Z1468⟩,⟨(R u49 Z2514 49),(R Z6036 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3212,(R (R Z6951 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z4442 u106 106),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1712,Z5350,Z1712,Z1712⟩,⟨Z2686,Z6299,Z2686,Z2686⟩,⟨Z3320,(R Z7263 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z949,(R Z4649 u106 106),Z949,Z949⟩,⟨Z2040,Z5638,Z2040,Z2040⟩,⟨(R u127 Z2847 127),Z6511,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3589,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R Z7690 u104 104),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R Z5069 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2342,(R Z5847 u106 106),Z2342,Z2342⟩,⟨Z3091,(R (R Z6779 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z344 79),(R Z4172 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1502,Z5218,Z1502,Z1502⟩,⟨(R u113 Z2537 113),(R Z6076 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3235 63),Z7007,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4496,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1815 u100 100),(R (R Z5378 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3380,(R (R Z7309 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z979,Z4696,Z979,Z979⟩,⟨Z2121,Z5707,Z2121,Z2121⟩,⟨(R Z2906 u104 104),Z6559,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3637,(R (R Z7520 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3875,Z7755,(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1287 u73 73),(R Z5125 u78 78),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R Z2369 u38 38),Z5939,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3122 u92 92),(R Z6901 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4238,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1537 90),Z5264,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2570 113),(R Z6196 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3256 127),(R Z7192 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4538,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R (R Z5444 u36 36) u100 100),Z1911,Z1911⟩,⟨(R Z2776 u38 38),(R (R Z6383 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3488,Z7375,Z3488,Z3488⟩⟩,⟨⟨Z1026,Z4768,Z1026,Z1026⟩,⟨(R Z2159 u10 10),Z5747,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2947 113),Z6607,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3689,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3982,Z7848,(R u65 Z232 65)⟩,⟨Z1367,(R (R (R Z5155 u36 36) u78 78) u100 100),Z1367,Z1367⟩,⟨Z2454,(R Z5984 u92 92),Z2454,Z2454⟩,⟨(R u127 Z3166 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4302,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1629,Z5307,Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z6232 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4585 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1975 102),Z5501,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2798 102),Z6436,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3527,Z7439,Z3527,Z3527⟩⟩,⟨⟨Z1072,(R (R Z4803 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2229,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2229,Z2229⟩,⟨(R Z2991 u26 26),Z6656,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3737,(R (R Z7558 u24 24) u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3799,(R Z7647 u92 92),(R u1 Z36 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4885 u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z6721,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4140 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1478,(R (R Z5198 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3218,(R (R Z6956 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R Z693 u10 10),Z4452,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1737 u38 38),Z5359,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2695,Z6319,Z2695,Z2695⟩,⟨Z3326,(R Z7281 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z960,(R Z4658 u106 106),Z960,Z960⟩,⟨(R (R Z2053 u36 36) u38 38),Z5659,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2855,Z6536,Z2855,Z2855⟩,⟨Z3596,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,Z7696,(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z5078 u36 36) u78 78) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,Z5855,Z2347,Z2347⟩,⟨Z3096,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3096,Z3096⟩⟩,⟨⟨Z360,(R Z4180 u78 78),Z360,Z360⟩,⟨Z1509,(R Z5240 u106 106),Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z6087,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),Z7023,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4504,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1886,(R Z5398 u106 106),Z1886,Z1886⟩,⟨(R u113 Z2743 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3395,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z986,Z4710,Z986,Z986⟩,⟨(R (R Z2134 u73 73) u106 106),(R (R Z5712 u36 36) u100 100),(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6571,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3644,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3880,Z7765,(R u76 Z175 76)⟩,⟨(R u90 (R u74 Z1333 74) 90),(R Z5136 u78 78),(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨(R u102 Z2382 102),Z5955,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3127 63),(R Z6906 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4262,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1550 u78 78),(R (R Z5269 u36 36) u100 100),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2593 u82 82),(R Z6204 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3260 127),(R Z7196 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4558 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1957 102),Z5461,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2781,(R (R Z6388 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3495,(R (R Z7400 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1046,Z4776,Z1046,Z1046⟩,⟨Z2197,Z5752,Z2197,Z2197⟩,⟨(R u113 Z2956 113),Z6616,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3697,(R (R Z7545 u24 24) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1390 u92 92),(R Z5168 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2477,Z5996,Z2477,Z2477⟩,⟨Z3195,Z6936,Z3195,Z3195⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4320,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R Z1655 u92 92),Z5311,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2645,(R Z6248 u92 92),Z2645,Z2645⟩,⟨(R u127 Z3293 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4622 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R (R Z5598 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u63 Z2808 63),(R Z6464 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3538,Z7451,Z3538,Z3538⟩⟩,⟨⟨Z1081,(R (R Z4839 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2238,(R (R Z5776 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3002,Z6667,Z3002,Z3002⟩,⟨Z3745,(R (R Z7562 u24 24) u88 88),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R Z7581 u104 104),(R u1 Z5 1)⟩,⟨Z1086,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1086,Z1086⟩,⟨Z2245,(R (R Z5781 u36 36) u100 100),Z2245,Z2245⟩,⟨Z3018,Z6683,Z3018,Z3018⟩⟩,⟨⟨Z264,(R Z4022 u106 106),Z264,Z264⟩,⟨Z1403,(R Z5178 u78 78),Z1403,Z1403⟩,⟨(R Z2502 u104 104),Z6007,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3200,Z6944,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),Z4422,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5320 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,Z6276,Z2669,Z2669⟩,⟨(R u127 Z3298 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z887,Z4632,Z887,Z887⟩,⟨(R Z2024 u104 104),(R (R Z5611 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2823 63),(R Z6476 u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3553,(R (R Z7490 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R Z7673 u92 92),(R u1 Z45 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4900,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2319,Z5836,Z2319,Z2319⟩,⟨(R u127 Z3063 127),(R Z6755 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4152 u36 36) u78 78) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1493,Z5204,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6064,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3225,(R Z6979 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4474 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),Z5369,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6344,Z2700,Z2700⟩,⟨Z3353,(R (R Z7293 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z967,Z4676,Z967,Z967⟩,⟨Z2090,(R (R Z5670 u36 36) u100 100),Z2090,Z2090⟩,⟨(R Z2881 u24 24),(R Z6544 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3617,(R (R Z7513 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3860,Z7731,Z139⟩,⟨Z1235,(R Z5087 u78 78),Z1235,Z1235⟩,⟨Z2354,Z5862,Z2354,Z2354⟩,⟨Z3109,(R (R Z6801 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R Z377 u24 24),Z4202,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1520,(R (R Z5248 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2547 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3249 127),(R Z7173 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4514 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,Z5405,Z1897,Z1897⟩,⟨Z2755,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2755,Z2755⟩,⟨Z3455,(R Z7341 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4724,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2141,(R Z5733 u106 106),Z2141,Z2141⟩,⟨(R u49 Z2927 49),Z6587,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3663,(R (R Z7529 u24 24) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3895,(R Z7822 u104 104),(R u1 Z201 1)⟩,⟨Z1349,(R Z5146 u78 78),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5968,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),(R Z6912 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4276 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5274 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6216 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4570 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1968 102),(R (R Z5468 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2790,(R (R Z6395 u24 24) u88 88),Z2790,Z2790⟩,⟨Z3505,(R (R Z7406 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z1057,Z4784,Z1057,Z1057⟩,⟨Z2211,(R (R Z5765 u36 36) u100 100),Z2211,Z2211⟩,⟨Z2971,(R Z6632 u104 104),Z2971,Z2971⟩,⟨Z3716,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R Z7635 u92 92),(R u1 Z18 1)⟩,⟨Z1096,(R (R Z4865 u36 36) u100 100),Z1096,Z1096⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5785 u36 36) u100 100),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 Z3025 63),Z6695,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4034,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1452,(R Z5187 u78 78),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6023,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3208,(R (R Z6948 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4432 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5341,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2680,(R (R Z6294 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3317,(R Z7253 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z922,Z4640,Z922,Z922⟩,⟨Z2029,(R (R Z5615 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6495,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3561,(R (R Z7496 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R Z7684 u92 92),(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),(R Z5061 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2328,(R Z5844 u106 106),Z2328,Z2328⟩,⟨Z3085,(R Z6763 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4164 u78 78) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1497,Z5211,Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z6070,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3229,(R Z6994 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z732 15),(R Z4486 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5375 u36 36) u100 100) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3373,Z7305,Z3373,Z3373⟩⟩,⟨⟨Z973,Z4690,Z973,Z973⟩,⟨Z2104,Z5694,Z2104,Z2104⟩,⟨(R Z2885 u24 24),Z6552,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3632,(R (R Z7517 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3868,(R Z7749 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨(R u90 Z1265 90),(R Z5100 u78 78),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2361,Z5915,Z2361,Z2361⟩,⟨(R Z3119 u92 92),(R (R Z6805 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z390,(R (R Z4216 u36 36) u100 100),Z390,Z390⟩,⟨(R u90 Z1531 90),(R Z5261 u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2551 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4526 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),Z5414,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2768,(R (R Z6379 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3462,Z7349,Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4753 u78 78),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2148,Z5738,Z2148,Z2148⟩,⟨(R u113 Z2940 113),Z6596,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3680,(R (R Z7534 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3951,Z7839,(R u65 Z225 65)⟩,⟨Z1357,(R (R (R Z5152 u36 36) u78 78) u100 100),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5976 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3163 127),Z6917,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4294,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,Z5289,Z1606,Z1606⟩,⟨(R u113 Z2623 113),(R Z6223 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4578 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5486,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2795 102),Z6408,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3521,(R Z7411 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z1069,(R Z4792 u106 106),Z1069,Z1069⟩,⟨Z2219,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2219,Z2219⟩,⟨(R Z2988 u26 26),(R Z6650 u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3729,(R (R Z7555 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7641 u92 92),(R u65 Z29 65)⟩,⟨Z1111,Z4882,Z1111,Z1111⟩,⟨(R u76 Z2287 76),(R Z5818 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3045 127),Z6716,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,(R Z4126 u78 78),Z300,Z300⟩,⟨Z1469,Z5195,Z1469,Z1469⟩,⟨(R u49 Z2515 49),Z6040,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3214,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z680,(R Z4444 u106 106),Z680,Z680⟩,⟨(R (R Z1733 u36 36) u38 38),Z5352,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2688,(R Z6303 u92 92),Z2688,Z2688⟩,⟨Z3321,(R Z7264 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z950,(R Z4650 u106 106),Z950,Z950⟩,⟨Z2050,Z5648,Z2050,Z2050⟩,⟨(R u127 Z2849 127),Z6512,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3591,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,Z7691,(R u65 Z116 65)⟩,⟨Z1167,(R Z5070 u78 78),Z1167,Z1167⟩,⟨Z2343,(R Z5848 u106 106),Z2343,Z2343⟩,⟨Z3092,(R Z6781 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z346 79),(R Z4174 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1503,Z5235,Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6079,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3237 63),(R Z7016 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4498,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1817,(R (R Z5379 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3392,(R (R Z7310 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z980,Z4698,Z980,Z980⟩,⟨(R Z2130 u106 106),(R (R Z5709 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2907 u88 88),Z6563,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3639,(R (R Z7521 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3876,Z7758,(R (R Z167 u12 12) u36 36)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R (R (R Z5128 u36 36) u78 78) u100 100),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R Z2373 u38 38),Z5943,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3123 u92 92),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4246,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1539 90),Z5265,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2572 113),(R Z6199 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),(R Z7193 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4542,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,Z5451,Z1923,Z1923⟩,⟨(R Z2777 u38 38),(R (R Z6384 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3489,Z7393,Z3489,Z3489⟩⟩,⟨⟨Z1027,Z4771,Z1027,Z1027⟩,⟨(R Z2162 u10 10),Z5748,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2952 113),Z6608,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3690,(R (R Z7542 u24 24) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3986,Z7852,(R u65 Z233 65)⟩,⟨Z1382,(R (R (R Z5156 u36 36) u78 78) u100 100),Z1382,Z1382⟩,⟨Z2465,Z5990,Z2465,Z2465⟩,⟨Z3177,Z6933,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z600 76),Z4306,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1630 u24 24),Z5308,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6235,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4586 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5506,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u102 Z2799 102),Z6444,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3528,Z7440,Z3528,Z3528⟩⟩,⟨⟨Z1074,(R Z4806 u106 106),Z1074,Z1074⟩,⟨Z2235,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2235,Z2235⟩,⟨Z2992,Z6659,Z2992,Z2992⟩,⟨Z3739,(R (R Z7559 u24 24) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3800,(R Z7651 u92 92),(R u1 Z38 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4887 u106 106),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2303,Z5830,Z2303,Z2303⟩,⟨(R u127 Z3056 127),Z6729,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4142 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1480,Z5200,Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3220,(R (R Z6957 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z694 u10 10),Z4454,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z5361,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R Z2696 u100 100),(R Z6322 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3327,(R Z7286 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z963,(R Z4660 u106 106),Z963,Z963⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨Z2859,Z6538,Z2859,Z2859⟩,⟨Z3613,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,Z7718,(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),(R (R Z5081 u78 78) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2348,Z5856,Z2348,Z2348⟩,⟨Z3099,(R (R Z6795 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z366,(R Z4182 u78 78),Z366,Z366⟩,⟨Z1510,Z5243,Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6091,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3242 63),Z7026,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4506,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),(R Z5399 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3397,(R (R Z7315 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z990,Z4712,Z990,Z990⟩,⟨(R Z2135 u73 73),(R (R Z5713 u36 36) u100 100),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6572,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3645,(R (R Z7525 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3881,Z7768,(R u76 Z184 76)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R (R Z5138 u36 36) u78 78) u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u102 Z2388 102),Z5956,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3128 63),(R Z6907 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4266,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R (R Z6206 u82 82) u104 104),Z2594,Z2594⟩,⟨(R u127 Z3261 127),(R Z7197 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4560 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1958 102),Z5463,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2782 102),(R (R Z6390 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3496,(R (R Z7401 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1048,Z4780,Z1048,Z1048⟩,⟨Z2198,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2198,Z2198⟩,⟨(R u113 Z2958 113),Z6619,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3701,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z244,Z4006,Z244,Z244⟩,⟨(R Z1392 u92 92),(R (R Z5173 u78 78) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2478,Z5998,Z2478,Z2478⟩,⟨Z3196,Z6937,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z609 76),Z4324,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1656 u88 88),Z5312,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2647,Z6256,Z2647,Z2647⟩,⟨(R u127 Z3294 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4624 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R Z5601 u106 106),Z2002,Z2002⟩,⟨(R u63 Z2811 63),(R (R Z6468 u92 92) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3539,Z7459,Z3539,Z3539⟩⟩,⟨⟨Z1082,(R (R Z4849 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2240,(R (R Z5777 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u90 Z3004 90),Z6669,(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3746,(R (R Z7563 u24 24) u88 88),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,Z7584,(R u1 Z6 1)⟩,⟨Z1093,(R (R Z4862 u36 36) u100 100),Z1093,Z1093⟩,⟨Z2248,(R (R Z5782 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u63 Z3019 63),Z6684,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4024 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1412,(R Z5179 u78 78),Z1412,Z1412⟩,⟨Z2503,Z6015,Z2503,Z2503⟩,⟨Z3201,Z6945,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),Z4424,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5323,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),Z6280,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3299 127),(R Z7243 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4634,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2025 u104 104),(R (R Z5612 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),(R Z6482 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3555,(R (R Z7491 u24 24) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3817,(R Z7677 u92 92),Z88⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨Z2321,(R Z5838 u106 106),Z2321,Z2321⟩,⟨Z3068,(R Z6756 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z331 79),(R Z4158 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1494,Z5205,Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z6066,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3226,(R Z6980 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4476 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),Z5371,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3357,Z7294,Z3357,Z3357⟩⟩,⟨⟨Z969,Z4678,Z969,Z969⟩,⟨Z2095,(R (R Z5671 u36 36) u100 100),Z2095,Z2095⟩,⟨(R Z2882 u24 24),Z6547,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3618,(R (R Z7514 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7737,Z141⟩,⟨Z1247,(R Z5091 u78 78),Z1247,Z1247⟩,⟨Z2355,Z5863,Z2355,Z2355⟩,⟨Z3111,(R (R Z6802 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R Z378 u24 24),Z4206,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1527 90),Z5254,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2548 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4515 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),Z5408,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2757,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2757,Z2757⟩,⟨Z3456,Z7343,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z4726,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2142,(R Z5734 u106 106),Z2142,Z2142⟩,⟨(R u49 Z2929 49),Z6588,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3665,(R (R Z7530 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3907,(R Z7827 u104 104),(R u1 Z211 1)⟩,⟨Z1350,(R (R (R Z5149 u36 36) u78 78) u100 100),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5970,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),(R Z6913 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4282,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5275 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6219 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3267 63),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4572 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1969 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2791 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3506,(R (R Z7408 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1058,Z4787,Z1058,Z1058⟩,⟨Z2212,(R (R Z5766 u36 36) u100 100),Z2212,Z2212⟩,⟨Z2976,(R Z6636 u104 104),Z2976,Z2976⟩,⟨Z3718,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R Z7638 u92 92),(R u65 Z24 65)⟩,⟨(R Z1100 u24 24),(R (R Z4866 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2274,(R (R Z5786 u36 36) u100 100),Z2274,Z2274⟩,⟨(R u63 Z3030 63),Z6703,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 Z283 102),Z4038,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1464,(R Z5189 u78 78),Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z6024,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3209,(R (R Z6949 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),Z4438,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5342 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2682,(R (R Z6295 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3318,(R Z7255 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z941,Z4646,Z941,Z941⟩,⟨Z2038,(R (R Z5616 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u127 Z2841 127),Z6496,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3575,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R Z7685 u92 92),(R u1 Z102 1)⟩,⟨(R Z1151 u24 24),(R Z5062 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2329,(R Z5845 u106 106),Z2329,Z2329⟩,⟨Z3086,(R (R Z6765 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),(R Z4166 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1499,(R (R Z5212 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6071,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3232 63),Z6997,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4490,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1813 u100 100),(R (R Z5376 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3375,(R (R Z7307 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z974,Z4692,Z974,Z974⟩,⟨Z2107,Z5696,Z2107,Z2107⟩,⟨Z2886,Z6555,Z2886,Z2886⟩,⟨Z3633,(R (R Z7518 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3873,(R Z7753 u104 104),(R Z164 u36 36)⟩,⟨(R u90 Z1268 90),(R Z5116 u78 78),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2364,Z5922,Z2364,Z2364⟩,⟨(R Z3120 u92 92),(R Z6827 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4226 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1533 90),Z5262,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2568 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4530,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1906 102),(R (R Z5433 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2774 u38 38),(R (R Z6380 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3464,Z7351,Z3464,Z3464⟩⟩,⟨⟨Z1023,(R (R (R Z4758 u36 36) u78 78) u100 100),Z1023,Z1023⟩,⟨Z2150,Z5739,Z2150,Z2150⟩,⟨(R u113 Z2943 113),Z6600,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3686,(R (R Z7535 u24 24) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3955,Z7845,(R u65 Z226 65)⟩,⟨Z1361,(R (R (R Z5153 u36 36) u78 78) u100 100),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5980,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3164 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4298,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1627 u24 24),(R Z5296 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),(R Z6227 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4580 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5490 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2796 102),Z6412,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3524,(R Z7432 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z1070,Z4795,Z1070,Z1070⟩,⟨Z2223,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2223,Z2223⟩,⟨(R Z2989 u26 26),(R Z6652 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3733,(R (R Z7556 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R Z7642 u92 92),(R u65 Z30 65)⟩,⟨Z1112,(R Z4883 u106 106),Z1112,Z1112⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5819 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4128 u78 78),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1470,Z5196,Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6042,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3215,(R (R Z6954 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z691,Z4446,Z691,Z691⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5353 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2691,Z6312,Z2691,Z2691⟩,⟨Z3324,(R (R Z7273 u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z951,(R Z4652 u106 106),Z951,Z951⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5653 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),Z6520,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3594,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,Z7692,(R u65 Z117 65)⟩,⟨Z1168,(R Z5071 u78 78),Z1168,Z1168⟩,⟨Z2344,(R Z5849 u106 106),Z2344,Z2344⟩,⟨Z3093,Z6791,Z3093,Z3093⟩⟩,⟨⟨Z349,(R Z4176 u78 78),Z349,Z349⟩,⟨Z1504,Z5236,Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z6080,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3238 63),(R Z7021 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4500,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,(R (R Z5380 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3393,(R (R Z7311 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z984,Z4706,Z984,Z984⟩,⟨(R (R Z2131 u73 73) u106 106),(R (R (R Z5710 u36 36) u100 100) u106 106),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6564,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3641,(R (R Z7522 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3878,Z7759,(R u76 Z172 76)⟩,⟨(R u90 Z1321 90),(R (R Z5131 u78 78) u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u102 Z2376 102),Z5947,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3124,(R Z6904 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4250,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1541,Z5266,Z1541,Z1541⟩,⟨(R u113 Z2573 113),(R Z6200 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3258 127),(R Z7194 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z758,Z4546,Z758,Z758⟩,⟨(R u102 Z1955 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2778 u38 38),(R (R Z6386 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3491,(R (R Z7398 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z1037,Z4773,Z1037,Z1037⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨(R u113 Z2953 113),Z6611,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3691,(R (R Z7543 u24 24) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3998,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1388 u92 92),(R (R Z5165 u78 78) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2475,Z5992,Z2475,Z2475⟩,⟨Z3185,(R Z6934 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4308,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R Z1631 u24 24),Z5309,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4587 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5508,Z1977,Z1977⟩,⟨Z2801,(R Z6456 u92 92),Z2801,Z2801⟩,⟨Z3531,Z7442,Z3531,Z3531⟩⟩,⟨⟨Z1075,Z4811,Z1075,Z1075⟩,⟨Z2236,(R (R Z5774 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u90 Z2995 90),Z6660,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3741,(R (R Z7560 u24 24) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3810,(R Z7662 u92 92),(R u1 Z39 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4890,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2304,Z5831,Z2304,Z2304⟩,⟨(R u127 Z3057 127),(R Z6749 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4144 u78 78),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1481,(R Z5201 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2527 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3221,(R (R Z6958 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z695,Z4458,Z695,Z695⟩,⟨Z1765,Z5362,Z1765,Z1765⟩,⟨(R Z2697 u100 100),(R Z6323 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3328,(R Z7290 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z964,(R Z4662 u106 106),Z964,Z964⟩,⟨Z2084,(R (R Z5664 u36 36) u100 100),Z2084,Z2084⟩,⟨Z2860,Z6539,Z2860,Z2860⟩,⟨Z3614,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,Z7722,(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),(R Z5083 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2349,Z5857,Z2349,Z2349⟩,⟨Z3100,(R (R Z6796 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z368,(R Z4186 u78 78),Z368,Z368⟩,⟨Z1514,Z5244,Z1514,Z1514⟩,⟨(R u49 Z2544 49),Z6095,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),Z7030,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4510,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),(R Z5400 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3399,(R (R Z7316 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z995 u24 24),Z4716,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2137,(R (R Z5714 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u49 Z2917 49),(R Z6576 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3649,(R (R Z7526 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3882,Z7783,(R (R Z190 u66 66) u100 100)⟩,⟨Z1341,(R (R Z5141 u78 78) u106 106),Z1341,Z1341⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5962 u82 82),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u63 Z3136 63),(R Z6908 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,Z4268,Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5271 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6211 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3263 127),(R Z7199 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),(R (R Z5465 u36 36) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2787 102),(R (R Z6391 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3498,(R (R Z7402 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1051,Z4781,Z1051,Z1051⟩,⟨Z2203,(R (R Z5762 u36 36) u100 100),Z2203,Z2203⟩,⟨Z2961,Z6623,Z2961,Z2961⟩,⟨Z3703,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4010 u36 36) u100 100),Z247,Z247⟩,⟨Z1393,(R (R Z5174 u78 78) u106 106),Z1393,Z1393⟩,⟨Z2479,Z5999,Z2479,Z2479⟩,⟨Z3197,(R Z6939 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z4330 u36 36) u100 100),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5315,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2652,Z6260,Z2652,Z2652⟩,⟨(R u127 Z3295 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4626,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,Z5604,Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R Z6470 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3540,Z7486,Z3540,Z3540⟩⟩,⟨⟨Z1083,(R Z4852 u106 106),Z1083,Z1083⟩,⟨Z2241,(R (R Z5778 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u90 Z3006 90),Z6672,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3756,(R (R Z7564 u24 24) u88 88),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33819 ok33819)

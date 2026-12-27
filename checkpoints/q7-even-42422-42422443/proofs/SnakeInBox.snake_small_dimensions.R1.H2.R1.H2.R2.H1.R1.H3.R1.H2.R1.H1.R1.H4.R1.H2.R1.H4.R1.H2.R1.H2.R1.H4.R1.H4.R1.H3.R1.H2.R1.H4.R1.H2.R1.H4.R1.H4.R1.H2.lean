import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s39186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 2550431752) (lf 57349)) (node (lf 2214830105) (lf 1116994973108994106) (lf 9002893911361545863218) (lf 2214830105)) (node (lf 113812943986823) (lf 7379481341585722294300) (lf 113812943986823) (lf 113812943986823)) (node (lf 138554573168874) (lf 9298276023513268551766) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476770955) (lf 3342691) (lf 909804095509135372) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 1008923977362178134) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893181585) (lf 9297969756748374245422) (lf 13893181585) (lf 13893181585)) (node (lf 16712114405) (lf 909804096918732812) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 981891930814890000) (lf 81370840072212) (lf 5570256915)) (node (lf 1107989974220161174) (lf 8264952072126085890064) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549304248956272712) (lf 981883680853688372) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 141304224719037) (lf 14966128676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959660571) (lf 1134996726765027356) (lf 103361072824356) (lf 3959660571)) (node (lf 103916399665309) (lf 8855220865286147522584) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990819) (lf 9150548936441364922432) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 945863680263340100) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1098971775351734280) (lf 1204363)) (node (lf 15100813465) (lf 1008913531800387648) (lf 8707746011679214305340) (lf 15100813465)) (node (lf 4899528713) (lf 9297969746852769595420) (lf 4899528713) (lf 4899528713)) (node (lf 16040911023) (lf 105013292728328) (lf 16040911023) (lf 16040911023))) (node (node (lf 5167620109) (lf 3195253) (lf 7305676342096147333132) (lf 5167620109)) (node (lf 131954281660560) (lf 1135030262339436640) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026183699) (lf 7600959373956556062766) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880279) (lf 860280997248581652) (lf 16577880279) (lf 16577880279))) (node (node (lf 83417800140907063963435012) (lf 783709902542848024) (lf 7748434233061047418900) (lf 83417800140907063963435012)) (node (lf 2040001) (lf 9298023783451228373008) (lf 2040001) (lf 2040001)) (node (lf 1843419) (lf 9298167918430513791028) (lf 1843419) (lf 1843419)) (node (lf 909407) (lf 115455096930342) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 1008901984982138926) (lf 1062960569982205988) (lf 1286173)) (node (lf 516151) (lf 8855274908481676066840) (lf 516151) (lf 516151)) (node (lf 134156258156740) (lf 1117002666804346952) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424537) (lf 1062958376529264710) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 891820483057057800) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1008916278633300040) (lf 8707755023276515573828) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 9298023790048298139676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 108858027065352) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 3473789) (lf 7748479264659274694668) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 7895891089861657165840) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400341) (lf 8265105211006091182126) (lf 16443400341) (lf 16443400341)) (node (lf 8389615707) (lf 1004418175557320724) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147990677) (lf 1008895936929988632) (lf 8707754996888236507156) (lf 12147990677)) (node (lf 138001260109995) (lf 8265069165716397735952) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 900822185156345914) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 1098983323848310826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638229) (lf 981883685752750132) (lf 1098981670956531750) (lf 103914654638229)) (node (lf 2105537) (lf 9150485864056349065240) (lf 2105537) (lf 2105537)) (node (lf 13282196226605860028488) (lf 9298239987019668127816) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326245) (lf 1062964968028889170) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 666609713215078412) (lf 13745036271623)) (node (lf 2885984269) (lf 131954482479180) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 8265069172313467502620) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 105012755988492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224988445433233416) (lf 783715955024183312) (lf 909804097522712588) (lf 1224988445433233416)) (node (lf 16443154611) (lf 6862972500923845558288) (lf 16443154611) (lf 16443154611)) (node (lf 135804116066455) (lf 864790089602433076) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 105015977410596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 864780749122306076) (lf 891806189405683748) (lf 12282159239)) (node (lf 4094124061) (lf 7084252369413516525592) (lf 4094124061) (lf 4094124061)) (node (lf 876579) (lf 8855337980866691924032) (lf 876579) (lf 876579)) (node (lf 17249018097) (lf 882808887433527356) (lf 17249018097) (lf 17249018097))) (node (node (lf 778255) (lf 1008906383028650038) (lf 882798992432857130) (lf 778255)) (node (lf 15369576645) (lf 8265105198911463276568) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234301610) (lf 1135030259721961548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 801717702841434120) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 107756703219720) (lf 155659)) (node (lf 2214797329) (lf 900827140743299136) (lf 9002902918560800620594) (lf 2214797329)) (node (lf 127008023109831) (lf 8855220867485170778140) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 9298239996915272777818) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476885643) (lf 3309929) (lf 1098955282677268492) (lf 11476885643)) (node (lf 16040452267) (lf 1135024766928781398) (lf 16040452267) (lf 16040452267)) (node (lf 16175079625) (lf 8264979110216524578862) (lf 16175079625) (lf 16175079625)) (node (lf 16443547829) (lf 105012756545548) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 1080971122617221136) (lf 846758097832951828) (lf 10403094675)) (node (lf 12953510041) (lf 819734302119346192) (lf 12953510041) (lf 12953510041)) (node (lf 1794139) (lf 1135006070465986612) (lf 1794139) (lf 1794139)) (node (lf 16980549869) (lf 134148203995172) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959644171) (lf 878301994572759086) (lf 909834881834975268) (lf 3959644171)) (node (lf 139101174472885) (lf 7084360455804573614104) (lf 139101174472885) (lf 139101174472885)) (node (lf 7852597349) (lf 9298140903429819285568) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 122608700686404) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3195211) (lf 909824986230177800) (lf 1597587)) (node (lf 303139) (lf 1116999922857476160) (lf 8707755018878469062716) (lf 303139)) (node (lf 57729259970569) (lf 837755297698627612) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 6375637000) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 702640716170477700) (lf 3252619) (lf 8707628891700623392780) (lf 702640716170477700)) (node (lf 63225610018867) (lf 1135039058432458864) (lf 63225610018867) (lf 63225610018867)) (node (lf 12470512453668770955282) (lf 9150485876150976970798) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 1004400583371014164) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931262867980292) (lf 878301993096364056) (lf 7231970434992514236436) (lf 10182836931262867980292)) (node (lf 1531963) (lf 8265042144118633463824) (lf 1531963) (lf 1531963)) (node (lf 1794205) (lf 864791189114060854) (lf 1794205) (lf 1794205)) (node (lf 2105583) (lf 129757338239014) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 1116999921649516590) (lf 1098993765584617508) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 7600923333064909127704) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 8265069196502723313736) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 945866978798223434) (lf 3473693) (lf 3473693)))) (node (node (node (lf 107762072780933) (lf 3227987) (lf 1098986069003108360) (lf 107762072780933)) (node (lf 3154468875) (lf 1117002671837872200) (lf 1062957271447568452) (lf 3154468875)) (node (lf 981897982089117834) (lf 8265042150715703230492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 122609640030216) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 3383707) (lf 7305793435686459179020) (lf 9731956871)) (node (lf 33538661834773) (lf 9150269686876188377104) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443285653) (lf 8855446057362144362542) (lf 16443285653) (lf 16443285653)) (node (lf 8255266907) (lf 1062954525352886292) (lf 8255266907) (lf 8255266907))) (node (node (lf 1677910035) (lf 1080971123154092056) (lf 1098959680724336660) (lf 1677910035)) (node (lf 9224227824150620029098) (lf 9150548910053085855760) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1135009369000869946) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 1004406082942500914) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386137229) (lf 1080962877555081268) (lf 1062958370958917670) (lf 103914386137229)) (node (lf 614467) (lf 981868287690899480) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 1008919572671742028) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 129755190755432) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 7231790286609372577804) (lf 79791760533807327459983364)) (node (lf 7315218445) (lf 138551552344140) (lf 7315218445) (lf 7315218445)) (node (lf 12322920488879339945998) (lf 8855446047466539712540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867061) (lf 122604942049292) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956877) (lf 878301992559493136) (lf 8707809035685718540300) (lf 9731956877)) (node (lf 12685058197) (lf 8043564121643404345360) (lf 12685058197) (lf 12685058197)) (node (lf 1108007568553853078) (lf 8265006135112823734324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419772) (lf 107758515421220) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 107212853313564) (lf 1098971775351734308) (lf 1253401)) (node (lf 35738221977629) (lf 8264843990133075312664) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 963875879145537600) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 105015977771068) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 1116999922186387510) (lf 1062942977796407338) (lf 1319055)) (node (lf 1630279) (lf 8265123213309972791320) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 8043744299713359953998) (lf 7315742797) (lf 7315742797)) (node (lf 3424565) (lf 909804095508938760) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 129749620129800) (lf 1138821)) (node (lf 6509830161) (lf 107215269232704) (lf 945853785262669874) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 7084360458003596869660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 9298276037806919712880) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3375473) (lf 882782497342275596) (lf 1155085)) (node (lf 1581231) (lf 1080983770423492698) (lf 1581231) (lf 1581231)) (node (lf 131956429406408) (lf 7379562416274619760686) (lf 131956429406408) (lf 131956429406408)) (node (lf 8121147479) (lf 1098983321835044876) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 1134996725959720976) (lf 6567806583544469602324) (lf 12013756563)) (node (lf 16711606425) (lf 8264979093723850162192) (lf 16711606425) (lf 16711606425)) (node (lf 12765696389844702937114) (lf 9150512901047276126260) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445872513900345131196) (lf 122607492284454) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550643867) (lf 900815593925050414) (lf 1098986069003108388) (lf 12550643867)) (node (lf 1135012671898730676) (lf 8264952076524132401176) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7315693637) (lf 9150666030031676768320) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 1098986074036666436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1098976173398310920) (lf 1409359877)) (node (lf 1400995) (lf 109962102145096) (lf 8707773033276978577468) (lf 1400995)) (node (lf 1663051) (lf 9297996768450533867548) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171752) (lf 93464864047112) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85771370446980) (lf 3473785) (lf 7305712370893166362636) (lf 85771370446980)) (node (lf 63225878437907) (lf 6420151563962208682000) (lf 63225878437907) (lf 63225878437907)) (node (lf 16309248211) (lf 981880382318805038) (lf 16309248211) (lf 16309248211)) (node (lf 8121131113) (lf 882786897200971796) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537312403) (lf 900827138058944536) (lf 846758100785922068) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 927820693310636048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980385949) (lf 1008906378532192310) (lf 16980385949) (lf 16980385949)) (node (lf 2056431) (lf 846770194809847850) (lf 2056431) (lf 2056431))) (node (node (lf 10478020865789331144716) (lf 878304193998700596) (lf 846770192460890150) (lf 10478020865789331144716)) (node (lf 1441222253865320508) (lf 8855301930079440338968) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 135255904018630) (lf 8265123239698251857992) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408159) (lf 1062960569982206015) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 111057654333448) (lf 2617319431)) (node (lf 129205167055019) (lf 113262784528460) (lf 8707773038774536716358) (lf 129205167055019)) (node (lf 59928551710789) (lf 927827290380402716) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 129755190755336) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 3506559) (lf 8707745985290935238668) (lf 11745222791)) (node (lf 64324987412501) (lf 7084252365015470014480) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986667603) (lf 9298239972726016966702) (lf 7986667603) (lf 7986667603)) (node (lf 16980599019) (lf 1099000914557960212) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175943) (lf 1135014318682636312) (lf 103358119854116) (lf 3691175943)) (node (lf 1548349) (lf 9298140877041540218896) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 9150593969139103825978) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 1004418177570586674) (lf 8658034753) (lf 8658034753))) (node (node (lf 6936696433977169445004) (lf 1135014320561684532) (lf 6936777505910978658346) (lf 6936696433977169445004)) (node (lf 1663171) (lf 1134990677303197720) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1080981565829988428) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 134148204068959) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205143287027277828) (lf 3473761) (lf 8707529812508821061644) (lf 9740205143287027277828)) (node (lf 7315365901) (lf 1008919579315667022) (lf 7315365901) (lf 7315365901)) (node (lf 13893197967) (lf 9298239962830412316700) (lf 13893197967) (lf 13893197967)) (node (lf 13724936101522781798452) (lf 860290892316508172) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187981) (lf 900809545336029200) (lf 9003074034455920082956) (lf 1187981)) (node (lf 1098981675319574676) (lf 9297942718657935556624) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510272537) (lf 900818886621462580) (lf 6510272537) (lf 6510272537)) (node (lf 14020102025498824900668) (lf 111063492804644) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 2214797321) (lf 981874339434151964) (lf 909824986230177828) (lf 2214797321)) (node (lf 68723839311901) (lf 6641611576436974796824) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 1116998268757835840) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1098983325056270396) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 878307492936286266) (lf 846774593460338738) (lf 1269903)) (node (lf 56630687883271) (lf 8855446045267516456984) (lf 56630687883271) (lf 56630687883271)) (node (lf 8389501029) (lf 9150593980134220103758) (lf 8389501029) (lf 8389501029)) (node (lf 3473719) (lf 81366276538376) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 846770192460890120) (lf 1138823)) (node (lf 12953329821) (lf 963877535526600768) (lf 9003074055346641010738) (lf 12953329821)) (node (lf 4899528773) (lf 8043591149838238384156) (lf 4899528773) (lf 4899528773)) (node (lf 16175194287) (lf 14966128703) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957189) (lf 3506545) (lf 1098955282677284876) (lf 1140957189)) (node (lf 1581201) (lf 1080987066810892384) (lf 1581201) (lf 1581201)) (node (lf 131956429357200) (lf 8265006131814288850990) (lf 131956429357200) (lf 131956429357200)) (node (lf 16712130803) (lf 81370236092436) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 734172511369134104) (lf 9002776801278559600660) (lf 1220629)) (node (lf 1482905) (lf 7896071233846752313360) (lf 1482905) (lf 1482905)) (node (lf 16846119115) (lf 8855419039062914973748) (lf 16846119115) (lf 16846119115)) (node (lf 1007735) (lf 107758515421222) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 927848737299611694) (lf 1062958370958917668) (lf 12550627467)) (node (lf 1135012671898681500) (lf 7084387477402337886232) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6778560549) (lf 963880277192048712) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 909835982755938374) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 945859281344233480) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 963880277192015907) (lf 1098981670956892220) (lf 10773348927598900822020)) (node (lf 99740291233317385855918146) (lf 7896071240443822080028) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194349) (lf 122608163454984) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973575) (lf 3375485) (lf 9002812825677532119052) (lf 1140973575)) (node (lf 133603213631667) (lf 7084234350616960499728) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007251) (lf 1135002771931103278) (lf 2007251) (lf 2007251)) (node (lf 17249018101) (lf 909808494965243924) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537345173) (lf 963859940656201752) (lf 882786897804951572) (lf 10537345173)) (node (lf 103916399583387) (lf 1080943082922934288) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 7600923351756606799930) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 105014769811498) (lf 2023647) (lf 2023647))) (node (node (lf 10537361557) (lf 900827139937992756) (lf 882803388063301670) (lf 10537361557)) (node (lf 1581245) (lf 7600959361861928157208) (lf 1581245) (lf 1581245)) (node (lf 13282196226605860044900) (lf 8855446071655795523656) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 115461539561554) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 129749620686856) (lf 4765048839)) (node (lf 1053937981793255562) (lf 119859854393420) (lf 9003074068540780544074) (lf 1053937981793255562)) (node (lf 1495237412451287052) (lf 1080949679992700956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577880243) (lf 134155384815624) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 138549404860483) (lf 891789699013197836) (lf 1187857)) (node (lf 64324987297813) (lf 8264843985735028801552) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 7379535397975390371892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315707) (lf 93464864047140) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282175639) (lf 878300893853155356) (lf 134148203528228) (lf 12282175639)) (node (lf 68723839311931) (lf 9298239956233342550032) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 7600959383852160712768) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 1062972119552196658) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 900827140072210486) (lf 7305757423382114566186) (lf 221207)) (node (lf 11953832472922519257092) (lf 8855364980474223640600) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943787) (lf 1117012562409111628) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 1099008066416705644) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2885804043) (lf 3162467) (lf 801717702841630732) (lf 2885804043)) (node (lf 1351139265865875468) (lf 1135020366734786638) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 131405532717199) (lf 7379508373079091216430) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549875) (lf 882782499154460684) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 846758097832935444) (lf 5570207763)) (node (lf 11437512784544503480342) (lf 7379508356586416799760) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967241) (lf 8855337974269622157364) (lf 8120967241) (lf 8120967241)) (node (lf 139105067180221) (lf 115455096930340) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87971199107220) (lf 1080953531236483100) (lf 1098976173398310948) (lf 87971199107220)) (node (lf 8389107741) (lf 7600842268271616311320) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 9150512907644345892928) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 909834889686761540) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 981891933633462330) (lf 7453367409167124955186) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 9298239960631389061144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091621) (lf 8855446079352376918102) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 882786895388639240) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 93461307228168) (lf 155653)) (node (lf 2214830097) (lf 1116999922454822970) (lf 7453376416366379712562) (lf 2214830097)) (node (lf 127008023060679) (lf 783712102170083356) (lf 127008023060679) (lf 127008023060679)) (node (lf 138554371817700) (lf 8855446081551400173658) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624254603) (lf 3178857) (lf 945832893064970252) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 1080981571400237142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16175079631) (lf 8264961095818015064110) (lf 16175079631) (lf 16175079631)) (node (lf 16712114357) (lf 945860934504169484) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 1062930883167944724) (lf 5570453523)) (node (lf 12953510069) (lf 8855247882485865283600) (lf 12953510069) (lf 12953510069)) (node (lf 1549291054145536024) (lf 1008905279020564532) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 17249050861) (lf 129755190755364) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107144219) (lf 1135014318951071772) (lf 1062952873400696868) (lf 6107144219)) (node (lf 139100906021045) (lf 9150368770466037219352) (lf 139100906021045) (lf 139100906021045)) (node (lf 8929278100447367282850) (lf 9298122889031309770816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 1004418178778546244) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3293511) (lf 846774590507466760) (lf 1335435)) (node (lf 15100813457) (lf 1080969474624847936) (lf 9002893916859104002108) (lf 15100813457)) (node (lf 57729259986953) (lf 819740899189112860) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040714415) (lf 81370235961352) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 3277173) (lf 7453250294686092181516) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1135030264486920288) (lf 1466419) (lf 1466419)) (node (lf 12470512453668972421186) (lf 8043681231726390607918) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 1004396185324437524) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 878297595049787416) (lf 801722104512135188) (lf 10182728842672787832836)) (node (lf 16711688345) (lf 900799095412162576) (lf 16711688345) (lf 16711688345)) (node (lf 16980386011) (lf 9150666023434607001652) (lf 16980386011) (lf 16980386011)) (node (lf 115457138689183988937637950) (lf 122609640030246) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025429) (lf 1008913530592428078) (lf 1098989367538040868) (lf 33537051025429)) (node (lf 516143) (lf 9150422813661565763608) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1135017065582264392) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1062958370959122502) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 909834881834975240) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 1008916280780783688) (lf 7748542345840383574084) (lf 10847144912192639614982)) (node (lf 120410416439435) (lf 900805692481929244) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 111057050353672) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 3506557) (lf 846753702739410956) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 8043465042451602014224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007237) (lf 9150548926545760272430) (lf 2007237) (lf 2007237)) (node (lf 8389615675) (lf 105013293416468) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147925125) (lf 1008889885857701912) (lf 9002902902068126203924) (lf 12147925125)) (node (lf 138001260109979) (lf 9298086833846011674640) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 8043681238323460374586) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 1098971775352168490) (lf 2105473) (lf 2105473))) (node (node (lf 10805813397) (lf 981891933230809140) (lf 909834881834975270) (lf 10805813397)) (node (lf 1597507) (lf 9298059816646293913624) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 9298276015816687157320) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 1062972121699680338) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3473755) (lf 6272559594774731063308) (lf 13745036271621)) (node (lf 7315218469) (lf 136350381572172) (lf 7315218469) (lf 7315218469)) (node (lf 43435743043599) (lf 8265105201110486532124) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 76972189581324) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 878297594512916496) (lf 8707773006888699510796) (lf 1224996691971784716)) (node (lf 103915996995733) (lf 7084333429808762830864) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568553951430) (lf 7600923348458071916596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 103360468844580) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 878307490923020316) (lf 945849385739436068) (lf 14429642887)) (node (lf 8389107771) (lf 7379400274593406222360) (lf 8389107771) (lf 8389107771)) (node (lf 942115) (lf 9150485886046581620800) (lf 942115) (lf 942115)) (node (lf 17249018081) (lf 1004410481660166204) (lf 17249018081) (lf 17249018081))) (node (node (lf 86441664369572614215221262) (lf 1008913531129298998) (lf 8707746001783609655338) (lf 86441664369572614215221262)) (node (lf 13490495621) (lf 8855401009271242670104) (lf 13490495621) (lf 13490495621)) (node (lf 1941613) (lf 1117024657037197388) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 846753699786227720) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 108856349065224) (lf 286739)) (node (lf 4362346521) (lf 105558217064483) (lf 7748542335944778924082) (lf 4362346521)) (node (lf 118211393151111) (lf 9150368772665060474908) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 9150666047623862812768) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 3342697) (lf 765688905285812236) (lf 13624369291)) (node (lf 16040452239) (lf 1008926174237950042) (lf 16040452239) (lf 16040452239)) (node (lf 15101141137) (lf 8855274920576303972398) (lf 15101141137) (lf 15101141137)) (node (lf 9298276040563618513076) (lf 76972794044428) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013707411) (lf 1116982327450206224) (lf 882786895388786708) (lf 12013707411)) (node (lf 16711688375) (lf 8264961079325340647440) (lf 16711688375) (lf 16711688375)) (node (lf 67626072629275) (lf 8043708256622689763380) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104664527037) (lf 134155384815652) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107389979) (lf 837765199141748782) (lf 945863679390810148) (lf 6107389979)) (node (lf 139101174472861) (lf 7379508360984463310872) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 8855446067257749012544) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 1062957277017636932) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 945853783786012680) (lf 7158066364012550996100)) (node (lf 319523) (lf 1135012670153392192) (lf 9002902924058358759484) (lf 319523)) (node (lf 7047028745) (lf 7600896313666168111132) (lf 7047028745) (lf 7047028745)) (node (lf 70926084186217) (lf 14965571592) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 702640716170477700) (lf 3408249) (lf 9002776796880513089548) (lf 702640716170477700)) (node (lf 63225475784723) (lf 1135043456478969976) (lf 63225475784723) (lf 63225475784723)) (node (lf 14698602707) (lf 9298059828740921819182) (lf 14698602707) (lf 14698602707)) (node (lf 9150697582724241866934) (lf 860290892853379092) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931263069331460) (lf 837759151089598488) (lf 7305757411287486660628) (lf 10182836931263069331460)) (node (lf 33539064487979) (lf 8855337954478412857360) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980336797) (lf 8265006136212335362102) (lf 16980336797) (lf 16980336797)) (node (lf 2105567) (lf 134155384815654) (lf 2105567) (lf 2105567))) (node (node (lf 10477894764999764770828) (lf 1135002774548742190) (lf 129749620686884) (lf 10477894764999764770828)) (node (lf 1564847) (lf 7896071238244798824472) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 9150512912042392404040) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 1004418179181199434) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3277139) (lf 945864778902454280) (lf 1105927)) (node (lf 7181033515) (lf 1135017068199903304) (lf 1098986069003403332) (lf 7181033515)) (node (lf 1053955576127045770) (lf 8855337961075482624028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 12818645000) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 3408255) (lf 7453367388276404027404) (lf 13892722831)) (node (lf 64325524299827) (lf 9297843639466133225488) (lf 64325524299827) (lf 64325524299827)) (node (lf 134154513055892) (lf 9150593962542034059310) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255266875) (lf 1062930883168428052) (lf 8255266875) (lf 8255266875))) (node (node (lf 3691192343) (lf 1116982327987077144) (lf 9003074038853966594068) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 9298122862643030704144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585337444088922144) (lf 8265105217603160948794) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067521) (lf 882810542271004722) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537312397) (lf 1116991671687872547) (lf 1062960569982205990) (lf 10537312397)) (node (lf 680003) (lf 1008889885857775640) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 1135020364117164108) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 129749620686943) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 7453151215494289850380) (lf 9740205138888510980100)) (node (lf 4093943821) (lf 963883583041880142) (lf 4093943821) (lf 4093943821)) (node (lf 12322920488879339913230) (lf 9150593952646429409308) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681444) (lf 765688908842614796) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956877) (lf 837759150552727568) (lf 9002956940865608237068) (lf 9731956877)) (node (lf 16443220149) (lf 8264925050528321617936) (lf 16443220149) (lf 16443220149)) (node (lf 9076798001593970114710) (lf 8855301945472603127860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619388) (lf 122608700391460) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13745439023113) (lf 927831143905607708) (lf 846774590507466788) (lf 13745439023113)) (node (lf 68723839311925) (lf 8855139800492854706200) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 981890277923455040) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 122608163815484) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 1135007172595253302) (lf 9003074050948594499626) (lf 1564833)) (node (lf 47834058006599) (lf 8855419023669752184856) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930637) (lf 8265105228598277226574) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359031) (lf 76972793364488) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 134148203511816) (lf 1204357)) (node (lf 6510092321) (lf 927847087293972544) (lf 9002956961756329164850) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 7379508363183486566428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 122605479125012) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559947) (lf 3408241) (lf 909804095509151756) (lf 15944059559947)) (node (lf 1433745) (lf 1117012567442522202) (lf 1433745) (lf 1433745)) (node (lf 123159128375440) (lf 864786791067549742) (lf 123159128375440) (lf 123159128375440)) (node (lf 8121147447) (lf 1098955282677751820) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1134986279256612880) (lf 6936741465019331723284) (lf 14161240211)) (node (lf 1581237) (lf 7379562399781945344016) (lf 1581237) (lf 1581237)) (node (lf 14698569931) (lf 8265105214304626065460) (lf 14698569931) (lf 14698569931)) (node (lf 1056891) (lf 105015977410598) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 900827139535339566) (lf 909835981346619428) (lf 14698127515)) (node (lf 9298023808194401697948) (lf 8855247886883911794712) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315693605) (lf 9298239982621621616704) (lf 7315693605) (lf 7315693605)) (node (lf 3391763) (lf 1098986069003329604) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 882808885621522440) (lf 2483101701)) (node (lf 1466531) (lf 109956263641155) (lf 9002920938456868274236) (lf 1466531)) (node (lf 50033081294923) (lf 7379562406379015110684) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723052) (lf 97862910623752) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 85771571798148) (lf 3539321) (lf 7748434228663000907788) (lf 85771571798148)) (node (lf 92487031301390908245950482) (lf 6641512492847125954576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14698569875) (lf 1008901980485681198) (lf 14698569875) (lf 14698569875)) (node (lf 8658034793) (lf 1004410478975811604) (lf 8658034793) (lf 8658034793))) (node (node (lf 12147925139) (lf 89620398833688) (lf 8707709960891962720276) (lf 12147925139)) (node (lf 103916399648939) (lf 963849490866470928) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072733) (lf 8265123229802647207990) (lf 2072733) (lf 2072733)) (node (lf 2056415) (lf 882810541734133802) (lf 2056415) (lf 2056415))) (node (node (lf 10478020867438799912972) (lf 864790088797028387) (lf 882798990016725030) (lf 10478020867438799912972)) (node (lf 11806492703664705601568) (lf 9150449835259330035736) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 8855419050058031251528) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 1062960569982378058) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 1062960569982205960) (lf 4764803079)) (node (lf 129205167022219) (lf 117653516156963) (lf 1062958370959196230) (lf 129205167022219)) (node (lf 42336231399437) (lf 963856087936237596) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 129749620613128) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 3539327) (lf 9002893890470824935436) (lf 13892706439)) (node (lf 33538661720085) (lf 7379400270195359711248) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151127) (lf 9298276001523035996206) (lf 5839151127) (lf 5839151127)) (node (lf 16980599003) (lf 12818104356) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 111055640772644) (lf 5838921751)) (node (lf 35738222026805) (lf 9150593946049359642640) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 9298167921729048674362) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 105015306682418) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 837769597188259894) (lf 7231925411090868355114) (lf 270363)) (node (lf 1728707) (lf 7896134288639582126104) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1117010363385823308) (lf 15906726091) (lf 15906726091)) (node (lf 3457325) (lf 134155384815720) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3490145) (lf 9002677717688710758412) (lf 1138699)) (node (lf 1351112876378849292) (lf 1080977171206242382) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 16040714439) (lf 9298275991627431346204) (lf 16040714439) (lf 16040714439)) (node (lf 13724936103172250566708) (lf 846753702135431180) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1319057) (lf 900827137522073616) (lf 81366410887188) (lf 1319057)) (node (lf 1499191) (lf 6715425569931664982032) (lf 1499191) (lf 1499191)) (node (lf 8120885321) (lf 7600959377255090946100) (lf 8120885321) (lf 8120885321)) (node (lf 16980599029) (lf 111057050353700) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330320810210796666888) (lf 981891931620196380) (lf 945853783786012708) (lf 10330320810210796666888)) (node (lf 4094074909) (lf 7084333434206809341976) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 1135012667535753280) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1098981670956818492) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 102265520750650) (lf 8707709977384637136946) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 9150593950447406153752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389501005) (lf 9298167932724164952142) (lf 8389501005) (lf 8389501005)) (node (lf 3506487) (lf 765693303332175880) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 882798990016725000) (lf 1204359)) (node (lf 15100813469) (lf 981890282822516800) (lf 7305793462074738245692) (lf 15100813469)) (node (lf 57729259987013) (lf 8264952078723155656732) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 105012755791880) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946296333) (lf 3539313) (lf 6567806579146423091212) (lf 1946296333)) (node (lf 1974465) (lf 1080987068958376032) (lf 1974465) (lf 1974465)) (node (lf 1728595) (lf 9150449847353957941294) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 122605478903828) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465171) (lf 878287699444989976) (lf 6936777493816350752788) (lf 29139004465171)) (node (lf 2039989) (lf 8043645186436697161744) (lf 2039989) (lf 2039989)) (node (lf 14698504347) (lf 9150566944242804670516) (lf 14698504347) (lf 14698504347)) (node (lf 1007727) (lf 122608700391462) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 963877534318641198) (lf 1098987168514752548) (lf 14698111115)) (node (lf 1564735) (lf 7896044216647034552344) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 981894675969966152) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 945864779774967878) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 103361072824328) (lf 4630618117)) (node (lf 30239724199943) (lf 963880282359513160) (lf 9003074060844199149628) (lf 30239724199943)) (node (lf 99739700883462732043010058) (lf 8265006121918684200988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 107764957872136) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 3391869) (lf 7231970430594467725324) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 7379382255796850196496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728661) (lf 8265069182209072152622) (lf 1728661) (lf 1728661)) (node (lf 140754200477940) (lf 1004413777510744084) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10268876933) (lf 963877532842246168) (lf 8707745989688981749780) (lf 10268876933)) (node (lf 138001394393259) (lf 1116971880478769168) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 8265006138411358617658) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 93465468461098) (lf 2023615) (lf 2023615))) (node (node (lf 10537361549) (lf 98966985867316) (lf 1062947375842476070) (lf 10537361549)) (node (lf 12953559201) (lf 7896107267041817853976) (lf 12953559201) (lf 12953559201)) (node (lf 13282160193960349040712) (lf 9150593976835685220424) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195173) (lf 115455701016658) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3293529) (lf 134148204068872) (lf 13355835527)) (node (lf 1053944578863022218) (lf 123156241842252) (lf 1062964968028962898) (lf 1053944578863022218)) (node (lf 12249124496039062568972) (lf 1116978477548535836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846315731) (lf 860268902083624972) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 878285499884830736) (lf 8707754992490189996044) (lf 9346855575561)) (node (lf 11363716799950764785684) (lf 9150287701274697891856) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116164807) (lf 9150422829054728552500) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 122606955348004) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429659287) (lf 819744752848519196) (lf 801734195516096548) (lf 14429659287)) (node (lf 4094124085) (lf 9298275985030361579536) (lf 4094124085) (lf 4094124085)) (node (lf 843843) (lf 7896107289032050409536) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 1098983324385181746) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 107214598144054) (lf 846770195413827626) (lf 221199)) (node (lf 97926681079912863791333380) (lf 9150512885654113337368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846250187) (lf 1135026961187029068) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 666609712007053320) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033517067) (lf 3195235) (lf 846753699786424332) (lf 5033517067)) (node (lf 1433647) (lf 1135020368882270286) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 810743595539005486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 1004410478438940684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422740499) (lf 927848735286345744) (lf 882786895388770324) (lf 3422740499)) (node (lf 12282388631) (lf 810727102864588816) (lf 12282388631) (lf 12282388631)) (node (lf 6510157849) (lf 9298059832039456702516) (lf 6510157849) (lf 6510157849)) (node (lf 16980598973) (lf 122609640030244) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269787) (lf 1080971123422527516) (lf 882808885621522468) (lf 1269787)) (node (lf 106115557187765) (lf 7895990173451506008088) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925315) (lf 9298086860234290741312) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 909834883244310596) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 1008908582051905594) (lf 7748515314347014651954) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 9298275989428408090648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 9150593984532266614870) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 81370839941128) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 97859890610184) (lf 90119)) (node (lf 4362346525) (lf 1135009371618508858) (lf 7748524321546269409330) (lf 4362346525)) (node (lf 118210990497927) (lf 7600842270470639566876) (lf 118210990497927) (lf 118210990497927)) (node (lf 138554573168868) (lf 9150593986731289870426) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476787339) (lf 3211625) (lf 76972793561100) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 1117010366271782998) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101190289) (lf 9297978763947629002798) (lf 15101190289) (lf 15101190289)) (node (lf 16980549861) (lf 945832893937762316) (lf 16980549861) (lf 16980549861))) (node (node (lf 82814444134824463330082835) (lf 1008913528579162128) (lf 1098959680723779604) (lf 82814444134824463330082835)) (node (lf 1499317) (lf 9150395787665754980368) (lf 1499317) (lf 1499317)) (node (lf 1549304248285069336) (lf 1080962874132234292) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 141304224653501) (lf 129757338239012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959644179) (lf 810743601377476654) (lf 1098981670956531748) (lf 3959644179)) (node (lf 139100906021021) (lf 9297942723055982067736) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 8265123235300205346880) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 107764958167108) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3342663) (lf 882803388063301640) (lf 1597579)) (node (lf 8265006124671490523280) (lf 1080971125838446656) (lf 7453376421863937851452) (lf 8265006124671490523280)) (node (lf 7047028805) (lf 7084387479601361141788) (lf 7047028805) (lf 7047028805)) (node (lf 8855513644349823500462) (lf 122605478772744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720907) (lf 3309941) (lf 7748398199865981878284) (lf 86321394720907)) (node (lf 32439284441139) (lf 1117024659922944112) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470404365078690807826) (lf 8265042160611307880494) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 860285395295158292) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931263069331474) (lf 810737553325326360) (lf 8707664924895688933396) (lf 10182836931263069331474)) (node (lf 2039961) (lf 7600959357463881646096) (lf 2039961) (lf 2039961)) (node (lf 15101288605) (lf 9298239976024551850036) (lf 15101288605) (lf 15101288605)) (node (lf 2105595) (lf 14966128678) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025421) (lf 1080959579020197934) (lf 115455700910116) (lf 33537051025421)) (node (lf 1581247) (lf 7379562404179991855128) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 7896134315027861192776) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 1098987168514957382) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 107759119400968) (lf 13221601413)) (node (lf 1400875) (lf 1080973874818842696) (lf 9002920942854914785348) (lf 1400875)) (node (lf 129207314768011) (lf 7896107269240841109532) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 122609103093768) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3539325) (lf 8707709956493916209164) (lf 5301985295)) (node (lf 1482805) (lf 8264825971336519286800) (lf 1482805) (lf 1482805)) (node (lf 1613973) (lf 9298122879135705120814) (lf 1613973) (lf 1613973)) (node (lf 8255332443) (lf 81370840555540) (lf 8255332443) (lf 8255332443))) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 8707773011286746021908) (lf 6641530511650192507012)) (node (lf 138001260044443) (lf 8043744265628499492880) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 8265042167208377647162) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 1099000916034355242) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805813389) (lf 1008905283517022260) (lf 1062957271447273510) (lf 10805813389)) (node (lf 565315) (lf 927825091357147160) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 963883575726948428) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 1098993765584617535) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 6567707499954620760076) (lf 40133852274697)) (node (lf 4093992973) (lf 136352529055820) (lf 4093992973) (lf 4093992973)) (node (lf 12322920488879339946054) (lf 9150548916650155622428) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727597867123) (lf 122604942032908) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971784712) (lf 810737552788455440) (lf 9002920912068589207564) (lf 1224996691971784712)) (node (lf 134702859460787) (lf 7379481334988652527632) (lf 134702859460787) (lf 134702859460787)) (node (lf 999917328870719638) (lf 7896071253637961613364) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366077) (lf 122608163455012) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 900827138327379996) (lf 93465468026916) (lf 14429905047)) (node (lf 68723570860061) (lf 702645109854011416) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 9298059838636526469184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 891816085010505788) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319067) (lf 1080963977066709046) (lf 8707755008982864412714) (lf 1319067)) (node (lf 15369543813) (lf 9150548914451132366872) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 1135039055815114828) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326259) (lf 882782497342062600) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 111055640756232) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 105564055633984) (lf 909824988243640370) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 9297942725255005323292) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 9298240000213807661152) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3244397) (lf 801717702841647116) (lf 13624500363)) (node (lf 131403384971407) (lf 1008926176385433690) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174882961) (lf 9150422825756193669166) (lf 16174882961) (lf 16174882961)) (node (lf 2023543) (lf 122604942589964) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1116999919636250640) (lf 1062930883167961108) (lf 12013723795)) (node (lf 1499289) (lf 9297978747454954586128) (lf 1499289) (lf 1499289)) (node (lf 12765570287405265141786) (lf 8265069185507607035956) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16980549821) (lf 105014769303590) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537361555) (lf 864786796906020910) (lf 107759119400996) (lf 10537361555)) (node (lf 139100905971869) (lf 810731500911099928) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258149) (lf 9150593972437638709312) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 1062957271447494724) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3260747) (lf 97863514603528) (lf 1089541)) (node (lf 352291) (lf 1135014321366990912) (lf 7748542341442337062972) (lf 352291)) (node (lf 13490512069) (lf 8264979100320919928860) (lf 13490512069) (lf 13490512069)) (node (lf 13577380161132323242088) (lf 14965587976) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79174300680324) (lf 3424633) (lf 6936777489418304241676) (lf 79174300680324)) (node (lf 32439284424723) (lf 1135043458626453624) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309215443) (lf 927837185985052718) (lf 16309215443) (lf 16309215443)) (node (lf 2039929) (lf 1004406080929234964) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657363) (lf 878304192119652376) (lf 7453331363877431509012) (lf 86321931657363)) (node (lf 32439015923739) (lf 9150485859658302554128) (lf 32439015923739) (lf 32439015923739)) (node (lf 2072801) (lf 900819986133090358) (lf 2072801) (lf 2072801)) (node (lf 2105535) (lf 860285396771553322) (lf 2105535) (lf 2105535))) (node (node (lf 10478020867438799962132) (lf 1135014320159031342) (lf 134148204068900) (lf 10478020867438799962132)) (node (lf 1581121) (lf 8043645190834743672856) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 8265105225299742343240) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 111057654505546) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3293523) (lf 108858631045128) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 1135017070347386952) (lf 9003074065242245660740) (lf 90068884532267569981440010)) (node (lf 1053962173196812426) (lf 9150485866255372320796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111830139851395719213236274) (lf 6980100104) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11745222795) (lf 3441023) (lf 7748515293456293724172) (lf 11745222795)) (node (lf 29140480991253) (lf 6420169578360718196752) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 9298167915131978907694) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 1062972117538930708) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 93461307244580) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 8265123208911926280208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2105569) (lf 9150548933142830039098) (lf 2105569) (lf 2105569)) (node (lf 8658034801) (lf 882803389875388466) (lf 8658034801) (lf 8658034801))) (node (node (lf 12684861589) (lf 1116991671687995444) (lf 129749620686886) (lf 12684861589)) (node (lf 1614019) (lf 1080947480969445400) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 981902372551442508) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 129757338239080) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205143286557491204) (lf 3408225) (lf 7748299120674179547148) (lf 9740205143286557491204)) (node (lf 7315365925) (lf 981897981551394894) (lf 7315365925) (lf 7315365925)) (node (lf 100949364644899552838074382) (lf 9298167905236374257692) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936103172250681396) (lf 860285394758287372) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1187983) (lf 864780748316999696) (lf 1062926485121990668) (lf 1187983)) (node (lf 16443154581) (lf 8855220860888101011472) (lf 16443154581) (lf 16443154581)) (node (lf 6510272585) (lf 9150449850652492824628) (lf 6510272585) (lf 6510272585)) (node (lf 14020102025499227553852) (lf 108858027065380) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1677910025) (lf 927848736091652124) (lf 882803388063301668) (lf 1677910025)) (node (lf 4362575901) (lf 9150287705672744402968) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 1008911876090331200) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 1062954528037240892) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 1135014320695902262) (lf 7231970451485188653106) (lf 1826977)) (node (lf 47834057990151) (lf 9150566928849641881624) (lf 47834057990151) (lf 47834057990151)) (node (lf 8389533805) (lf 9150548944137946316878) (lf 8389533805) (lf 8389533805)) (node (lf 3408183) (lf 1062926485121237000) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 103358119854088) (lf 1335429)) (node (lf 10805813401) (lf 927848738507571264) (lf 1062947375842918450) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 810733699934355484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 12818571300) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143932939) (lf 3457393) (lf 76972793577484) (lf 42333143932939)) (node (lf 1974447) (lf 1135026963804553306) (lf 1974447) (lf 1974447)) (node (lf 131955221397648) (lf 7600923345159537033262) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986896951) (lf 1099000914021089292) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 1135014318145765392) (lf 765693307493105684) (lf 14161436819)) (node (lf 12953493657) (lf 864770298393133072) (lf 12953493657) (lf 12953493657)) (node (lf 16846119123) (lf 9150548929844295155764) (lf 16846119123) (lf 16846119123)) (node (lf 1056879) (lf 122608163455014) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 95668450983982) (lf 945864778902454308) (lf 12550627475)) (node (lf 1135012671898730652) (lf 9150395792063801491480) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 9298276011418640646208) (lf 7852564549) (lf 7852564549)) (node (lf 3522835) (lf 1099000917779185732) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 891816085010481160) (lf 4630585349)) (node (lf 3557072901) (lf 109964249628744) (lf 9002956967253887303740) (lf 3557072901)) (node (lf 58829979639883) (lf 864776895462899740) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723048) (lf 105015977410568) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1171471) (lf 3187075) (lf 801717706465624076) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 6715299469142098378768) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 1080959575597350958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515496) (lf 891794096455729172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86321931657349) (lf 107212584878104) (lf 9002857866071852417044) (lf 86321931657349)) (node (lf 103916399648923) (lf 981863889644388368) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553499271324) (lf 7379562422871689527354) (lf 138553499271324) (lf 138553499271324)) (node (lf 2056383) (lf 882798991828877354) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 864790095440904244) (lf 1062942977795899430) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 9298023787849274884120) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642313) (lf 9150566955237920948296) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 1098989367538212938) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3178841) (lf 115455700910088) (lf 2617368583)) (node (lf 837765199679471754) (lf 117653516156995) (lf 8707809069770579001418) (lf 837765199679471754)) (node (lf 59928551710733) (lf 981870486714155036) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 129757338238984) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 89619861889040) (lf 7453376395475658784780) (lf 13892968591)) (node (lf 64325524299813) (lf 702640711807500304) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839052823) (lf 6863008549512073887796) (lf 5839052823) (lf 5839052823)) (node (lf 16980598971) (lf 14965588004) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893331) (lf 878297595318222876) (lf 6979633188) (lf 10268893331)) (node (lf 4362575931) (lf 9298167898639304491024) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 9298276008120105762874) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 122607492726834) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 878304194132918326) (lf 9002812842170206535722) (lf 270351)) (node (lf 1613893) (lf 8043708241229526974488) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1008926169741606988) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 1099008064269221996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 76968364376076) (lf 2885787659)) (node (lf 1351139264657915916) (lf 1080977173353726030) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 13893165199) (lf 6862999539014284247086) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028083) (lf 1004406080392364044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 89619861962768) (lf 765693303332306964) (lf 1204243)) (node (lf 30239992635415) (lf 6862999522521609830416) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839069209) (lf 7896107282434980642868) (lf 5839069209) (lf 5839069209)) (node (lf 139105067245757) (lf 122609103093796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268893333) (lf 1008895937198424092) (lf 97863514603556) (lf 10268893333)) (node (lf 8389107765) (lf 7379481339386699038744) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 7896134310629814681664) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1099000917242314812) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 107214866579514) (lf 9002857882564526833714) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 9298167903037351002136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110016824881924623630630988) (lf 8265123247394833252438) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3522871) (lf 801722100888010760) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 891806189405683720) (lf 1335431)) (node (lf 10805780625) (lf 981891934036115520) (lf 7748515319844572790844) (lf 10805780625)) (node (lf 40136939708425) (lf 8855247889082935050268) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 76972189384712) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143965709) (lf 3424627) (lf 6936741460621285212172) (lf 42333143965709)) (node (lf 1974417) (lf 1117015863829921888) (lf 1974417) (lf 1974417)) (node (lf 63228026216531) (lf 9298023799943902789678) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 81370236108820) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004497941) (lf 783709901133471768) (lf 7231925398996240449556) (lf 29139004497941)) (node (lf 16711590041) (lf 8265006115321614434320) (lf 16711590041) (lf 16711590041)) (node (lf 16846119067) (lf 8855446060660679245876) (lf 16846119067) (lf 16846119067)) (node (lf 1007711) (lf 122608834625574) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 981880387217866798) (lf 945866977925742628) (lf 14698373275)) (node (lf 532543) (lf 8043618169236979400728) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1008916274136842312) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 108858631249990) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 1062952873400696840) (lf 2483200005)) (node (lf 56628540203047) (lf 963880284506996808) (lf 7453376426261984362564) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 8855301932278463594524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974509) (lf 107758515421192) (lf 1974509) (lf 1974509))) (node (node (lf 5301739535) (lf 3416479) (lf 7305757406889440149516) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 684626313297985552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443400389) (lf 9150512897748741242926) (lf 16443400389) (lf 16443400389)) (node (lf 2056315) (lf 945860935041040404) (lf 2056315) (lf 2056315))) (node (node (lf 12147957909) (lf 981891931351760920) (lf 9002893894868871446548) (lf 12147957909)) (node (lf 138001394393243) (lf 1134986279256686608) (lf 138001394393243) (lf 138001394393243)) (node (lf 778327) (lf 9150449853951027707962) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 122606955855914) (lf 1958111) (lf 1958111))) (node (node (lf 12684861595) (lf 107214463926324) (lf 882808885621522470) (lf 12684861595)) (node (lf 17248559293) (lf 8265042148516679974936) (lf 17248559293) (lf 17248559293)) (node (lf 13282196222757368004680) (lf 9298167929425630068808) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260709) (lf 122609640210514) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 1099008059235991560) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 123158389325900) (lf 9003074072938827055186) (lf 8633913991695749628042)) (node (lf 1495254455082893324) (lf 1134992876326453276) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16846315699) (lf 666609717040283660) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 734172510832263184) (lf 9002902897670079692812) (lf 18143082815497)) (node (lf 12685058227) (lf 9297861653864642740240) (lf 12685058227) (lf 12685058227)) (node (lf 118211661586583) (lf 9297996781644673400884) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 105015306240036) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 878301993364799516) (lf 846770192460890148) (lf 12282159251)) (node (lf 33539064504349) (lf 6420169582758764707864) (lf 33539064504349) (lf 33539064504349)) (node (lf 843811) (lf 8043681241621995257920) (lf 843811) (lf 843811)) (node (lf 17249050849) (lf 1099000916571226162) (lf 17249050849) (lf 17249050849))) (node (node (lf 778267) (lf 963877534855512118) (lf 8707709972986590625834) (lf 778267)) (node (lf 11953940559313576148996) (lf 9298086838244058185752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250155) (lf 1080987063388209228) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 76968229961736) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597722763) (lf 3260771) (lf 882782497342259212) (lf 9597722763)) (node (lf 25841409253391) (lf 981902379597906006) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101190345) (lf 8264952088618760306734) (lf 15101190345) (lf 15101190345)) (node (lf 16980582645) (lf 891817738975625228) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570224147) (lf 963877532305375248) (lf 891794094777729044) (lf 5570224147)) (node (lf 16577388723) (lf 7896017190651223769104) (lf 16577388723) (lf 16577388723)) (node (lf 8120967193) (lf 927840484519936052) (lf 8120967193) (lf 8120967193)) (node (lf 141304224719085) (lf 12818645028) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378259) (lf 1116982328255512604) (lf 891816085010481188) (lf 1946378259)) (node (lf 106115557187741) (lf 8043564126041450856472) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 8265105220901695832128) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 1004413780731969604) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 1008913531397734458) (lf 882803390479368242) (lf 1564815)) (node (lf 118211393167559) (lf 6862972507520915324956) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 9298167937122211463254) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 1062930883167813640) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3473729) (lf 103358119837704) (lf 155655)) (node (lf 6509830173) (lf 900825489529700416) (lf 891810589734125618) (lf 6509830173)) (node (lf 127007083520135) (lf 8264925057125391384604) (lf 127007083520135) (lf 127007083520135)) (node (lf 1957999) (lf 9298167939321234718810) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3260777) (lf 1062926485121433612) (lf 13624270987)) (node (lf 11745452175) (lf 1117010368419266646) (lf 11745452175) (lf 11745452175)) (node (lf 16174932113) (lf 837765193303277614) (lf 16174932113) (lf 16174932113)) (node (lf 16980549813) (lf 1004418175020449804) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 801722100888158228) (lf 10134659219)) (node (lf 1581239) (lf 9297969740255699828752) (lf 1581239) (lf 1581239)) (node (lf 1549304248956157976) (lf 1116991671688069172) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 17249050813) (lf 134153237332004) (lf 17249050813) (lf 17249050813))) (node (node (lf 6107127827) (lf 819750800632234030) (lf 891820483057057828) (lf 6107127827)) (node (lf 106115557138589) (lf 6862999526919656341528) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315726437) (lf 9150566950839874437184) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 107759119622212) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3162443) (lf 891810587452260360) (lf 1335443)) (node (lf 1335331) (lf 1116998271643877440) (lf 891816087292264508) (lf 1335331)) (node (lf 4899512329) (lf 7379535384781250838556) (lf 4899512329) (lf 4899512329)) (node (lf 1974385) (lf 12818087944) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 3342709) (lf 765688909446594572) (lf 86321394720901)) (node (lf 30240126951443) (lf 1117024662070427760) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512451469747699730) (lf 8855337970971087274030) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 801722103908155412) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836929063844724740) (lf 878300893584719896) (lf 9002812830075578630164) (lf 10182836929063844724740)) (node (lf 1116998272919437464) (lf 8043681215233716191248) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 2072795) (lf 9298276004821570879540) (lf 2072795) (lf 2072795)) (node (lf 2105591) (lf 129755190755366) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 1116988376039227438) (lf 1062964968028782628) (lf 33537050976269)) (node (lf 1564859) (lf 864774696439644184) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 8043708267617806041160) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 1099000917913403462) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 1062957271447273480) (lf 13221666949)) (node (lf 3959808043) (lf 1117002669690388552) (lf 8707809066472044118084) (lf 3959808043)) (node (lf 1053962173398212802) (lf 8043681221830785957916) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332435) (lf 115455096930312) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 3359103) (lf 9002857861673805905932) (lf 9731956875)) (node (lf 33538661834789) (lf 8855121781696298680336) (lf 33538661834789) (lf 33538661834789)) (node (lf 2007189) (lf 9150566940944269787182) (lf 2007189) (lf 2007189)) (node (lf 8255332411) (lf 122605479460884) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 1080953530968047640) (lf 1062930883168501780) (lf 1237015)) (node (lf 7010609527555859234970) (lf 8265105194513416765456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1008908577555447866) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 860290894866645042) (lf 8658067569) (lf 8658067569))) (node (node (lf 12684894365) (lf 1008913530995081268) (lf 1098986069003108390) (lf 12684894365)) (node (lf 581699) (lf 963853888912982040) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 981897974504865868) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 1099000918718709842) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 6936642381429482881036) (lf 9739988966106397196292)) (node (lf 7315365931) (lf 138549404860492) (lf 7315365931) (lf 7315365931)) (node (lf 12322848423038629232654) (lf 8265123215508996046876) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727329415221) (lf 105012756004876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224996691971768328) (lf 819744752043212816) (lf 945832894541742092) (lf 1224996691971768328)) (node (lf 134702322573461) (lf 783705505100316688) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 8043645206227906461748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227619436) (lf 107764957872164) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7896026202252887867526) (lf 89620667269148) (lf 1062942977795899428) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 7895909108658213191704) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 927847081589702720) (lf 1892581) (lf 1892581)) (node (lf 9482761497348356702400) (lf 1004418178241675324) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319063) (lf 1080971125167358006) (lf 945849387216158762) (lf 1319063)) (node (lf 1026930679425286276) (lf 9298122867041077215256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501035) (lf 1135043453861691468) (lf 8389501035) (lf 8389501035)) (node (lf 3391797) (lf 891789696731021320) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 6979616776) (lf 1106053)) (node (lf 4362346513) (lf 105558217089088) (lf 9002920932959310135346) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 6862999529118679597084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 9298276029010826690656) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 846753699786440716) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 1080983768276009050) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079569) (lf 9297996778346138517550) (lf 16175079569) (lf 16175079569)) (node (lf 8121147507) (lf 1062954524816015372) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161207443) (lf 1134986279256350736) (lf 1098959680723795988) (lf 14161207443)) (node (lf 2039991) (lf 7084387473004291375120) (lf 2039991) (lf 2039991)) (node (lf 12765696389844703002650) (lf 8855364995867386429492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980484285) (lf 122606955348006) (lf 16980484285) (lf 16980484285))) (node (node (lf 10537361547) (lf 878307492130979886) (lf 1062957271447273508) (lf 10537361547)) (node (lf 864795044787683484) (lf 7896017195049270280216) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7852630117) (lf 9298167925027583557696) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 1062972120760156228) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3293515) (lf 1062947375842476040) (lf 872488965)) (node (lf 417827) (lf 109956263641123) (lf 909830485801779260) (lf 417827)) (node (lf 13490503876) (lf 9150422815860589019164) (lf 13490503876) (lf 13490503876)) (node (lf 13577380161132323242088) (lf 105014769303560) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798154) (lf 3449251) (lf 7231925394598193938444) (lf 85771571798154)) (node (lf 63225610002451) (lf 5756068777307456864272) (lf 63225610002451) (lf 63225610002451)) (node (lf 14430134419) (lf 963865983540887598) (lf 14430134419) (lf 14430134419)) (node (lf 70926621122665) (lf 882810540257738772) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876947) (lf 878307490654584856) (lf 7748479269057321205780) (lf 10268876947)) (node (lf 94905178124558541550665754) (lf 9298059812248247402512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843357) (lf 8855337975369133785142) (lf 1843357) (lf 1843357)) (node (lf 2056439) (lf 860290894329774122) (lf 2056439) (lf 2056439))) (node (node (lf 10478020867438799962124) (lf 837768497676632116) (lf 1099008059235991588) (lf 10478020867438799962124)) (node (lf 1441187619047702560) (lf 8265006119719660945432) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16577781959) (lf 9150548940839411433544) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 122609103339594) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3342675) (lf 1062958370958917640) (lf 1543577607)) (node (lf 102816082649227) (lf 113260637044812) (lf 909835983359918150) (lf 102816082649227)) (node (lf 8634058124478159274122) (lf 9298059818845317169180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 14966128648) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 3473791) (lf 882782499758440460) (lf 13892706443)) (node (lf 64324987412517) (lf 6641530507245635469328) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839151175) (lf 9150666020136072118318) (lf 5839151175) (lf 5839151175)) (node (lf 16980599027) (lf 1098983322371915796) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 1134996726496591896) (lf 97859890626596) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 9150566924451595370512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843361) (lf 8265123232001670463546) (lf 1843361) (lf 1843361)) (node (lf 8658034785) (lf 1004410480989077554) (lf 8658034785) (lf 8658034785))) (node (node (lf 12684861581) (lf 1135006073083625524) (lf 1099008059235991590) (lf 12684861581)) (node (lf 1630403) (lf 1116976278525280280) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1008923970718318668) (lf 16040960235) (lf 16040960235)) (node (lf 3375405) (lf 134153237332072) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143287027277830) (lf 3440993) (lf 666609717644263436) (lf 9740205143287027277830)) (node (lf 7315169293) (lf 1008919577168183374) (lf 7315169293) (lf 7315169293)) (node (lf 13893198023) (lf 9150666010240467468316) (lf 13893198023) (lf 13893198023)) (node (lf 13724918087124272316468) (lf 1004400582834143244) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805715085) (lf 878307490117713936) (lf 1098955282677825548) (lf 10805715085)) (node (lf 134702859460757) (lf 9150368766067990708240) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967255) (lf 9298023803242437673012) (lf 8120967255) (lf 8120967255)) (node (lf 14020088513050675347516) (lf 122608834625572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677893641) (lf 963877533110681628) (lf 891810587452260388) (lf 1677893641)) (node (lf 8389140541) (lf 9297861658262689251352) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 1080969471202000960) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1062972120223285308) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 864793393975787578) (lf 7453331380370105925682) (lf 1269911)) (node (lf 56630151012359) (lf 9298140881439586730008) (lf 56630151012359) (lf 56630151012359)) (node (lf 7584194637) (lf 8265123242996786741326) (lf 7584194637) (lf 7584194637)) (node (lf 3424567) (lf 1098955282677071880) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 801734195516096520) (lf 1597573)) (node (lf 10805813393) (lf 963875884313002048) (lf 1098976173398753330) (lf 10805813393)) (node (lf 1646665) (lf 7600869292068403839004) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 14965792806) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559941) (lf 3482023) (lf 1062926485121449996) (lf 15944059559941)) (node (lf 16174669969) (lf 1135026965952036954) (lf 16174669969) (lf 16174669969)) (node (lf 131956429406352) (lf 8043645202929371578414) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986667575) (lf 105013292859412) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 702645107102547992) (lf 8707628896098669903892) (lf 7748434236364146507923)) (node (lf 16711688373) (lf 7600923328666862616592) (lf 16711688373) (lf 16711688373)) (node (lf 14698569883) (lf 8265123228703135580212) (lf 14698569883) (lf 14698569883)) (node (lf 1056863) (lf 107756703440934) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 107214061273134) (lf 108858631045156) (lf 14698111123)) (node (lf 1135011022429913244) (lf 8264961083723387158552) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852564517) (lf 927851479636213832) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 909835989198389318) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 909830483788398600) (lf 1409392645)) (node (lf 6778429477) (lf 927851487487967304) (lf 1062952873401057340) (lf 6778429477)) (node (lf 50033081278475) (lf 7600923335263932383260) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200706664) (lf 103360468844552) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140973579) (lf 3219847) (lf 8707664920497642422284) (lf 1140973579)) (node (lf 133603213615283) (lf 6862873421732043227152) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728709) (lf 1116988373153185838) (lf 1728709) (lf 1728709)) (node (lf 16712130805) (lf 1004411578487455764) (lf 16712130805) (lf 16712130805))) (node (node (lf 99516339658901) (lf 927848735823216664) (lf 7453367392674450538516) (lf 99516339658901)) (node (lf 138001394393267) (lf 1008885487811264528) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 864793388137316410) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 891806191083634730) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 878307492533633076) (lf 846774590507466790) (lf 103914386186389)) (node (lf 1441222253865320480) (lf 900803493458673688) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 108807751488355205487820872) (lf 9298140907827865796680) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 1099000918181838922) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3211609) (lf 1098993765584617480) (lf 4764917767)) (node (lf 1053944579064422562) (lf 117660831105100) (lf 1062960569982451786) (lf 1053944579064422562)) (node (lf 59928551661581) (lf 1008892084881031196) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 134148203995144) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 89620667195420) (lf 7748524300655548481548) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 7600761199080276983824) (lf 64325524299797) (lf 64325524299797)) (node (lf 7986667543) (lf 7084387492795500675124) (lf 7986667543) (lf 7986667543)) (node (lf 16846315739) (lf 105014769303588) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893319) (lf 810737553593761820) (lf 129749620146212) (lf 10268893319)) (node (lf 35738222026781) (lf 9150666003643397701648) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 900825483691229248) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 1062954527366152242) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 864791194952532022) (lf 7231970447087142141994) (lf 778273)) (node (lf 11953940561512800755778) (lf 8265069170114444247064) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040943819) (lf 1080983764853276748) (lf 16040943819) (lf 16040943819)) (node (lf 3408175) (lf 1099008059235991647) (lf 3408175) (lf 3408175)))) (node (node (node (lf 5033271307) (lf 3539297) (lf 765688905285795852) (lf 5033271307)) (node (lf 1351139265865924620) (lf 1117005970372755534) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16040714383) (lf 7084360467899201519662) (lf 16040714383) (lf 16040714383)) (node (lf 16712114419) (lf 882810539720867852) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422724115) (lf 107212048007184) (lf 801722100888141844) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 7084360451406527102992) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120885273) (lf 8265042163909842763828) (lf 8120885273) (lf 8120885273)) (node (lf 16980599021) (lf 115461539381284) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805780629) (lf 1008913529384468508) (lf 1062947375842476068) (lf 10805780629)) (node (lf 68723570810909) (lf 783709903146827800) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 8265069192104676802624) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 891820484734795844) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 963877535123947578) (lf 7305793456577180106802) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 9150666008041444212760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091627) (lf 9150566962934502342742) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 846758097832804360) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1062942977795899400) (lf 1597575)) (node (lf 12953329817) (lf 1008911880586788928) (lf 882808888037507132) (lf 12953329817)) (node (lf 7047028807) (lf 9150395794262824747036) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 122604941836296) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167521805) (lf 3178869) (lf 7231889365801174908940) (lf 5167521805)) (node (lf 16174817425) (lf 1117015865977405536) (lf 16174817425) (lf 16174817425)) (node (lf 50033618214931) (lf 900815588086579246) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 122605478920212) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465157) (lf 783715955561054232) (lf 7305712375291212873748) (lf 29139004465157)) (node (lf 1581209) (lf 9150449830861283524624) (lf 1581209) (lf 1581209)) (node (lf 9224371956382669815962) (lf 9150593965840568942644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 122609103093798) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 981891932828155950) (lf 111057654333476) (lf 8043618171440365453450)) (node (lf 516155) (lf 8264979098121896673304) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1080973869248512072) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 122608834904134) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 1098981670956531720) (lf 4630683653)) (node (lf 56628003266567) (lf 981894683016511560) (lf 891820485338775620) (lf 56628003266567)) (node (lf 99740291233316286277107722) (lf 9150449837458353291292) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2105585) (lf 122608700391432) (lf 2105585) (lf 2105585))) (node (node (lf 3154239499) (lf 3441021) (lf 7453331359479384997900) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 7600743184681767469072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14161584277) (lf 9298086850338686091310) (lf 14161584277) (lf 14161584277)) (node (lf 8389615723) (lf 945837291984273428) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312389) (lf 1008889885857439768) (lf 891794097059708948) (lf 10537312389)) (node (lf 102816351084699) (lf 7896134284241535614992) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 9298023806540972556346) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 1062972119015325738) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 963877534721294388) (lf 1062952873400696870) (lf 88521223348365)) (node (lf 1581217) (lf 8855337958876459368472) (lf 1581217) (lf 1581217)) (node (lf 13282196226605860044872) (lf 9150666034429723279432) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309861) (lf 1062964973599031378) (lf 3309861) (lf 3309861)))) (node (node (node (lf 108861718642823) (lf 3359067) (lf 666609713080860684) (lf 108861718642823)) (node (lf 4093992997) (lf 131952334995532) (lf 1099008059235991656) (lf 4093992997)) (node (lf 1495254455082844172) (lf 7896134290838605381660) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16309182643) (lf 1004384090159480844) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 878287698908119056) (lf 7748542315054057996300) (lf 10035172900632860393480)) (node (lf 12148170901) (lf 6641611572038928285712) (lf 12148170901) (lf 12148170901)) (node (lf 135804116164759) (lf 7379562419573154644020) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846119099) (lf 122607492284452) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 837759151358033948) (lf 882798990016725028) (lf 14429642899)) (node (lf 68723570860085) (lf 6641530511643681980440) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 8265042170506912530496) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 882810542942093372) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 981891933365026870) (lf 9002857878166480322602) (lf 188431)) (node (lf 11953940561512599404548) (lf 8043744270026546003992) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772246187) (lf 1117015860944044108) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 765688905285599240) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10403029131) (lf 3309923) (lf 891789696731217932) (lf 10403029131)) (node (lf 61026049810471) (lf 1008923975214694486) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174932169) (lf 9150395804158429397038) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028021) (lf 891789698409218060) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3422773267) (lf 981874338628845584) (lf 945837291111481364) (lf 3422773267)) (node (lf 16577388695) (lf 8043591143241168617488) (lf 16577388695) (lf 16577388695)) (node (lf 8120770585) (lf 963869282075770932) (lf 8120770585) (lf 8120770585)) (node (lf 17249050869) (lf 6980100132) (lf 17249050869) (lf 17249050869))) (node (node (lf 1946378251) (lf 1116999920441557020) (lf 909830483788398628) (lf 1946378251)) (node (lf 139101174472891) (lf 8264925054926368129048) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 8855401031261475225664) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 945863686705791044) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627507527822) (lf 1080966176089964602) (lf 8707746006181656166450) (lf 8191210140627507527822)) (node (lf 127007486189767) (lf 7084333436405832597532) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957302051044) (lf 9150666042126304673878) (lf 131957302051044) (lf 131957302051044)) (node (lf 3350935) (lf 1098959680723648520) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p39186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ee466872290f3231c391464d913a19322b2c87d0ac91ede43d85648f6b21e42b247b3910215923d7c87f0ac9078e3da81e28f4b1ecc0f147958f6e078a3c9c7af03c504163ca81048ef31e4c082400d8ef200323bac77500191dc63b8800c8edb1db400647698ed200321cfc2070a72152c43688bd0f4a06040d688bb0d861bac43588c90fee0b44197c39f065d0cc61cf83308a1f14ec28744d98a7a1362233c53f08cd11b629f846c88cb14fc232446b8a7e11aa21dc3c9087510fe1e4843e88730f2421c44a9879612a2367c2310d9d4d361d3934ca63f151498f534584624d1299fc3a7267d4d9e108930aa6cb1d5c96e52f587a24bd297fc65f25fd4b861e892e0a5630f1495852db873e4b6a973c3d125cd4b2e1e392caa5a70f3496952a3879a4a8a147c3ab051d11ee2a3847a84ab08c412a42598462096212bc23104ad0f9e1e683e6889f0f44227444987a21122223c3d1088d49ae119926a86030ea4180434f874e0d3a1a4c3a706910d1e1d3834684b708c412d42bb84660aea15fc233057d12d61e984b488270f3c20944eb8a8a13aa274c54509d1139e2a284e6858708cc16142bd84660af2160c23305810976118825c882b0f3c20a4411879e1042206c3cf0819103e1e7840e88970f44225444d87a21132271c54509c513962a284e48a3f150c28f533384624cca956c54525594b4611992d08f4322bc3d05363827205e23d8c7b103c54d8601f83dca6bf03e49a5535d8ae61a2a3f7c8af0fdd4d5e9ab866ea6b706440e853598cde0f749abc81711494d5607b934a8d9f0a1c04282588bf31e7445245f78bee17e42c140d184661b5436782c2819b0344066802a87bb0f141ee5353840a0d5c0c081aca6a3066c06381fea69f081c43b81ad0f5b20343d6534d8daa0d22309c6150c26160a456c8af11594396228845721c94d2e1e2803f024e4c5c1ee534987a60f342655341a68230fc1aa8c2ea68f10bc2378414a68b0f442ef8582a687010c950434b874e0d2a3e6c7ff0f990ace11782b2a6830d841b68d3ca67f1b541a552d78eb64b5a99ec5a500a64cee2de933980da4cde444878190d21e0294ac26704e245a404090888fab4a543ea434d874e0d3299ac3a70daa0d32999c5df011a096a998c53109314cbe3a286690dd518862c585bc8c3b188430e8582a65b133c282532b885e11cc20a53299646026c621532789fe36b2992c4f709e213d46dd53238852162c1ee53218e8e1baa98fc15b09cd4c760f281ef02f14c6e1d386510caa0d221efc59107bd205e43488168f3b21a43ce53198b361c2c345531790321e7e3ff879ea62b15c42b986e0a627183c1d180bb05054c463a386c10bd61bb4319930f917622f4449530d8c1e17b431943b38e960eca985c5390ea6152a984c7e10f2d4c1e1e785470a8a1052982c16f024d4a4632280f70ce24a4415a47e1916a1f82981c5ed0bde3782980d3010b2e164c9265301a31e163c8c852ff822a12d217bc3a105ed4bf601a83db00d24bee3bf8810a5bb0e7496e52f9806a0f6a97bc3cf00b6035420a52f581061122979c80125e323243ea52ef8a72152c0d592ed90da4bae45e87a4a5d34a5441d40b38da21b3c2c140af815e004405952e78106112a972c1db01c54b8e0c18510a5c3020c22652df8a72084c96e854b101221ce43a8872a5bb084c1db52db8d9a062c19752d9874e1b7496bc6130e814b562a183a70dbe1d02969c04707cd4b4632f8115057d4b3e16880f702514b362c68238a59716ac02c83f8a59301ac963c7bb0eff22dc3bf52c582d201b2442c0f101591dbe40783dc821320443b7888502114b0e36a8740a583073c05852bf8ed6203a95ec63d25771c3c30043d7878a0f5a95cc3c507bd2236454888ca56f0b5495ac6e50ce11f2e95a87ca8ee71dcc4518670904f209c95ac8b5101d4ace41388b50f714ac62ca803f07bd4abe07c8128a55b1aa40b284e6a5570f2c32180f909514aa609492a78f7a1e6e447879aa54b078c43088bd0f614a8e02283e6a5430204054527f87a249fa94fd29d02ee051294ec10703fe05d40a2527f8bbe023422547778b121dfc3c0876f0eee2284444866f021315642de41078212041c0ff527d81b249f493f8033006200b4059929b0396440a94dc63d253314cc30052918fc222d444f47c3a5221f0a93ec0d924fe4a6493e8033006200b4056808121ea073c13390f8a4cf0f34216846f07ce15a422547c98a8e188c23d42e784660b9c933477b8ef61f22411c86910454a6601681cb01654a5e3918635118e4a564648890903722d4413476b8ed6206a949c81b252322d44414837912e20da947c8b50f954a360ad81fe90971dcc425528b8b4a0fda944c5bd250f1dbc44252858b7a1564335481d8ede2072941c6b10b794a0641588a9109149fe01a8033005e00c482f84c520f91f1645b87c4a4fb00b4059482f8eee20ba93dd0fb05d245ea93cc8b50f8549de2d385bca4eb039c939c8710f1b225c3c6460582be058c01546018c0a15a4300416182c20574015527182ae0554015526f81760392936c5f3013e11721dac39d076949ae16f810b057d49a604d80dea4cf042c32a82bea4cb2f3c6ef84f11ba5498e856907b059e431a1ecc3c507b149869309263005e00cc82f5263a4c23fc401c8fdaa4c300c401b803d1fb9) (ReplayFast.packedGroup 6 0x503e2de940ba50e1eea9fcc6dd06994f465828c1f1a0e4f449fc84831a22502ca06c29518fd502e101809d017a038c3c688070f0e20ec30884690866346c14d8ced280a148c69353f9a7a24fe46838d230bd61b8c5828c1f013a04d4057860106f24312a04c0bb0c1e4bbaa03c18106ae06baa02c3710765500e9b980e2a7a32c1460f8d070406347c9e88d23053633b4a00c36d26194f4604e820326ce21b443892eb0f1a4b949e8836d19d94f46101809d26ce21c43c680e301764f429ffc6df06994ff605d80e2a7f71d242a553f98a5a349a9fbc37127954fd61229312a7e702ec071878d10e24d9a9cdc5d504ad04d69cd829d02694a362a2928ca79f1d2c9f84135a79e04d29f8c3b50dda4fbe44e8802a7c3083c04f93bea79f14bc9e74135960a4f8468f412d826a04b401553e7848e0cc29f0c35104224f9c14d939aa7bf210443e539ba79e4f842988d2327be33b43aa8d0706a2349c2f5939b27db18cc44d880b07614e6e691939b160a4fae307829318fd4f7e9cd829916094e6e6838d23279e0d449cd838b070a33b466d8755041e17bc04f939927b24efc4018c7f016a02f43e88d1104ee188c122828ea737341c69183511a4e1d1c2f593df19da083c9cc88032736201a9efcd2327be349a9f4c06501c94f869e783511a3e4f841c593e8a7c3347c1a893e105324fa69c98ceca7c3349c6918d1f06a22c1410893e727bf4f3c1a8837d19b64de49e8c29118fd4f3e9e88d23053a2c1414a8c7f0176307c14d8ced040a4f3c04d93e11a3e0d449e180e30e2a1e1c41d8d0727be120c68853d1983e0d449e88b0505260a6463f8ced1a0e17bc9f2c60f27754f4660f820306a24f9467687551a0e02749df81db27a14f8660f8351040e4f84691829b053a0a546768b0518fe026c3ab93c2a7c3307c103835127c22c1414c93e7a61a33b29f2d3cf183e0a441bf8c7f19b64f8e04d93d8a7c3307c1a893c6a7771d549dd53df88d210cc2918d1aa7bb076c9df53db8f8220629ecc0bb048e038c98993d7a5e21e1a9eac6cd086614429e9c0c508d54f469cf88090f560814683809d035d4f3e60f8d2707320a64148829b160a31fc69193cd8406026c05d860f0e8e17b497753cb840a4c329e4c6df0a3d4f1e103809b26ce4bb443881db0f1a038a9c5c60d27154f1605e846b084618d29e1c0bb277d4f0602180aaa77f0ed49ca80e2a77b183c9ddd39f26fe18ca9d1c5eb0e8e060c36084330dda4e8c28853b9a5d61ec29dbc6ed276b1eb446253b383161b3419853b1835e4dbc07153af83d207dc0bc53ad848a0a0a9a8d3510a954eae9ca83b4a7534dbc06f53a78c1a11a29d2c6c10a214e8e3ff88c2a5db081c976539d8e8e4e749b353798d86232c307824711224bc43fb9379050518de97882828c6318dc38a8630a743081c2a5539f840a4e629cec86d10e24e6e44e8895272d4e663aa83b4a72f1bb438d8632a72b1e3c404539384264c329c8c3b504f21f4c403538f8eae0ed2976d36725da06ba9c6c183035d4c363ab930ca71702f42345389912a18d29c3c181035d4e160d792ed0a954e0e2f78632a7031c4c1da537f9016226a9bec769101d4dee05085ef04f14de60ed8330a6ef152c9bac87311314b8e97180e4a6e720ec3c342858c220a129b8c0e525c618d29b7c78d0f514db64258814a6d71b042875369a61e1bb29a8c6ed268f2274436533da6ce49cc072532387720e62986c3b5260b2024439854aa4eb084404f92750a954bf63ba87aea5cb4b940d752f983c621f2977c0e30c664b8e3c8889aa5bf16549ac52d7842a4d8a967c3fd09d14b3636088a8a56f02f40725295822a197c1605291913a1bc23b7c5950edd4a2e1e89346a50b1624942526f88464cf2934c22f2521234e10392ee91a30f1497e48cf84da4a52466c0312609232e3a3930c9193165c95b48c7873a4b7a45ec20324d122ee2a19350916f00d499148b58da24b5a1d9c39d07650f7e1e283de915f0f1497c48a98a764b8a451c3c72515225e11492cc90eb00fc96748698d361aea1dbc39d076d0a0e1d18282849b08b4126444187921102432c20f24dd152e29c854a87e70f1c1f943f9878e0fe217cc3a105f1090e1158242848308ac120428587460a12140c3a3050110f61e4843c847308a411c42b5845e0ad21d8c39d07610ebe1ce83ae87b70f141ed480d807e0f62253c3cb094d0fd61e383f487ef0f1c1fb43fb878e0fea251c3cb094512961e584a48a1b14ec28645118a761442234c53f08d11e564068794820b2034082480b901a202a3fac80d0fe91f7e40687de8f2320343c841e390ea078a3d5c8750f5520e643a8838908321d442047ff90ea21923c7c8750f1d00363ff800c8f831ffc3e047858ffe1e123c1c7ff0f051f963ff87e48eeb21a43ba485b90d2216a426c8691099225644b8894907f225c41f47db912e1f6a3e9c8970fa51936457864c8fd322bc3f44853915e214a3bcc8bd0ef1227645e88ba90c322f44304835917a20d23fcc8bd0ff11f9e45e87e68fa322f43e84879919221e23c9c8c90f25217e464885e90a32324428483b919220ea3fbc8c90fed1fae46487ea911f223c4514859911e2162415c8a91055215e45b88568f6b22d43da4769916a1da2422c8b510891c8e46787229103234c391487f91961c8a43ec8d10e45)) (q (ReplayFast.packedGroup 6 0xf9aa9dc79d025154e6266926509de13dc5e555378ae2112aa90c58905a25482a9ac3f90ab2129aa99c84b1041503e2c6940f112d54c60198896aa5f165ca96c2cf047154ae27b84fd168d54a65a48ac909e22d4aa93c5890d6249baa92c53f018a078aa91c16f00d94a9e07b82cd254d54863229510aa3f165c7e7551d8eea1efaa8dc5d325c1546600c80aaaa2f0eac1d2863d2a2b03c415055058f8208e2a6ccced03593c9e020859908320f72789c46f24fd3c362d283f29da701ec2e6843e9ccf3b4c1d383a52a0a53647898f0d04c609847938e670e1e544e0e78394aa231ac4337550983425422a6cced32a0e540ca6c550f89ea3602a86c3a70752542e08a865f058554263718394aa0b3b4c136825f2a09541e1d383ab29d954167938f0d2a070e9c1d5939aaa03049c2fc866ea9ff07241c754fd874e0e940e7838ea9f7195415e54f9884e0f72a7bc04129eb225c3df881729e710941ee54f19822303c1ac8c20a9df1ac409a54ed81020952953c127254e225aa75c6ad064d53a621185a529cf014c1fc54e5807a538e09394e1a54e08e2a6fc041295153763258103094d536e44787bca9b33c9c1378e66a9af191433754d58e160e42a69c60f0c6553461ac81530d2e0a9417b83b3299f1fac40054cd8eaa4efe10793bea997084c1088b16a82b1974a0a54c98d861bb2a63c09d040606baa62c59f2545530e2da8630a82f0314a0b54c190961592a5fc15b02f152f61bc8d3ea9771d3c4695449a8921b9aa5cc8730ffe152c0e98510a68f1b043a4820727f60ddc9a354b7884a1882a5ac06d29674b1c11c54b180a200d403692fb07b1031e06380c9005505fe9ca83b6812b02540bf81aea95f0604361832ea95b1a9c18054ab8422336a3fdc7ef0ff552a62cc83dca76f0d949db54a789fa13c470054a58c1a18caa4dc6930d6951ce103947285f3052c34982f8a64f51a42485303a60638342f98ddca64b37ec5f98bbd09e62f826fdd325264e37ea5ddd49b1775528e27d84f916d9526e27d949aa94317b4378549f82ca13aaa4ec6c126a12eeea4e8daf09fa2eeaa4ec4ef09e22f02a4dc4f909da2f920c6c18d03a1044e27e9264821f044c08781fea93317bc5fc54978956138aa4ac14103a1524e0c8838103a15246105948f86d60ecaa46c74b27e31b049f8548b874e06440ff548983220d329c7c21310024e3aa22c1532889521e1aa93b3848e4ecaa42c331076a1fe4401548381025202a17d42f07b552062ea8258a8ff4bcc14149cd870a2732a3ec213271d51ee366818b0fee0cc23e7c24706aa09dc3e787d325e2201c1418715076951e60c8933ea8ef07c4367834ca8eb1b34a1a547383021b34a1bc331286e06baa38c2030e8e027424e4b0590f22c12972c2030f1e1eac972546d813a51b2a37c0bd28db080ca35d3fb24e749cc0715469882611ea60fc7530422307aa33c1530d2e078c3f982f6a8cb04bc09d802aa7a34f4407154638956139aa30c0510485517e2ee825aa8bb047410081aca8b7081c9fd54598d821bb2a2bc71f05ed5156a1b81aca8a720fc43852db854a4b6aa28c10b0575513e3fb92daa89b05942745347a68e1baaa25c0bd017632f29a8c74926a151269a3854aa86b091c98994350661511e1239312a88b1a5c17b544390d6152aa20c01b028950fe3a382030bda50f604d92eea8771e544215439a76a06baa1bc7ab0ff950d63fc87d6a76f060436193b7035d4e762f6939ca59f056c9675433a50e1eda0c2c185065d50c63c28818a85f16f4a10d2871021506e1a680c5048a504aa06c36d1a2150062d78412a7ff126c26553eb8ffe060c36081e309a6143a9ded2eb035d4e0e3a585eb2779349e9b488ca9a4721844364d1f8ffe144268dc215283534461da8d07835e33b63d5880899b702f40714c7fa7b60f7260fc60d017a4bba24ec5eb281104d624e8d23091e347c14b829f19da084c24e8d23091e347ca008c1f18fe1274691848f1a3e1d5c2a5930d10d64bc441d849d1a46121c6888d07026a0314a0c94131a36091429581931a4e0d649ff8cda9a47127469193eb090a3444683860d281a33b43aa9421285e20ec4489382a8431274691940d19da1d549f584851a22183468385ef0c66226c405939906da0dbca108c1ea85f50346768205183e0754691849d27d61214688860d1a0e11a421985251a354fae68f849d27d6084c14c8cec8fab1f5431953eb9a0e348c68f8753093a152c43888950bde4fac3195429831a063c0155377a6ee18caa06c29909394f463c687a49a2b218441e449d893a14bc9e84b05912218ca24ed3d1160a347c24e8d07013e503410881350176038c3c3878d25e221c42a587150e920a0c6938245048e336c4e6c1912669272e108854a893b2c1468f8d232852341c24b84990c46035420b84610bde027c3a98211139a272c9b3927510de21b44388853106a1e3444a845d08be038c3198631086200d42c581df016e1c7c304860b08f60fa41fe8d1509b20f74407881b0f6a1274220542d842a04e498e81d0a857209c1ee54299a462c1463f94278ea60844a12d3672823183c05d886b10e24bc43c688952626504407154238e960dbc9f054218a62349aa0fc83b08d150763508740a83704e40e854198866505e3088468a82b19643a054138c220a0aa08c2690c65) (q (ReplayFast.packedGroup 6 0x3cb679682631ead31d663a8ea505b23d6a1cdc2eb07353abe17583a707520e940948127034205a47c84e3b80aa23247a58e771d5e38eca838f331ebe098c7c54f91872619f41934f5f81ee0b347af8f911f9f191470a4f5f874e0e9417594d49c773d2c75782cd007a3d7c71d82390b263e2cabb95809c773d2c75780f7059a00f43df879d024e05bc71d4fb98fc21ee270ac03d0b2e385411c4f85a80a3d4e3c988009d9f08146884e6181e202ba70ac3a7074a1efc3de879d111e04a4a84867099ab1664a7b4c75859e0b34767439b874e0e940e7870d07250ace2128f52847b202c459405591923b747738e6100aa0acc1cd8e971dc20b2407b8ee7078a399c1d383a907560e94a838ed7065631d466a823d2ab63bf47138429116e4d2c4088169250e0c9c35685bc8737232402a8edd07363b84165954e8737232476e955100aa3b844648edd1dce398415995071dae0cacaad83c51cce0eac1d38c750752335417a823d04fa0e9466b8e611c2a08ac1cd951701e23c0c57a85c7041e4f4407f87e485673b747e78e971f720bb47838595058a3b8415981031f090ace1958645056a1f8444f86710dc6072c1594fcf858a3b8476e811905e23f3c0d0803f01ee04a43cb879b0fc22054a838ed706560ad42aa83dd084e389a3f2c2b50fca1eca958c751076d3f3e77095071dae0cac34382b3874e0e941598c3106de3092159c3a7074a0db4a5e405591923b747738e61074e0e9402a82b329fe3a5a159c0551cc23f3c45292b11e0e191416882b2a5630e9c1d292b09f9f0e9c1d2879d1f9e3c1c958c70d07213f3e1d383a510ea06841c740559cc20e9c1d282c505d20bac74b8f0701ee00fc32282b3114a1e7409481a100aa0e52159c595074e0e9433886e32a2501e623780830a26112202acf070c8a165401f80f7058a0d441e28e611c2a399c1cd86e30ce2541c44f88a5114e3b5c3f0879d05660ad4094812702960cb410080550f261e8c0d74055845601e402a800c9f0b12ec77b4ef1a5f601b2761c77b103123264648ec31cc23e147788f0705ca545c77095071dae099c7814ef1919239847788fb9aa0e3b5a778c8c92a1a3bdc3218ec31cc23e141628ee71f72555474b83a707520b0c00980f5004200fc7788fcf1e06546c28484a9109e1e7ca7a4fcf9192543477b86431d8639847c282c51dce3ee4aaa8e97074e0ea4161801301ea0084a7e86710dc60e9495a8fce9de33bdc3218ef10b9a4ac401f879b29e94ac61e28e6704564ac42b254fd807e22943ce94f5825206840584fb9aa1a3bdc32182c5078a15e4a7a8ed71f723c0caab95470ce2227c42284a90a124b8477885cd29f9555e7dc8f032a1a558c74b85791dee190c16283c52aae19c4aa3c6e32a8d555e44f804329ea3b5ca7e85cd1de25526041953b839602c2a7ece6704561ed4958c5a71df93ee62bc94f51dae3ee4ab192b09f7315e4a7a8ed71f724ac674b82e304ce3b827dcc5792a1a3bdc32182c51f72229433886e325613ee63218fb8a5630e9c1d286e51f9f544c7704f85aa1a0e9c1d482bb28a20af400980f500421954a7e8f849f73213440b84a92562142422892e11de13e167838ef71dce3a5c01f86411dc20b5c7dc8f852a8e3c0a7dcc6e30ce22294058879d03424aba7c2c03f074e0e9416b86e5256a337467788a506ae54ea761cec30b1216547c24ec39192561c78348c9854623242cc85970b2639dcaa48f911f160b94abb955691935614abe88c92a1a3b0c7dc8fcf0082560a7e7d5871f9d564e00980210159564600c80acab1f004c01080aaab1b073c057558b8e1e180aac4c53d094d560e16c9582ab0f0e9c1d4865505c20af2ac2c8c91f09560e11c864301f21ee43df87bd108a1e7444784a7024e13dc33752b58c864ad2ac0c25f1e6555fea8288a6aafb0ea41d382df28a1551e2b585790c0553d61d383ab2a8d53ae2f592ee9ef3014403648c9874e0ea446480411ef2514416294f49ef323247bc8041078a399c2d383a9074a38840288429116e206440887830f824a1c03688970c4205a416294ea9ef323240208f7929e955ee00980211eff03c40554f79874e0ea41d583a5058a0b6416982bb057a00842bc865504ba3d047b8826307221c3c7ea48c985460e9c1d488c9058a5144aa482d91d5d2326a868f7f079639dc73385a704560e9c1d483ab11920aeca2882bd01ea008475786410af200f412e88971e661ee442287b50952171c2e685091f16546c7bc48c99cee232444b803d1d5e541c1719556919339dc4649579aa2e3e2aabbc3a707561754aa348c98f7a223c46482e11f212326a868f7f0c860b744648f5eaaeb0084161557381b255c61d583a5054155be03593370b7555b673b82611e6555ae2d285baaad303e4093556784724f6c1ed55658af20972ab1c0f701f23b74a868ef6aac300d41ee92fb00d5557e3b5955d901e0f72aadd55b0b1a162c773555b9f0a166477e55598ace15c42ff55579e66097c7af5555874e0ea408582c2aaa7174c97355518c8a553e2638f06aa9b014c036554b8af21a2aa05c16929d516e6a0585b898ff010463f8238aa930e9c1d48f9129f63d2aaa3c08104b955161318e2eaa87177c046825caa8300cc1678896a86750cc2de553fa81616eaa6dc66f29b6225a089d5391b9e044c5e3553d801e) (ReplayFast.packedGroup 6 0x151c6e28b3f0232150c2a385451bd21cac39c8139098e317c35d8183013a52ec6f64097a93e2cfc10885470a82124c20b8e190e56151429b87390a8602f4ac18a551b9a294c727958b023204e46298183098e131425d86bb1f123ef46e9874f1e4a152c469886b01261e4c07e809707b201449be558b83f607b40bc558383f607b40bc84c51f122d147d784531d1a555e0e580ae968b150c2a392f525863a3422b8fcc967f151c0fd854503da150c5998b3f168a10cc7d792f525863a347e684572aae3e22ac0c5410a8e125ca4f85410a8e03642488e4f082e07ec0f68179098a3e2401a8f2500a201a43c188192aef131c1ee85951fa5555e2628178aa230edc9c4d389100d527e78085450a822f842a38bd3293e2f8c30687530c6a226444d878f10164d945d583b905323dac560826b2955527e14d829d052a2eac5608b7b0eae084c1db80bd101220043c792f127fa0984a09501d88663eba7e7c2130eae1b041b5948f1ceb4fbc3754dfb8d5a15042a284fd1bf504a609484c71d1a3a5435883c5203a222440b88b71c3d04a67468fcf0b16397c01f83dd10224a1c0948e950d624072094ce5f1d1a04a4356803f1f9e162c1ee8811250e4072094ce5f007e3f3c2c583dd10224a1c80e8e5f007e3f3c2c583dd10321e7ca4f87330a8215140fa9511058a0bac1708127025239d41a584fd09ee54ae1b08d4aaa23397ca4f952b2a2239d498c86551cde0b34732552b8a82151409384fd2a5313dc68955119cbe0b4c732549f8a8a150c07a80f901ee3a1c737865f09694f761e992fea6130b6411c52c38a86151c810c5d3088d40762c58e690b4e16f47e7c4291c3d34469ee8d10909b1b7c0ce834c8fc715441ee456587064cfa23cc75b25850fbe07b864505a2049c98482b4877750842dd423f8fc6011c7f89021047e213416b90072b320b147138e2b07ca004c00883ef201a112c226851b0a52146429383bb293e180c80843bb85760e4c17e82fb07760ef40ff84790e810fbe0238ff1109a0b5c80380f90c860f8c1f2802d001e0f2c03b8fcf109e2124425882b2b1640442c785c51e5a0fbc115900087df118400683ef0ac93f3e0238ff1109a0b5c80380f90c860f9400995970ae65604ac59010909b011c7f880f90c860f8c008800f1f9e404480e884d105e12a42538509099a11348068f2d099e1184ac143ef8b460fbcabb52afaa5654a27e7cfcf203b2294321900f1fe71624a884fcf808e3fc41f2802d0f3a553cac590068fc709bc3f1802d1f9e40847f9826b05b208fc32183e307ca0044007901d0b2e229433886e30c065674aab903ca03b190c3ce884d255e049c25381a1014213d427884cd099e4ca46ce852d090a180c207904e8fc700b47e790210b2e3fcc13582d9047e190c1f183e50022003c13782610fc619bcacf889f114a1f84422879d056a129c95781270652133426781a1014213d4278825b203a4ca46ce8485081d1f8e2cb826b05b2190ca8287e3114a19c4371959f0c060ad4ace832904b5567e811902f2aaa405aa82c79d109a049c27b84a6a56b01641204ff3847e0f94023826f2a263ff27e7c23f008e004408180f91fea09ac1308ff72aae3fca11fc047047e03e47e7423f808e08fc7e7cff104de3ff413085d51fe508fe81085710c8608fc7e79597108a227ca90900e9f9f09bc01690210b2e09ac11f82d104c23f3cabf952120b13f3e2ea92bd20310fc631e8600847f541411f859705b23f3cacf92b50b86190c01683cb109e1ecc25395a10b4a0fc411c87b90ed201dc82855a187c6003c2b884cd0826413c2ea826120395416016823f0b2e0b64a82423f9f9e567c95a85710b86190c01680130796404480690050baa01dc8019597109e21343cf87cd001a553c80395a10f5e15e42e182dd05820ca4126823f200156862c4900eab2f0f8c0079597094d567e114822d202217548014fcf84d200b42c78fcf0af2004c1379003200a401c19982dd05814ad695a85d30bbe5676137959b84c2407a95ac5df0ba64ad2acbc4cd099e565aaccd599059e0b447f855999fea0b6480252b5a56a4042acbc4132015408680983e52b2a408482e559584de404aac3c57904b556161999332ab07103c8055581858a0b44802949f058155de208900aaac70ee41c855578666096aaaac70f2a8d55463588500aa9f0b5c0d392aeaa8f175430154ff8baa17fa810c26129fe175481055138c7a17faa84c5d3089553fe13586030e1e40faa7ec66b0bd616daa7ac5df08993ee67dc82b4a9ab064c28f54bd8b4e01441204f2d80ee1714796549f86664ad6134900287ef1694211805307ed3f3e16b92b5034e22943ce92ae9f231b543884f5f8b4e51827adc5a5084616f27a5c071013a048a796c45508793b26427879f024d3aae354949e9d4b15a42b3846f082238ee00c844a873700e40198fe4856701544648e3b07360acc75282c7059a3aaa752c599008208e43df881707ba392e21284271c950ace2cc80411d4a3d1c16982390f7e205c15983dc9d5f13fc6354ea189f204d272dc7570a9538561b2867098eb166402082388737015471d8599008223241cd8e6d1cb603dc1668c751d2253847574c758c8a0b3407b8e148737015446495172a0e0e6c75082631d910e6e1cd8c752a0e3cb47a58f4104c63f527a5c0f71f9d)))) (q (q (ReplayFast.packedGroup 6 0x15042a18eeb1df63b940e68535098e1b8c2508f0b102a1ac43218bee9b9713146e54e45886a13147228dcb8072372a722c5410a8639140e6870f0a6939167228eb709763bec00284c51bee3b9426386af1e162054321888f0d6219bc1ba866a9d6f131c1358e45000a13146fb84bb0d5e3adc7808f749d6f001475b8f01839a1c3c763c3b905d20e6275bc811250e1ac478a85a7296d3a7e16288969c8b00142628df709763e0c775826b1ec6073438784c71f2a190c35894db1c270b149914df78b1a162c7754dcb80763baa3c2c5d504b51b162e687b48d5f0014250d01d09411a3e2d38ed48c5710949ac44a19f563df472283cb116d10d675d843509423acc002845308360fa42a2862b0d623b4425c8ec1099e10bc6cc462b9d6600ec002858b07b620449438e4f0a82151c2db8627085e1242250c0050e561ce42618ed10d761ac425b879b099e3b0221aceb7086a3acc2508ecd0b3a10b4314c5450a8e54f420744a184de3a6a21ec76909421ed221ac0050c563aec229803b0b161abc72792b910224a1c21a86e3087a3b3438492831da110f6409888d101e206c40b862b08a6162c74f822b0792393c2e28f2d0bea1ebc3628628886b10d42a1854103da07d404881d10a6910d675d8453007600142c592b910224a1c407881b102e18ac3578e9f045601dc1e48e4f1c2614dc21a87af087a1b142de85bb0e9a1834347462b88523892314ce9f1c9e384c29b86290c561a3e4089287101e49e42de868f10fa210423580c3018a090221ac453007600142c592b910321e1435780770a82150c2e285cb086a14d41a885410a8e06840518dc91d1a372a357c077012200142a081ed03ea150c35781a103a20d446fb8eb30b1600ec2298533257237546ed880f1032206c3c2843f014617142e58e8d84224d426fbc00503f61cac2a0854503da1ce42a18df68d5f00140fd872b0a8215140f687390a861abc7598df782f2130c76886bb0d6238146fb84f117d91abe00280770a82150c2c5803b08a610941ed880f103610fc2e28ecd0d5e03f476846af88a6001474f8e4f1c2614dc712858900a200bc03b842907b6203c408927910364a1c1218241087e10ec2de85bb0d26031430785cb0d5e4f7c2354e4f8b4e3a7a6f6c42b1c4937a62d38f1e995f50ec2344b458b162d122abc5570b792f762d38f1a97b74a244504b45885216f23cdc5450a86151c6fb8ded0866374a04bd2870b6d001604b8005098e3b1c0b78e4e8ee7150c2a392f4893f1dac42284a7094a156421983f281fb1c2429a4097800a393c07e849f1f12393c01a8097168a3ebc2298e8d1fa6165400285410a8612ec0e58fbd0a6a1e6c32186e307ba2054447866b09ee13f4657449f893e393a3b8c84b0ee1127e00284c501fb05bc7634097812e00142a0854509ee13f46e74097800a05a439585410a8a1ce435d9264800b37a47d7809700ee3a3403980050ee651fc7c4859108a203f424f8ec7027204ec3cd8e4f17b602aa24fc11917b9025e07e81fb03da05e46f48faf0ee61714a3f8f8908a23c04407881b087e025c25d8fbd093e3c9401a8e4e9e031dcca3f8f890b2237a47d784510f360f5a3b9c0fd03f607b40bc84c71f3e3a347e685410a863f4ca3f8f890b2a3d540e584bb0a6a3ef4371870f1e02190c3cd8f6b008255dc16a877310293d567e9947f1f1216542a285431d8e5384ac083d325fe3d5407b879b26955606a3f84caa9c30b64780547f898a2f727cfcf9f098e2f7280ec45325713e7e5ee8fd31bd23ebc03b80970e561ce42a184c509763e247de86bb08a600ec2ca92b9101e3c9424f8dd90a82150c2778dd49e4b3c941158de91f5e0f243b480511c9d2f76ac580fc97b703644684bd7898e1c42406c5430a8e02342ef844e8f37109c72740fd81fa1b8c04b85410a8614d40d0879b179651fc27684c3098e12e47c48ec71f7a00fc40680f918bd1e6e2a1854101fa1b8c29a81a1012e2f749618faf17b6130c26384b91f123b1c7de8453007e03e47468123039e1e6c7b5881517ae1a0c780859905a60f742768b9097af15042a18bd7086640725ebc5410a8e2f5a5edc0970e56150439c854717b52f7607e85f31f9903f604b85410a8e2f747e6958129c23e2425b8fbd099e3e7c216849101fa124aac0cbdd012e1ccc395854117a25604388867d2a7156065e880970e1a51faa70cb4508a23ebaa5dc46b293f1c542a54f3d8182030c3b44bef911e19aa5eec5430a8e4b0c7d78f3d17de2f742198bd09e7b4b0c7d78709012e1cac2a087390a8e527c5edc6bb1e7a10cc5ebcbd709de2f6a79ec5410a862fa404b872b0e721aec79e549f812e51fe39585410e721aeca9c537d86660e42090d4e102414d8e2a2854327b94b76199838ea03b2fa479ec4ef17d9386620b934a9bd3150c2a392f524fe4b0c7468f3d04d23f326e6c0c5282532be2a285430a8237d42a38deb1b9e4bd480e4c5fa62e048a59fc50314ab215c4084097ab02025c07e863d0a8a151c6e285411b9e3f34078829f052e3a346b48caf04d21d5c96e8a53818a1844a3f40fd81fa3ebc31e8fcd08aa03c474640fd8a86151c2238449168a15a40088f89091a0f9a04bd49f03f615042a281ed0a86151c59f80971bd637d46e784331f5e4bd4746809d26c6318a04bd49f03f607b404b81790a8a) (q (ReplayFast.packedGroup 6 0x4bfc25c870a9b5f15142a180f901ee3c8c9ee8f108b6f1a3c314841f0ab615042a38dfb0b6e189c248479b80823b523b9c00107b91a3e314868f07d210ba385cf112a423caa347c7731e3e18a4395873909861aec34784b70e161e6a5eed4c1094d1dce4068f0f25863ca43b982691cd12e56314841f0e56151439c84c30d761a3c6d784b70e17133c791468f8d623caa314ced50b1a15142a1868f1bda18a479183d325fe130425f8f111e563c6c16794f68c533c745ca8f2b0c860f2c3478ded086a39a42c682291c5a156c2a1870b2a363c7c31487b50b861734787808104b62f743df8817116e131478d4bdd9c5a00cc2c682392a820b5478883331e2918a621a8e691c5a203c45b8f1b0b3a3d1420b8628972b1a3c72f870b8d1e37b421a8e6900863ca4131826d1e1e3c5407881c925411a3e71680330b1a05bc9538f1126c63c8c07c868f29c60b4c78a468f823207b40fd81791c5a05bc019872b0e724a9c78882dd0d1e3cac35d82d90d622e52347ce2d02de00cc9538f1105ba10ac2c6855b0caa1a3c2dd85bd0c4e1ab498c8f290a82151c1378fbd1cd11a3e716816f00664a9c78893631e4603e421588890f3a1e0409180710342036404d80af1cd1194ea9f82388c571c2c2fe455d807a4c222adc5a71c5a18ac2d3855b1e22194c166868e8ab718ac2d386530ab63cac16c868e8ab7194c31586550ab60b4c347455b8b4e16949b18f230ca603e40b780310c560b142ad855d0b463c7498392f517ba3c54025801b0efa39a43b482c100ea0ccc7874bdd8b4e4d8c79180f902de00c431582c50ab615742d1930725ea3c54025801b0efa1da416083331e1e01ec3b98de88ca710ac2d285a70b4610d46f68f9f1cd21a3c79f8f1d04da4a0a315c5a70ca63cac7278bdd0c561a3a727ce4f098a37b2727c4b70b4e194c79586b10aa2156433788a50f3a3c8c07c88cd1c5918ae35885510ab218aa329c5a50b4e168c2a285431c9e3c8c32984b500364c1c78e4e4f8b4e393c9ac93231d454d6672793590d1d50ee3bf8798a6b3169c716842b0aa200cc11c87bf0f3a1e0403680071d4600f40934e4f8b4e15445ee8425098e393c07c934b264705bc716462b808218aa97ac5450a8e10349838417009601b2941c043260e3c5400c81c901613d162a1951b1bda3e7c3628e5f25061754040825905263d12941c0051e56162476a8f1f1e223c3c11483c90c8a173471687b30f8255027cfc6c51cbe37b421a80050a86168c2ae855b0aa2169c2d2868f1e5639a4a8d8de91e3a3c44983804b003238b401995410f721efc3c0881700d603647a28f0f00f61da40818f23097e0f745ee4f4580861ccc0fa85d504b64a840e4834a8d8b10d400286c50b4e39a400286c50b4e397c2d285a3250637b40218f451f3e072478e93071f5f00640584f9f9e1e097c78a4f45808600142d385a51e56168c2c685d501023c7412d93070666012c78a8e2d05aa00cc11c87bf0f0201ac06c80ac8d8b00149418ded05be042c72f84351f3e3a540218f2b2646150ca8d8fb726c63f1c1e5858d045205a472c803300a201b43be927904823d7c13d82f324d6520c32086c51e893e7e9418ded05be397c21a80050e561ce47cf81690d763ebca1d85d52906020413d825b06664d6497a803300a201b4120947fa4f21df297ad2f51c7150ee002858d0d6200142de8887111e0c3416f873303ea49aca288641069a072433586e31d8d3ebe2c68e691c3e1ac47d753599e2a4bd616a94ee9f3f37b416f8ded1f3e042c0219322a507397c21a80051cca3c2c3479283290609ec97a8ed4a647072c0a252f58d1e162471586b1251301442de87c304814a0e2a1951b1dea3b6c2e6822d0b124d8c77d864307961ed4441889f0d6216dc33586270dc61802932c08104b13e7e6f684351f3d3f360e48ec69f5f00cc028933a9edf1e0c4124ecd80a252d275dcebb2a522e4275dc4ef09fa2e3a094c1291cf53a8e2648dec9cbf37b421a8ea31edd37b621a8e5f1bda3b34751c5410a8e18f47de4e9f8b3a4a8a6f6c4351cbe49940028ded1d3608a47518e9f1da23ebc0028e4f0b1a0f243db9287086a397c07880051d36163472785410a8e125c35886270b6d3a7e74d84351cbe00146f68fcd250637b42c685430a8e010474f87bf102e0f6c22892f51d753f367e68ea38b8a171c75d880d1d453f367e684b91d813f3674d84351cbe00147e6928389863aca7e6cfcd24cb1dcc75d4fcd80820f2c2c682291c9e11441ed880f0f6a19043258ea91f9a3f4c1318ea29fa702044424fcd80260b04131826d1d460ccc7564fbd81e2125a7d7c5450a86190c3228fab9d824f747544f9f8252131473d4f8981e24a827b7c129099239ea7aac1030c961f92722c29d0c0110d621a92c31eaa391421a880d04d23b6a2f2c5e50b6d3dae212942e9eab39147824eb78c8619ba722c435101a391475b4f3f8b4e3ca2792c02102893c0614782a09d6f09bc1308f3e9c8b4b0c21a4e15821605126fbc35d1c29372ea1083dc812f025c40846af885222ba250c0511e5110d6722843509421abc7b7826b1e091abe25d8dcb039a131c2628fc31fb2190c0028f8f1bee3c141308f3f0d5e206440a87c1111e3a7c7ec83b91d8e0e3c37183330ce20b3c7ac44a1886a131421a827104de00142c38dcb0976) (ReplayFast.packedGroup 6 0xd4e1a9836906d630c2b25cbaf040230ea32fc6550cbd29265249647ac8e592c2778a3c9493292454f564b89f2591ab24c7551b7d4cae99585ad085d292654384ed1491591e54084f3148559162b48624a7ab08141b493d519da06a2b21c36906d63032b20c5eb24b158fe03f807d03fd58f6007801101ad58ee0888335057558e62ec8258ac6f02240ff4faf801e3eba32fc65f099558d60088258ac6708c41198a1b2b5627ba9c6c0a1271958c600c8410a65f1b040c1932eac5f176412b4b8f89e62e3ab16c5ed0bde3422b15c7e71e3958a63438710ac4f08cc1805625803a10429eac20506d20ed29dac5730af2189243fc53f27aa1b3443f532f835a4ed4997544d869251341a5562383320962b0ed61d0601588625684e691631d3433485eb11621ad2b0fc4e3097a10ba7aac22f1ea958760f7834eac370ff4271561980860512b0bc5d924c9585645c86ea90ff218443f5455a6320d940c094548c3f173c2ff461b8c3e186a15bc2b7069552d640287e905b548c691894b52441526eaf3949aac27139c2718163082158461e983cf09c5197e11983d30cbe160ab07d197083a4632b06c4ad263d582e25684e2ac1312b4956560781ae07fab02c20715a1580e0428258ac033674affc4ff1bbd51ce12380a128e557f69ea8d159a2a5012afdc6c103061bac9da81aca5231d141b7820b25220ece1b783b2abf302849db53058eae082c9829490abeb028408e95f4abef027c04d8c02abeb17cc0d893b50de157ce010801b01ad57c679f8f45084606caad9c7290e6e1aea9a7d34f0a953cfe79f95b32bde46b21cbc05329d23dbc03541b383660e5aaf7c2d105b245d2ac1d58325695676ace8db909fe382aaf4c0a12bd157b60f78300abd7052c90b476d8efe1db2af4c207270f0d849c355e7913a22aaad9cf3f22013d167a295b2abcb10a42119186a96752cc03355e38b4a503a95cc04125715786029953d2ad5577e08381668e7b1cfc39e873706020cfc0ff55dd89f613f46b155db87c2576634485a0abaf0ff43125291a522200a828d05920a211547f555d58b560feaae9c45107bd574607c84a6ab9f43b4868841b21b557368768fed0846436aae5d0592492107492952b58b564ad2ae4d25721da114c92455c789e20fe2ad0c1112b4157164308802ab873ff4166902eab83060ca1c9458ab7f109c2109240ab3340f40b791329f7319147dc41b3ab323ffc1669030836306c40e981b2ab7b0b3c85b55bb81ee23321cfc749073d1886310942107ad37fe7058bf709e237faadcc1cf073156de8d590110852463aadac2d121e956ce8cd90fd05a245ba8d0d18f210e114c8d055b18bda35caad7c5ed0bde368a6e8cde309de3742ad6c4fb176156ae0ce834eab532efc6df84fd1b71569e02894f6ab4b169ca5e95a38f8616ea1cbd59920250be63a8820b05f1064e0ce8193072d568619a82c0ab3f13e45df559d89f613f46df47a78fd21e9aacbc43321c54be6349814b25f154660079518ab170b448a755838f8e208c965558188a24032a67c0532ac10be617c94cf076955de01890089de30144778554f82160afaa71c107028922c6a7188b0aa8314cc057553f884610a4920553da66e01aaa94c52f092d54960289560aa37043c25a54f7806a01ac457d2fb115d53be0c8834aa9c7225431654e188a6495aa6dc8170d5d530685f8451217552dea5b918908aa41f2a5bc45708a24202a5ac453218952be04080aca9431ac49a05259a49a496422990f0a9070beca33c10d057d514e01a842900a252f4a3f806a87770eec1ed544d811209623b7c3c50edd347e3a58d1e9eab0f2c7aa4f6b8b163daaa21c53d28cd4a9e01e92a6a8331d1ca50537986c64de29e1c20f27850e7e1af839ea4d30b4493453f384224fca315c59b0c55407601d901c972b162c5ca4479874e11e2a06c0372a9d501e1d19524a80b0314a0c53d583164f529e2c20f27f94d661bc93c6a61b084498652ff8b324bfa991c36d273d0e6e020839aa6330d94a575309840a501245bc3c5116d4bfe02083daa5eb0e44961c39903220d3a357c58b0d5d4aa62ca94f8a543144c22652838d52513290bc69305ed11ae2a5945308d5450e02e840e9f7b16b42084f9f80b607fa236c0c50c2211b22dbc0f70b6d3d167a282cf059a450a7a2d11f05b2482279fcf3f242e0b648914f3f859e0b348a44f3da82a0b0249dc547019607fa49cc9391276160a794c205041e082c5574f1f950a13c454e4f1d854a0b6a78ac60d017a2024403878f108222549e280e48c37186c2c14f11840e1d5ca0648c78eae231a787c5ed0e8e18ca751c0bd0c1a11aa734c08b0a36113272fc08104b5393e3ac86ba9a3f1b04a2c948d1186074c68f4e17830636ba6fdc207035937a610893fa9b5f081c0d74dad840a501a6d2c2d905a23b7a5cac41b26c128e617082be8f3703e407b8f508e17131c6f6468f8caa1a2a2dbc03d255208e202bc68f00ae2e5478d4537897a1aea02bc629083e156c2c5879b00ae37b429b84bb1e4514de26783dd101e1dac1fc80531c59015e3cd858b0d1e18a420f8e17078e156c2a085450a6e151c1ee880f10322054408876b108a1e7c4478859250e36bc3858f23099e129451c8da51b5a0fe479e80570b6e107c091932d0d66060c103879328851c2e2a2854307a6))) (q (ReplayFast.packedGroup 6 0x1d02b82c59d07cd194610082031579193e328864f0e815c0e1018379013606ba970c6d5069d1b7697086dd0bbe0d32b80c20f06de0ed2a1ec20328795bfe098813f01995bf6107835507690a160628284adf74bac40183aeadf31a6c34c8582adef1c6c3744e5f8baa397a0bfc20f02fd5bd634e86ba82ff05fc07256f3854e0bdab78c72f2da9110e221847aab6b417c16890788ceb56d48ad40718cea393a037c071000201bab77c40d2c8a5bb62d78740add7083cb5956e9841e0ed231ac74d0c695b9e0bf80e2abcf579c3744121807a0482b12c5772c495b96b728cdf06de33eab72c36706ea3592b71c60d2d654eae9d580e6adc3183409556dfa28605e2b6ec26723015b6e101837901365702b6cc36b0e9639d4a4856d78bb6111ab6ac67d1c9d52161aa82470eaa183cb6a828303aa076ca4256d58fae4bc43fc88010662074c9cc56d39b9a505c9f6c8410fb9015e02b800482571d549f641258256000c09256d1886618343a385eb0d8218b444c87ff10821444b67c1db08d15b363a987491b2553e601894f8ad4f18e4b53569d8b325a72a1bc5e3286d353e36a8d4eac431a84b1056578e9a595ab05c6a12c154f4e30893d2a55300d4954560d8d425832a3cc38528f110f61e5843ca7d714ec9f54caf8a7e32ba3f2c22f0fc9541607c9504a65759c49954fbd88e63ef278fcde31bba13f45e6494192823c7c4a54941ad9a250427b8a7ead9b13f42778938acfb59bcb3e56c98a2e067a84fd09f04de09a48af509fa13e098c83e566fad9259bab65c5d7088d59468d5965121d95b26138826704da41dab37d66f20f6098c84e566f84de59bab63c089067e04440cf56c587fa4a0ab61d181218609848ed55678b320104ab356c1a0ea09948a656bfad5641eab5ec2052d5d5aee10693769aff13c46bf56b9974e13c46b45689ad1236329bbc75326ed5abeb57968aad6f1ac4a0756b58b1a108c02992c8acdf09a4138915c9a6b59bc134826f200518962d684730c4930b66168d34ad675abc9cc56b19fce106c7f556afa6fe59eab56c26b04be422a7efc25f1fbd5aae8bd845322fd5aa61329002ad4f167430f56a580b24bf2b51c59523595a860b79526ad3f163492f569d8b22162c8d5569b8b1a164c2cc9248ad33190c322902aad2f223cb4ac6430ce159fe09e81789b5b0d5c6d65677acee3682b37cfdf04c63f72b28c26123d1566e7f6959b2021592e02892c980664b2411c5629a31e478c12f9220a393014c02891c8ab3b00f47fc54738b2608e2a1bc5912601396e81e92372306488401a86af27b6225a69ace5b1875309e6138c3306c234d29cfd66f2c9531be18d8c6ea7131d549c4939e9cb70d8469d4c2786da0d546134dad83023b3a637c31918dd353e1c1834c98df396cace838d07060d44149829918de149c1c6964b07060d446a78dad09fa35c464d8d87187e51cc69e4dad974e2dcc5d68b9928e62d826a7cd851a7630ec6b68c9903061b340508247286d31be149829d0532149c63788090f562004b3793930fee59fc6a780a12c51353e6d681af0306353ab14cdd51a8e521c659559dab3a58a2b25d6512c955a3e861968184de4602b3ed0c523ba09848c14e5b8916396ab3cc3611a6d02c600a80230161396e14e82930532567439887290a5a1a1c299871106a20e0c293959f2cde31bcb3e8809100221cc3d587f72cf2396c6ce80a12d1d59f629986072cde31bc404880110e61fdcb408e5b2cf95a4e1238dccac531cc439496288c6b16d431a567dacfa377c2f78e0aac271cdc2d696132c895a46109820b17795a3e6248dad1a8931beb378dff18dd5a0627c84ff2d0137ee0c18dfaad1b278c5388a5d13fa2a34349887ead171d541db56899afa13dc5d7567386da0eba9bad3750c61567618c8293053a173c2ff96010902121418d959d0532567eacf9672ad0f107486c5673976657746c6559face6567c5d7567389fa13fc6af559f89f22e92acec5332ce60a74149829906360c64b3785cf0bc6181c2ff960109025a1c3a883b7100e2254319959d09fa567aaced59d17e15a1eb3786072cfa31ba616c36d06aa30b2b42c5a7281d5a0e9bf9398ad032dfc5f49487173d59fe6168c67290e301ab11d34d2c464cfa637d66f18dd59f6404880710e6225472d8e0b2cf71d543194c6f875e0edc3aa8c6eacf3311c6139487180159de27e8bb6aceb312427e8b62ace70a7414985cf0bfe1214b004c6f86da31bab38c3cf079a10bab37d651041608145b4566d822a132aa31c6c10306143a6aad4630a6930be6aa835906e230ba6aacc7306ae3552aebc5ad2bad485e0f781f7011e49c20ecd21703b20cba9c2c211013a4e12121c059048559ae2f594c886bb0d741af8c40acd302f405d8cbaaccf0ddc997566583663cfc7a295f1072d575602c95d4acc71d24235440b8816017a661c4f11985330627e84f719814abe0b492aeacc3100402f4dff8ea20ed25f1cdff2cc22f8c5f8566189fa13dc6fc4be389de2f8ab2fc453227559762f5949cacb717ac9a85177a2060b448bb56598caa0afab2bc74f0ea2362ab2ac2cf22490326064805eaca7006c20a56518426081c1068b60ac9f593c212842b2065593e90f8427207559369418bbaac8b16b420656018ace5912992d60117952eee5dd9324936f26dc51486691459) (q (ReplayFast.packedGroup 6 0x44041649174a5430f3c20196090b05499e6b684ef1ad148362c585a7077531fe2cc8c7ea3f3056c8e9c69d09cd0d760c1835ca37317bc9bb4f6f817a52ea5eed7612321158e2b1845708aa47e45ee808d1edd456e2379142a05b4cdc2de4493892640a614e849097bb115c2b1845523f22f748dc8f6f0bbe3c4c95091f7204e47ec13d841f2e11409e04685df04b1405eb8c88209edf09a48e94f4b810e11c42244ea59ede55325eec4570ac647f228cc5192dad1de6137916c8ac713142b1826f21ed17963bc87b08017133c2d283c70d62190c5ee800b000e0fe4410876b103a223c44187b70bca19aa2e1cea508de0f9c00780112a6e10422b1c4550ac600442e18f4b202e0f9c9038ea52419405e21692069e9711542b180110b863d2c24d9017082e10b4bc79026a02f11542b180110b860f9cbc98ea504de45ba7a5cf4b07ce12dc9028ea524153d2e25b842d2409170e13785c297bb190c2d2858f099e1ac42538847108a4a1c44f94fc8b8712dc8b980692009158e25b8f4b0ae211542b1920b0b864814216901724cd170e2b185c302de130c90980372e71158e2e18f4b0ad215c422a8bdd0ac60f9c00780692052104423784c3241d01a60b780f9079600dc029842100d1158e0b780f9079600dc20b842d2052014c034c4cf205a158c2ac83f9104a1e7c3c1800d0246024c0345029898648225eec5c301f23d2c01b84550c8609bc8148bdca05b05bc07c803700a6133c253978d109d2f768b8916f0bbe456c116807517b940a62b48571085a0f9c8b89017801e11bc2084bdd8796014c267800d109e129a2e1cf4b096e130c2e18455205640a481883cb01f208fc2ef858f0c86499c80b9027045a40b426785a517b95ce6a9392109e973d2c22a9790ac2b014c21084cf2e713d2e07c845509865d4420b8f4b085a40c4814902d204e190c22585a5099e1184bc384a69e975d4426180f908aa3d2cbcb864301f2133cbc484a72a6653a27a5d751085a130c20b80f9006e11549019209089a05bc2849615109e1e7c3c18f4aaea3130cba883e7047e5e5422a826f22e25d648b7579581f21154029826f2f2a45c2bcbc053241e5e56226844b099e108428484612e735ce4252575188aa5d44bc8c26f2f2245caba8c3e10b3e046422a849b04de45c4226844b1d4a14242309750af2709bc8b85751a2ea45bc8b99751083e16942679787af0e211abc8d2a122e15e3e01b816f04de45bc8b98053099e53a407c88252f1b1e7c3c18123013a01a2bc5c76b07ed5e2620b842d241a481c950844b089a014c90884610a1203e4267973909515e1e40e83f2a2370b3c16a82d92235449e89382cd05a647d2893d135058e449abc2c09b01c54eae107836d01364eaaa78c203013a5022691c18106ca06ba1aec2072616348c2874353a9e20d4c1ae8c24af075434265554980865522a0ec54528395e06a0a82c2a9d71d1ca75577f8ad617eabbec0a11d9d59ee0b286a90601540632180f92a010756270841481cf17bcb3d40e181c20754073577b8742052c3ca577983d607e40bc57778e96060c76754cd817a5332bbac54b1a461442bb9c5ed2db50ade36c82b6acd71d1cb355771814217cc13c576f8b165db62149560aed70dd49ce5769a6ea4d9a0ecc35f03b158de12a80852c6d4f8e10193e2926b2844506802a926724d4499802aaecf174c22655dfabbe07fabb2c57d0ade180aa18d08704be42a2051d43101455d8e2f68dd69a930dbc1aa8d48aec3583c90082cd22795d7e2c8858b0b2a497ab51c58b2d45347e2198d1eaaf317bc2f98e10aadb15ec2b685faa3c7159c209509f84620a3a7c5c36b0cd20b6a799d42903a13b9e84f91e3231e09848684e779dce3e2c73b95071e66098cabc4f8b9dce0244137956d2a063e2abaec1cd071d55d62bc9574aeb7169c2dd575988de112ababc20b041e2b12468c09b11a15a9611596a4aeab0014ba9c4cf29d155fe2cb957f2d295bde3a585ed2dee04aaba8d0f722f24aac8b956158c8612a20ecc6690d861d1415296150fd61fdc0ec574f8d3a138a33bc6810cee160a0cdcfe11fde0b3c7ee41978336065aba6c15b042a05e2ba5d7470dd150e6a1c86eaae93067436f834aae8f231440583b4ae8b39d41da4197832e00aaba1c4ab2c16525c272872f0d4a07bc3028583088b111428f5741a5e24fd2b9fcced07694f260ce93c8ae7b12ec7d446db8dae1b6c2c1573b89563752b9cd53307e95c8e2ca9722ae3b1404b8e9720ae6f12ac6e357358f825ca22e6c03b2e2e209c1ed407b8a7e14ec03d85cd08815cce29f853b0a7a14e46fa83fd1bdd5cc614e80aeae5f1d84b7a572d8ec65bd2b95cfc109763b2a959d2b30881554629e85392aa15c960419724ae530b64a9857178a7e14ecb8b572789763a12b92c1cb27814db69b683dcae470f749b697218c8614ec29e84a287bf14ec29e864307be4db4251571f8a7a14e40b785032e265c764228854ae37216441044398a7e14ec2e284389e1b14fc29e8f0cae332164281571780ee10eab8ac03f07b24db4b89c53b0a7a03e4252571180a60fd2b87c5c5087d53d604694f4ae1b005401180acac1f5c3416c82cf22395796b8795e52c1d5c3e80790090836402a5c7c4ff171d517e19d945eae1b43ec168916cae17505415e5709899e560ab83c65b0cae) (ReplayFast.packedGroup 6 0x277a3f5c8ef06a21fcc3f587ab100251f4905920923f6260c908c74b0761482e1a8852d0a4e25dc54691fb840a060c0d647a791a20b142bf856d2692198c386868b23f61e9c1dc920986a223bc8fb8a7d152e277ca2287eb100251f49848a8d240f14bc4b947a791a24d24331870d058a15fc2b6868b23f60d443d3832311de48244628a89240e5112462cfcf22e622fc46287ef101651149848a810a5e25ba904c9ed1f9e45cc4f188c50a5e202c984895ca40f1fb43f5889d100251f48b98aa30a5e260c10283aea2e71b043a586ea8f4f23449a486630e1a0b142bf856d0d160d443d3895122e6481619088ee8f4f23449a486630e1a0d443d39206a407260c544811d21611e9e284917322de1e9c278852f154547ee162835106220c2c47791f722de1e9c29791fb22e625442788aa2a3f724f42788a8ca3ef0f441e993c90a520e4a8b9c5091f9e1b043d396d90a5e25123d3d1731306254454b811d03060b6c3d3945ca2e745cc3608973127a0474a5a9308a2e71d2cb6c86eb123623144059308a2df15fc2b6857b0aea24e453e8a890d825b62890c3cf07a6484c2679208a23f483c85c8453240142ce1e783d322e6133c8b750b1879e0f4c89084cf223d40ae05d943e938700a400b956091a348444e181cd11a20ba480ec029002e0514bd089be91a315fc014801711a20b8c70a830d057d2346014801707a20f4c8fb901d05d205144ac81692162133c8b990b3241640ac2cc845300a62342858c3cf07a2480c8588453137940768fb83cf07a20f4c2798419240645bc90290b1241216643219357203947de1e683cf07a647ec26791f6a423270c9a45207877223ba767c09b1d9d270e1a8857f005215b41e883d30cc61c34175868b13a2481c15f82c12792270c36083110616249c477874b04165d12903c57f0ada0f341e982eb0d165e744df9207099e47ec8b98cd52421481e1e683cf23ee45bc66a9206ada70f341e9896914b229a4265820503064c2408c94d8ad7707d43a05561839a0512a4fc81b101e40729d4c13d09954a960c88346a19706c410193a8945b0034418844094535e8c12c4a218f1e4f1250ec70d099528662978398942b14b41cc4a0982d255324f8c5952ac12736307860d131f265cbc98a50915f22bc03642438b56090a4b1c025002e2212497c72f0e2123be50c8a21145223bc014801f004a005c5048481126a24bc51689630a4e28724b1ca19142a28844978a2d2f46263c21994052bfa20f441d89f110c221ac8658963139a0914b6950cb91521c4c9d048efaf460a8400f80170052009449a8a19144223bc50a847f14522822512c09d01c523be50c8a2111de0844bd1898f07a20f4c04f93fd2f1e1e1c123883b13e25014bca4a19925e14b45164a118422038a497c92f0be628424dbc4d10a1d24be371949f14425aec51287492196258c95297af10da5e6444e813902821b9c4978a19136d5ebea4f8a210e92152c5148211141212344775799a93e28843a492a5079a0f4c436889d0dce198c2655273842249cc2a556bba93e2884bd1898f0c1e5e64b5d892e943313c4bce8a18af33527c51097a3131e183c3a490cb12c64a943198893113a1b9c09c866326915e5e3079376a93f432c2978962a54b0f441e986c32f2d135e43e84d109ae4a9428750cba196527cbcc97af090e2892bccca21040e1d2450897a3131e0f441e98a150a9621ac436883b25d62274a029417143a4f244f88d2308aa5e62a4fd0cb1442081c3a48a1103421b8c1e883d311de152c29a886d27924baca4f89f0af5f432c51082070e9228440d086e307a20f4c2f5930b10da2274bcc89f12cd74f2429a50cb94225e8c4c783d107a6432c1b289f1279259ac50a8483144a51c424288eeacd7287450897a3131e34562198d152599432e508966b144a120c50a8a110342009400b848f11de02ac04e90cb0866148450e566baf46263ca3888ef2cd6121450a566baf46263ca3888ef0bd6183c3a383d107a64e8c50e93c913e259ac46188c1108222549e9862d0916107c50457a385265e8abd6d11b224d5eae3069376af5308449bb53b982960e849dc945caf4f0f3c1e9853d0a7e24dcbcf8a6aaee71d1cbb957a5a6de385a553d7a5153e1d4c55357a58e9a1d3c54d4fdf9fc63f7c7ee50cb879a0f3c1e890d52196122420c8a08a93f027469151f9906620dc41d8871293e11a2514c3d309f213ec2768a29125e47e450c57a3852a5e4cb388494af430f3c1e9979f82b61392bcec69d2c215e6e44c878f01c15e661b294c8af27188cbc9579793e21b04bcad3c914394cf6108933caf270f3c1e880d508f55e46123978fa9564f5c6e647c981aa1f22bc6c29504b152de2f59376a34352dc8d05789837a067abc3d13323060b6491d5761aec20b548935761aec2441416590f6aec30b2416b9178aeb3114c91757518e061bdc3a05739ae7213fc27c8b90ae7333dc27e8b8aac7b11d4b1e5719840e4d3ab07cfc908ae3a228c4c20726a14206b07908100764622b07c0390082432a5eed60f17b95c26106846a8b9f173c2e8874088d70314308846aac0f58fcb0356d786da2b72aa5c5692a9535fe5d88d7f1b155a760af91d2ad375a6cb4e918f0b0e4632257c4af09953e463af8f90ac13096412a85dd069554de2d7869d082953f60e49618a977))))) (q (q (q (ReplayFast.packedGroup 6 0x42ca18ec43f020206843f8852d063a23bc1bc857f0052005c5568323062e0c2c4a889d1028a0afc901431d86e20c7453484f5149a0694245809d122910fe08087f10f4e00a400f8025002e27644db886108a614b42908a6514d2296421f8663098e1a0c4de81ad023a24cc19188ef062223144ed41ad879e0f4c0d6443f8a4214b40d08029079a005c1e984cb087623bc1918317028910ee0d096d2835b44ac267912e82031fc41e883d30a1204045408a7d040e4f2429389f715121b0c98c874906ca51543fb811911724d2433186ea820314243d389e7020226dc0d2c0250af60f4c0d284cf2106097cbd1825921490696012857b079e41fc12f8a292141040608081a504d606b21f6d243099e48f20d6c3cf07a20f4c8c984cf233906960d384ed079e069426781ad098e09ac87e41ad899e0f341e781ad04d6461a0d6c077079e00ec22983d9101e205440d888f087e154c2af81ad04d6466a0d6d2df06ee19aa0d2c3cf07a606b426381a504d646520d2c1a7034a13b410384d506f20f341e983ed04d6462a1f6c0770a7a0f0c1e9803b08a60f6440788151036223c21f843b0aa6157c2b083ed08c619ac3b48fc50bc906b60d383d304d643fa080c4ed040e0f3c1e989d900ee218401d845307b2203c40a881b108a223c21f970f0aa6157c2e485cb02024d44335923514ca19f45344101840e14f426784d109523d9407c8101035a44ac3d184c710f248ac3a4866a90c30f341e783d310c1279e1e683cf07a20f4c54693c90a4e27f452e8aa306ca27644db845310c34874267921a8a131fc43d3853b030614244308a9f150229c44f3832311de0db44db89ed13d22a6a4f6c487120a027452e49e9936e2764bc989a327ca115452e49e7af26268c1d18945029a13d41008a430902241405d879314ba1e1c51248618a12060c3f8886113c70db49c949b7879e0f4c85e84cf218126a6a6c96e890c3081cbd188ef13c613c427689b7149225344d48a7709020e8c43080bb0612510c4f449b78052007c01280170646248c49b89310902218423f8933136e25224f1c8ef2f4615fc2b6857b0aea2a1c4cd8a6b064624e427d8a3d090223f423f8a57150626de04e93f290c3243419188da863b0dc41b48aad12a20c744e847b18a76078c3d8887d10c226da284c1830a1206843f887a70a6a20f454f8a8114ba278cbd188ef13460c8c4a2820109a5278e219836d13b30f3c1e883d3244a133c916483d83060f341e9820713b220f44f18a650cfa0c8c26588ef023204f43ab89bd06d24d3a4f1c2070306278c47789e70646134c54349e38866081c0c187570a9621ac42f89ed1076278a4f6c757040e06841e683d3150e19f42658119027a4d3c1b4901c93cf5e8c47783231351278e288850d0e36133c232483d8afe00a400f856d004a15ec2ba8017127224cc4ae84d388660e8ca028611018a20f4657886109a614324ecc1a100520f3400b83d302d213c4543867d099604640a289d913bf0c5c47749d9840e060c3ab836d269d1fc63f8979d079e0f4c27281f707a2584439b847b14ee07bc397851f15261a340a387eb05ee1fcc4208a65280a2626bd189a890f7083429993fb15591fc63d383cf07a63aacbd0961109ca079c0fb83d10e6e11ec0f7872f0a3e15fc014801f004a005c3f884fd127a24dc4c4891b03a2525449984c7057e21ec4934989af4213f41e783d309ca07dc1e896110e6e11ec49b81ef0e5e147c49e868d028e1fac17b87f3040e060ca03895daf46248a3f8c7a70fe2584434683cf07a63aacbd084e503ce051c3f582f70fe607dc1e8873708f607bc397851f128a2a34538895d12ee08040c197a3280e268a4aec57f00520f440e8949514ba131c15f89c710f710cc90791ef05aa45c23f8d6110d1a0f3c1e997a109ca051c3f582f70fde0e840fb83d10e6e11ec0f7872f0a3e14b43f8852f123625cc4b6898309fe14ec360874512ca21ec244860d12f524a629789688fe358441e783d309ca1a34bd081470fd60bdc3f981ef07a21cbc28f81f70e6e1fc41e783d108f600a400f8025002e24cc52c8a510402060cbd19407132d1fc6b0883cf07a6139434697a1028e1fac17b87f10fb61fb43fc87f310821ffc3f783a103ee0f4439b847b03de1cbc28f8929127a2544468893692530f3c1e8847b07a6147c27f97a3125225743a29319131229b4a0d89f8931314eca0286c1146e21ec244860f14e9257653d9405152d24a64d68999133e234621992cc8fd70f3c1e997a12f3a3aac49489e909fe13f44ec89e30912122c297852d13ce23a44ae89db13da51c4bd189888f4f0f341e988d1058a1e9cbce97a1138628742bf856d079a0f4c34584ca8f4f2344162857f0ada1e9c35687eb26921c3434547eb8f4e23441e683d1098e07343f5896f09de13cc4bb89650a5a12244b489832ada25ec33496408fd723443d383b9058a073408c835111de1d4410283b5100a20243f487ab1f1647ec4ea84ef241647dc54b47a791a20b141a88029002e0f441e987a7023207340a283b911de1fac188897f13be20243d5935323f6280c9e48a9293bf51f49848a9f0a5a2ab23f5c2c5039a0ee4477811906a21fac4b782052df627561e883d326a647ec4fb93c914f91fae477835107a20f4c3f5944512ba08141d788090f564d4c8fd89d52792) (q (ReplayFast.packedGroup 6 0x7bcb08872f0fd65e74151857f0ada0f3424684fd12ee14cc55184a90d16271c26582a5039a0d2c4fe44a983ce07bca4a8141070e4d2447786630be64a42246c3cf2c221cdc1e883d309ca07dc23d81ef0e5e147cbce8a9f12fe2a4c53b887b086621ac41d8463a82e262221fd7a12f3a12240d3830b09fe0d66297891a861714bc4bf41a78a5e25920d2c57f0ada15ec2ba81a706a20c2c0d28a8706b22a0452484fd127210fc4b781cd26920c64345443f95022a243a283d107a6081c23193c913ee295c0c086c3270a23f424693510bd62a0a1acca890e8a0d441e683d30a5e14844b78a5714fa1b040c1835911fa080c04e94390cc619a426582e9137d0d6652b8a89091e2a0c9d1848514d506960d3830b15120d440d28a810a5e14844b78a5714fa13440c18a6b08664e8c9668a8310ce123c3d694c711f9069608081a706160f341e981a506b21a0c17484ca86b323bc1098a8906a20f341e989bf23ee29f41ac866305a2132ca4781cd101225bc3d58dfa86b329f47e78a88834b0c2c54483510afe15b42bd8575034a24e41068317138626fc9a4866306b225bc2948a5714fa0e7e2f9949c86b308343a483d107a60474afd8a7d27920e7c4fb41a586160f341e98359034a26fa1acc31113ba2a243a4835107a20f4c15289f727920df453e896f03064d1c168971886170d441e683d30e1a14cc2968527099625bc5408a7d0232081c0c1934f0eae1d3c4778a8707120c8c4e141a7834e0d6454441a7887e5e8c4cd88ef06162a1c0d3896f02020a8c2bf856d0af615d452b8509062a24e427f84fd147a2a04244848b095114263718a870afe15b41e683d1137e1a2c1bb866924c6488c269c453246510fe21f8a5688c72a042848a7c887f069c4b7830b150e0d645448371087e29f42909393150110fe3a8930903060dc410283cd07a2202440187ab113a06bca2c843b84de5aaa1acc30b0a5a59c4524430b834e25bc08083cf07a21ab419088ef06162a242968527150229f452b883d0eae29ac231939311fa0da406589bf18de11ea185c57f0ada15ec2ba8371061626fc1ac89dd062224e408e949119da27521acc74b06e20f441e982a513ee4c249e48809100629f43d5889d0d8247ec16886ea86170dc41e683d30d06132c08c89d519da4c220d3c101054600942bd85330a5e2a2454081a70b9226fc18e97a311de0c2c4ee82a513ee064412c8346863b0dac9c941a7950215fc2b6857b0aea0d62080c57f0ada15ec2ba87a70fe204040d3896f0a5e2a0418e8359950e13f4a168938863b14bc5408533151215fc2b6857b079a15d41e985c9137e0c74265813912724c14902431d8b9226fc2948a890cc60c748b79204863b198c2e489bf0a5229f4191831111de27741b588c4834f040418e81a712d214cc53441a782021e9c0d6831d08760d6421f8977034e13bc4bf443f8f4e04040d6831d08760d6437181690272154c9a48a650d0610fc4de443b8052007c012801714ba13c4499435986b225dc277897f06464e4c4774359842a14a409c8a5d14b24d240e887490d82198c0c886eb13ea513c45c431d8f4e04040d68561063a10ec2a985cb09e215fc2b68359129a2ab409c821526920744345819109a6280a1acc43b0f4e04040d68561063a172421f892713a204e410a832303a223bc0c88359136110fe2e4857f005210fc15f830b11de0dac1888950887f42cc21f82d5098e44822e5ca9f154617241ba89c68b93050434193488aa715fc2b686ad09ee13bc4a28aa3027208540e8934903221a2c4fe84d3862a0d64477443b8f4e04040d685610a660c761e683d312ee13bc278897f12360c8c0d388ef130619f4265813d06ce2562184c3cf07a20f4c18441ad879e0f441e9852f0a5a14844b48973130606b448d84f512ca122423e897b2ada25b42f58433061349542679250835b260c36089690ac214f41e881a712fe13cc348874512ca12244bd956d0bd6122c23e88df12da02f43068433274e3ec49ef41a7879a0f4c19188ef06d625640d2c68327510406080831d09ee13cc2a981a5126214b40d38a4d06ee0dc44dc831511dd06960d281a782020c743d389b710c200ec2b084f307b220643cf855309ee1ab42bf8029003e009400b852d0a4224cc5348a590e8a060c0d684c7027a10ec4de88ef0cd24484184926a834b154c080831d09ee134c0d281a7014200a400f8025002e26f4499813d26920b8485844d386ee5e8c245847d0a5a29a42968521135a245453d8a970406060c269455382020c743d385530ac202840d2456193b226dc22988608aa713bc52e41ad8d8215fc2b69349035a198c34586eb058a230c09387ff01f2143a18ec1010fe21e9c18e96712c8d142654482070e9e06841e683d30a12132c08c813d265e4072284ca890d82198c37588c309ab21cc9d044638a4e29f40c183cd07a24e1404e88d302324d243438709137e0b4c8d0431d863a14b4544431d879a0f3c1e886e314ae0c7447e848f150655b42f5848b147a16d492494e12b9d0c7618e8a8328e25e8c4cd431d86f2295c04e83cd079e42f485d8489083228f2080c7f10f4e0f44080831d150e14b42908a57151229f423184d114d610cc9d190bf1506027424788fc89a35e4c2428483133612a647e94711505118e1bb837113be26fa21fd0b105a6) (ReplayFast.packedGroup 6 0x1db403643cf84165a2a1e6d6ad2d810f0e9498f5a86b31e3c4324311908a5372185c1f708f50c2687a9111059e446214bc37d254906b61dc9134834f0ee4b3e41a5860e0afa0bfc8410ffe10ccb6793a4828f0a4c12c40cb86e25dda00bc963002d0306065847a8053141c52a83d8803f1d2c0bf4017802e030400f856d0af617fc06080170c7a007a012d2eb2e05005e00b80c114ba13b4b388a34802f030400b84890a5a55b400f83590a5a030400b84892ada007c534848b11ee29844e687470a42296436080250a7a14bc4b4820303064fac26b4025817a02ec4c7401f879a0f3c1e9801f034a0f0c22a83d12199007e1e783d3034e0c2422990e9099e436a00bc0c1002e007c2968a3509e614f4297852112d2299452c8a6906221b044ed83a10d2e00a447b848f090a298452889cd0e8e0fac391883f004900a60a983a10d82060c101802914a25e4c241899714c2183c05d87470f6100a610181530742060c29e80bd07d61e544218025a7a60c2a00fc0c1003e009400b852d0a4255b40148485028e28fc5268a45052e28da0a3c3cd079e06b40d283c308aa051c1e8c4cf21910f0e1e683cf07a20f4c1f641a588ae11440d241ad879e0c240d384530832436a0d3c3cd079e0f4c92384cf248100a629e88f31212125448a890109e65e4c3a386c1121a238c18883a30c1e23a434b88791122232a012c3cd079e0f44241848f11e623ec1f58521120210cc014401f81820094290801f035a120c29681a6835b14bc4b641a7835a0d4490380d9092a5e4c297898312f62554080c60f2621007e01280c1079a0f3c04e852d0202051c267801e828f0f341e783d321ae10648664101946e2934bc98483132651c452240258a420304012920708660f341e783d1034e0fac014d23d084a493a012c3cd079e02740d28433147e0fac00fd0c9084a436200bc3cf07a2007c241848f091214bc2908017004a13d448d893d126e236c1f58433013a4352012c01f0912005c290848f090628fc0d38a3711e610cc04e81a4803f0404297852d0a4255b400b801f09ea28fc5268a45034e17ac1848433146e5e4c242899328e223ca00fc9491236254449e85eb061210cc49b9793090a248ca3888da802f00a400f8025002e28d427a89328203122c23e8101029a14bc29685212ada051c534896914c223dc3288a5914a21d1c3608183139a02f43d8835987460c2ebd18996828f051c4b68a750aa629ea0a3c1471202242448a8297886617ac1844147828e10cc18481a5013a25ec2f58982834b0f3c1e883d321aa133c86f414792e62a5c2b08a908203122c23e88db126e007c00b8029004a24cc4a483d10a5e14b4290891b12a255b449e809d0bd6565a060c1a52f3a5e840608147125200a400f8025002e04044994147879e58441e883d309ca07bc397851f0342051c29a97a10052007c012801712661fac10083cf2c221cdc1e883d309ca07dc23d81ef0e5e147c1d0979d14ca29645288a6909fe14ec0c187450d8228d4244848b14c223dc4e680bd25f1051e29697a10052007c012801712665e74080ca5d09fa2992060c3cf034a584439b83d107a613940fb847b03de1cbc28f87eb0742051cbd0979d1d5604041e183cd052e0c2c553848d09520684100853506b22a7c5498a77274210cc435908110be03021acc20107a20f4c28f82a307860f3427e8a8d14e22a6c0c184330c1a4204060968d10ce0d2c2b287ad06a251744e3430b852e0694bd0843f0a5a0d64b0883cf07a6139439b83d103ee11ec0f7872f0a3e1fac1d0868d2f3a0c2c27f81a7091614bc4b9896d12f6260c46f853b08661d1c30686c1017a21f442093a6887f14b40d2810105460a5c21f9611079e0f4c27281ef07a21cbc28f81470fd65e742688463152e1424548848b12021586a3897a3133d13461e796110e6e0f441e984e503ee11ec53a8a7b09a2122c2a9c8fb28e25e8c4cc446384020e841e183cd07a210cc231908109160304431883f282e262427f97a3132510fe1e796110e6e0f441e984e503ee11ec0f7872f0a3e1fac1d0868d2f425e744a6893d126e25243a6860d10fe24b41a58351274614b44a84297879e0694b08873707a20f4c27281f708f607bc397851f0fd60e840a397a1020210fc14b848f0aa624f449b88db0406118a2a9c1a5079e0f4c27282970912123c080843f0fd60e840a3820109a2118c284c3cf07a613940f783d12c221cbc28f979d152613fc51f4463879a0f44219908108c513461e796110e6e0f441e984e503ee11ecbce8a3709fe29da231c1830a760f0c060886310ce20fc3ca9417017a5e8c47142978202069421f83cf2c221cdc1e883d309ca07dc23d81ef0e5e147c3f583a1028e5e84bce83c3079a12a41008297152629dc21990810182218c41f8462852f051c1e683d109fa2a3453884332102060c29d820107420f0c060886310ce20fc3ca9417017a268c14b89048183060c11788a90a1a1c6c08194dd195e213c06080c3001912a611783c3079a0f444a2894d127a24dcbd3874f040e060c21993a1210221ac42f87930a1a030406181030ee2537221fc43f091b0f3cb08873707a20f4c27281f708f607bc397851f0fd60e8434697a12f3a12344a2891b129a24f449b97a70e9e14cc21989510d8252e443e861112b912361e783d309ca))) (q (ReplayFast.packedGroup 6 0x273c11d8a05048e47448ae82a5059e27ac8ef830f0d1508ee4e781891222077451582330ade15f41188347032205ec4c08205075e20243d5823b23a2457414e82cd0bfa06a4048967c8477077451580b1046608c41a38191130208141d78801101215fc54a853b052e27ac0bd83490d7a062448883a304760c9455587510d2621e4307829d155108ee0ee8a2b130208144e780b10746009c00a894f028a052c08e81e304fa44220c4c18913d60c1405881dd046228ac3fa8a0506aa091c0c489eb061e457411991d10b0215bc34589cf059e477a0c4c0b103ba08c451587f5140a0d541238f3122ba08cc8e891b1041e02ec46c83a3044e08ec17a82a5055a0ebc4e788090632078c80c91db129e0624031951d2a611fd60ee8a2b041e02c405d80d9074608cc0118231002a15fc1a3829703222a540bd89eb0152260429d836d0136423c85682f51ea60eba3ecc6bd0d821b0cb194297846608c41a483470e5e57b20eec299016208cc2b7857d04620c1c3ec81dd053627943fa829713a617f42f68363048e47723fac7d903ba0c1c14d895b0ade008c2be8231002a17f405483792cf90cb69bc89ae83bb1f6405883a3063e0c4c19089090c1e1d1c45788e5026a249405d8693041223cc48289af0d8624340ee872311021f6c3fa9313065a57aa486c0b10c1e02ec1048905286a26ba482c0b1074608cc118857f06920d1c48289c091e71f64479837912ad23ce119823111e522be18f8313064215bc2c0868b0466009c1188015115e5d840a288f3852e23ca457c7d9063e0c4c190856f0b021a2c4848627046615f411888af052e243433485fd0bda48ea486c0b1046608c450082a5048e4742457c233004e00540a288af0cd2446c4be894b023a43e2484c90d05362424483490d85362722484c0b1017608cc118829b128e2a9410481d913fe15fc14b8347151e25e40bd853b06ee4ee23ecc307122227ac18f87d905362aa23ecc94f04120c8455580b1017624243ec8a0492131d34058860f074608cc118857f06920d1c54a89058d7a05ec29d92f88fb3253c1908aab0162091c98987d90fde57ac1528313139d236eb86976511b502d642093d2816302c414980b49203027c50648fd923213f44be48fb929e13f455548f791ee0d6c1b9895e91ef26bc1b0895691e723cc4d78363139d23ce1ba835b1409123e2f696b2816b02c424780b5052a125a477c351272523a6970838e91c71d2cb8048e18c1a5aba2b0c20f0eaa158246fc35506da257a46dc23109a12316107968a8de328ac1b189ee816b02c43788295016921f630696bc8c0f083cb7140b5852615f42478023089615bcb8685ff0a5a123c05a829110f902d624782310bde0a44462809f21c642a4843825f016a29e4a668a2a816b027c24780b51426183405e88db287e258205ad423041e02d4b598607213d236e21994cd0a4a286a462c8f911da2444306836f27764c4446e887f8a4a23fa43ec90714e6288c55480bd28451bc6058829301621bc414a848f09291bc647a852f0de2259c43e852d14cd21f6058848f149e1fee30680bd287d1bc62448a5e891f0354311909e81631bc4058848f2a291bc6058848f054221fc4d08995134a17bc2be856f0bfe08c400a8485091658944c883e72b7e566a247c7fb01622634378863d132a123c470809f10fa15bc011857d04620054244848313220f9cb12844b1dce4684ae7845104c6428a247c87f091e268243fc7fb01624e4c4c6487d8ff602c44c6970d091e1bc243dc63d05411fee058898d06aa0dbc1b3898b135621844c240b190f61fec1838987063e247c19089a710fe21f4058898b054a0764af589ab0fda0e2c3f38953023a3c723fdc307130e0c844d3887f0162262c11982310626261415281d922d647444d587fb04c2267485682990046005429580a890ff02c44c5831306b6261243ec87d06a2198c058898b046621fc4c282f106c205044a9487f90fa02c41ad898a90fb21fc4c2887d135619a419089a690fb21fc4c2887d12a614ac4ce87fb8162262c190831f060e269c48f8987054a4b6c3fd95ea90ff21f44a9866304660e1c0a082f090fb21ec18f891f0342009c00a82c5023a051443e83b921f121f611983b9223521ee189898481630c4c1198231052e254c2c0856f130a02c49a68347135607940f881f506ee21ec43f88af0d1621f4191811d123d22be1199127230921f61198231052e02c49a6834703ca07c40fa887f135621ec4a9898506ee21f243fc3a5002a0c7ca71487d8b0215bc89a83210d1521ee4a9898506ee08cc01380150cd2269c191891f028a047488d90f8816308cc118829706a20dfc11880b12eca069a2bfc19d0afd2186119823107064d32378d39313411bbe37887130ddd20f61be884c8fe30d2c1a387eb8bba49920d2c191052e0d3432e81a48f63169c2c685bc8f2700fc3c947a7807e03e43c9cc5f07b91dc63a58e75076117961b58c5c8b975a64818864b20ad1726103820504062c722bfc23304621b7c1a7457b840a080c47645759e520eba2b6c7552a2115962b290330846487a2b2c41d083640ea2b0cf152d15154e2ca83dc8a130844a0444d78ec21aea268cd352b3512a61ce81831f09123601a88ae88c70dfc150443f813e52aa1f6c18306da5df21e9d25921ca491422a90d287a3) (q (ReplayFast.packedGroup 6 0x5e3c6e6809b25e24e3c4b043eb87d6262614d897887d725dc05f835107d6261e481897fa72623b21f5c0bf01620fac4bd88ef154229bc1c289fb048e37343eb852b0ff2521c545497b817e0d440588a1314560e144f782471b9a1f5c29587f92766286a1f5c97f07d623bc4bd89d687d702fc1a880b1143e29bc3a593c32dd22024400878f10824bc443293d3050a00bc11989e12cf629fc1f58243061e1f1c54e878109ee55324bfc0bf06a202c44bf8a1f14de1d2c9e196e91002200c978889d1b9a261c4fd857f151609a4a2c4987848e02c24bfc0bf06a24e4c4bf4829a82e4f4c6e6828508423b4c41888290f062074aa6898589e24b2a4bfc211017e0d440588a1312fe27bc2bf8a1b27f65274435887125e21e346e68269295525fe4c2897f144d261605886110fb21d2429c83a30d2622043ef969292ff0ca437180bf06360e424bdc2332cf60c3c50b84ef144d25e64bb890712f625e40588a73153202fc4bf8aa9130a288c1be89ff048e37343ee88731bd1261654c88ef91de02fa4bfc0bf06a202c41c58385144627fca3e824714a525ee0588907017625dc54c8a73017e0d444bd8aa912fe288c4c1c75712b525fe05f80b106fe27fc04d979092f7026ca3749778a5e25dc4bd8aa9120e25e44bf89ff1306027452f4983840602c405d80e30f124bac691497f840602c42bf8a8f0306026cb81936f27f925ee4bb89070a5e25e41018a73017e02c413d809b27fa1e1c9788dcd048e118c4ff49778a5a14bc14d8977017e0e542bf897a92ef14bc05f835105360e542bf898312fe261c4ac8a6712ce25dc4c24987816202ec53c9423149d26163a596da930702c405d89611456286c101809b0306038c9b7970292ff02c405d80bf06a22a544b8874b12b525ee05888f511ba23e44888d1511fd25de05f83510162009c00e8023002a24d452788f514ce238c3a5880127864bc41348dcc92e702c41188a5f13fe2aa42f9809f048e42a24b7d37911d525b69bc89fa92d302c49fe93d90f1e281444c88ca92cb248c0bc496380ba3e7a4aec09d25c9256e04d93be92b302f4107809f27c210cc0718715283e1e1a4aac60d0bde5aca4a9d1d122d6098c8f94951a30a0b448b5494d887a55724a5c0d3005525263a585f306de4fc24a3c18326d6571498449458306081cbba46a189c64a0c35082be890f020c02280ad0b3a174c24385fe80030004003812692830c1418694e282ff18340bf493d8e8e17aca2c4939840e46e22e0c20900ca4b8c31a45bf8b8215442df46778062548a2d6c5ad2dd9005e00b86768db7005c36d4937802e5d0a0cbc017032d24c600b8f32925b005cb7f492b802e50a2494c0172df1249e00b92168c37005c30d40c7802e031a096c0170259249600b94648c3b005c30e45f7802e17da309c0170c2502ce00b80b282c3005c0b04923802e49c2302c0170c0900ae00b802a8b07005c2c1491f8c1a17ac3a386c102fe230c373491b9d7604d248cd5b52111196e32d8515096915de2c0856f0afa15dc4a0491584660b64ac5490d88aa115c8e149099212291c52084ef1475242648484f909da2a12484ca9d09e629fa482c26922ad23ce11888f311fb098c137908a91ef41d447b915691f741d447bc26922991f9607b86450fc923ce11888e7a36a098484b48df80760f6246cc1f32d75197e2b5865e893b1d1c24e48d7841e0eda457c3512ec1173622985cc90f7053cb7941d58b5e07523fac5992d451f56109975680e31a64038476f8eae5b322e1c42d0b85033600b827b0162033232fc5730cbd1b2e1ba95f48a1301043b7439788460e5a18ac0d32cc1062e0c5947483131d5c9e140bf817e14cc0c442ad813e17bc977429f8ea6142205fc0bf0a5a062214bc2c7220d09fe4f7818112c109f64359366817f02fc119823103124d340588023002a091c4af89fb04fa0a5c1308263053e02a4475967d211e02ec13f863d13fe1d4ca1e429f853a08cc1188189269a257c119823103124d3414f829913dd0a7e0588233046206249a693e513fd0a5e13e80b1048e008c00a8f7f046608c40c4934d12be41ec05089f284fb08cc1188189269a02c4123895f06da23dc4f78315062e24ac27e8a00847702c40eec27b054102fe119823103124d3405f89fb03ba27bc46f939283bb08cc1188189269a02c40118015053202a4475966f052e0a6c4ff40bf817e08ec078823106c20a742b7857d0bfe59f205fc23b046608c40c4934d12ea02fc1aa88f70626258205fc231016207744bc91b10c1e235c14c8961203251f4a42805110021b2c363827d25e202fc141427d8462457411991d12362089c8ed90190b4e163401987af0f6e1dd43e282ad28c10776119823103124d34058829f12c2237ca3e880125e237340ee423b846608c40c4934d00460054054823b04fa25844ba88dd0faa23dc18a831711f91f56118909d0de3027c4b342978c1e1d4c3ea931284fb08cc118836123a2427404d88ed060e239c152831311c908ee00a8023015208cc1188189269a02c413d83ad11be21ecb3e4189831208c4bb2967d01e25c320eec48712d506260c481dd046608c41b783790de24a944b0418983ba08cc1188a2b03120d541b68a05254a26020c4c189122208ec18c831b129e2aac47d84ff1542122c525423b81621604119856f0462) (ReplayFast.packedGroup 6 0xd44a3e939913f6120c4ff416b8136288405840fb8136062405f8027071221841c68023002a02a413f823b016202ec1a883a3046608c412381810f9e41dc84d8e6b034e164c3d5878f03c606a445e80fb02d6539213fc23b016202ec1d18233046209fc4b089ef0136091c0d38e6b2136422c0f182f5060a275a11dc20f04062582013c01d017e009c107820314560e1c4c04027803a02fc0138a050afe0e041bd8a951302060c04d8a2b017e0d4468380bf06a20eba013c01d016202ec08f80bf048e009c0c08981070e28ac11d87870f1a4bc4403824b85061c54b7e423b81624ff404f8a66804f02c405d80bf06a2069c01385390e3a2a84a1a84831551009e05883a303c6009c18289ea834f02c412380bf06a21f743fe82830e364f9a013c14b0632253a00ec11f003a11fc23e824b0dc6062405f80b1065a183c3ba87f904760844a5b8967070e26ea00ec11f004e0074011801504960a9c241829b066224d45188a5b034e13e45314331817e0d441988a1f0fb217cc7464331817e0d44058874b27864e4c3db42a78dc60a9c196c189139215bc2be85fb016209ec05f970d05420dec4b942a78dc6062405f80b10ff20a9c198823b070e0cb2198c0bf07020df419842a7831202fc11d895706f602c49bc895e849702fc1a880b111ea092c483860f262223fc2bf896e8497047c05f83510906240c9c9829b11d90926109848e844f026ca35418987d60a6c1f586f10af6047c41480bf0ade15f4118801503120e14b86860311b611fc1f3969b1dce0f1401a87c5016208cc124824b0fae089c13195bc844f08cc113907520f2421402885a7054d1f5e844826321e1062605883eb0de2047c05f835109061f5c12388eb13de06244fd47d78de220a4b8687c5846608c484d90ab059e41da378c3eb05361bc41f5811f09061edc05f8351272624023dbc09f14b51bc62bd83eb053623b41f5811f0de2084c3db46f191da047c1f580bf06a20ebc404880110e61fdc378891127f61ede24189028de302c405f838511d6521c29588fe8af70fac16280bf06a208cc118829b071e0e64970817b0de22374476857b075e20243d581af0e27028447a46f187d602fc14d835101621c4c4b0820f075e20243c786f127891c4e04d8203016202ec16280bf07d60a6c1cc838f046208cc970817b0e251dd63eb8a5a855709a48d742a785563d7c15382a925f90aae3e387c50eea0aac3db4463a50e3d7c179846290530fac08f8829090621fc481890b09f211fc478487f817e047c1f5882905360d4443f93930536047c513847f09f2281a43fc483143e02c405d80bf06a2120c54e8a5b0ea24f82414c3eb0536047c05f83510162120c23f882910fe287c52d820f013e0ebc9ca93fc90ff00540588027003a008c10881a7126a027c9fe878d0cfa21c49fd8a2a834f02c405f83510eae51f49e188090f1e0c9404f81a6905302fc1a889868ff34f3405847d78162183c05f8351154217aca3896eb0fae287a1f5c0bf016209ec0eec3b90541069e0588027003a008c00a88f514620774499418b8f5647ea08fc1a7023e062c10880b10ea650920d3c1a7023e062c3a980bf016223e448883eb11da0e2c1bf88dd11d6091c6e684d50fb9179e25584e4834f047c0c580bf06a2069c9c980b111da179c46e945b10e2225446541a7823e062c3a980b10c1e02fc1a880bb042252dc1f585ed0c665024a4e889911221e3c42092f101ca00bc0d380b11052284a0d3c18b0422047c3a980b10bda502404880bf06a21b8c313856f0afa08c42fe81a687d723bc0c543318162183c05f8351139e26d44dd85eb2dd507760328864831707740c58331023e0fac3ebc0bf01622a844ba837d12d90fae0c5811f066214bc4c08747017e0d4405893790bda232c4af88930afe2274a2c8970831702c41f5811f066202fc1a881dd07160dfc4ba895f0316148c4b841dd8162077408f43eb8662047c05f80b111ba240c1f5891107160e144bd88eb290a1b3443f43eb87d6179e05f80b106fa25ba1f5c0b103bb189c0ee4331823e0fac2f388f9120623ac0c080b1017e0d449bc8247122237343eb87f906621b3429188fe8bcf0fac08f82030bce026c4b445e7823e0fac2f3471386a24ec22f3c0b127c614b44fd44638b7a502c03643eb823e0fac2f38203016215fc313809b27fa1e1c41d846314f22a54a028a6688c702fc058827b08c5179e31380bf016209ec231891087d7047c2bf80b10c1e40ac3a380bf06a202c447f86c10bda349a08fc0b1023e02ec38983eb12ee02fc1a8898911aa179c4b08757122b4f844b345e7842202fc1a880b10bce026c9fe878d10e2201ca2d947d145627bc36a963291ab02c405f835113f625d404d857f04064ff4545878903064ef22f3c211017e0d44058809b2f4a4ff208fc71307d625dc05f835101620e8c46e88f911aa240c47582070a7e0314308857f11fe060c4b5837f06f62444472945b0e9252743609663268e21ac4a297190be2179c43c8667122a10dc08f811b0b525a924b5c0bf06a225fa389c96b07d625dc05f83510162237447c8903040e06041238dcd0fba1f5c43987f927ce1c4c2a5496b87d625dc058896b14de25d41238203013637349eb93fc92d702c405d83eb12f202fc1a8829b131625ac4c18a12931702fc1a880b1048e)))) (q (q (ReplayFast.packedGroup 6 0xdec21586b1267508be0c48437025208bc16dc189086e0b6c3ec81290e5615042a287390d7637b45dd82d9099610b47d3422f8a8a151c7858eef1d364c1c20785a3000a105c1bd86b1205a0f0a0c4c2db0d8a08bc1628119086a3b7c0c4876c886b13141e58129086a396471f88dd0b2e01046e54435886e1b1416d82c5098a0f2c08c812903f61cac39c80050d7610d431483b9064e0bcc1808f5f031249e473d85090c5510de16d87d902521b1411782c5086e3d443eb8511031210d474344378a0610dc2d48129000a5d4c72c8e3f05b2131471245a988320104a54880f108a1fe426785a90c86129c00383f90ab600122d4c1291e5510de28182db0ed6203c21b8f270b5110de4108859109620943cf84cf0a0608a41e382db025215042a285470f8a3b4472c80f902de00c409180530842003425384a517c22f4c99684370c8e1d3c4a247c585b237b22d4c6c5045e0b1408c84c51e9e062421a8e7a8a071f640948f0b0f6e3bec26785a91dd6140c410884b094e03e447245039c5610843ec85031df516a671584210fb23bec09485a91e150b6e3ec812903f607b40bc84c50f8a203416d8f0b1df63bac71585a98b2a00d41ee880f0ed6140e3fc8ed485b707ec0f68179098a20340b482db1c7e3e0c0198503265a235442e4503825223c47ca42db83f607b40bc84c5101a04640b481290d8a0d4411780410b320f7440788150ed621643fe8fc705b639642679753265a1f9c02985030e9e22ac1fc85a90d691ff62cc804103f607b40bc84c5101a0f7440a885902d21ff4724932d11e31ac400247fd8b3201041ee88190f0628223e2c1fb03da05e4262816902521f141e587fd11d73e5472c84a11e551ff60fd81ed02f213140b488eb1c7e3c6c476878311161ff2475c59700820f74408928711ba1284314800491bb38b43fec0050d621ec23e2c1fb03da05e4262816902523c2c7758e2b1daa00d495484271de11db621a8e648c5710d474a44a180661f14a5441298e1604a425084c3000a3bac01f858b07ba20643c183c39c560f0c33b44a189860f2e1e58004825300142618129079710943fe412980ae001446e870b007a08a425c822f0a86151c2509021025218ac71f8f831efa05bc1e183cb01f201dc3b688ec8c57237411786c50e16001402b84a10b1a156c01e870d058a0f7440892870f6216ec35686272a9618aa250c58d11d6128470f816f29f21f1697d88ec8943163413787c51caa12840b7976d0f4e0274a5848eb91d639ea477d2c711d923ae1378f8e91bb1b140e7870d1c251b1636288dd1c7238ac16984c71c492376002842b0d8a0f0c26384c31bda19dc3c18819116e3bac1698f628d8b23747858f7505a608bc7ae8ed1098a3e5472c84270d8a09b47ec48dd91ba23aa476c0331ef123ae77282d91d5a00142ad84c51ec638e435892a928422d1246ec8dd0c8608bc16a82d71dbe23ac7758595000a10943588e2b0d8a4aa478288150dca2fba475c2d505ae23962628e9a91bb1f6477d8fc705aa3d9a3ecc49b097212ec3eb47cb8f960f7222cc02104b508be11782cb05920b1c3858f0a845f08bc16681190546001422c80571c56014421586770f06206445b84c31dd51f3e20f88288bf72b1456084ef159108be15187d9045e37b22e3c00f288108be21a84c7054608bc2fd8043039a0b1439981f507720e3c7c4834e845f131c002837b0ab612ec1178efb1e160f2c32586b10f9e1b8c387866b1e0a227c2e387b48fb323743ec8ee491bb131c75648db85a24d5246ac7832a9921fe2148c7e90c3218401f80351c49218675980311c7d20ce77d95691d3520a626787f92a6653723ecc7d91eea0b1c7ae480d8842106471f47fd885638fa3e7cded086a1f3a310c58b0c411fe626792ca8fb30b3c16a8f488faf150c2a2845927ba144476047cf9f9a39923dbc6430c8a1edc77d45c78b8a171c77a880d1db51f162a285431eb24f747e147b7a6c63b7a3bac0f71eb91c4e63a859927b64ae2378c03d281d1a861ce80bd11c6083c7a945fb9d2a0b3c737457d852a300a2bdc0f12b2514467e382d91df5116622c8ed11d360b3c75444599b4a3d741668f0a87d715e42b585fe879b1e0433b43c380a2014c3144389801e56420d3c053034d0dee2c4858d1e150cc63218645065b3e0c9b18f4e85eb060c2198459106620ec42f84690e361442153c0bd282509fe1e691b1211e09848a8424b8e8e0de42f686ec848f45dc16c9654847741c416c9086835343c413091ea834f133c0b780f90a0621543b588452a69062608594fc82bf0f0ca74411f85860afc16e884c81f71a840af84e481531ac421283d7004f2054408888f250e4a12011c19d0dbe21341a5902725a24f2200ec189017e0d44058801d00462444472838910c20e3447688eb11ba08140c080270ffa20249c093e6804f1eac0c4802311ca02fc00e891107120e3446e886111d60604476820506a206bc011818911ca007448880bf071a1c4c46e40238312047c05f8023004e0ee44da4027804e1d543ab89c909062712013c0b1017602fc1a893e11375008e05880bb017e0d440118015004e0e24430838d015209fc07d8915017e0e343a8831b12f905ae12380bb0fba202412540fb817e009c1c48861071a008c00a80a904fe08ec08f80fb034e05ac40441a7817e) (q (ReplayFast.packedGroup 6 0x1b642c1499ba83a1a942c14999a3fe0b3489d4997976a13c46c14995880616c24c9d47f00d926460d98f3f2bc23d124c7c20d157126361d585ad25ed25fe2b8897e93171c1c1964989acbe45124c3d06920e2114483549838be65262208c5ad08211c161c783990e0a218497046a38d4e1a8c2c1492384f602c41d5824f0672248c0ff45fba55e17ea4c0c0450159096e12d85790585176e2ed832c92ff15e4355497d8d6e1ae4196497ba08e5ad492049798856107c7f349778042059a4b9c70f073125c62a0926a92df0ce41c7496d867207fa21ac4351abd1be637c8705065925ae6b08d2f1b7e0be45df496986f22ed23fec05d0ff9259e10a81d092c7572ca9f90470836413a4b0c0350b1657824afd059083e413a4abc0a1013e2b4a485c09b186515962b2890b243525460ea842e929f1aac323467f8daa19fa0fac6450d6207d2499c09b18691e4e3c98932890f121caa9467f8cfe25163ac871091ff250447f8c3292830dbc1b68c4e926b07140dd81fe8f270dbcb6b418982de53e43c98819000e0622499cad106f22c8248ac4232bc1244602294ae9217489c2149034920f0854946480da5521ac44068810920711ec24b49018b3a17fa013c6b1004e4aa247fc3791ac90eee2c583ba91f34604214900691eb0b6486348f180a2169cab748ef8ab602b2475c92b03fd239607780e903fd237646e90870b0e421246ec58d0b2643b246dd7390269235600d84b4916b04340b3455d8b2e1572455c60509c92296b8d850090eb21642804127824e04d211dc23b21e121862a082be906720cc43090db04c24792430c26304de428242ec5db089d09761a2825c824f049c27c84f31a2520ce83f919904d24582406d2870b7d1ff62709400889b022c22647e7875205640ff4349a5860d223f0c217086d1f66bd6895121f11f5e19992948f8b0cb40028fbc819b033414747b78b120b3c96447b58b1249da0aed4ad02ba12d23cdc59526c11e6643a93170aa51dd67b882cf1e8d1db604481fe8e8308640c8837d03a11ce6ad78d9f0be63702399c1ff12561b12002c00512c51cae00289408b5b00142d6470b800a5c2a362c00529c5193e00296068b9f00142e74647800a5d42320c0052bbd18ae00296368c530014bc045a3800a3cf22adc0052c7d151e00297068a8b00143274543800a5bba23cc00508f115060029414886f0014a45410f800a043a1e5c00511690f0e00292d886f7001494f4331800a4a72083c005020d0cb6002874083ff00140ff4311840a0d5cb9f9352856b0014b83951a83f700144b1841083eb16245ed866e83db162c1ee412987aa4ffa005c41f0d621624267800b1ba5049e67b84ef19e9015e2d587b4800b0014715812900ae198c09381ed18fe38fa0f6ce2b02521314712803d0ab5049e0fd872b0a8215140f68739082e049c71f84c502f21aec5dd412787aa0f2a02bce59098638fc1e5837b1c5500161e18437056a0cc40948311000a0bb42628f0b18fe3e52002c3c3086e0cc42d187330a8a07d40028be502de3b4434382eb05c23804756834b06c63532002c3c3086e0cc4094812700ae3c2c74d8eeb09720b840b7800480af1ccc2a081f500ae05bc2788ed10d0e0bac1708e0f1d5a0d2c1b18d50824f04a425b84c31f8e3c2c76880f9006605bc0934311878610dc15a833102520c4427b832d0a8612dc2618fc71e163b4407c8033024f049c79587990efe23b22a1c3c3056a10dc198831109ee0cb409480571e163a6c77584b905c200163cd934b0b160012196c2ed06590c461e184370662168c39985410a8a07d41888be102de150c17482df05da05047ba834b2a56318a2a1c7330a8215140fa8ed10d0e0bac1708dfd1d5a0d2c1b18d4a86230f0c21b83310b4604a42a085450a86151c27e8bdf17a60c4426284b709863f1c0898f0b1da203e42198033024e3edc3cb85c30ed65d547d34311878610dc19885a3025218a4430862b1e1612e41708efb10663b7c18887968c571ccc2a281f50c5612e434382eb05c22f9c1a58b9b06c604a47b18f671d5a16649af462b82523e5476884cb0b324d2c9b187748c531ccc2a281f505d20b7c17681411eea0d2c5b383611735168e0fd81ed2cfd0cc609481fb0a8215140f681351d7605a40bc84c7065b13144758f0a856b10dc09482b511e204d215ac32d027a0cb416f82e902320cc41e181290a8213140a086290b463b7c7758ee5020600d495492df0b2a203c40a87e1108a223c15a94dd1bee13dc2778b688c530f0c09480330ab700142ad96b6865b0cb419881290c5200cc2cb82390f7a223c478866e8c5304a474d803102de20cc3ce88a51fe60012196c4bb096e0f0c19686291d363bac0b7822e8c530cb425d862902de37b2314cded0b2e04a42d4c0f729c90cb625b936309360f0c0948edf18fe0cb2198c3c3025215142a185550c821edc32286430b5218a40b782db1e4612d425b80f526960cc2314c5450a863eaa2d4c4bb05be3d422d1cefb09763a6a288c16f2a0110de1e1872b0e721aec385816f086d140e019940e886f12e4002812900ae130c7758efb0e16162c9af44359ab613c45d243c3885600121bdc12918fd0b6e0198ecc80af04a4002805711de54c2117c59511b506263c18676825304a40c4822f00960b6c7858e2b1d3600c40b780050ab6) (ReplayFast.packedGroup 6 0x2a644004e1f8b2e497a51bd66f146d384e19d8390980b183c3068c048bcb17946708c1506e2342268bc6e112f9251e60d8d1719d2251c6904e0190be14326fbc2fb1be70cd40ff4deda4be09bc8774de9915e0b541639200915f4644165916c8fb322bc3ec45e58bca35cc1bb8c348bcb0da42f24dcb973246026d6d1d704c242ea6d2d17529ba46926c1cc2f187d35f605082769aeb1d14ae04d5b975613bc5d9450d830614325a2c1ef168935360e381bd03fd352e3aa8db89a931cec39686ba93871cdc4e14d458ace4d72548c2c1276a168a086c10d152130c614e8c310c0102ce35280b293131a7c35d46758cea45a200bccf5002d261e4c3898908aa115c89b4d3796022acc2788afc9a6b175c2234d2facb21954529c111021a294c15e45dba76a15122ebc5d70bb5349e5d484f11ae934564fa8d1386f20db46774a1b94363672683c10b2cd9279e4f384ca99eb17742ec897c99db1c242fe4caf8c021d6437e86ba98bf42342b191ba98831c6c9e749a587522692618cc6f0c8d30a63a694f0981f0cfcab282c29513286c5448bca97df1cbc39286ba97cb124423d8bdfa9ea5d24aa14bdb8af209624bfc97f06591bf62cd86fd0b9e17fa5e9cde71ae20dc462d4bc78af25dfa5cdc4cb0a4212d25cccb9905a60b1c8914b99a3e20b3489842c9a2da43ec164917a812f162c04b83dc968b079c0e84189884e06224b0c41b12c1009e2148026901b10944064aad806654b2350c53f0d41256e1b6895a895308142544aa784162a9a498c0bf126128ee2118a3a94cb0d9c5324799807e1e62555c3792ee1197e2bc865e9473195451c41d580ba0752516c3c9145926a610189a8955308049dc44a98a7612a2553c60f2d5d2a961b796f6834b0df40d24aa386da3b3a550c2111edd1bc62d386f093d30a7400e89e8953f499c6b84a9d899614a425a49b599e2368c6d08c43176e366c10089b495272a4c6ab4a599ada315c6a38a591bbd2a6e7038df3199a57f46a94a999baa51ec6a34a97896e147a54acbad17322dccafe8ba8952713e46b84a5d94ba07fa548c11103fd2a3e0ca88e4862331246dd8d5f1a8a1d4418841d9999a320c6658c7d03b23222546c7450cd21ad2545cbaf09ea35f2544c4f51b9d2a1e6708cef11a2339a4f4c61313d12a161068ba695072a047f484511fd92a0622b845320a529fe3c0806e94fb304c66f837119f529ee3a494489437286c27684fb178d286e50d8bb69337266c1964a7787061b5453b4a7992525b52045c08b08911f861cc87e1072129de34389f88bef01c433e96d50e5e1a6c2fb89f894eb1b544fc4a738ea20ec2538d03b083e40d2474c8e9073129be2b885790d560f0a536c5ad134d237e1309018814700ec05188de94d727d4608836f1841297ea818a5e94d30d846084a6786aa0db46144a6586aa0db46074a63898e0aca530c3a902c200ac0ff81110601297e7708e7104c23cba52ec1970899296e1789493058527165d289c5175d16e62dc88968a2f132c0de85170a6929663a88dac94af366452b8da0932b160c352c6a5132924ae047892b03320e5252bc4ef1b39294e1d381fe94a312fc0bc4a3d947a09b451e826323b528c65189010949f00cca594a4d80ba056c20a4a239446455a525c5a72b463d7a512ca2504c609b48d84a498b1a23c2518ca31203d239e4739156821f041c08784ca948f15c420a4a4580824832521c26304de429a520c36f272128ee2c68a3a947f28fc8018267200d28fe131826d203128f6b6e9164947700ccaf04a37acfa50c4132826b22cd28d6137827122f928c612f903c9457136c36c4a298b32569a513c399072a0b744e04a25a29a099c8a84a23a36a097c8df4a1f93fa59f250dc4f11b3128062ee825693fb27f45008c2506c6310250bc135171a13f4681443b88765302509c59f07cd2836842826922c9282612a89770c55281e87391a504c2479a4dec56907cd004e4bb82590ad20f9c007801302cd08be4de843b215a42ec1178986937b4884899822f23e526ee4dd83a913620ce44de49bb8752095c31585dd1375281612b82550ad227524f6c5790ad627b2501cd9d2726355a4cec9b113f60e9c2d689fb067207ea4b1d5e512c609bc4ce435393fa0d4a32dc65b099528061aa836f186127fe6a48d3706c635ca4fec36d06f20d8469f49fb84ae09542b8963093f31d6c38849f78a8a150417849f586ce0dcc1ba8c4093e738146f88d512bfa332a4f7c4db099527b6b1a83e693d7136c19649e98bc2160a4f3c4b10a6927965bf8cc119952786ad081fe93bf59dc6ce49dd8b2a1664a1b91ae93b7020c23d49d99e8a2f740d994cf1e8a2f7420e81b293af15142a384ca93ab00441f349d385ba0ba408b46d9874e0cb41e186d893a304cc01549c38e5e270a4e7c4e50d552736174832692db25b431549c992521aea4e3c5d3124d27162768baa936317744d849c38bc21a8a4e0c6df2b5517f62cd954b0bf926fe0ca81ff021a0d3a4bbc01912ed26f60ff89bb85fe0cb24dcc00f015926de0028414936b0474b3349b18676095a4d7cce90cd236324d6cc9d176a5c246bd49ab88563cfa4d3c0050825262e37d898a934b1a8c196499d933a5ac421496869347001420749a1aaf658624cfc89d0ddd267686490cf08463f9207dd2d101f5265e4cb8d8e8db3))) (q (ReplayFast.packedGroup 6 0x1c0c14682a12cf6125c31180d5056a132a146c3a9044a0fac30086470baa0bec17e828c8c8f407c150444d87521132146c28d0c8d113636a833f28ee07fa146c3a9051a1cf4735428d851a580a043c44d010e5d9a759d0b3085e407475986aaa2c75e2c407499b8e4e266a8b0c21115ed353e6a782c28bf304942fc866ca2bb0844b02514d821a0aea8a2d5d709c544de8f79233059e45fa897d2f7051d273e0c7808e8b9f1744216890303e207dc0fe834d0b9e542c4e7512b87520bf42e751279a0613bc67f5123acd60e4a481c90309313b360b78ecc9b0f00742168d87092d40ae19392ad1775240e21689028feb40ac3fa91910b12463219bc2fd066e0cb236dc3a70575065e0cb86daa2434c9427c84fb179d447e16a82c7223d446e89c82cd23f9268e3ec8356927724ec4d14a8f874e2a3a1dec3bd0ecd330e894816f206533061049408951706fc5454b7b8fb2246a4f2c9e519822dec5c14cc193ca33046615111826a2c0427e8ab28cbb0aec32e834ca1ab021402d80d69ba337446ee435786ae4352766cecd00d943fe0f786daa1d31c6c9bb4931843224c2872d17523020b2c8d650e38e9a18ca5bdc4ef09fa2dea614c13518fa306c68e8d0318522c02269c4d30d62430cbac921ea1bf0bcc19344d389a6488a86dc6b1202505762b993dd02b9435e01a803f1fe1435666f939319ed03a6b0c80e91ea10d5e66c8cdf06ae304a761cec31ebd07a681f92392ede488a0e8c1f103d20742864c475085d42fe095860f0c1a32b2859d09f085d42c627f84f316cd2b0627f84f3158142a617d82fd068623640ff50a79b860ddc62650a5a302428e3589184a1435afc931905708a6134c16791ee9b0f252c23d4a95918e361c27e8a949297033c4a5509f8b9e1894196509d8f0223b2457c8af213738e41659175004e4012845cd5706d2310a843cd9f1aae310c9f28c9e9cd3249c0bc4e4b9c9639da716ce691c594206307812aa0ff266c27347758eea3b82269c4d3218d41e635896849c7338e484450778d623da2835cb8b18f233e45538cdea0af45ec8f682cf2445414e32e9488a08333a463e8b91154e34721a1c1ff068639aa0b0c161060140ae3fa85970b1a492a059c731016511de15d870b057a043423b93b49f9f3f3cb45501f9dd6125a80ec42f07fe125a80cd26b057e05540bc5003a0260b2c8024fe9813a03827ecc60d29d53f3e9bf86309f9b440416b91ac9c73114c8d14a5d89964b443ec499b8e5e1cdc39d899a889b174c2264a5394a60afa238c5d308e22972477ce391405193e0df88ee8c5307140dd864e88b317741a084590c511b6e36d851e9f8f1f2429394f494cf299cb3c8c349f8b4e4c54f49339f62231c4994f5380a2169c7a94fc384f6569268acd1514d53ede18c83989f632cdc04d8c569dcb3b946c7837918753b961b7836d18d9089e10882269217242c9c98ee49f57377c2798dce9f4f02eca114f9f800a07fc0fd80cf00553e5600281ff010a00aa3b6c0850ed93e3eb01896c8b47042c2d14a319382409c9e4495792ae4ca24b4c96914622d824b4c36d12d138ee206840f0ae238ea7c4cf891fd610947f24f89884e10ac8674f85853a3cf27c1c0bb12b53dfe3a893c29c5b11c40ff493392662c52485c90b162528fe3a5974a94630dbc5b749db947e28c2069c16301a5102e03e89da81a7034c2054a7d9c5a29f246bc8d7272a4f12043c08703fd3df699a884d01153de62d886d8951704c40da8005005527161018ac4886b10d44e284fb15153dd65f38bf509de2fea7b7c09f27893d9e0e58f509ecb2f149e98b769ec7231c5e54f5d9ae235b427e8ba69eb30dd41b38d729ea74ce42dd4f51ab1e58627a7c6790d0a160a6aac4cb09ba35527a4c55b015534f64e08534985f30bc69e4f478956136c69a4f3d8a5e02ba160c2c10fb13cce7a5808b089200643204f318e121802797c0f12aad3cae14e958c9e5314b43004f27821a0afa78dd32b1e353c8e31184969e3b10ac8204f1b9dbe10ba78ac7fd08f53c2e16283989e0b0b8c96e4efba2c6420c13491a69deb53fc30f828e9de352f4a2987c7013e536a777d4bd0f861ed2775c6231dd526e6209801913713bae06a828e93730a744dc84129dcb2ca404d8c489aab132c26d8d549dbf0cb42d686aa9db7006400d96c900093ab6756842e8557422415591689dab03c44884ed381e21262768cbcd0bda2f42767c5ed17f503bead88d6e81d303a4077810690eb205435888749bfb03c4ac646739c1e13dc6fe466d8ce615543364ecda87604924e8d4a525d23a8a0a1c14313a13b0636c92949d770f8c0154eb387fa125a756c48108293aae0b287e09d5302f4a014e9b851258e274ac5ef26ea4c2a746c807112a39ea743d36527de2a9273ac3751cea3c3a73dc5ed0c6139d638d93209cdf04441a64e6b821a0b02732c2bf25a25a7250dca891435396628984ca9b075a2c1db96571c1534f66c18d3d06ca3652716ce2d1aca0ddc6194a89882e2a2233ac2cd23d90c261848675059a0b648ea4d178d72151468b4e5584d643b2724d68f246d38fe867918d04de492271ccda31aae0dc46214dad9b5a45ea716c36b06d2313a715d10d059a46ea329c58d0b4e194a36bd4d527921b5c1614d879af2326c6c395fd1a7938966b48ba709ee35c254cc3af118e) (q (ReplayFast.packedGroup 6 0x14cc24482250c761d6c29384cb08fe071c0ae8d4900e20a543cc415d864e0ea414a89b6821f0a6c23f8489038e00b400e863f0c760b0429a815d2ef2043a0aec15d2e5e135c43486991455057626583270752275c0ae85a10b9e59ec3548ec0858318ec31f848905825de42178325099614a4258830d0a290b0614d81c70a520e6426584b3096212ac31d863f08fe122411282c11312352443492d12e921ccc21742c1864e1b44160891a936f275c3ccc2b52be612d2399cedb08291b4696a82fd2e91043e10a974d275e0a34087857315391a9689381348a2f1f544c78bae895f098c8eb41c78632071a117c0af045e24cc5338fc514b108be4c383d30e6608bca5086a4838f0c140e3415d885e14a42658a9d02ba594a0e3c63f063600b44f387f50da205040e3958d07021224299851705ba14a426581a108fe0b143138417003a18ec21789b7095e2a0473b8c7f1dba3a5c3cc8f069503137493080491e8e3e542688ee7031231fc4c39101241a43ca4dbca810e6a4c544db49e78c7e1b440a08529005a007431d89e6945710bcb298a9c93cf132caed842f05e2542c9ee840314551b46182802d13ce29dc3ad80af19fa0ba438886d1052a33fe12b8a3699fb0c6c244802d13ce29dc265950b0eb60c4c162841705e21bec31d842f1502136c4c58e77056631fc49984571e052a068bb82b30226027c2fd49e7862600b400e8a8105d20e5418284890b42279c30983a70c7e0c6c4f38515085d2a061828a81052a0b7c057847f091200b429a84bb146228dc93f82551402022428f4a81891218fc31d831b099610bc178950d13ae145248ccee707ba31fc40a8efb2d2e0aaa399d75f26951a9690f91e104ce4922337ca811fc11856823904308aa3f922e7c6150d4903ee94180fa87af2464830855d21310a3e2c583d6827f424413091b2805b0fc438483f10dc610bc8c5863d232a0a841d58de90d5a0c3c19287592b6601c443496f525ee0a3c789813f201a00b4387852d0a661d7c49992631d660d9cb5c402da01a10bc1f485e3082e19bc0168ce11a0a2bec5c68cff0eaa274467e847d09e2340a016c6e3085e007429685330a4e125c1128401021e0ad40b384cb0e6600b469b809f219a173c83e466f8fea38e4337500d9a0e1b6a09fc0af2b2652bc09f8a9c9c7331fc3718e39201a14b469b8027013e42126f4c63d22fe0fc2689cde920ad19be1eb9567102a204444792870cde46b4a6b91748cdf16f42ac85a70cde4562535cd1314d5465619083b90265464e38483f08dfb556435586fca3233c6c76f805e8df355641f5861f0d561be28c5c3f10d0e0fc431e831b22fd263e108898ea2cf0dbc9e74861874a459a36dc6db10c1193e05780430c9d461e2448600987330fc61d84ef187145fe3878132a2ef151c76f5171944e14d2526c42f02f216b42398a4c9d4b073425d85c7255a105228acd550a2a132a69ecd3d07250fde75283f695fb2bf409a4deb8a7214f429f8deaa2df2e449c98b88a2c31d143734f49a2c233a209bc177008605d409b8f48906f117c376883711812bf658084ef15f9145629a85151dbd45b609a84d322d733849c98d02a2d31d343a38c72a01b3f7480684532011459ebbc83269f231e04003806c9efb49fc7be4c0f8112303a556c597155926561bf8f90932357c44c8492b803224aa4a8c20327611f960b189508e570ea439542d185a21f922fbc0bf0bed12b62568994a2cb223c336512fa3be09848c2511f8c1a32ea612d6a9200d29961b98a6506b63092888ceeb05413c960088f24a1673a6c196509b86ce0d6c1ba8d3ea03f04fc098802a9cdf0afc73782bc9d670dcc1b38c3a851b5de477a4133851a0c6409983130519296e050809f15b104ce300852d0265173eabf90d28267173c146813314b502a62c480a88267011c48096a70266174c6c34c298baa588c9cd4a5b9852296c24b85cf051a10bc86483fd0802089400e82a1075619047758089028530a6182828c94b7173c0a0828c915f13840ff4785831a296a2e7cf290f0a0a3418282f10b3a17fc2e994ff0c3e55641f586010e06173a3c2c497051a0bc418983052ab218041f582a107563bac311842f07fa1aac38186c588b20cb2226d12f05410a36226831f0c0214b4146844d889a4a6430085e30d8a14b485946c58c0214b422683271852246a226c44d063e180429686c48ebf428488f88ae8d8b1134146c28d05421b142ce80470c3e53fc09780cc8d8b0eac146817502ee007424b90c9062a3bac0ff808912491136300852d051a0fac300844d060e13143af83a505223aca226c28d098a4a6414682a1064e0ea411280af0c021b8c21784972d8a4324775846f0d8a17540088785089a17ec089809f2142447c84d907c889b0bec2264ef5a63a10bca5f89b6851b0a349d7831f203e167477a82a0a03f0a34bbc830d0c0214b41f587030dee10bc24b847307fa3b7a614d6c5092d0a36300852d25320a3480f82910bc630a2759c6f71d65044615f82bd02224cd2859c291185304d4614874f142e444427e8b5f172653c45b8501f851a18041f587d9060e0afc15e92d102224cd4a7f859d09950a36146859d0bfe174c30f86010a5a0a8424b80d5120529a65328a6919ad0a36300852d051a0c9a80ec0a10e7b027c567428d87524a6411286010a4e) (ReplayFast.packedGroup 6 0x111c72c85271a891bf68ad8a3704660b0430085fd0a5a268a15ac319043a05e41dc8159263a4ebcbbc94bf000203641cc838f0a5a287436a92d1064a1c3438385270fea0ad45268a6d13b2049a2fec5fd07d61bf232ec1f303e20e3c4b68195033215bc025802a8adf3b9c2e5976f09a108ce5328a688327149c0c940678b961344211883280170dbc1b68c72800303c40058139043a0a74294800104665de49d794bf263a05e4a16810d27ba1f9c297853305ba406415d8bc70ae615e4199926100ce0f8c2408447124d019e10e8169053a12444d38461096500060058139098650b429784b70a66197420b842d053a4aec93083b902d20a7406c856f064a0c641c886f9026a0ca4b1685150002019a28ac85d0a2a0fdc8e492c88adf49840d98f3f1e8a549c1cb84cf0add197600581390a6614bc261821d275e0a7424894bf0cba24ce10e94bf02d20a7449983250632049a499c1b31e7e10ac39c82472296486495391ae84770984131823a889f1624227486990ba46ac2c791ac90bb16342c48587235d1e668179011059e4172399cce91a4231f49c18c1a8df333ac4638d1c8da32a7c85f8dd0866b0e9c1198335018e0dea19bc3371899002e262800a8cbb16742ff861f2ab25c142e9800f28d10f966248d5f07da36c2117c22f1bb9002e078800a80df197480c400b87ca02fc10e8179275e4c743f394bf098605a414e80d906320c9418f86d1082e0f841f1842d0916259437c873325a201bc005870586ce0dcc61c400ba4c25e1cb47800b04de28d480395272309002e86090c7001642f2037d261026a1c143cc806f23561f5613890848f331ac446783f704d643c2399c7d90e6604d453487048da308740bc8293063e0c9418c93af07ca055ca5f84c30da24ebc98e87e7146e281439989ed20311cce3ec933f026a29ac382ce490d62428c91d826f218d1be62ff94ff138d1b4614e859d0c0217fc30f95590a5a174c993466b8fb20d2c53445a38c020faca7f8d4e8003173c3df80010b450f9618c83e48b9759442e58a0c87df1674a7f4067a35a44041f7917480031e743c0806700a6000489f46598856107c80545e18be635f22e5ca432ca101be2e787bf0f0201bc2d1d0590a2f09bc7f543e587720f941f183e1082e08749d7931d0fce52fcbbc84c302d20a7406c832505260e641c786e30a5a1be4194851704624b7481389650102498421685a30b961784037877f0f76173c8d691ab220245d42c792688bc3414435245cf847251cc70f45cb826a498425b86a50b96436c1fb85870bde1ac448a919a8b97225c2e787bf14fe172a2e7c58d112e1efc3de8781111e01bc3389031254e3ffa2d1d26103663cfc7a29527072e133c25b856fa4ba43ac13791a88a2f0f949d7821d053a5de498e87e707320a4c47490190cb2262c24093b48a2b1ac482e444f8d6219aa1fbc6b1235d0f9610e817902ae05549d7931d0fce52fcbbc84c302d20a742278325063e0a4c1cc852d0a2a159c2b5856f07ca104c793896511d20204930849108c2049c0d98f3f1e8a57c41fb45158732087429693af263a52fcbbc8169053a4a8c1f38011092212dc2308399071e1b543838a6d0a2a409c74d847a8a2b4984259c4d110661084029954d0efa1dac45183f5099e281a258c41f0856412c11f8fe6889f0a742ce94ff0772187c382435383fe043460743379b6a370c6df93a31b550b06538842b0842489a117ce0b1b16380c634965707d9071e3ea898e83871f5428b82091639045e0fb81171295066e10089c48167071c05981c30eb6066c31d844e833702cc117812f027605dc0ba8139091205a414d802d03861d6c29386e3038e007423f842f0c760c9418682950fea168419b838f074e1b542d684bb033641fc1a985e106723e520cdc38f074e02bc0168417058229bc20a8f8f009612c435289330336123477344b1a3420f4c1cd8919059e317c26884a11dcd0cde0578336845f070c299822e889f55f42d1900d05fa11e2117c02d038e0a6c31d8489085e070c3ad847f052a02cc11289a1066e0e3c1d386d508f216b41178ea5064d0cde4fc86d5140228da0e1c4b10166113cabe81c3038e18fc31d8391066e4032258c3b90385113e0e180b3038e0ee4244847f089d06761d3819d1f2a2702227c4bb039a34f493f912286a73d2c045928c8583105400c805b089e21742bc9190838702cc0e38489038604e409782c12afa18fc31d85a30db61b4429a42c18166070c09c8489038e00b429a974905360d4c192955705824ccc50f42c1a2da42844999262838702cc0e381c31a0e0a6c16087612b66262436d42c1aafa3d9c016832705fa18fc31d85a3065a0d0451b41c388fe02cc0e3842f0582135c6a49537045e070c2e342c1838e0a6c217829501663d9c25d847f091200b419383a9255a0b040dc81c30a52001420a8571088e112648d81130ebe0dd485042c18a6a3c945188255146d08bea9b85c7037200120aed027146d043e13190aa816700b400e84cb021e1d6c31d815d2ef208bc21785a1016627aa117c63b021e1d6c14d815d2ef2275c2998527099611fc2448325096a0084224801b01ea4f74bbc81690eb600b420b830d052a3c6c36a86fb14021f64117415d821e0a6c0e3802d003a0574b97832707521aa494183cb0b424a820aec29b021e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eec2668a0d1362409c4b68a0503de0e041c18a9712be4e4c477868507c9283641985cb072e13424f6c54d13d9281e2f985ef1b2631c41f68e08940325dc5ed49ed890a122c16280f124c203cc0768a01096e0b141a89261053a036427284e313da07bc3979027140a147c1c0838312be1ce484380690a2a0cda034d0ed20b2494c92d8069228d257e14e895f130613fc4f3d5791bce17b46f1495f93ce257a4c1c001053a260c000829d1da1280600080d912fe12dc4f6497f936225fc4b649ed9066172c26896b5072e133c77d49eb8a5a1ce24bfc9771d3625fc12c48f79066172c26896b511ed26de6aa89b70995272663f89c893cf10ac210925293bb10848cb49d7989a311427b8b6292d7000414e896a939346ac8cc901100a65dba4bdd24912f6463a4e3c7392f0d1cce000829d22d6269c29a916f0e660f8449b84f1272633924e2c69d1c9d26de2d7898a934f33ac9c98d1c934705bc8814999933230ac1aa8c3693330d841b68d388d57000414e8d7e8663132c21783310d55263e981939301dd23561de816f130d1aae46a84148caf3f842b1902e8b5f136c2d786570d5525ce39c9086929f54f42de47298e521cc4388494b83f64c543e2493386664532493c3eb2ab2253a492c5a113911bf614e80d90e7223fc37e9182921316b420948d9884e10948074089881a59142d780888c2b15ccad094ac84b705d412d43bd9506185212ec7070779022604488d90bba0972479d08b19e11d7e03b970e8dfb40f491b96b524511b46635836d1b1919be1239219235e0b348a544b393ba4c02202cec925550d1e06486d0868b3efc1378ef6867f09c4803425b8092249a10ed6b51df5055e044810d067e096a093c089067e561c7354029821a0d12000c0f1005204e429785332ef250b4000821d053a0c6419283bd024e12042024127800200a409c92d70a663914b4d821d06320d1c1498325285a0ee40ab83510a5e4984a5f81a102d20a74248893308c23514aa584b908261bf4259808d024e258c5018739130e46844cc82cd031219ba37ec25908e11b46b138a608d0b595cb2446758cba401a335c33f2299197680182c705aa40c232dc67522f515be1b383731865146eac09010880b05e40aa94bf085e0a342d6865b0dea3512014c0f100510d5e14e8f28868b3c9c9da86da856b1344773841d1065031e5cc94bb1b9500a618f80288117146c0454087ac9e10ec5014029856a00a42968001027a05a414e8e451d8e122c68a964f0e7219aa014c0c7056a04f414e832519da0ad40ba8001027a00a4063830d064a0a4cb10926b068a087414e86010dc630a49a684bb0a4e4c7c39d808704665b0c8b690a11a26498c054912e868b04f44b9433189b6427a063c2b5027604bc0ba813d00520a4c1a280bf018e08741ab83310e7612ec98f435786ae0ad40ba813b025e00a41498345017e0a74044802b0192034c202849086af0ad40ba8029052628dc1a2c13d043a0e3c1d380ed251a19741a284bb2f3d0d1609e83990e1a04f41c7819907321b8c00080d906ae10141a24357827a0e3c0cc83990dc6000414e80d90922034c1a2c9250ade3b9c2e584d100a2009c4799158866b4024215918c83d347243cc4147ade22512014c3570902000419a842f053a00a4aac85d5082a00640a34029866a08c41ab82b5000203b42178481082e04bc09d8175043a0a741868325052607a41d380291f2a1d9c044834504b258e42bc8ede83d3095412b8019148d00a610e813d0cba000493f8231025e04ec08c8169074e1b547ca8353289a05ec04485790bb2249476f804b0e86131c37180d92d3600a40f4875f23424b241368c7f208d07a654f83670d4900a6335843b03d245b4b4786b1005119761c783a712d90cd61ab8481056a000419a842f053a556420a80192a1218041f585e3027a0c34192829324d64aec9a68ced053a08cc36890a109a604d219ac2b5061a0c9414983351d8e28da19ac335146d160621d83d305aa468219ac357056a04bc09d8175027a0e3c19a813d071e0004970813b043a036434285810cb91a161c786d5074e03643838f1b0c37012c2b74029a26e498c68980770076028cb8c80288bfb1c9c3978bd688e33b9c2e584d11066458c45b4357856a04ec097832505260c342fe8175027a000410e829d0c3603b405f805f005612441ab9027011211ec39f833086af124405f8a370c020fac935934d06ae11c47258c2714bd19e6674836d183517f615a813d00020a7418683250526186c248846f0cf218041f5926b18524d341abc2332c9e295c1ab90a114be17f233cc6790e0a049a33cd64f0876295a30dc21d056a05d4149832501da04ec09e8001053a03641c783a706624aec484865c887710ec91842b586320c7c15a434782f2056432f9018856b0ad410e817902b24c74bbc800105260d1c30d848109163bd42b8857304ae4064011933f0a69186e1a3821d02f20a4c19282b502b2055498e93af2ef252fc0008169053a186c2968d152c9e1ce4722866ba306488481e84a1237d186e30d85350ece008c8a68a012c5e1bf230dc491204e02fc3358a390cf21a1437986ff0c361bf65368be48cd7132c32d8a5d22da4b443354347843a05e4192800100920ad405f815902ae055498e9779297e0a740378e69068e1bf4240928b0ae2) (ReplayFast.packedGroup 6 0x19c18d830f02ca1b8c3ac8e4f02020754a9b85cb09a23b9c0ff804b004e022c1e994f682cb1fd41a883990342064c0b2893304761e641238bdd0312452a11dc29d0256269a0b2c4d11dce06240b24067802603ec216848100d203cc078829301da0a64000829d01b208ec124832704ba1bec08080670b5a59ec30d841484930a64076829301e203cc009806901f610b411d86e30fea105c930829d058a0c14637825d131604042d78918847710b43fa8481082e0d441f4829d0ece04042688ee722e206840c4819302cb445c881823b02c9064e000829d2606263c2f9876f272626b20b2cc7f220504062168481053a26c44b685ad00ba0754756832d09ba17648a240fb80d2004c07980f1052603b414c8001053a03ec18d830f17de56cc814846f02021d6472783370ffa1a746a682b903fe10d450d8193118e352c1f2410186a2000414e839907221f840c887fd0f8a1d0c0b28933049210d426e94d507ae0404ad68d60820304ac0d98f3f0856280c6b28c91020235721ebcce91abe0d2e4d581b28493000414e88c707624c0c82088030f323cfc123889d08561bbc6de416587220e641a88001053a134415c89bf25ea280c96886d702ca35946af8ba51aba05c4b2e8d6082cb231cb488dbd129236c2095d62d02c503ee034801301e603c414980ed0532000407d8bbb02560c14956967b02ca37cc94a412b80022eecacf835124c2036419382c5071a0e0c63789b7140a172c26882b910ba277c09588f112d504ae2f782490256183c65440fb80d2004c07980f1052603b414c8001177603ec755832681f70004acf829d0ece0d4406c82c501f611cc19b85cb09a20ae439c8249272636ea07dc0012b3e0a743b3835107d2267415c868507622024420939301f50cde4d8896d0ffa0cb20dec7fd0f8903ee65293d31b5101a600980f301da0a64245848500d20c6c3b1972d081e450c49d85430032006c3f0833d0da65e22034c4850916004c079829301da0a6400080fb00d20c9a07dc013090a122c07980f1052603b414c80fb0379092642e86b106960fda0dec2c50a5a12142458351053a09241eb81bd144e0ae419b43d780020a745e78d71196e378c6f3820b0c1e123a124c48509160a7406c82490a9a26742e584d1144e0ae442e86b10d66281c155834bac96473a15cc5cb08561342124c48509160d44000829d12e613fc5e28ba716ca2f344c1887c837b15344ce406980d259ec20691430c2a24ea07dd493071a15346a681bd0a4a07544a540298e725b82009c0f301e20a4c07682990002004c15c831b061e00a451b830904922fbc21789451a2a03ec05f87d907c61cca124ca370612409c000829d17de56cc4a2847b1a2a09243ec80fb94a603ec500835286132d14184862a84930b046798cfb19ee337c67c860d04910c265a284368053000414e848b090a1d8c014972d146e28245f7894506960c240c88d148573004c07980f101da0a6400082b9064e0f5c51b875d8dfa2dec271c2fb09c51bf6b3d816509c7049c0ff43d78916121429683090a5e3452184c29d0582271c28a42b9802603c4079829301da0a6418282f1021a0ae451b8353168a0c241eb842f05e202fcaed83e32c16181416182531336137e25b84e287af00049cf829d022627945f1860f0bde5abc9bb9688861328dc81382c5053a12440608c6f06110ae607980ed05e2043416280f1091628dc1a98b4505720c264af86fc85731d740688710802703c493080f3052603b414c8001053a004c1798305061e0ae4184964d09021ddc20b800101b23d140d98f3f2cca137c029806b10ba1df44c892791ebe54e435885ef239d0c2614e830909020f5c3bbc25d00cd0f5e000967b12350c26000964c85730bcc078926101e603b406c848500d21ddc7a281b31e7e57c4029806b10ba1df43bf92790f763d7c1eb88ef06122764242848b01e603b414e854d057123be13089048eef59ec242848b06a2000409a8b8f0a2b000414e8cdf19e22e2c67c8cf30416255215cc9bb2c7258044ea4069853a0bec033875d0fc1019e17d810d15220ae44f0401386a203c493080f3052603b414c8001053a036403483270d5a004c033893309be269c0b185ef22d5058e000829d2082231c5c48c77041a5e5a033c0671066172c0b184d08027000419386ad24c20a7406c848b090a1d8c01484df0026258c66f8cf118f22e2c67c85ef154d004e00083270ec60a74242802909162fbc35d869d002614b497a4013802625b226fcf4503663cfcaf881638b4a014c035885d205901a6078829305320c6c03484df058a10bc4b18001053a03640b189df0bde56a226fc2c5053a0364245896313d6058e4e4897a80d303b407880f313da0b141a8926100020364477841709021ddc118824502c60e341c18a0904ae09542b48011126e23dc26f85ef096e01a454a851513e523de000829d1e3e2a5411744dfa73e2a647ae41979b9237346594163a4c20b1420b80d90eee25b481389b1048a08c41a88001053a1d9c515949312fe095c12a962f065a058c2b885690022137c0cb88f7152a27cc981851500d123de7ae8f6304162a623bbc0d91066172c26888f700b25ad403582ab0d621dda515c29d0ece00048b88535046225fcaed83e3126d283627e930291df0d4407980f101da000414e80d92b3e)) (q (ReplayFast.packedGroup 6 0xc6c39d83a703f2392c26e848b090210bc9cf83e9257a145408c84bb0686139c9a08999185a2794b2b846a8a2b5e0c17844dd8b3a392c1d3929b0c7a309c95d8a5e89a7166c248c299091f000400a8471875235241934449a152294a059c29d01650fde297849287cb12fc21743d788664e2a1a9c0bb0c1e17021a3c7470bd652921a1c2c50686401c8c2915124f601444f8434398fe488c2cb810c81d300040e580e886830aec15e80212b0d0cdea2f90b28663418c838826320bd0c461888d6d04162f2a188c21315090c063a586ec85ff0cb417e870a847718f4ab841ab835608ec2cd83130c7a53fc3234249884e092217cc4f518c909fe05793310c0109765868b2116b60be4565423b8c7a08ea124c419209908ee0f492bb063604ca0f4cf29093106ae31e8f28833f011cb8241639fbe309413588de81df080c04e81aa80d303bc2f9806882bb19644ee900e825759d4626410787c60122051c4532389021e8df8ef1244100560438015053a4a6200ac0150636004c00085c71e4a021c14e80a3061e18041f587592a9e5bd414980ed01e652040838641269a058a060c001053a41aa051c04b010f03042998013002a0a6418d80c101e2085c14981e9047614bc00081b9010e105c240842f07d20014a9b86bb0e86028c095836706ea067a095c29d02561be2051c0bf03420a7406c8a37204e10ec4c7901f218a488403980a2810f021cb728f8904e209acadb408782ba021a11dc4c5002507a606081cd0025040603593371eb50306009801506360c3c08080c10532000407481471e4a14d414981e9004651420f4d74904aa287a060c013002a0c6c1878101000203a42e38299053a0e641c787590daa5bd429384c52b66393c34d8ead0922242423080c129ea11c2080c00101d2171c14c829d04461214245972d052614b420783991a2a131429085651e6610ec4b940d182022e441058ce8802b0a6400a829d0c0214cc00980d1002a000419381e9053a55642e380ed01e61cac02384bb255a3ab45dd41e986ae0052033c25904aa1774a77401585320344000832700ce0054078801301da0a4c07984c5146e138c81386fd089105162ee825880cf0a640688001064e005429680f10446122c2428013053a036407684c5146e138c03389632dca145439c8d130f3207a4bb79236802b004c0e6801301da03cc08380d100020a6419382931e4a0514763838f002a011c6fb823b12da58e417f898a847759ec2d0838f0daa171c474961d03de18544e1852d25162eea068c01302820a7411d86010626004c16f82e9058a03c408c800101b20d5c1498c29269a131429387f50492105c24080d120422a544f98c2d09a50926acf88c7185a593c18840d194ce034211dc01302820a4c00980f10476122c24082e900020c4c9cf841705be0b1406c84c50fea28dc1228bdf049210ec8d083bd04d609b4b2590968493000414e8f5d1e3e5a2c123c8c710024bc40cb423b8526004c17480f106260b7c000823b098a14b451b8bdf2b3e021c1b688c7027e1b4427f8b6884770a4c00982e901e20c4c16f8001053a131451b8bdf04761ce447f843b210d08eeb278f89047609ac8d0423b97a613fc5d38b6506e22f42117d06711ea41ea0dec2c50e25067e4d68d8e8327183cb594165a3c60f9a0b1c527033d0436086917a827f357c1b68c48821b46f4b25903281a336b4068827f2a4a401a005c00b1b2a0de461f40fbaa424122069d00f02de4402068c0d12ace04fc130964b20350346ab3813f2c963f92044c05d02cd01a62f78d928027004c06880690112034c17d82fd01da0a4c07880f303fe012414e860107d639ac1a18199068e1c0c84f40d381120344009829d01da03cc1f58a5280d303440348013053a1674480860107d653fc2e880891cde1c0c89540898026034403480890fb20a742f182990526058c37c40d1860a01a4178816501da03cc08680d101e20a4c0c98c6f06360224009829d07d6556406984810e0630c449387e506a6047c19840d3860a0a74178810d009231bc000849101a652048138353018203ec4bb40d3853a124418283eb05860c6c05f8001266a066401580d31775064e03482f1060a02fc0448013053a16741f594ff01da0a4c07880f30f0a043416185a3023e07bc0cc8193085a032475d419380020c4c9cf829d0636178cacf88c7045e4c946c196af0eaa201c30783e5112a530c66541659c8a004a080c20d04262e22044c29d1e52004a034c01300970a7495d4013853203b414980f101e6004c0258069146e0c24044831b061e04042168bef128a345452e823a820328dc1848bef128a345414e823b2f0e260c39c84fb2605022651b8001011210b4080875d064d040618282f106a6017445a80fb89ba132a044ca370002022419386fd177502260008a3706124e7c813829d060a0bc41a981570ffa01747de88b50d8a13743a187250a3e567c46383b7099608bc40483d5264a17bc41c96af08be183c0508c0680d3012c00980f301e20a4c245848500d21d8cb96840f000a022451b4069890a122c025801301e603c414980ed0532000451b89fb00ce15340344067864e019c37e86a7081901a618282f102ae0d4c1a081bc80cf0c9c37e84e322860c02025c01307d203cc078829301da0a6406c806901f6105c240842d0fea) (q (ReplayFast.packedGroup 6 0x1ac356878310320c9c16282e905d64b2474b879b1e0d1ede73b955b04ca08ec3db83ab03b91ede7338429006a189c3cb809f11e108ee77e87b701b208ea3dbc7b7047708ec1378fc88f6f399c14e87b7084e28a23dbc0912576583a132c7e50bc6540c13287e50fc2399c0288e771192298c02a82b309d63a247488e6d08521edc31e95728fc31f94a818e351c4e097c717426581221f8413247f580a200d42c585a70852253a3f2c7e501221fd43f08f028feb09c41378ee08fcb015415984eb1ce209b474747e184d6297c7b6468580623b322fcc5f904da097c88b45f9a206099c87a4511946e03c4057842d13b6011405681a1082e130c3f086850a2228f413388cf21ea1ac416b86e502de17e2288c86913b6440c8d791ab00621ac416b8511096e469a3f0c4c313b610b43f080330fca566491b92292a4e48ea3f2c033147a098c88991d92d42477a3f0c4c3085a276c43490f9230245f4018816f214649ba342c03304da097c34291e523d21ac416a95e2895f12bcb1447a380a21f1435887a28f8b10ac33b47a3a66e1ed21e9cf1307a51e6624980b3092d1e5e214920c880b03e420247858ba6544a080c42300a604021e3d4f52e924cca02bc3c700ad0c260288035085223c42f794f683a3074418444af8f0a09b42574785a2be099c8bd4777848a21323bacf0f0bda1d1c9b4433f9fba0cfc808416b813e28840b545e1853a1784300475d8b4a107c2de45e984de0b422b5c2d104de048c2e1919685a3421416884cf898a41ba168c1230b8643641e385930246178c2f4826d0b96430c9998329066642d484a82cd0b560b447aa90ef097a439a091c75d08a21154091859302ca433c26284b7098641bc87390ef0e8615720b2c75d08a2059409184cf1cc10af63df879d0579133e0e7826d243d129e04092c0893f00f42ae94e51f221efa15ec16f02490596091826304da03c4ac6891123b50576a728007149d048e3ae8451231a403c262875d2202115484284c30eea15ac8d68efd01a605748cb84b7234a03e409195ef119a1e5c0b28845099a3692091c4c3235a12dc8d2864301f23bf40188165099a4ab4253884f0f3e233409182c503420afc15e9467151e563a0b2c42d008a059402e805b126a3eba0aec15d096e46920aec03101f20fa4069815d099e127a3bac03108aa421495184b7082e10b48d2919701a6133c07c849f893e1df4aa6475d8eba4384137919e8edb18ec24c475d81e202bc0e7922f04da467a3a1c7bd111e1efc01e82d90c86541475b4733aafa25c20cac1f103291786384808e81d313ac074448786f2178222cc72508b1069e21081a685fb1cdc17e444381e2121a1a1c7370685033e06784428387070c0e3c549038d066e103819a8e5b0a74369472b842615249cf800122b91c9e008892a8e230b1452e4703a6ca360a37ec0431515116639884588df3076c9c246ed87421d14349872281df02f40c1843301de1e8c41d885f08d21c6c45446d78e9a1d1c6e146d383d253fa132ca3714be01541328ed68bab17543a787511abd17566dd87571ac5118e23187550e963792231cd6f0e8e35ca0d6d1491ffe441488786d3035a41cc137826b04c2452c89a91190c7a1754480913d08523bc4514827b01b207720d6c6d3221e06b4368914a835b03c42c6803300a2169c131826d2232244489e84290d5e559c407881910220b140d684628da7443c36986d720e603c4368914b04da563489a46d18c7a1b4236bc58d0066027c137826111e2452c88c84290c7a0fbc89e46d38c4e17bc8a586d120e609ac95d91348da318040788e61090e14c401684988d8f07f439f847a8d671024ba746a7853a06aa342d1af04be47aa338c80f10322044231d2790f06118a2a0ca95022513aea8b957d098e399c27582c505d215047708f691c6a19c4019842b2d0915063968735098e1c4439d86bb2a0e0e9c1d28541028230ba2a0c5410d623bf412f8f388a833c1c1368fd489d71cb439d84c70d761cd41d383a509d61c441aac541026a0d54338d0771ee115061d383a521361dd2275d50703e60e940e488e8830b1b1c158818489234c744b3448fa1360d562478cef06aa3372247c36306de335a235c09101c106560f781f312d9050e457832c81931654338408f811e540c00a408f89221c3c05f808f266a07bc0ca8199019200ac1f1842e811f124438780bf0a66149c29685e30002120407680f120420a6400a939f0e7607cc0fc808f0192123c0a182f12a1a13ac2358c2d14bd12463718491002a0b1420b842d1cee31fc7138efd004e3c1a29bc69d0a6e5d3a224c5410891193e327826f04da423a327d1bf04d6425a323c2cf20f118ae4bb876c85fb1c9c17e86da8c3707dc32793ae8c2b35946ae8d75186504861c48629015d018600380610241057e267815e890f18f47308601008a3a7c24395932d4e14c46c345d98bb242e430a8dfd23e91856078917904da097c90c91d50c7a18522ecd17904de486413585d88c2b397c05794790c01012e025958c8bb34af48fa45d188de10ba2e0c0e31422070a2d1c727125d166e3a886b48acb0c84150434383ee3c520f4c3430c7a167401681e88a2b0c7c15044dd8c1a183c65e44d39ada028461d446b8002231c69397ab0d550d0e07884d30002036494d863d0b3a166c00a82990526) (ReplayFast.packedGroup 6 0x1804390853b03ae078438b85390a6214ac70192ef1699012e4778fd700961cb4749827f8c7a09fa396cf0904c23d0c4778fd7072f18f4369404b91de3f5c02582b31f69012e1cb8e931e1223bc7eb872d1e86097c0258f728e5b23d44778fd70e5a00b247ac3971d2623bc2218fd6872f3c2420b853d007223d47c9842d1cae3e947e88f0d072e207c415809f2e2d23d62cc85cc91e31c8429d81d703c21c5c29c8dd5169a0ab470148ef9e1223c4477441d8a7e14f4029841d07e910e6228843891e309b46fe8f7291df09bc74948eb8a4235aa474d62d1a0a17cc692427f81e209fa472c40f081a13ac0c8931491bf003c00c8964919f083cb7348cd9b2e355c6d18b23017a1d2c1b793be9193472403642499192109412448c99192108420f904491933c7491f440f800a103a146c47d051922ee74688e2916b080c15648af86de5aca454c5ed26ed21f6327907485ff0ccc17f4861a162275a408c01d0542187478047e5866209a413790f48fc310ac8a345cf912e173a3e7c42b21d91ede21590848e7f0b342ec432f83020cba39dd0b105f30be45b6414386e60474132405580aa050a315c0550c55048602a81208c37015430d433780aa0cda0e8c05503a1004e02a801285ff015417f473580aa2422271c05509c5112602a8448826f015409b466b80aa19aa0abc05502ad049e02a8126802f015400b472780aa4532387c05514111b1602a86c48dfb015437e447780aa11da385c0551c5918a602a86288de3015449a46c780aa3e7a22cc05508b11abe02a8d168d0b01546a6466180aa33d2320c055195d175e02a85d68c4b015469a45db80aa176a2d8c05513ed16b602a8a6c8aef01544c5441180aa10422b7c05512f9158e02a89068ab7015447241fb80aa07ea002c0550009151e02a85ac8a8b0154385454380aa19022a0c0550ab5144602a85468a0701542a244eb80aa150a274c05511750f2e02a83ca86f701541bd432d80aa0cb20ffc05503fd139e0c18f1088e3026c625444584124fa2088c11126990ea614c853306260c7c1d48b8d157a2f345b283730a5a4f1c5e543ef85222dda1d4c32106260ea4299852d026a316c1b98b3b1bc64f1c6ef43a9863e0c841d4852d1e3d0ea622283a907dd1116106820904022cdc2988ad487df0c7c19083130a5a285a1d5c29118f50ea6296874d09fa0ee41488cb30a662cdc05d860f015e315c7d88373287a4ff483d878704c618da1d3c5251ad50e969cc947d1bb90d5e1018205174e000458a434580aa08544754301a242277a16dc46f1c75099687c830922520c04132913305b6419c022834486ab1ac40d6430986123fda1a2d4af04c6444a184d0f904ca44cc2c89131085209bc13183450d5e203c40c92790f0644245228309297a23b405d931304124f5c071434584ca44cc1319113226210a42c884510bde44b48138fc322110c06078906705b70994899826f21f109961328ff6856707a43c242658566419c2218264856743e4132863d07de098488942658c7a44c48948f31035a18043718026802b015400a42578ade337c1b68c12808f011c70a41f983f2095c8c2826f2475095e1358271235d07e684490f104da431a0f9c6c1100622742f6830083d718ec312406b82ca46aa02fc6191e4501563db83a7075607ac12b805503f23f5413782631d2253b47a0405584ae07ac02a81f91f920e9c1d5826f04c63a24a768f3880ab095c0f5805500be386c0fc82da80bf095c0198e6700a2169c0f983a9074a352421586b10a0616f41628889064e1e0496240559cce169c12b83a909d6015402f8d4910c21ac4162850280bf13ac7338e2105b21ac4378405584ae017c02a8e9f03d610ac07894af00d5095e7838e271dfa399c02a84c51d2e07f621587a283f3017cb82805483e71634a8f41eb83d60acc0f98357035507ce0f5852d00aa01142978011074e0eac1d28255072a28da0f5c055008e017c0fc81eb0e7605e46a48bbb096e139a095c12b29463abc5b4408f85b2127a035d5451ca1017e1d5808f00be122c24481dc80bf023c6fe805f00d6023c1aa8055085a105c73383a50e1e1c3423882c505d20b7413283e1096e07cc2b18829068a3a0a0f9c2651cce0e9c1d59543088a172c41980a10f9e3a0a02fc06b011e0d5439d8055085a07e42748e670e7e16c40fe805f082e1cd41d381f307560e941f183e1098a12dc26184711a920b1416e89d30aee1984015858304ae14d40d084450d8e1c9c2a09503153609942b185f310523efa222ce67074e0eacaa1878504ca172c41984d10f9e01643428ebc84af1cd40f9844480d7023c1aa873b00aa10b40fc84e9074e0e94089831b00d63522047c2572326095c1aa83a508e206ac0478e4484af01543db84c5074a01541aa8471074e0ea41d5851105e2095caba82548f6f130c02a4355800255c402a81eb03f205e4abe832506320e9c1d2863d09925d7439a83a7074a27e41aa45639f2e3e8422a8e7c856701541d484c51a922182132ce6d0ac63d5a02ac2b300aa099471392bd05b709bc72842b380aa0acc2758e1a8477162ca17406b8cfa0e4202ace77006a099473383a9074a556c03588c914c6015415984eb1d123a447368429059e0b6cb4281690d5a2732035d55b1cce014473b803504ca0ea41d2823b08521edc06c80010fea)))) (q (q (ReplayFast.packedGroup 6 0x113c13484390a7614e42948dd52e66115c7658fa30a665ccc29c853b0a7a37d420b80370cc61c7438b8e0709724ab4ba786e7009634cca4d8e048aaf14fc29d85390a5237ba2a9c47f0c01150694081028a0302745a6426984d200dc2808f8d0e121804280863d1f19140631c8438897714fc29d8521188e369c6cd8485013a2c9a255d71f1f35129e2648f7680f73c3403d8e4c893f130401b443988723974227c4c7006d040e32581032b1107b621281ec887309a473c803f006e12e47458e85080b10942c5936d2e2509a62618036809723dc5ca4037806e12dc02540798a7a14e40b78421202e01ea025c079009614ec21c82691d8a3eec018816f080a0b6477f426980f2012c1348855108a5c8424f8ebe8873391c0259721108a227c025864300f239347118ff305b238a220ec0ab02ea05dc2a042698a7a14e4280407b8a7e14f4b884079898a00de29d853d0a7201e401b807b1d6209a40008e3d02de10745f484ab17c11076000853f0a7612142908bd484d3107405782688567020c04082b280f712ec01bc04b006e01e47c6858f04d23e04b908845113e10e4758807b1ec21b94b4a82c501d303a4aab407b84d201e421c8eb10086012c7c09721109220ac2538f3500f655247bd4439809601e47c09721108a227c32184391fe63e1a21cc07900960b64774441d84d200dc03c8f8d039e3d841368ee887bf1bc47304079802a01e211fc035007e388a03cc04b04d208fc03c8e432e4a388c01f88751c9901e602580352552109c227880f2e461dac20e83df08723ae403c8ebe88735c94b9e423f809600dc11f8035084e113c21c97232e5508fe02580371ca6114411f8e4c87bf3e64b928eb484d309a40258e7907be397401f88751d15113e29e8539255205bc2138b3e887310e441395d287bf09a4b9382690cda012a134c04b04d2155c01d845707be113c11f8fba889f012c13485570aa6115c227855f0a4217322afc53b0a72375424197628aa7115c29d85390aa6144c6ed852d1ba9154e2c7826f0aa63bca2abc557096e1cb2280c6b1085614022abc55f04d2155c1378ef28aaf1cb4134804b0aae170c3a184c50eba09bc74c475d8a7e14ec13780f91dda585471447439f360a3c79045578aae2082396cee904de09a22afc04b04d2115429f8f2d105a157c42597211f02113c22a853b0b9a14b429084832ec6376a2e6c53b0a7a14e4b9d8dce8abf14fc796882d0aaf212cb90826f0abd0a3e29f853d2ba909a601b8e53006e09a47d1804b0a7e14f429c842100a60fd441088590a021ac47e54269806e0a3c7c685c31f66394c01b828f1f1a09a401b855708563f2a2abc077006e012c29f853b0a7a14e42e685851f961ac4280885510b2206c44385570881173601b85cd096e3f022e6c0372e3e4b4c765428f806e012c01d88751f9509a61478417006e012c1348f8d085a3e8c7e58f0d0b121ac43b588830eb909a61478417009614fc29e82690b9a3e1c7ce8e4d00a60fd4410884b2e4212dc7dd463984de3ba22e6c42d1f0d09a62e6842d00960a3c35884170a7e14f429c850110aa206c7968f7b1e2609a479a45cd80960a3c35884170a7a14e42e68f770a0221544229721096e3e6a2e6c6b1082e14f429c86388abf12dc77c428f809600ec43a828f006e157c22b8fca8abf14f429c844f090211fc23e88f10956373a227c53f0a7614f4b9b8dc4851f105c025803b2e4621d47dd403780961cb401b8417089e0a3c2ca87850f3e00ec2e6855f2e461d0c7d4479f882e3a14b9180351c391e1601b844f005a14fc29d8539091612046f784ab1bd51d0e2e981e90bfd157e29f8539053a11fc2448dc9013e2d02227c59d006e105c396804b085a113c3c28742889f10b42ce84170a7e14ec29e85390f3e39fc7ce80770d62140442a88571036228403d84411e6e157caa386e3089d1e7e29f853d0f3e3c341fa80531c991e7e410881f10b220ac03d9551072e3cea3a1c53d0a723eb47cc86b10c73229478642b39e6a01ec7bd428f806e012c7c386b1051e122c016428f806e00b401b853f0a720a7424086011bd627146f8423f8a7a14e435884250a022954147419f91de3ba201bc1e9056600dc0cf872d009618e425d823f1f025c84424882b00f61e7c79a423f80961cb40cf8037056618e425d823f0e863a1231cceb1047e397230fc6390c3d1d0e025872d0cdb5c84425881525523872159c19f05661cb40258e811ef600ec43a8fac806f067c159872d00961d0c3368037109e3dec43ac53d0a7221d2427c04b0e5a0acc0cf866d0e8616242a992bd1ec209ac774479f8c7a53fa336c7431cf200fc2c4866d102a53ca336c63d111e180437192bb1ce60b5c358866c8e873a2c7d68f87047f16542a9419f8096067c159823f1dfe157431e87b910361674a7f8fad00f63cea11fc59d25a63b120cfc04b0a7a14e40cf823f1c4612dc75f86b108565c7211fc04b0e5a0accb828589096e08fc7318e850e86387211fc59d009614ec11f849f25561e7c42797351de5127e2c48ef905b210ac0b7849e8f3f14ec955884f10921e7c3e0882b281a5ca403d8ee32aaa3b623a1c7432e5108fe11f8e468aa7114ca4f9716821316542a9810925bd23de95f8f0c90eb109443a855291eb165c3a148ef9e6a097c7b0472d81e218f404885e31cc2) (q (ReplayFast.packedGroup 6 0x124c5dd84090c7618fc31e829b2b3e0a5400e964f06ce236caec81410b62160c0a0969b03420acc040825500ce0f0c17089ee819f105c14d959f053a051431e80cf015e020c040829d082e0c04a62812b11b60d9cac689db0856059491b412b83420b140a0812b2b1a276a095c42b02ca01ac8a3925f057a1572067c63d053a033c1f4829b0386105cacf82951776237415c8245096e4ab419382c502560c045028381094610ac2b587ce8257105c095836d0aea202440187ab0f1e1f440d781b104e6076c0be94e509fe13ec0b788bd16a5051631e829505a20ae4b1c81450b860a5420b829b053a033c16882b904aa409c22783011776136c27093c92c7a40ac24f8a770a69127e342849f09473fb47ee826d1fc5127e3db842b0bd21f3a227c29505360b4422744538ad21674bc682b8889f105c25b902b0d4e0ae4222c9bd04b10b4614e8980819f105c5dd84df05360b4425b84172c9a0c9c5dd84e503ee1cdc20b86a70926102c23d80cf29ea0ae2168c417053659342228301064e12dc261804509621a9c16895cc888b105c5dd829d003a12dc4554439994a235c594441d94ae3eac27684f91ba510665608ac909ea2d22202c043083a3d421fdc2dd0fad0fd6019959c87e72114ae840c38c1a10cc23293a701860fe21b2c0bb08890d1617084e31a5d03b614c80f101d90cbe5128a2281db1c2400082e10cfa0c9c19780f301da138a197c70d146d0c26143825485df000428a40b184f602c430e42b393b612bc0c485f906110a3eb448d5b09e213f46c0400380061bb2146c003160909a60018aa8847f000c94b41ed80065dea0f1c00327a1078600187a483af000c0f141c980061e520dfc0030e4506d60018880833f000c43c412d8e021bd4196410380a2169c33840fd82b20d1207ac5c91216278c6b28b1328b6089c43681db277901e66de8b291892357c3a5804b92b6076c551403788921f62001c003006e3bfa001c0371c9a03d4001842702de01e201bc0f5006e05bc001803f03da203c71488452e26391c0258cd5058a0b4c16686d11c6e38cc72987d704c638c201bc0f5000600fc29e8539084a2cfc0f6400381ea000c025803701fa3ddc2cf92a3082e390425e84aa81fb03f471e80fd1f0e03f4215803701ea5c7c25c8f8081fb012c081803681eb000c025803701ea03f47588eb50207167c21692a281fb03d402580fd037e040c0cf8001015d040e02581bf0392012c0df8001278103f607a80fd0096040c000801d03ae07840da80050259078607a81030002012c9e081d7809600dc03e807f0fce0b9c26084c305663e042a08f4c8207012c08181cb033f012c04080371e4a1324177819e8207040c0e4c03705da2684025410381fa012c0e480bf0df903f600184a7006d03d607a84b9006d03d62278ec5089e388c75f80370a7614f445b880f24f22114252810301ea075c753407b80ba006c02181b5037e1b1a03cc53d0a722cfca6f400387d2000c07e81e1049201ec3b5880f00f2391c45b8fba80f3127c0f0823f01fa0fa4124807b0ed6203c1ee858b1d8a01e472641e181fa00dc0018f811c7a130403c8eb081fb00dc00184c9097a03f2001c00303c2211c40e828f1e320784423881d009600dc2cf92a3082e01ea0f0c53f0a7614f4b898103094a128c00380f50ab20fec412877b006e113c7538ec51c46075e51c82f31ebe3a72001c53f0a7614f420c81d7094a128c001832e83af14fc29e88471096207440a83f307ea15443b9404b83ae012c0f0843904d200ec29f853b0a7a106414684a509460cbe00385552abe0fd2146c2690096078420c8439007614fc29e88471096207440a87e307e5075e02581e1006e12e422780fd9d7e01e4723404b806e075c025854f09721534227826907aa10e429f846f01161464002854708220a342448f3101fa3afc7238fc102de115c5e240fd806e012c0eb846f0a3215342a7808b000a10442448f31089e09a421c832f1d96115c29080fc865f00dc02581d708de14642a6854f0116001420884891e62105c13484392e2a5c7c22b8e5283c300dc25c844f087209a401d8eb51f3610147ce41d78096148421c826901fa114c22b8fb3009600dc38491870a5e155c25d40fd809609a421c87210a7e14ec0eb81e10e2e371c297848308fa121425d8dd7166a109421393708097012c07e8364809714ec29c804b065e319c29f8def087212042808dd481fb0cbc02580fd006d0d9629d85390a7e0cbc2af8dee865f012c21c853f0a7217346e4832f09023ec2197c5390b9a14f46e78553009610e401b86630e421c7438b8d9d0a2612e49e492ad1a8e34c42938de106ca1bac45c88c10fee225419782a51a061a0c6ef86350bc63772289c5390b9a14fc6e4853d1b9e012c21c851308de5d3c31c849900024c9231cc5390bc70a747d845cd8aa6028421c4557884a3eb22a9c04b006e14fc29e853918c631844ba855315b200042408b69189212e427f8c6b0d025d3c8e986b308de43fa2a9c4390a72012c04f8c568097155c01b804b0e12154c01b804b0e12178c13486630e421c7429d87170a7214a46ea8db11c0e1b9c46088950b9a380c212862c8b9b14e429d8439053a027c5a6404b8aae012c294855e8b8718fc196455f84d210e429d85391baa36c422984571f6611bc20c8fa28097) (ReplayFast.packedGroup 6 0xed49cc844e8aaf08141078ace83174e4c404818b1ba915564a3854b118e21ac6738cef1822217ca31455382ea05dc0ff403b80760e6c804802f20f9154630c86172be5151e21480350b221f1c93c881711060f6c2f7975a8a831d2cba391728a7f17ac3a386690a8222c431687190a7d1506334871f0e36579c546453fa61e1ba229ed27f0bbe1c2a29dce490a7314dc72a91aa8a6f09b43ea4515a14e04d2047c16f0856023a289c42b0f69140676188b683c307843ed828289c3060c04d81e289bf34344708d1c89b71cf40a244d78e56172461d44c18c7a00b20dbc1b7038207fa0b2c165228d12ee2458f3c894f129c19344b18a5e0512255c04121ad00fe01f803d2aed129e25c92ac894b41a487d826f2275127e11094be88a7085409c94be889f1d443a58e1086631f94198910304c2445a204cbf71b7e01945ab42f990c20be44eb42bf8576414c15f4037858a00da202c2d722050fae16982d5035907a6171954e8357447cb5941178a8e10ba016c5e1081210140f486d30c821a7c2ff85d30c3e180437b83eb2576125c00e802d0356240c26284b71cde07c41f18116881314b48c344058c023cc48bf43e797f62e0c9bc8ba2879b23f44734007a9ca1efc00383cc878717bc5df433588421fe2041c08305a3011444242b7870619fa129c0af12ae0e6447f8fe32186189c12990c7101a162435890bb0b7e222c83d87c10066035ca978265215a011c19282b684a702bc4ab839911fe430c0578957073223fc7f1862704a6552c15b85850b0e180c86242b7856e0bcc525908e856f423cbad8327111241ec0b4909c84a73f8c31386ad0b7e22248478781102e014433b8265099222dc85d403b807600d40208fdc833327f468a8199056e160c12993f8856717b40a28357174e0de49e7871b2775087e97988e2828b0b440a28c53043e13bc62b421f85a20514629821f091213cc621421f843e30d4168875105662d940008ad5041e0edc40388951006227462c852d0632317460a86691ce90ace168814518a613cc62185210a5a122462a8c5d18b21b041f3421f85a20514629831f09ee2d920a2c2d1043e310c1598335186a0b440a28b65043e13fc62143358786087c62182d1063e2d9414d8c5906a60cd21e1c29915a9087e16883c318ae101410f84fd16c9101e43e915704e24542202c405063e2d92202c2d1078613f462b43c38a5a0f0c62e42d198b6101419082d0880b316c62b8405053a2b542448c43090631441928b6500ca02f42968c5d003e0c8461a440598b6315c1928b6518b2101c2458c43063610142428c510c1a5cb4331852d182a0dec62e440798ae14b462d8c57063631641908ad5080e310c2f28409064230d4303847d18a1102662c85ed18b9101e296832516ca01941908c350ec6317418d83cf003e15842f288030176314444e8c030c4613d4629869d065a1af499086630d75101627a8c5287ef0f941b7871b2d650f9e10583e58bda459a1e1c3c3091231621e1c47d18a217b41f28c35043e0f0c5b243e588fa314430687470642122c2908c5b15aa3154a5289d10d8222541f480032506308a1e1c60d0bda082c457437b9e1e0dd49879418866b0a4460142b389f2315a10fc21f064a316a10fcc350ea21ab40008ad5041e0edc4048841043e0fa41fe82b318a23a8c62c421f8ea2000456a820f076e2024439814518ae087c9b38c58843f5e7c1f2848918ae056c0bc821f05a3231c61a42b398b61d440008ad5041e0edc404884107d20ff462893d30af905163a8800115aa083c0ad8221028a120c2448c5118860edc404884102f21314124829507d24f4c601414598b21d440008ad5118a201440388ad112a051423e8c430c6a16d438f86b50a5a31743348319182905160008ad518b2231440488410442056c6288ea30ac20fa4621842f14a25e7a096c4c70029023e2c4808e82430b6420b87a320e9035e358803d05b21574a0780ad8f7a15644478ff2815704b4709856e80f70fa43e440679e5602ac0338325061e0a5403d8761053a10bc29b83892b26059c09040ab80ce3e14249406786360c3c31e829500f61d8414e8617081602b40579593008a010c0d086db00ce0b4203fc751119d015614e80af052a0a74ac6842d08fe01fc31d863f01560a741c480d7005a06840a281c5037601543f582d0828b0a741c484150ae25e3414e802d2d3656340d082b281570204216829d005a5a6c0d0807f2b1a0aca03fc42d03960a7420282ed016501ee14e8335008601ec23f81452a32563c055953700fa01fc26b82ed06f505160e5833480f71d8414e833500f6131c35d407b803a1a6c0a2807b2a310cd619a83c3254653142b3972f13710f0e14e958d053a02bc2948761066a0a741c481450d761a0c31d832d015e0fdc23a81a10bee18f40e281bb08920f0c35782950fe10f0e2ee82d0866b0cd4b9881a10ec218ec216848908fe18f414e801d0f32005c35b867d0d061a0436c956305a10cd6b98847f0806101c14e83252b260a741878295011218a2168d69b05650af631d832c835f06bc213842520b106be924842b208d05f646c8334828b1cbc34e8734819f04ac7c480cf0ec2105c0a286bb2e5e1a6c209800f0032114c1f3414589863e22095c97921b210847f540cf819e3e24067829d2e62563414e84170492))) (q (ReplayFast.packedGroup 6 0x103c37985710a3a2394370833d2c9e27d468a831b021900a600a848b090a0a6407882930092130c23d854901b2066401482c505da5a6c060927f097211bc0d340c181b20ef40f791a102ba261a014c4850532122c14980150092066407884c308f6000414e80c10a5e07ec0f782f9174a2ee45df8b8b0a5a0dcc01441fb8a5a1484aa584468183121414c848b05260054024819901e2130c2a6847b04460c3c35b81fb055203040f78001053a2e945dc8bbf06ce5b82154c001053a07bc1e141fb800218942eb844b12ee13a20f7c4c711a90666000829d002636645178a33193e365c6ab8d9f04160f3c27b860f018a5abc40288091b4215b42c387ef10820c3c18d846927a634b467885c50b4a511415494328093129c07883d9002a0bac16283cd091611ec14c84c30a5a0124272846f0a5e0436000829d0331012611180f1002a0f6417580bf05da122c2618049090a14b414e82c5079a11ec14c800103de2d1430285210d1204342b88447033306642d1964e833323fc39c843b1cb50436b4d80bf053a03640fd81990492043439c8c7f2305129e25c801487b30f3400a82990002129a1e6c015052603c42458299090a1d8c35b84c3079a0cb425c96132e9d0f36187831b002a0a743b185db1cca1af428c96f109720c6c26680150cc611ec000852f098e0e6468a92612c9e10ec1ec859a843b048cae441a79066172c19884d1034e0872184c8e7079a23ea0e0c3b902163c1419981c10612138c15d46298416089a311c2e901d1187e14e8c7106da364a30ec63f0ecd186e61d811d19d100b601684988c330a2436242d785ae06b416a8ff085af0b4c16b901281ef03dc1e846138bd65da2301c36f272518060788a368b372e943b88bc2847b1a4c2cd823d256117fe2ff8aca87e74024136904687b30994661816f07b2408c81c880f0c960fca2ffcb5509fa2d6a2fcc5f904c900fe01f90fa8bef0e0c53a45e9813e09da23dc63d08f5170e29089b488f700b479484991e62005211dc5a7047503d61df8224811b08cc36a8d14810b0214046847a80f323fc03c80f5118e30ca0f1c4990eda170a0d1c1a303c5001e2c9816f000e51ca2f1c3b924c5135626a85448bc3072c9a140e7a646201c44a88030fa2202441c878f06da026ca6687550bde0fb407393e126f63fa43188609016e21fca9892b308b5177627e8dbc89ab0aec26a87268b8f05dc112410f855609bc08744e78b265a7a165c1b70b8d032632282cb0dca032226dc533028a0a741d4852d1a06149c68084e7053633821d4c4db203a0ea22e9cecf17ed173698495c5259916c63a486f928d9096e297825b063233a212dc52f064a3634162825b1ad915f642e8f5284b714bc0008b1d0d5a15f4a16835104b614cc6c7457d800214bc58e8ce9042a06ec0e780210fce14cc6c783750af9096e04f85f30dc6000400e83990a5e085409c89af0dde230c46088390fa649b422f827708620f5412281792b1a096a2bec09f000215f40d0852f027226bc6958ce904ca1a4c04f85f30dde22fc46188c1115a1e3c41c87d3151a038422f82790b1a06222bec6e307e215f22d1c8ff12d213fc005459dacf60c9a2c2c001003a237a2bfc055085d154625b905485e3130c17845418a665cc229bc5372d1d113e01a879680af08ac02b40218002186a008c01100410fd63aa844e86130214184435780820fd2118c20106ad07961058dfe832b07940ca41f183e208c20abc1f102ad049e0f8812689ab0a742a8419d8afe0672260c3ad0e0504de000813684630794335415783ca055a093c1e5024d005e118801687df026c59c85ed16790ea604d8afa856b027c0508ada844f3104b594025844e516c0ed802510d90ace9b994aa854f060c9c24013856a2f440098ba706de004c5d382a727262f2a009c3ef054e2f2c15a8bd100262f3414c8abd0bda183cbd4420786f2081c2f688a90e364622153c52f028a0a9c5db82b517a2004c5e6848b08fa2af43fd8bc4854f0ad45e88013179a0a9c29782b2854f0a9c55e8013179a0ad45e887470a5e051432885ed013650241f742a7854e12c41d4839d075a004c5e68485178a183415a8bd10e8e0d5c9849389100216d45e787630a422f243608541033e198c34686ba87530ad41b78bd0856b14b45e58013179a0ad45d387550a66051499184d510110da625c85a2856b004c1d442a785322e9a009c29b00262f2c5d39365101221cc5d3801317961d5c14e8abd041e152a00fc69d2e5e1d84b7880710cf6184c196401389820a7455e80bd174e004c5e7875112b612c2009c29d157a120c5e280bd00ce12245db8ba7041e0c6c15a8b8d0026007c1b4829517a2523c404880110824bc47b282a7084609142e542b5853a2af42418bc5017a019c2448bb7174e083c18d8b8d06d22f44a47880910022104978863d052a0a9c7b2824507d20ad21b4c29d157a083c298814506d215d4404878f2f09007e05e820f256e007c3c68bd1100e14c41d78369028913062418bc489470db404d8276816b107c05a42a7957a2ddc1538bc4802718f479484c109861674969863d0026126219fc3b9144d0336251833f04de09ac81e402180420204066457d8be602bc862456b81764f149df85618f0e1c5431b446f88de124c04585190a9e153400284108abf083c1048bb08ab3) (q (ReplayFast.packedGroup 6 0x3dbc594424f8a5a0c6c14d824e86230a743138da31aae233416d8956849f0a7412742f9852a0a7417c8cab0a663004572829b1922327c1888ca106da25642938ca286230a5417c8cab0a66300414d8c910906278c65242f9853a0a54572829b1922083c471836f10121e3c64f809f2726336c652848319410b6e0c9836f053a0a5429782db27262ca47d38ca485b70dbc1d68a028327064c0d3c0010931064e0d38db30a5e312c2968d9f1b82032c0c98d608197081406585cd06e21154a4641a78a42069c2938dc0834f069c6dc8529004a312a154c26d04d643420cfc14b0d2a067c32482f68087010ca9d4015802a345214cc4c3098a46140c4900704ca07f48a84189831211ecb4092368313430c23d92370312487c0008045295e28f20c4c29923020004a5780af0086068481d818904c90a6623d8a3d246d079e0b78264824f14dc16280e9058a14dc8c08265018e0b6409392390caa079ca41855a83cf0b6491c82c505320d140f383de85331b3c2b486612a821a3a0c4c59903110a4e8ba90b504de485212cc29d09260d0c0f14253a0de09bc8a3424f8a5e094a125c2e526f9085e215816f1ea507ee27f94de83c3027466d41938326069e0008b2a8327060c0d082032e0611c43d4878d27fa0a44653417f80022c4a096c3a303c103ce9e38c3281db027ca3540eb9ab23aa4a0240d98406083c61940d1817602f465040a78b1a16e204ac59709cd01268748a7a80530bec69740178c362eba00ac351011a2512000c015002e19f404a829d0052029c000829906221304404884101b2120402488c71b9210bc1f493d3052632ca04ac0a701a2231c14e801705320254014800117e2382c27b81fb1bf1034606c8481014e00a407680d10bde5b8484082931975034607680d90902029c14c80950052000414e85ef06ce034407540f186ce19e2076c8c7014d03660008299012a0c9c00b80ed005259ec5dd40a7853200a400080a7175e0254079861b053a362c23d8d6d09a617bc09680f120e1029e00080d90026000414c80d9053a2ec40798b61014e24e2079c533002d036606c820d05320a74aee84fd090236446b88d790bde5eaa06cc0170cfa005200bc017053200a4000829d01b20c4407988c700d235cc6b790e926a103ce6b68de1118e3774981822681b3036400b82991eb1036600b8299012a00a406c40eb89be33a206cd16b19c20dbc68440a78c1e0a4c5b940a5882e11bc124401783261ab423d80490052000414e80d9014a4c0c07880f301d60054149817f204e19841de821d0856029c12c842f0c56100c00b417f86123b9c2e587f509a103ae1878192817f093c19b40a7853202540148001053a2ef46af8dbd1b725b9431440a5918e029c29480a4814f0a7414c806908f602541cc8d1501e24314050824b1879029614e8299118e01a43b78029000202944cb84350d561204693860d0c6652dc44c820d02fe2eb2052c0290a6a064c356829908f60124000829d034e02940538351039a23545d88bb5175a0a4c988860f16e5029e0528217053211ec04a80490876123c096935a814b0a6404a80eb2b72029c05286f1017e18120d3c0290a6a03c4a7a84cd08f60124b4d8ee70c0213440d381cd0661069e213816f29f2295428241938052069c00a8663053a0aa40c9836f07ea0ec44cf880283270a6404a80150cc60aa40c98029053a33a46c58d8d06ea14fc2da8d5f090235dc306837a83270a6404a8001118e0b6c0c984fd1711064e46382db053200a4000829d09fa2ec4acf837b0902064a16dc299012a000414e8135176636441ba820d06f61c6cb2d42a985320b6c15488c71b290b6e14c809500520a747068d8f1a420d9c840829319990aa614c800109fa231c5da4279806a0f7200dc01b0a4e12d450e41abad0618c204ac0950d0e00520c9c60d1751025614c82a9000200a49cf82c5053a0be416d81931c1a31a46c583b31012200c41c87d1012a105c1e68ddc812b00a416282a900024e7c17c82db1dca064c14e8e0d18d2362c24983b31012523440187d110721eac014829d08c237740508aab279e025422e845f18ea1afc959419380520aa416d8ee505f200049cf81ab08c2064c61d8d8f09a635b43a395c1067a18cc3ba889911261afc3d588390fa2227404a81b108ba09e437792b30ab90cf630782931931064e01496b303261c6c14983e5199906ae01482a905b63b9417c8001273e0b1419e8417035630ec6c78d7709a635b43a3860d0c66226444988390fa20f0a19ec029092506ae14981aa85b70aa417c82db0496278c154800100524e7c17c82db04960fdc5b784fd063631ca125c29d0ede0004014939f0a964ddc436871b0c1e227419e824b05262ffa19ec29319390b6e17c82a905b60a7415482c5067a30f46c9945b10da35bc3e88835079b02841e1c45f18fe2aaa19ec6030c3e4e4a16dc4fb05b50be617c829d130613f418d89e685f300a414e930285b700a4000829d12d22dac5f893cb17610aa6149847b042e03c400a82ed05d6074451b422397be10ea0fdc001002a0c9c076967a8357064c0d541ef8c1a183c65f41a7853a260c50689e683333dd4a538672821b231c6f040c184ca05bc066404989860052014c48b002a11ec14980f104460a64242829d0092153426185db0052092427582db081a) (ReplayFast.packedGroup 6 0x171a2abc0011e79078e00081e281eb000407a41dd8002077200fc0010aad007600e801e856b000415a4695800240721f7c00107dd1a3e00e892489af000426b468b800257ca1d4c00107511136000844c8813000420444198002106207ec01d01f91a2600088108d07000486a405f8002017a340c0012a5119fe00087988b8300042e04161803a05822b2c0010ac919ee0008f0084bb000412e4679800244420e1c0010385071e00081c6833700040cd467180022bf2336c01d1ef119ae0008f48895b007425646618002240a328c01d14f1192e0008fb08c9300747a7438980020e22322c0011a6d190e00e89a48bf700042fd4641803a1a8a31cc0010f25172600085c88aeb00042ba4637803a24b2316c01d125118ae00094ca8c53000499842a180020a82112c001044918960008ac68c3f0004570461b8002244a30ac001121d18160008af48c03000458345e180022bda2eec00115f1176e0008af28baf000458045d580022aca015c01d005517360008b108b87000458745b980022ada2c1c01d0b0516c60008ae88b470004566459f80022b7a2cdc00115e116660008ae68b2f0004571458d80022baa2b8c001168515b60008b408ad3000455f455b80022c5a29ac001159514760008b528a330004597450580022aea281c001164513a60008b2889cf00045a344df80022cc2269c001161113060008b368973000459d44b580022c0a254c0011615129e0008b3289330004596449780022ac224ac00115dd122e0008afa890b0004567448180022b12238c001156911be0008ac888970004586444780022d6a21cc00115a110d60008aae883b000456d440f80022b62206c00116b1100e0008aec87db000455c43e580022c621ecc00116390f3e0008b1e879b000456b43bb80022b721cbc00109290d1600084968687000458a433d80022d5219bc00116950c460008b2085f3000459e42db80022d42160c00115fd0aae0008b4c853b0004561428180022d3a13fc00116350076000801c84af3454020416382de3f72099c14b095102bea878bb2812f14b42e14041808203341cb81628083025c8038f2f04ca0b6481f8041298a593c01c8256812f09fc0208133207a000405784990a62025c39c427f8c4e0104099810f012f276c1608001026640f480389111e2640cc81b84510e2501060998189200e1634000841704fe189c31f863b0a8211fc02a80af206a169402085bb11161f0463a90331222276a020d007008240fc16c81cb04c901061628133207a401c04b81890a06552c34592e70b3e40dc819845100820eea13fc41704af000405781a1026640f40c490070b1a025c0e5826504ae40fc26185332066279c29784b9260640e427e87a684af401c06b81888267025c000863d04fe3cc4099409788f6000404b82650bc2276a04bd00708f640f43568189000200f44ed90151222169c819964f1ed617bc04b41a980022e6c24b410f8072064a075c09b028901e6155810f035100e614a80790a5e03ac14e8039118e2ca201cc0eb068a0a7417c80eb00720d4416d88090f1e01e49e2809f060204e4ba6841c81a3424c8a9826f239501e603c803905f203ac1d6829d12ae03442ea88c70871034607583ad07320a744ab82f909060f3201cc07901d6095c01c807905f203ac1d6863d0c4e062406880e913b6099419780310622037e2c685872305034614e82f901d60b6c40187d1031200e40488079048a09dc139858701a202bc299833c81a3091414e82f901d60eb416d880125e220243c781890122189c10780d10176037c1a1828081a30244075833701a2120c1a2c8c719490cde07582f900fe32a216dca73075e083c59640398c7a00e451b4257875a5b942998256807301e407583ad204e0b6c12b8189066e163401c81890b1a03ac1d682f90c4e3f8c847834380660c4219bc63d0312189c19b42dba04e01e407583ad0c7a189c29996e503120b6c19bc299234200ec8bd920d22a10b6e07583ad2dca0624122858d05b600e601c826f0c7a062407583ad05f2189c81e91bf06233d4c525816921bd0b6e0c4858d01d6189c7f1908f006629242b595a480f30cdc37180eb075a0a74313831109060b6c03c4311866e03ac1d6874b06de0ec440488410dc60a74249829506860344a11831086872c8c5928ae5280a1484593433785f203ac14e833709060a541a1834512ae0f361e68b23165a2b4c3a883ed0a462c9a1e6c20f01a2233c07187510f1a31341e1c8072ce50d1619b8343052a0be4075829d12822cbc6e18c4f1956026c7bf4343852a120c17c80eb053a14c45978dc31b4603443a8809f119d0cde19b829505f203ac1d685d5053a0d0c6248b29013610e21a1c8c701d50cde29982f90632370c2ee8bc281d70cdc14d80eb18660a745898d57013a359406c82f91ac623fc2f985b10c2a14846af40eb866e0a6c14e8b1301b235940758d5f052a0d0c64840eb85360a7458980d909060a546ab8c91013e03ac2928d5c81b3084406c852f1abd0cf659185f3165d0cde14d852d052a324417c829d1626357c2ea8d570176027c93942f98ec2093c14e82f905360c6c19281c3067a14cc33e82572dea10d41d79395066d0cf614e81c32dca0cf45898d5f1aca0d0e6ab80bb01d90cf614e83af118e20243c78b291ede367219bca032726))))) (q (q (q (ReplayFast.packedGroup 6 0x93c2418ce2849f1784012852f1822093c67081e10f0e217c2908a86804b093c67785e119d204a40128c10849f14b4674812908d2337c12782ca88d333a42f084ab1d410b2e2a481291822178423f8ce119c6027405e9272849f1d241658cef01df337c2938017882e17846708c11013a080c673801708fe338c05e843301de0bd48fc824f08ba05a42c8935f0a1a218c42f883f10d611a438a93a0802f304467381830a9200b42f08ce1013a33ac1a3875325da234c1a88147026a005c26b8369a59e056c1fe836909c9135e2778ce4802f005c608449d8a5a0f5e1a38ce119ce33ac67783d718ee1784bb98c11013e1b042f589b31dd6091424e854904224c2ca35937708da5da402481a710d621b40ed80b9016e1824305927d0b12105c42f87d1106a143c21e82750a12117a24ec52f19d10f5e2f097731822027ca13849d04b608245c4434799c217846758ce719c60f5c41d889109ae0d1c67744d78bc2339c6758ce119c60f5c41d886b26ce33a442187910a620784608439f817a3f62094c533073e02441ab8cdf027233a433585e119de4fec438878d2956338c23f8ceb00d201243318ce90cd64fec436883510d6217c2f0852919ce338407685f303b6117c094936a873f33a4335942d06a214cc677852919ce0e7c67042b399d213ec5c4401599d6068426b8cdf034233a42f0855507d23044674802d0bc2026c1598ce307fa339427781350cfa00549e342b385663a8a26bcceb0bc2135c25581350b6a33a43358e9519c1135e26b8c108acf304467485e10aab4d6467744d799de33ac67493590bc10b2e2f0874f0e9204d42558cee849f2e2427e84f1026a007467240178a92093c00b8ceb1712135c1a8814709fa04d2127c01703fa04741f68025176907f65c485e119de026c9ac946f19d613ec671847f19bd03ae842908920be3f740fe907480e314cc02d405d80ba12ac2968039034d017633e801b1c9e1a6c038847f085a0a8433c87c907c24d1202dc09f01d5006e18d81470956006c299838f0cfa1d6402e803900b5017623f805b88f60a8433c82510d1d006e255867d0636093c7278147085e54dc02d805d0596006a127c493049e0e5a00dc1470cfa393c03889c5085e006ca9b44ab89560c9400981471bfa14b420b81a7013e033a1aec71b06b912ae28984170955144e27d854102d214cc29680cf0a17027c32544d789ae278c273d3c70bc1135e2eb8ce909ab1d5402541478cfa11ec0a344ab8a5a069a0cfc09b0ea6067a248c63d13d111de47c824083c3080c0f044758b2a5a52236c74924e9119623d8a3688971ac428940d9841e0362209c63d0bed103631e8a7486e30bdc2aa41f386e207ca055c6b70155102e26a847687df00b453b439381420fba17fc2dd05fd0d5e20b82590a5e069a12cc139275e00e42978357039e1a1414a8393204e26c412c4393805a0ae21abc13906ae019c2484357863204e410a8357285a15040dd8005072605540ad84130ace15cc6a292a315390e4e1ab942d0a5e124c23a86f086af04e424883570a5e124c30b840b05a10d5e31382498492043a15ec63f0579044698d8110869310ac1de43378a5a2ed217bc5c90e560d5c26b42b5822e1922016c63d0059097615a8145013612e20f2cda1013e12620cfc8d303b649ca0a6c2252d8e07fa093c1270902079412e819f0ec20c840a6833709d10536093848104ba07940cf972f09ce053423f856d0ec2175c19e83d90386524440288010fde4bc435d8bef13121a34254829505ee53442c682a30b9a37341228348833f0cf426085f30bae0dd431e851d0cd248ec1dc83911bfa0c9c03c8333033d0cdeb7a84f509cd098e1dc804084bb09740f2c1270902175c299840f023a0792093c1270a66175c093829b07b20d9c20785c9075e20243d582178a4e13049c682aa83cb0a6c1ec85d706ce103c2e483af10121eac0d880010981049e2eb833d06ea049c14d83d907320c943a583b10a3a200c33481e4824f049c192851c824f09742eb833d06ea18f43138669247617c48c281f9046a098c07491df04ca049c8e08217008109762eb833d06ea0a6c1ec874b0762200c44e86630bae0cf41ba84c10be61bba120c29922f5079644e91730a520aaa0cfc4810a3a13dcb3d84e6833b0a6c1e741739ea642620a5c63d0c4e13442e5857d061104ee7ed90611ea641ba090c4170d62035c09a81211fb904be66a81230e25030e09785ff025e14d422384ff0a32030c244840c818704bc29a8447089612ac188835104ba07944028843116613fc27b852105b6146423e85710fde57ac3d088011012052c105875111361a4c1d0860d036a067c36480c30d6a04ec18887510b1e18ba09dc52105b61b3428c847d0ae218340ce861b0c2a49a40b98051027616ac232419d88660be209dc6c90f5e1ecc411877b25960904a03850b08d9030e29082db0a3211f42b8861b0c2a169c2d987af1046030c17c412f825e08547db412f8632111c351833d09de0cdcb06815b06220d44a3e88090f56114ca5f901907760e4c08c813b025e37ec16d819d0bcd1a8e18c8a188957111c1a8880b07720c446ff947d040a0cf429783ba86af083c207403f89560d5c01f469f858e44722e0c1c327260ebcb3488090f1e1702000c00114b500b6000802c8bff00042ff45c78002) (q (ReplayFast.packedGroup 6 0x18f429d829b06322852055c2590536016c313810f027a14bc24983011512185c18d80670a6e5cbc0558128827b016c0918295204e189c08780a5010604a202dc627021e18f482c813d029e1084929805b09060174009806502de13fc27a91470972129c264972c80bb0174110849f2dbd016e31e813d0c4e043c14d814f00b643b40338e6104b20c0202dd0592356016c262914680b7000c0b7801306320d5c192830d05ee0ea412e82d9047a016c269414f8c7a189c0d7810e827b18f482c8627021e06bc2618125098a1f82092c16f0c7a46ac92f809505b215740ae87bf0f3a04940d0809d2e6243b209bd27f025318f42e540fd8a7626c42e5407d885e0922035cdfd031210bc31e8ed5010601f4035812304be47a203ecdfd1cc20a6c168818f1daa15044ff834d0e5e1c9439883e10cd901be31e81371daa0b44730857b071215046fe80450106063c03e81cb0536062414a81290632085407e806f0fe2123a09bd0d900a619dc26741298bf205bc018801302462322072d56b1106222c3b587c129d24b2c11c900081271c341cc406388aa1d7a02ec05d00c6024c07284c508f60072072c13701d1024e03184c50149018e29680630a5e3b1a031c4c5063e017409e80e902ea088429780630a5a29f2031c47b087614f451b405d827a14842968063064a0174297811901260c7c0a280030462118c2f283b710121eac09480e51bae599c6f24129a3f63762072c5b508c608c400183b7100e225440288ad0c6a3f3c38f8a8d1bb6060c1c993d4812714bc0a2848b1a0a342403ad7731a01018e192805d02320c7c0c9852f00c605140019323100a1fa46788da10302060c6a08d9b0a46368c7c582a307325d22031c003028a064c28188f30eaa26a202ec13d098a0a6c29780390a5a1794763964e803b0d2410e4003803a14b40018d6900ba35c403a806309120072031c01d00c612c203ac4f31aad018e1f881a11ae6017400183431cc201a41bc809b218a0e6418c8e2480bb018c02e8d57003a12241504063800635a402e8d57003a0c3c694869702a60e841a182951ade018c6b38325017a1834009820900ea35cc2318069287e0a340a286c1074d01d600e83430a62148c0a284e11ad5018e23e801c80bb0c940018d6909ea004a001c003003a4ab424d8075028a0d0c290852d1ad635cc0c1946310ce1eb4b814003803a14bc00e852d003a14846b5805d1ade12246ab814f1926120c6b38611028a08c41a180bb1a5235cc03186c11ae2000c3c6883f01ca10849e9405d80ba14b400e405d828a01740948063828a35ac0c18343029e324c05d8d29063600542f2826903c5017600e8d7111d634a4349862708c635cc0a78c930c1e0e8400e86c1047e000c0da85b50f1a01740318d5680bb0d0c05e83a11416283c1188183256e038c0e481ed005e024c0a8805c829f01d40a2801d052a35bc1a181291ad614b4bb98d728253148400e40758a5e0072031c47d1acd00761a1812900c611fc6b380bd1ada084403a8d71052a324c308814f2d720074b97869d1ae6598c1f4961e829f01d41928d7080eb1ab47ae926702b64b5c0a28d6d0e9e018c14a8c93274204a40b4806308fe359c1a18d6d082e08445058a0f10de21ac43887ef25e220ec3c68dcd050a4f4c95b94ab00ea01442d5802f07a201b43be876b24f20c9418c94e7048635c400a869110f5018e09480ef00c6324c6b68d6f0ea60d0c108814f153e056c2298145068a0ff4bcf87c90bce152c24d84311ad63804435414f864a03be6b68d6f0ea60d0c1088f5d029e152c99e887703b603ba0a7c01302de35b4b5c869d02525b546b78069029e0fa421784b72e9d053e34e8d6d0ea604a4016834313a2359c1fe961b085e12fc8a04129834e04a41a18d57029e01940f1c3250025053e09482951ada355c033802d019a13444d881e309da1a746b44129952635b2077c01300c6324c1a18d6d04223d74b5c84fb0d3a355c07780bd1ace0ff43e4949729ea3baa077c1ed061e34a2031c27b054101760a783d0802b178402e8c11002a11840128ceb017a33841a3809d0a4233a43a9927280bb005423080250a520d1a00acce30252093c23e81fd002a30440778b89049e105c35685e100c60174677406399c2178404f802519d617bc3358ce90dc64c2c23694b707ae21b4031939d1d2a182c3e8940f06a2123c3bb8274802b00540a38351004a33ac2738ce8802b33a40128ceb0bc233bca2d886d106a33842f5809d08ba10c400a87c8849f009467585e119be12ac12780ef0ace178466f84ab004a14841eb424f85660094290849c83fb0094150412999c604a409a824f171213f40fe424f8252009467581350e9a03bc23e8ce909de33941fe815b2f3e179c24d801706e107f623e8ce8825304d466f84ff17123384077813519be009467585b51822178404e802519d639842f7847b21d903be2978128804b009412780ef19c611fc15940ef81de07f42998cee83fb178405e8ce1049e33a42f080251712082407640ef849e33a40128b890bc207f428980ee83fb093c6748c11004a07f2159c2b319bd093e2f08025171208242448cdf00ca120c31d8ce319c213d495b8ce50f0e1e2442f92eb049e12acb968cef0ade14bc608809d150e348c36f8cd6849f00945c4848919be13fc09a4025804a) (ReplayFast.packedGroup 6 0x26c410a85ac826f04a407880ad00de11fc01c8483052a12ac2998c07013e31ac05d807e825303c4056803d09060cf4299840e81e302b423f803901e213ec27684f9025204dc299841c826f19f429989c5064a2d9a094c03d0a6a0486192844681e301bc23f8039001218f404f842b01e10406154907c81e31d5c10980e10f1a201c1da842506a20fcc0668ed513b502b64f181a11cc201bc01e847f0072120c14a80090c7a02b419e80a101ca10ac15c80cd140a0e0c199870d098a06cc2eb40e588fe39847c48038815b0684730803d08fe00e42418295053618f428580ad1dca039466640ad890606842858e6108fe00e414a863d095602b43a88ccb06da03962b580b3848a0ae2056c29b090606840568351185a03c4343840c815b120c0d0850b05361724688406f89060a5414d8003015a051403782f702a61e341e1406f88fe120c01c803d00de02cc19284f9097102ce14d80030eae084c0568145007a11fc01c8295001202cc25583b709f220242158359196d02ce7c18cb8815b11fc2418039007a0964037c01309f613046f084ab2bfd00f623f803909060a5414d803d000601bc0e18013076620243c784fb09820d94659406f853600f4001874b090611fc14a825905ee05141db93f700dd00f623f8039001210ac2f9847f007218f40d785f30c7a00f404f8fed1daa01c66fe89da807b120c14d803d07b20dbc2f9863d015a01046fe8fed00e20002056c00908fe029e2158038811710ac808403d8be611fc01c80090c7a189c27c842b035e404426184c520ba3ff416c803d0aba02b40534071890611fc12c803900e2231c2408127063613fc28e40718536120c23f803907b213ec1f640639bfa134202dc35100c64bac436805a80c70d449c98e170a4e09fa02dd3930a961d3c0ce867d2e5e0f94278832507d9014e01283990e1a02cc1cc80530e1a05a473084c524c2105c0a54053824a005c21740258536122411280250c760a6c1cc838f08f21a6434d870d0daa11fc31f82950166005c029834f05fa1a2c224405388fe022c1f08490804b0a6c094863d00120e64386885d1cc2105c19382f300b5005e3ad829513620af431d8195024a11fc93f835100c61a7417f84c5096e147c7309261082e189c00486ad0b7e222442d88830ed619f418d83250c7a217414a848908fe005c2838053075200942e0864480a7498433e86ad1e8a06cc0af810102de01c48364017882e231c00b8f450366169402995c724dd018e14a81251cc2122423f841706a2002431e862700c60b141c185270d0e0c64262885d044a4984182870f099a03940908a9513e61ac400090dc82430514001857513c601be404878f02a5018e09292dd025205a4262870d1cc24984004863d0c4e2174031806f013e1a547a289150365018e7308489082e051400184db13c6018c6ef406fa4c2105c09d812102e601ba094c29513620af4122848906a20c9c3548113052a122414789e50bf6027c2b54125885a11fc2448125052a26c40ca8683057a07540ff822502ee0c9418685af143904961ca839906760ce414a848908fe1a0c15e81d5063203d40ff40fd8986052a07bd08d059a418206ec6b103f102ae7f7959520b901de6f084c1043e065a037cfdd01ae3fba035c39904ad016e31e862700b5018e930863d0012217431381b30cde3d4c358909904de456202dc3091496134202bc17d005f09bc0d740098012016c02a806a8013016c23f812924fe002409280ab082e18f4313829b052a5a6c01d853b01fa38fc1ed8813111a00bc876908521c2559c2e282c50bea1b8c9be8293059a0734837402f80b6105c1ed8813111a203c40d83c50536000c23f812924fe18f4313802f2356403c8aa919f0456569c02880770b8a018c796848d0ed217d40c381490d4100be02d841707b620643c1880f078a0a6c001839d0c7a14e429d847f025249fc114826f24ae473482c80771452014447680dd0ed2036c1d781490c7e18ec40481d705fe03fc1494009815618f4094853b052a26c401790851fd6015c00480731d365e3412a8329070a0e04199829300de43bc2b7954a80df2ab41678fb880af18f40178feb212a01448428033045243b402d847f025249fc87085c50792237414a853b1362105c216863f0c76436403782ff0efa0a4c93c80570ed20abc121402f8c7a0a54094853b1362016c23f927f082e04dc1378151233e455401783c900ee08ac028842d0c7e18ec8cb82ff052603dc8808829097e469209bc63d00b611fc094927f24ae01dc31e9059239a014402d847f025249fc92b83c9235600cc11482950a7626c405584170c7e18ec17f829301ee07348a340f782de03da092c0ab00b611fc31e812924fe048c828821d0a7607348a384c3024902ae02d847f0c7a122405581450252091414d82950a720bdc00183af101220043c792f102a6053c04d93fd295632b2055c0ab00b6122431e812321da027c00080a1118e0a6c21c40ab80b611fc09b405b80b60a540558e61027a048c813812882bb051c68a413d81560a5414d8003028a04f41b68145000608141d788090f1e4e4c0a9c4c11966192c9e241518a2e403a09ec0ab028a0a6c00182051cc20a54313810f0c7a120c1b685cb075e091440092f1027a004c0a7809b00ca3faa0a7c5991b9a137a09ec0ab1cc2))) (q (ReplayFast.packedGroup 6 0x27ec36a8411001e0064222401b8a8218f400d803900ae3e2200dc295007a006c2a0803b07d2007400b84170912009412288c72cd232cc0568dc8804b002431e86271dce4834184401b8a820a5431d863d00360af41e584790df633fa00dc6270c7e18ec14a803d003a0094087842d0912150400b829b0c7a075402d801b25ae0c641868053046615141118a368037027c00d805d119e01fc3ab8d5102d6332a02ec0bd0176512cb3484fd16f1016e2a0803b0c4e043c244863d003a027c46e803d0536002429983ef00a6033443e8f7d1ea617f446a4025882e14b4249401d807a0a5431d863f053618f402d8025091200e473082b9204e01bc033807113f611e436a84eb08221a74354800f00ba00741938a13082501c631e8025091200e402d8e6100121964095842b083e09bc82740678c7a0094244803900b6398415c8245007a0a54004859909be0314033406f80b60a6c31c801700de0ec453985750e960482037c63d004a122401c805b1cc20ae4122803d052a0a6c40488011006210497887d100e2053c1cc83050636030c24383cd1b9a168a012c05b004a005c01e8295053615b42c6840f018a01bc6e68245014e0cf498488091082049c0388319060a0cfc24084a902660aaa053c025007a15b414a858d0536005c02d806f1b9a0914b4985cd0c7a150451b8383024d01be207836d05ee1f7497887ab10024c2410b833c80b714cc14a805b019e202442080a7016a01bc17c859b280a149416d40b5814e016c0678809108201c440092f1004a0a542c696930b9a0e04093406f814e016c0678809108201c440092f1002e0a5431e8489007201bc2f98d1f1e560ae41228dcd0a4a16c2037c03d052a16640a793d3048a01ba053c025007a02d2038c05b004a00f40048627008201c406893d3014e15b2068c00900b6010401282950b1a029e24480a6819f0094067852f0679033e9088016816b14bc2b6407192c228ec120405b804a005c01e8295001218f41b7833d0ae2166c24480c50072016c033c41f0159016e133825f0115009600b802500b321dc4059364804b005c3ab82130a95005e01e829b002e00946bd852d002e00f414d80251af614cc14d8003007a005c2ad809f052a325405d8d7714221e249758493004a35ec31e8c372bd249cc69c874f1af2051c15b8052804b0a6c01e8295002e32542ad80bb0006027c0128d770c5651aa012c29b000617cc01e80170ab6027c31e84891ab214bc73087cf1fd9005e14d8003052a002402d87870f1220ec41a80250b2e027c05e80171932122401c8059192e10cc233841b05ea116c5ff85f30a62327202cc2950536009400b8c99091200e402d87890fa2000c31e8059057214947304059848a14942918bff090e327200bc295053600942cb800300b61e344388787107600f42a48493154218f414a829b0b2e027c10880bd28d632742a088dd082e0024313956b110649e495a8309204e21f484b80d10866114464b90910a56005a012c05b0f0e20ec978829b000600f430880c52d260a0c142940527a6505c122843100de124c02c83d9004a019c0e34059807a01bc24984170f161fbc14d8003013e01c4108946b00b2150469f8d891bfa213202cc417001218f431388dd2ad6222440b80592342537c773405980b200242d384170c4e18f446e956b11061dac1fc88890f02134419a84f11ea623b493084bf210501c602c80090b4e0a6c31e86271a76361442689c11bfa0a8c46e956b11061dac93c83f9288a090a037c0090c7a122401c842300e20ae202dc29b00060a54004863d0c4e01bc02d809f017a078466d80e1041202d446e80cf01ca108c0878489175e096c61d40e5801218f431393d3015a210c12287df057220cc142810f1ea610b401d40cf96e6096c5ff40ad8c2202b49e940b580de016c14d8003013e336c730825b0a5e070a02dc29b07b2155c2448039052a0a6c2cb80c50c22002431e82b9048a016c14140ada7da0a0a037c29b000600f42a48493087e009417b81c3064a114c1e784ef07c9009614d802500ce21ac2a5874f064a0f3a033c2950536165c06286110c7618fc978883b2d260a0ca0294170b86091413f8431279227042888115061a047a012c29b07da13f414a829b0b2e105c00486270b7e220c3b583cf004a21ac978883b050a26149e9402585364fec188831b028e14cc012405b816a1f7201ec0ad00de00f423f803909060a5414d863d00ce0ae406783d9062203c429982f70872028402d840d09860392078d02708fe18f4502801c819f18f423f803905360a54241803d00de02b403382b9013e033c5028f88819f0a54056829b090603c464c847f007218f401e806f00ce033c04f82b9048a002429982f718764ff43c492eb0fa20fbc2348eb304e604a421580cd0e1a02aa094c2d9036103c623f8039053618f414a8483007a01bc0568067019e12ac04f80090856567c27c82b91f1203347ee85330632326c61f8a0506a20ccc23480bb21960b3432b40cf813e32746c780bb042228443c3878d25e221c42a58715275a0ae2033c54100ce363c27c8d94815b01bc01e8483052a03c40948137199a027c05d80ad00ce01fc70740ad815a120c01e80f1026e31b40378129052a33340b58d530322027c23f80390c7e002431e842b0572033c0958453019a) (q (ReplayFast.packedGroup 6 0x8606d822526ce08443a99411030a008468483ab002a45ac29981e0844b122c0c2c0db0042041410b8601028e04d427c85dd030a126c27e86710baa5e7c1fe8030830b008406d81050c02061416082210a661212110c35d1271061601080db020a149c30041058ea608449b397a92ed2027c93a886f10d621b443b94110e3e1c6c306860b0c1249cc3fb885f0fa220d40ed81df016e02e493e845d08be0f24214858b041a084c2878441145a20c441781bb0f5e0ac40c281050c99084e4a6942b08810836114822d04e904162c58429079208343e081bb2a6209d4116832b001a084c220882d1036223c40784750f360412109c50f087a227c23a420d9062229c22084750a1d06ee3e687c1049a54c413a402181b61d4c2f68021042206ec9b3939d2f525da4024886d28220d8c30485890fa220d41d5809f08da03b422f80b724fa10a4106887f04e908363e5824c8377036c010801506de4e72010c5ed01b6008400a821307ed008606d8217040e121410685d5064619c401081bb2859008668d80210ac5083606d85ed02d2083427e8645009204d433187652de9087e1488b70842f0ee41a880db2726005206dc0db0bae087c11080150266083c46296af100618343e88d0d1dd609142518c1b042e09dc1b785331a41085e10b85d68443087c06d85d707720c7c1908291172204d463e82090e9a534ca04889101224bc49fa8464843f036c2f78d02842f027c68140cb8916032c160420580e207de29680bb0c1e09ec0bb8133064204d43a690e3287a22449789313288e09140fb81fd075233045af41fd86fa06942bd846483ef2e1c1a98cd883db4de4302401f8a5e007a0f1d4bd00a2264a0f0c36d028907762809156805307dc01441d78a6a17b409541c9821e14640778dbd0a5e313c0a184d51ac9071e13d81328287050c18f8bc28287072423d8519038e313c47f809b03ae0c6c67d8399028603a40a490c483af071c0eb85190392043c6b28c4f02d20c9c16280e71b45075e28c8c4f013607240878d650eaa03bc6de830519f604749ea81830a4236da0e4c29119560c8428c80bb021e183c10486d7055a368a0e3c0ef0a5e36f2077c54900e1002600480ee835300240d441b5801207720d8c0090ba5069e0048558833b00242af419780120fd20cac00913cd064e004844c831f0024204418780120bba0bbc00911d105ce004868882d700241d2415f80121a020aec0090ac9054e0048ed2829f002433c414b80121982034c00900d105260048738827b00245f1413b80124c0a09bc0090c5104ce00482a082570024312412980123072093c009174104960048b8082430024687411f80122f6208ac00917ed03f60048df881e300245f840e5801212d206fc0091725036e0048d1c81a300245b540cf8012333a062c0090805030e0048c8a816b002469240ad80123322053c0091811028e0048bea81330024705407f80122ec203ec00918e101de004839680e300240d3406f801232d2033c0091a09018e0048ddc80bb00245fc405b8012334202bc0091a31015600494f50cf25b2c33d405380a21f1201ec16f08562d8a01cc6e5031100c60048344803b0b1c2ec401b921a028c8e54017a126425c2289090801f0d440ae40018002192a004c00f0012122401c80170256002400e809f013612c200bcf850013015400d8417001e005c00e820f001218f4313805700fa00c451b830910660d4402883af101220043c792f1007a1ab42df888311121dac93c878111465d4ca5e87c51b9a4f141988261097e3bea01ec017003a083c31e8055006228dc1a883af10121e3c14a803d0036015c007829b00b60c64029863d05360a5401e8017003a003c00d805500ae189c03e8031041e28dc1a883af10121e3c02d8169082e04e493080fc80b728dc107805d01c6027c009811302de4a0c4e683308063006c02a80570c4e003c03e8417001218f47308dfd03960cbc2fc816f00623d4c261885c80af015431e806313b5015600d80551daa15fa02ac295002e0074107803d00aa015c1a883af10121e3c07188c72cd1015e31e8055048a006c20b80cd0c7a237400e80170012189c43e95a501764f142b088ce80ab189c007807d048a006c20b8017003a083c01e8295001218f404f809b0132051402a80db00ae50b4009816f00b60dbc1b3826b04e2440c8cc84c90b4a21740fc85bb0d624594443405b82da18f431380c10532037c1d784c90c9e201440081f92b4a292c3f792f10c8e515c1414057848a005c00e820f007a0a541a88247075d015610780cd06a20ebc404878f256e2194656401b807a124a007c017003a083c004863d001e00e400d802506a20ebc404878f085611ac15c40258856276a00dc03d001e0a54341801b0fd60af43fe83de803700f414a800f007218fc004863d003226742a78492803310ac066400f801e007400b803d052a0a6c004841709120154216803b0032409c341805703aa009400d868502490096122802480af0a5401e8019204e091402a842d0076122420b800f003a005c00482bd1362006c012c8c700ed006e31e8627013e468421d887d06ce194a00cc055085a00ec20b863d09a218f451b83512d36005c00e820f0012189c1d78809004a0c243c7809f278a5692007c5410c7a006c2168039057210b401e82950c7e) (ReplayFast.packedGroup 6 0x14b402e85f30042027c1908133033a01fc1d9836f1012200c3c787d119b609dc08f82451dd5007e010802300ae17bc025801f16c22ebc03d8336803f008c00f85ef0042015c0368bf316d201ec5fa83b9028d01ee3a3837900eb257444c88c3272d01b6011801f0bde015c010832116da01d43a396db00f5012e2f780571cc2008404f83ad041e1d54a04804b0a5a0fc44b496e92d6606ac8628609072a0ca440187d100da02cc13b404b8eaa008402b802300962da200fc5ef0042015c04f80230e9a007c050852d127e250c5b480712756256c20b927d03b602dc05c80e707a2046c9ea40a18bde007c1d680571cc2008404f83f112d2431405a8394803f1d3401080570046028400f8b6929e2032a00fc0571cc2008404f852d07e2007c1dc809d2189007e296874d00422dbca78801e81431d3402b802100462d845d7852d176a5b6c2908bac80af008c02b85330a5e028205ac329026609ec3a68021118a201c44a86330c6218242da806d841e2024401878f0fa20384071927d016e02e4036877d0efe4a3c3dd824d04ee09d41b38896814317bc0e18baf07ee2fd202bc52f00ae008c05040578046015c29280b501970a445bf40b580424de44658b9f11225d0441e405782be015c010829116fa4de44658b9d11224bc41899313048a07f202bc0570e9a17bc010809f00461b0414880b5013a24f4988883711862304307878f112a0384318842908fa2dd205ac6c10e9a17bc5bf83a30c1e4c4414683750d2600541818b9680af008c02b852f014314cc5fa407b8a422fb202bc52f0046015c03d83510bde070c5d7948d0a522fa203dc29107160df419083e680af008c02b8291064201d403d809d86ea020e189801480f72e0c5f9860f0a4a4c445f640578bde008404f802300ae005403d852f06ea1d1c010893f1286070c5d780712d6622ec52084170e36182c30482372866199c51f407b804601ea02bc02300ae01ee03a81470a5e2fd203acbfb0a5a2fca02bc5ef0046008418d8bf31766083c1b7948d0a4a2fb2011c021013e00842f7829f00ae008c09980750a662e1203ac0210bde0a7c490891d04224fecbb580ed115211b4024886d1d2a4e7400a80b70c1618242c487d106c60c5c0dd8b830cca1eca02bc549006217bc02b80ef07fa1f24218802126ce21b441a845b07aa10ba02bc02300ae01d42998be680eb180c1488baa80af0084077805710a209f202bc021082e015a033c0830ba1015e2f78c1f04221d4c9b38e9524ea49ccbd4886d03be02dc05c927d0e3e182c30487d1106a083422f845d0b16084c218807b09b1008e2f78021013e00840119359278e0dcc08240238a9201c40188021053e2d7448b841708c208443a993671d2a49d4bd4927310de21b438f860b0c12077c05b80b924fa214c41a845f08ba162c21882130f920fa41fe84d916cd00860958023086a015c14e818300260084240819b0ea64c2c43692eb106a02842f782211d2a234c6d7845f0b1603e41b98e1900e100862968535004204ac1f6802300ae0a7421a81f326110086296853503ae04ac3a38023086a0de402b829d28b2230444a802080af148402b85270a69015e01184350902081c095402380460c8402b402380b204ac29784810ea6008c00a846f0a6614d433480130bd614a414e86c1123e29ec8b0856903a6230c3ff94b926d610c42fd849b07fa586c27287370615016629780708043232c010405787da14cc29a852f0902008c18e8014804714bc2408023071a0e1c29a860307d9008e01185330a69008e0a0812b002612043a985ef0c060fb410c831708de13e4282802306c616e418181910e8211c4294857b07120e84349829d0dba1b04146860d0c1e15a424b87c901aa0ff40b3843680471204095860307da14a414e93110c1e00861488496803f0a445c24015819601d40108023002a0c8409a801f01be082402b812108fa13fc087405780ea019c02c8021003e11840af81290a42027402b88d110c61e3466d4075804202d400f805901b6148403a40b581b6008405a8023002a148423e8321026a01643a2801f0bd60394b6d8d0a81cb007c06d809d00b2080c1cf40db804202d401180150a4214bc23e8321026a01640a28c171832247c35896d0816b008c00a801f004202d41d580cb03ed02d60118015003e032c10280b5052201640118015064204d400f8c790b6a019473d809f2f35032e011831f002902d600f82050046087c00a4059804214bc0108023002a0c8409a852d016a1d3400f8c210406026c1488c812c5a5022011c0210a5a0fc41d68023004214b468a839902ee0ea473090c4804714bc010401f803e0084190852d0a5e121400a86010a42032a00fc01f00460394010852d0c020a442cf860f0eea1b0402c4023803e04d41a8829100460e8c2cf40238042039429686010e8e0a44183859f0bb6183c46581ed0d26225401181bf0d820b0202cc5210581007e07280210a5a180400a85ed06de007c113402181b6085c01081e1002a016427e8135028e180c05a40598042037c0f080150042039406d8059064a04d202cc0590309078601080db064204d427e831f01bd06163a789ca8043078410b8185028e00842f78a1683c3078410b8185028e00842f7802d19e200c41b486a483c3085c0c28147026a13e406d4185ac5a)))) (q (q (ReplayFast.packedGroup 6 0xdcc1bc8015064201b403e409d815a17bc659408382363264024804b005a02e40a081310a6613142948015034a32cca7a8ccd06ea10ea03dcccb020a01ea03ecccd00f7045408e404981da0c4c0418049013a01ec00a807d060e321203ec32119a633342cd8209054a57ac3f9852f0f5601f4afb9386810701ec190852d1996027418383130772320c00a82a506b657ac13181890fda05bc358962a80f705a419080fd016e0472024c049064201ea03ac075196501ee371807b060e0c4c0ec40498642012203dc09d064201ec06280cf04121d14037809f0be64edc29780a680f7027404186c300f60c84017847d09ba1dd203dc5ed0e8e027404181690a5e1484a6488c311821eac44a80c300f611f40808c050c6504060c097028187168c2cc80992bf101ee27f8c012ee601ea041c35f010502760ae8c8d02020454644811f0266040464780c30c3e027403a8c8682030574646852d0202322208fc52f17f904760248cd2820b04cc18f80b7820202dc2998c0a816f02dc5c180cf020a005408e819e820b040416280b70dc6033c65b85ef0209046e1d68132822b012407e8c9d016e13f45c284ef198a0c640ad801525ae590c98640ed863e008a024c049016f125409984fd063e0082024c101019e045465b802f082e17b41088613296e4c2c04f80ed08da4e7402486090c1621b405b83630b1216f43e881bb11150456080976b019d040609980fd863e13f401140f98a5a32ac23e8cbe81e71d343a2805a81e319040b040e7a31e07748d540e5800604ca03bc077008103661f58fcc80eb1d1c2f58074810f11ec0c48041010e431206ac70500290016002841480fb30341dd807d22d2051430780bb04120ab204cc20304020082043c47b010d02060f191c0803300643398bf4803317b401180fd09ee0262001c08100320a44001802f09fe035406c80e18632008a06cc0e708f6109c71f84c3057203649be813725b9036600a84c51e7d03560018291005e13fc215802306320d5c070806a81471c3412540819bfa0062012d64f08f603640d74019800611ec06a800308f6028c0c4801901020092051c00308f603940d78ed501450396001826d02fa3b5423d80251479038e23d912521ee09bc83240df88f637b48d640d984da05f2001c291000603641b781c90a5a04dc463813e81b3000c07088ff01b2149403840d98006037c07180e111fe14bc0e48d5d0d820364087802f1abe29ec35897688007038c08780e5000614b46af813701e5000e07280e3021e0724001939d1abd000e07280f11182072408785211aba24f400140f1805e037c07280e3021e1d343e98895294a356477582450bd2355a072c0e501c20722072c0df021e039401740e381be00bc087817f01c613a429681c901cb0dbc5398807112a200c44e86310d622a92071c8c702fd037e070814881a311ec066926103c6193c20340cb88f6193c8a8407f8a8e52f2017c02f00fe032c038852d00b20c6c1cc40bf817e094431640af88f61292045c47b23fe1de4857405d88f60aa402e8271231d01fe03f855702a501fe06f807e805f03840174065a3e609bc856402f80ca00bc065807f06ae0c64035839900ef10ac0c44065805e032c03f83570632022a017c0cb00fe01dc070802f015e01941e7836f088d02be5d9836f17f500be017818900fe10ac03b4019831211ecb2782d10031022e068801480ef01dc29680ae80ef00bc0658077011601fa057c02f08f6054c066408b88f603340998eeb032a3b540d7402f81960394017818f048a0d4403f808b00ca008a045c3cf0042082c1d788030fa213ec28e852d01c6111c13b84b904ba25242928280805f00bc0658bbb0a5a01fc20c80af032e4eac297873a805f01fc0458dfd02fa11ec0178f888117032c07280f100fe11ec038852d1daa039c50c82c505d60b7442e81951fda022c7fe902f01de0972078c2e903821672077c1a10b6d039e23d815120b1039606580a30265038e2f681b100ca111a070c52d00e1036e23d8241217609bc91040d186ce0dcc61f40cb81a20ee403f829106260c1c00a80db01c2012cabd80cb0576031a070c07f0772037e23d80d481b70ee423d8f2f01a903461dc807f08f603440e580d5803214ea068c313002a0a441dc83bf08f602e406894ed019617e451e818905a646aa068c1d108c9032e23d94ed004902e60258740816b12546059773198d01fe03f80b500e21264087852d03921d1c148831f19522f0430780bb04120ab46d040b5893201c429681c90292043c6b180d906de069c30388031b561f440a7824503ca09da03fc07106420c6c296813304f65b9450c807e816711ec2e580a10611028e7758076814304cc13d85a7251101fe23d8147031201040a49183237e1ec43e194bc80f7043c65193791a85017608090ba80af0354018404b80960df4730404b9cc20644183831305220f043f8857b0db6585c0d240238026007e00f805700ba14cc00f805700ba008401180f1005a03444f1807f00f6012c0a381150a4e1d3c15380a28097007c010802301e2278c03f805700ba027c1bf81270302012c4a8407b86e60d8400a812700db1a1c4ca40578042007c01180f10422027c301946b00fe012e05d82910249008e010801f0a5a01742f98023022a1d1429780d12db614840514023803e) (q (ReplayFast.packedGroup 6 0x34162803f28e61eec943826f219e434c2259090800f13140068007004a0bc2003cdfd08f6003417582e9058a49842e787bd111e001c00e802520ba41647fe9521205d0076003800d05d60b1423d82e924c2173c00e8ffb20b623d42a8401d800e003417582c508f60ba493085cf0f7a223c13780251fde3f6ca908fe080371ee493c8016800f003417582c508f60ba493085cf0f7e1e74012800700364854add91468037001c00682eb058a11ec17492610b9e1eec94387bf0f02006c8e780530359006e047807c800f003417582c508f60ba493085cf0f7249e4189813301ca09bc13d84170036001c129401ba97a426406b9060802f071ca5e400d802a11ec00b801d05220ee4006804100360b1c074804a801b11ec00a802509860034063818901d214e2006c47b2d3600cc00f8015004a08a4215804901d201743278a37078a0144122804b058e088c227848d29ee4bfc307817102da02ec40c812d02f603fcb0480730019012e012804b04d609b485b404b804a0192024c47b002a0094037805100da012ca76804880db0054012807508f628dc813806d08760304246406d804a0b4c03b40498bf20b4c1668952803b005400e804900f201b4074801a80db0054012806d01d2031a036c47b2d3610ac0748033002a009403a806d00dd01e66fe8049803a005c263804880db04cc13d8103014207ec0f1404988f600540128079009209bc036407988f65a6c00a802500f2022c03d8293059a094a045c02501ee09bc715407b826609ec1cd81e30142040c0b781fb015d01e601284270856446a03bc2c701c501be012806f05a60a5a037c02500dd01b67ed82cd1fc1012601295c2803b130c00b401b804a010416982c71fe9005e23d8015004a007400b83b90fb203a42f1801d004a07e41378078802f005c0748015004a37f4bd6401788f6006c04a80e5082e10bc036807707a63c4c10e801700920ef203bc0e5082e0e6c23d8095002a01dc06f80ab00f60f6c08191cf04de426203dd24d04de434a03bc39b004a0b3c04582930d6208ec8dd826f2119006e00a807b00ee11ec04a80250036188c0d98f3f035a0d2c16786b10142441a00ec02505aa007203dc4c5002a009400d81ad059e038a012c09f004a012c148807b077e0f04183840a804b009426180a3013e01ec03bc0e9002a0fac020818904ca015c03b803305b247040e381e2814737f404fc0a701460ee404f40a78986009204fc0250986027c051c02500f6131423d801507d608bc1379786813f01ec09980e5013e0bec20b847b012a01b496e82870d09027e20b847b012a01b404ec333068101f6225910c80f70b74012807b05be0c6403e4081888601143948011110901f6221804500463f4c016407b85ba11ec189813304f60b8416282df24c2173c3dc92790a760334a5e864e80af079c0204025804a09ec03d829108f601f402b8003082e020432a82e71472519c04f83270d721adc30c809c813f05a496b957b01a214ea04ec4af065e00b425089da8103005411a847b013a03a41f5804104ca062416c816f0101027602e853b019a193c778805a81370a1c271405780f611ec17980250136000c25d802505f601ec23d82f30136015c1ef409b80ba14ec06685010c9d01f603d8025060a11ec162807d18fe000c02e84af085e0a1c144845902ae026c23e8e61043607fc2a681d50659026e0128003085e11ec17085a1060a0b7c01282911a0e132c32f82c30162020c1288583095a0ffc0d44083829e00c203ec4170005009623d807d002a01ec04d802505aa020c17380e903f1009604d802500fa005423d807b031204cc18380e905ce017451b81f90c9e409c35885a70b02188204dc02500fa005423d80830266027416983eb29f6012c04d409d80fa4b4423d807b0082099426594fb009605bc02e84a10c9d009603d8024813709ac136907081070c1c099407d862604ca02ec05d01b501ee03e82e302160bf423d807b05ce07a4b1d85a10af206d41dc81cd1d8e19442bb83270516154a03dc1b505f601f4041807d05c6070403d841708f65a6c31183b91d8e1c3403640838c6e06da03ec3b900fa1c3417295b900fa0b941dc80a308f65a6c01f807b082e020ca6f85cb09a2040c184408380fa0ee4051847b1dcd01f66fe807b082e0ee416e847b096601b49be83fb143901ee1dc80e480f30b3c8f9401b85b21cfa00bc01b002d01be037826480eb01d4169865a80eb1a7c132406f859a46da036c4d100f2172c35880b280b707e4066887d11ba14ec024c6b1014100be0da83b9131a064c4b781fe805b276c0b785f8803f007c036802c803f01240c3801e805b00bc20b802d02660c84296805b0b36334c07c874d0a5e183405e8c0d116a32e2024c02f005a04cc190852d0092016c2cd8cd30e9a082423e8cb9197e07bc05e82ac809301b4016813306260054017852f0a420124334852d01e611f436580a7180a0dea036c02d0a4214bc2cc814500de5dcc658402f805a04cc18980150a5a00bc03a84ff028614bc334806d193d01d60c3802280db00b40998313002a0dd429680f30d96029c60085b50a7d01260998321016a033a016c133064200b407e807a805b046c64c80490b1a02b4016835106fa0dfc6038075199900b604e811b19320124025858d005a020c603809b218a) (ReplayFast.packedGroup 6 0x24c418a80308013000c00283b9077e000400484c5085e0ee41df942d001214bc183867f037243241fe84010a8500261628741031a1f6418382ba800b0004001800f000a072c004800b0a5e10bc01890c907fa11cc29981c50de20034187857b0111003616283270c3a0bcc01b80390cc6004a005c003039e0012004c005008a3f4c001852f010500160038011001e0014006841700020b1401885d12d3600ec8d0800b06ce0022008c003039a0042009c13d03320a3c74380188023001c0008005001a003c00180310ba2468400480130022015c299836b0219004600391a10012070c1a88533118e378403185ed044d00362978002800b0044262800705320004261800d04e20012008c003039a130c00783e307c2000c20b8001058a04cc011852f04f6020c143828900220c3c04e8017036500461938031085a052c04285df2b0a03c2007c003082e00041628169027214bc10a81790a6605540ac800f1bfa04cc13d8011098600a401f80c7002a04ec4638068802b001c80881e322ad004616287110fb23b5415f400f80020b140018215027205e40aa93af0a661614a168529020e00ac10a813300aa0e4449189ce8017001c0c48015048100160038405235d000e7308003052203b418383c107720004002800b085e007c399801124d5002e003831f058a0a64023801a800b001c0008003077203b4002801f098e0094689867521ca07e41ba8026800b131426187d88007000c00082c501d2000c00082c5001e00cc005852d028e171c0178005064e149c17d8035006243240a6400580020b1408582fd085e0c3480c92d10ae64c7c01a81f1000a154a017c007006600ecb4d800f0006105c00082c5098e0094689867521ca0f7440a8103111e455c8a780c922b1002e00082c5006600ecb4d800f082e001c68a806b0312002c120400f800e003c29682f706a2000c08c8033005e149c01885d1234200240a2818b02d500e600380e7202100be019800f0df61c1c08b800302ea10bc29685c700020b1401883fd08e600ba019c4c50005001686480048007398400140158082002e8a8810307b9000e00a800b00020b1401c852d028e000c07a8327026609ec019809b146d00ce00382c5018e0b24b3d80cd01aa032c03f8086800700e400a80330016105c00082c502d20c34099827b00060234119811104a21bfc15a4039802a105c00082c51a2a015c0998d1504f6000a019c0070016005400082c5001a009416b89f5028e00cc19382f304e2039a019c30d0e2100566fe80150016000416285a1001e00cc099838f0daa1c1c01a828904a202fc3218326806b14b40414033800e003c371800d001600fc20b8001058a05a49d7931d02660e3c13d803325ba3cfc5ee866f0366078c22b80a922b100ce2d092e10cbe05ca008c57903d5003e78580008017001c00082c5002212f400580330532003c68a83270a5a4ab438240338022005600082c501250046003841700020b14008829901b20b5c0998d1504f6020400b80d08023000416283990a5a04cc21680311f8e053a006c00701d5002e2618187000e21a40b48417000209ec730800b0532034406c400b800e3984930827b02d2105c1628399071e1b8c194800d25ba002a006c3990a5a3bac018400b9e7e06cc0f190f3229e49a48ac4003800e090402080350019000600a8313002a04cc00882ed05d200cc0018f2f02820ba4176831b0632002c01184170002016a005c52d0282002c06e853a8067001c23b8032804b001c23b80248067001c0c48241008242948c2803502110096003801d053206241209151214a00ec11d4021800e46ac01c91ac802304cc0018007002a0384069802102660c6418d84bb004a001c02f80310022019c16887c920120ff428d8112804b001c20b813304f605bc88190f30b0e169ca5e87c724f2205c44185bd09ee09e4ac190fb085a43f2010c13300060054070813304f6105c010801f80ae006e0668007003e006a010c007002a034c16e82eb002e400480290130b4e07d200bc00701a605bc00b90f31dde06b2000c25d09fa000200dc0070035007e13889a2803b001c120918308ae41ea00dc16320bd005e00380d302de0d52006c007031201040f19150800f0034162801b002e001c23d81af18fd006e23d8007002e411c019800d06260b14b4d9249238a006c11c4017801a005c174801d04da010200ec00d002e0b1400e801f0042552443f8122803f007400682c5000e007a010c04b003b00747978016803b005c00682e90091005e003800d058a005c63f800d058a02940974017800e005c00682c5003a3fe401290250b2603bc7304017802e00341628007007e51cc3df88170b2653e4012801d002e37f423d82650042012c0b2825f078e4452025c1bd0019008600682c510fe005e00b800d058a001c2c9802502de00842d491fc8043003418c801702de00841628007007e51cc3df87810b261f14047804d009e0144030800d0632026400b801d0122001c8e38f1705d6068c8de4017800e003489c82c5007e51cc3dc92790626005c885401d88f60074066800d003a0b14003803f28e61efc40b8593009653e4136826480970074024c00700b9007600682eb000e0b1400e801f98fe09bc7c4401d801a0b1401f94730f7a223c012801d208a3fe407d9024803b))) (q (ReplayFast.packedGroup 2 0x131c04b8021008617ac00e91af0d621452007c10f058a003c2f58096801f001c80891ab2306440c1bb803c801b000c02c400b800e11dc162817d0992011c872842b0cb90026003847705ae10ac06c400581ca000e00180050012072c1dc8291017253b401680ec8013000c002852f077200242638b45020e) (q (ReplayFast.packedGroup 1 0xe00185330021000e001800f00e100460008003000a0ee40a1800702920dd48c1400f800e0014001852d02860c8408783b900020b1418f800f1e4a) (ReplayFast.packedGroup 0 0x23d800d0006000400384c302f900060008003000a0c7c1dc800b0011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39186 : (runProg 6 (evenMask 217) (s39186,get4 s39186 0) p39186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h92 h102 h104 h106 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R (R Z6748 u68 68) u82 82) u83 83),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4506,Z7596,(R u15 Z759 15)⟩,⟨Z1798,Z5092,Z1798,Z1798⟩,⟨(R (R Z2803 u86 86) u102 102),Z5862,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R Z6909 u82 82),(R u65 Z226 65)⟩,⟨(R Z1150 u24 24),Z4680,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2063 104),Z5430,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z3005 106),Z6071,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4032,(R (R Z7050 u82 82) u116 116),(R u1 Z424 1)⟩,⟨(R Z1393 u83 83),Z4822,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z5554 u102 102),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3216,(R (R Z6224 u82 82) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z621 15),Z4186,(R (R Z7245 u82 82) u116 116),(R u15 Z621 15)⟩,⟨Z1532,Z4963,Z1532,Z1532⟩,⟨(R u113 Z2538 113),Z5741,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,Z6547,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z6792 u68 68),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),Z4540,Z7695,(R u79 Z791 79)⟩,⟨(R u44 Z1827 44),Z5114,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u127 Z2850 127),(R Z5958 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u22 Z267 22),Z3843,Z6937,(R u22 Z267 22)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4718,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2102,Z5465,Z2102,Z2102⟩,⟨(R u127 Z3056 127),Z6110,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z480,Z4063,Z7101,Z480⟩,⟨(R u92 (R u84 Z1438 84) 92),Z4858,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5583,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3244 63),(R Z6271 u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,Z4354,(R Z7270 u82 82),Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4999,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z5759 u102 102),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3434,Z6594,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R Z6839 u68 68),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),Z4574,Z7739,(R Z940 u20 20)⟩,⟨Z1897,Z5147,Z1897,Z1897⟩,⟨Z2912,(R Z5995 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),Z3877,Z6986,(R u15 Z315 15)⟩,⟨Z1286,Z4745,Z1286,Z1286⟩,⟨(R u106 Z2172 106),Z5495,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3127 63),Z6148,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4106,Z7143,(R u106 Z504 106)⟩,⟨Z1491,Z4879,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5663 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z6346,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z709,Z4402,(R Z7352 u83 83),Z709⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5019,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R Z2673 u20 20),Z5787,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3496,Z6667,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3735,(R Z6885 u83 83),Z146⟩,⟨(R u22 Z1082 22),(R Z4612 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1977,Z5168,Z1977,Z1977⟩,⟨Z2961,(R Z6034 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3990,(R Z7013 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨(R u92 Z1318 92),Z4801,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2235,(R Z5533 u102 102),Z2235,Z2235⟩,⟨Z3175,(R Z6190 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),Z4146,(R Z7193 u82 82),(R u79 Z555 79)⟩,⟨(R u22 Z1508 22),Z4910,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2520 49),Z5714,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3295 127),Z6495,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4454,(R Z7450 u116 116),(R u15 Z739 15)⟩,⟨(R u106 Z1752 106),Z5043,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2750,(R Z5813 u102 102),Z2750,Z2750⟩,⟨Z3553,(R Z6718 u68 68),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R (R Z6754 u68 68) u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),Z4516,Z7604,(R u15 Z763 15)⟩,⟨Z1808,Z5099,Z1808,Z1808⟩,⟨(R u63 Z2808 63),Z5867,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R Z6916 u82 82),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),Z4692,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2073 104),Z5450,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u106 Z3011 106),(R Z6090 u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4040,(R Z7057 u83 83),(R u65 Z437 65)⟩,⟨(R u92 Z1426 92),(R Z4829 u102 102),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2295,(R Z5558 u102 102),Z2295,Z2295⟩,⟨(R u110 Z3220 110),(R Z6231 u82 82),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z632 15),Z4320,(R Z7249 u82 82),(R u15 Z632 15)⟩,⟨Z1539,Z4968,Z1539,Z1539⟩,⟨(R u49 Z2543 49),Z5746,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,(R Z6560 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R Z6810 u68 68),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4548,Z7703,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1834,(R Z5129 u102 102),Z1834,Z1834⟩,⟨Z2860,(R (R Z5963 u68 68) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z294 u86 86),Z3854,Z6944,(R Z294 u86 86)⟩,⟨Z1239,Z4726,Z1239,Z1239⟩,⟨(R Z2108 u42 42),Z5471,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),Z6120,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4072,Z7118,(R Z484 u42 42)⟩,⟨Z1447,Z4864,Z1447,Z1447⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5599 u102 102),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3250 127),(R Z6288 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,Z4364,(R Z7282 u82 82),Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5004,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2608 49),Z5764,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3455,Z6607,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3701,(R Z6847 u68 68),(R (R Z87 u68 68) u82 82)⟩,⟨(R u22 Z1026 22),Z4584,(R Z7766 u116 116),(R u22 Z1026 22)⟩,⟨(R Z1919 u102 102),Z5153,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6008 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,Z6992,(R u79 Z331 79)⟩,⟨Z1294,Z4749,Z1294,Z1294⟩,⟨(R u106 Z2182 106),Z5503,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3138 63),Z6162,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4112,(R Z7171 u116 116),(R u15 Z513 15)⟩,⟨Z1495,Z4892,Z1495,Z1495⟩,⟨Z2454,(R Z5679 u102 102),Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z6408,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z714,Z4410,(R Z7368 u83 83),Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5024 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),(R Z5792 u102 102),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3506,(R Z6702 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z163,Z3756,Z6891,Z163⟩,⟨(R u22 Z1086 22),(R Z4620 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2001 u40 40),Z5187,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2978,(R Z6040 u83 83),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z382 88),Z4000,Z7025,(R u88 Z382 88)⟩,⟨(R u92 Z1326 92),Z4808,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2240 u108 108),Z5538,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3199,(R Z6195 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z565,(R Z4156 u102 102),(R Z7201 u82 82),Z565⟩,⟨Z1512,Z4917,Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z5719 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z6522 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),Z4464,(R Z7486 u116 116),(R u79 Z744 79)⟩,⟨Z1765,Z5047,Z1765,Z1765⟩,⟨(R u22 Z2763 22),Z5823,(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3566,(R Z6723 u68 68),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z6762 u68 68) u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4520 u102 102),(R Z7620 u116 116),(R u15 Z767 15)⟩,⟨Z1814,Z5104,Z1814,Z1814⟩,⟨(R u63 Z2826 63),Z5872,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3826,(R Z6922 u83 83),Z247⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4700,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5454,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z3024 63),Z6098,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4046,Z7069,(R u65 Z449 65)⟩,⟨(R u92 Z1430 92),Z4845,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2319 u46 46),Z5564,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3225,(R Z6244 u83 83),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z647 79),Z4330,(R Z7256 u82 82),(R u79 Z647 79)⟩,⟨(R Z1548 u86 86),Z4975,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2547 49),Z5750,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,Z6566,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R Z6817 u68 68),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4554 u102 102),Z7710,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5137,Z1871,Z1871⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z5971 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3862,Z6962,(R (R Z298 u86 86) u102 102)⟩,⟨Z1254,Z4736,Z1254,Z1254⟩,⟨(R u106 Z2115 106),(R Z5476 u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u44 Z3085 44),Z6131,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u106 Z492 106),Z4084,(R Z7125 u116 116),(R u106 Z492 106)⟩,⟨Z1471,(R Z4868 u102 102),Z1471,Z1471⟩,⟨(R u110 Z2390 110),(R Z5621 u102 102),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3254 127),Z6307,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4376,(R Z7296 u83 83),(R Z696 u46 46)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5009,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R (R Z2645 u83 83) u116 116),Z5779,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3462,Z6621,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R (R Z6860 u68 68) u116 116),(R u1 Z91 1)⟩,⟨Z1064,(R Z4592 u102 102),Z7774,Z1064⟩,⟨Z1930,(R Z5157 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2943 113),(R Z6022 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z6999,(R u79 Z343 79)⟩,⟨Z1298,Z4757,Z1298,Z1298⟩,⟨(R u44 Z2192 44),Z5507,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3152 127),Z6168,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4120,(R (R Z7177 u82 82) u83 83),(R u15 Z529 15)⟩,⟨Z1500,Z4897,Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z5703,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z6428,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z718,Z4420,Z7412,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5028 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R Z5804 u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,(R Z6707 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3761,Z6899,(R Z167 u20 20)⟩,⟨(R u22 Z1096 22),Z4636,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2007 104),Z5191,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2990 u42 42),Z6058,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4010,Z7036,(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1339 u82 82),Z4812,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u44 Z2249 44),(R Z5542 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3203 u46 46),(R Z6202 u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u44 Z583 44),Z4170,(R Z7219 u82 82),(R u44 Z583 44)⟩,⟨Z1516,Z4952,Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z5723 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,Z6530,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),Z4472,(R Z7585 u116 116),(R u79 Z748 79)⟩,⟨Z1785,Z5051,Z1785,Z1785⟩,⟨(R u22 Z2771 22),Z5833,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3577,(R (R Z6731 u68 68) u82 82),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z6782 u68 68),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z4532,Z7632,(R u79 Z787 79)⟩,⟨(R u44 Z1820 44),Z5110,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u127 Z2841 127),(R Z5942 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3831,(R Z6931 u83 83),(R u22 Z259 22)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4710,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5460,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z3045 127),(R Z6103 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,Z4050,Z7081,Z459⟩,⟨(R u92 (R u84 Z1434 84) 92),Z4853,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u110 Z2329 110),Z5578,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3237 63),(R Z6255 u83 83),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4340,(R Z7263 u82 82),(R u79 Z658 79)⟩,⟨(R Z1552 u86 86),Z4991,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2551 49),(R Z5755 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3413,Z6571,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R Z6833 u68 68),(R u1 Z41 1)⟩,⟨(R Z888 u20 20),Z4565,(R Z7731 u116 116),(R Z888 u20 20)⟩,⟨Z1892,Z5142,Z1892,Z1892⟩,⟨(R u104 Z2888 104),(R Z5988 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3873,Z6970,(R u15 Z305 15)⟩,⟨Z1274,Z4740,Z1274,Z1274⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5480 u102 102),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u92 Z3110 92),Z6139,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u106 Z498 106),Z4098,(R Z7134 u116 116),(R u106 Z498 106)⟩,⟨Z1481,(R Z4873 u102 102),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5655,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6338 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u110 Z704 110),Z4384,(R Z7322 u83 83),(R u110 Z704 110)⟩,⟨(R u92 (R u88 Z1643 88) 92),Z5013,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R Z2669 u20 20),Z5783,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3488,(R Z6662 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R (R Z6881 u68 68) u116 116),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R Z4604 u102 102),Z7817,(R Z1072 u86 86)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5162 u102 102),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u113 Z2953 113),(R Z6028 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z3971,(R Z7006 u116 116),Z353⟩,⟨Z1308,Z4764,Z1308,Z1308⟩,⟨Z2215,Z5522,Z2215,Z2215⟩,⟨(R u127 Z3163 127),(R Z6175 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4136,(R (R Z7187 u82 82) u83 83),(R u79 Z544 79)⟩,⟨Z1504,Z4902,Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z5709,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z6444,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4432,Z7435,(R u15 Z731 15)⟩,⟨(R Z1734 u42 42),Z5033,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2739 113),(R Z5809 u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,Z6712,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3765,(R Z6904 u82 82),(R u1 Z206 1)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4646,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2019,Z5421,Z2019,Z2019⟩,⟨(R u106 Z2997 106),Z6063,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R Z7042 u82 82),(R u1 Z415 1)⟩,⟨(R Z1366 u28 28),Z4816,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2259 44),Z5548,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3212,(R Z6211 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4178,(R Z7226 u82 82),(R (R Z613 u68 68) u108 108)⟩,⟨(R u22 Z1520 22),Z4958,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2534 113),Z5730,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z6538,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),Z4496,Z7589,(R u79 Z752 79)⟩,⟨Z1789,Z5055,Z1789,Z1789⟩,⟨Z2790,Z5857,Z2790,Z2790⟩,⟨Z3591,(R Z6738 u68 68),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R (R Z6749 u68 68) u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4508,Z7597,(R u15 Z760 15)⟩,⟨Z1799,(R Z5093 u102 102),Z1799,Z1799⟩,⟨(R (R Z2804 u86 86) u102 102),Z5863,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R Z6911 u82 82),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),Z4684,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2064 104),Z5439,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z3007 106),Z6078,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4034,(R Z7051 u82 82),(R u1 Z426 1)⟩,⟨(R u92 Z1421 92),Z4823,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z5555 u102 102),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u110 Z3217 110),(R Z6226 u82 82),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z622 15),Z4188,(R Z7246 u82 82),(R u15 Z622 15)⟩,⟨Z1533,Z4964,Z1533,Z1533⟩,⟨(R u113 Z2540 113),Z5742,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,Z6548,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z6807 u68 68),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4542,Z7696,(R u79 Z793 79)⟩,⟨Z1828,(R Z5118 u102 102),Z1828,Z1828⟩,⟨(R u127 Z2852 127),(R Z5959 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z269,Z3847,Z6938,Z269⟩,⟨Z1235,Z4720,Z1235,Z1235⟩,⟨(R Z2104 u42 42),Z5468,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),Z6112,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4064,(R Z7104 u116 116),(R Z481 u42 42)⟩,⟨(R u92 Z1439 92),(R Z4859 u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u110 Z2377 110),Z5584,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3247 63),(R Z6272 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z677,Z4356,(R Z7271 u82 82),Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5000,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z5760 u102 102),Z2594,Z2594⟩,⟨Z3451,Z6595,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R Z6840 u68 68),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z4576,Z7742,(R Z941 u20 20)⟩,⟨Z1912,(R Z5148 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z5999 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3878,(R Z6989 u116 116),(R u15 Z318 15)⟩,⟨Z1287,Z4746,Z1287,Z1287⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5497,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3128 63),(R Z6158 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4107,Z7144,(R u106 Z505 106)⟩,⟨Z1492,Z4882,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5667,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z6347,Z3264,Z3264⟩⟩,⟨⟨(R u110 Z710 110),Z4404,(R Z7354 u83 83),(R u110 Z710 110)⟩,⟨Z1659,Z5020,Z1659,Z1659⟩,⟨Z2700,Z5788,Z2700,Z2700⟩,⟨Z3498,Z6668,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3738,Z6886,Z152⟩,⟨(R u22 Z1083 22),(R Z4614 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1990,Z5179,Z1990,Z1990⟩,⟨Z2965,(R Z6035 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3992,Z7014,(R (R Z377 u24 24) u40 40)⟩,⟨Z1320,Z4802,Z1320,Z1320⟩,⟨(R Z2236 u108 108),Z5534,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,(R Z6191 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),Z4148,(R Z7196 u82 82),(R u79 Z556 79)⟩,⟨(R u22 Z1509 22),Z4911,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2522 49),Z5715,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3296 127),Z6496,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4456,Z7451,(R u15 Z741 15)⟩,⟨(R u106 Z1753 106),Z5044,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2753,(R Z5814 u102 102),Z2753,Z2753⟩,⟨Z3560,(R Z6720 u68 68),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R (R Z6755 u68 68) u82 82),(R u1 Z15 1)⟩,⟨(R u15 Z764 15),(R Z4517 u102 102),Z7606,(R u15 Z764 15)⟩,⟨Z1809,Z5100,Z1809,Z1809⟩,⟨(R u63 Z2811 63),Z5869,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3800,(R Z6917 u83 83),(R u65 Z238 65)⟩,⟨(R u88 Z1165 88),Z4694,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2074 104),Z5451,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3013,(R Z6091 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z440 65),Z4042,(R Z7058 u83 83),(R u65 Z440 65)⟩,⟨(R u92 Z1427 92),Z4834,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2315,Z5561,Z2315,Z2315⟩,⟨Z3221,(R Z6232 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z634 15),Z4322,(R Z7251 u82 82),(R u15 Z634 15)⟩,⟨Z1542,Z4969,Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z5747,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,Z6562,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R Z6812 u68 68),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4550,Z7704,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z1838 44),Z5130,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2870,(R (R Z5964 u68 68) u82 82),Z2870,Z2870⟩⟩,⟨⟨(R Z295 u102 102),Z3859,Z6945,(R Z295 u102 102)⟩,⟨Z1245,Z4730,Z1245,Z1245⟩,⟨(R u106 Z2110 106),Z5472,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3068,Z6126,Z3068,Z3068⟩⟩,⟨⟨(R Z485 u42 42),Z4074,Z7119,(R Z485 u42 42)⟩,⟨Z1452,Z4865,Z1452,Z1452⟩,⟨(R u110 Z2384 110),Z5604,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3251 127),(R Z6292 u83 83),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4366,(R (R Z7290 u82 82) u116 116),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5006,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z5766,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,Z6608,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R Z6850 u68 68),Z88⟩,⟨(R u22 Z1027 22),Z4586,(R Z7767 u116 116),(R u22 Z1027 22)⟩,⟨(R Z1920 u102 102),Z5154,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),(R (R Z6018 u68 68) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,Z6993,(R u79 Z335 79)⟩,⟨Z1295,Z4750,Z1295,Z1295⟩,⟨(R (R u106 Z2186 106) u108 108),Z5504,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3139 63),Z6163,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4114,Z7172,(R u15 Z518 15)⟩,⟨Z1496,Z4893,Z1496,Z1496⟩,⟨(R (R Z2478 u40 40) u46 46),Z5694,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3268 63),Z6410,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u110 Z715 110),Z4413,(R Z7375 u83 83),(R u110 Z715 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5025 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),(R Z5795 u102 102),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,(R Z6703 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3758,Z6893,(R Z164 u20 20)⟩,⟨(R u22 Z1093 22),Z4628,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2002 u40 40),Z5188,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2986 u42 42),Z6043,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 Z383 104),Z4002,Z7026,(R u104 Z383 104)⟩,⟨(R u92 Z1327 92),Z4809,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2241,Z5539,Z2241,Z2241⟩,⟨(R Z3200 u46 46),(R Z6196 u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z567,Z4158,(R Z7216 u82 82),Z567⟩,⟨Z1513,Z4918,Z1513,Z1513⟩,⟨(R u113 Z2527 113),(R Z5720 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R Z6524 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),Z4466,Z7488,(R u79 Z745 79)⟩,⟨Z1770,Z5048,Z1770,Z1770⟩,⟨Z2767,Z5824,Z2767,Z2767⟩,⟨Z3572,(R (R Z6728 u68 68) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R Z6763 u68 68) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4522,Z7622,(R u15 Z768 15)⟩,⟨Z1815,Z5105,Z1815,Z1815⟩,⟨(R u127 Z2834 127),Z5882,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z249,Z3827,(R Z6924 u83 83),Z249⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4704,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5455 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 Z3025 63),Z6099,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4047,Z7071,(R u65 Z450 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z4849,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u110 Z2326 110),Z5573,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3232 63),(R Z6250 u83 83),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4332,(R Z7257 u82 82),(R u79 Z648 79)⟩,⟨Z1549,Z4976,Z1549,Z1549⟩,⟨(R u49 Z2548 49),Z5751,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3403,Z6567,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R Z6829 u68 68),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4555 u102 102),Z7711,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,Z5138,Z1873,Z1873⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z5979 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3864,Z6965,(R (R Z299 u86 86) u102 102)⟩,⟨Z1259,Z4737,Z1259,Z1259⟩,⟨(R u106 Z2116 106),(R Z5477 u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u44 Z3088 44),Z6132,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4086 u102 102),Z7126,(R u106 Z495 106)⟩,⟨Z1478,(R Z4870 u102 102),Z1478,Z1478⟩,⟨(R u110 (R u106 Z2393 106) 110),Z5643,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3255 127),Z6310,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4377,(R Z7297 u83 83),(R Z697 u46 46)⟩,⟨(R Z1629 u28 28),Z5010,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2658,Z5780,Z2658,Z2658⟩,⟨Z3464,Z6623,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z6861 u68 68),(R u1 Z92 1)⟩,⟨Z1069,(R Z4597 u102 102),(R Z7794 u116 116),Z1069⟩,⟨Z1931,(R Z5159 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2946 113),(R Z6023 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7000,(R u79 Z344 79)⟩,⟨Z1305,Z4758,Z1305,Z1305⟩,⟨(R u44 Z2193 44),Z5508,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3153 127),(R (R Z6170 u82 82) u83 83),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4130,(R (R Z7180 u82 82) u83 83),(R u15 Z531 15)⟩,⟨Z1501,Z4899,Z1501,Z1501⟩,⟨(R u49 Z2510 49),Z5704,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z6438 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4422,Z7413,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z5805 u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3531,(R Z6708 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3762,Z6900,Z194⟩,⟨(R (R u22 Z1097 22) u24 24),Z4638,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u104 Z2009 104),Z5192,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2991 u42 42),Z6059,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4012,(R (R Z7037 u82 82) u83 83),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1341,Z4813,Z1341,Z1341⟩,⟨(R u44 Z2250 44),Z5543,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u110 Z3209 110),(R Z6203 u82 82),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R Z586 u28 28),Z4172,(R Z7221 u82 82),(R Z586 u28 28)⟩,⟨(R u22 Z1517 22),Z4955,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2531 113),(R Z5724 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z6531,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R Z4478 u102 102),Z7586,(R u79 Z749 79)⟩,⟨Z1786,Z5052,Z1786,Z1786⟩,⟨(R u22 Z2773 22),Z5834,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3578,(R Z6733 u68 68),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z6783 u68 68),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4534,Z7688,(R u79 Z788 79)⟩,⟨Z1821,Z5111,Z1821,Z1821⟩,⟨(R u127 Z2846 127),(R Z5954 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3832,Z6933,(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4712,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2083,Z5462,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z6104 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z465,Z4052,Z7096,Z465⟩,⟨(R u92 (R u84 Z1435 84) 92),Z4854,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u110 Z2330 110),Z5579,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3238 63),(R Z6256 u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4348,(R Z7264 u82 82),(R u79 Z659 79)⟩,⟨Z1553,Z4996,Z1553,Z1553⟩,⟨(R u113 Z2572 113),(R Z5756 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,Z6579,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R (R Z6836 u68 68) u116 116),(R u1 Z42 1)⟩,⟨Z934,Z4566,Z7732,Z934⟩,⟨Z1893,Z5144,Z1893,Z1893⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z5990 u68 68),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,Z6982,(R u15 Z308 15)⟩,⟨Z1282,Z4741,Z1282,Z1282⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5484,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6140,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u106 Z500 106),Z4100,Z7135,(R u106 Z500 106)⟩,⟨Z1482,(R Z4874 u102 102),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5659,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6339 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4386 u102 102),(R Z7330 u83 83),(R u110 Z706 110)⟩,⟨(R u92 Z1644 92),Z5015,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2670 u20 20),Z5784,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3489,(R Z6663 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3730,(R (R Z6882 u68 68) u116 116),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R Z4606 u102 102),(R Z7840 u116 116),(R Z1074 u86 86)⟩,⟨(R Z1947 u40 40),(R Z5163 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2955 113),Z6030,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,Z3976,Z7007,Z354⟩,⟨(R Z1311 u28 28),Z4766,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2229,Z5530,Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z6176 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4138,(R Z7189 u82 82),(R u79 Z545 79)⟩,⟨(R u22 Z1505 22),Z4903,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2516 49),Z5711,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),Z6446,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4436 u102 102),(R Z7441 u116 116),(R u15 Z732 15)⟩,⟨Z1735,Z5034,Z1735,Z1735⟩,⟨(R u113 Z2743 113),(R Z5810 u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,(R Z6713 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3767,(R Z6906 u82 82),(R u1 Z213 1)⟩,⟨Z1129,Z4648,Z1129,Z1129⟩,⟨Z2029,(R Z5422 u102 102),Z2029,Z2029⟩,⟨Z3002,Z6064,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z420 1),Z4020,(R Z7043 u82 82),(R u1 Z420 1)⟩,⟨(R u92 Z1370 92),(R Z4817 u102 102),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u44 Z2260 44),Z5550,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u110 Z3213 110),(R Z6212 u82 82),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z618,Z4180,(R Z7238 u82 82),Z618⟩,⟨Z1527,Z4960,Z1527,Z1527⟩,⟨(R u113 Z2535 113),Z5731,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,Z6539,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),Z4498,Z7591,(R u79 Z753 79)⟩,⟨Z1791,Z5056,Z1791,Z1791⟩,⟨(R Z2800 u102 102),Z5858,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3593,(R (R Z6745 u68 68) u116 116),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R (R Z6751 u68 68) u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z4510,Z7599,(R u15 Z761 15)⟩,⟨Z1800,Z5094,Z1800,Z1800⟩,⟨(R (R Z2805 u86 86) u102 102),Z5864,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R (R Z6914 u82 82) u116 116),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),Z4686,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2065 104),Z5442,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3008 106),Z6079,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z429,Z4036,(R Z7052 u82 82),Z429⟩,⟨(R u92 (R u84 Z1422 84) 92),Z4824,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u44 (R Z2266 u42 42) 44),(R Z5556 u102 102),(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3218,(R Z6228 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z630 15),Z4314,(R Z7247 u82 82),(R u15 Z630 15)⟩,⟨Z1536,Z4965,Z1536,Z1536⟩,⟨Z2541,Z5743,Z2541,Z2541⟩,⟨Z3380,(R Z6558 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z6808 u68 68),(R u65 Z30 65)⟩,⟨Z810,Z4544,Z7697,Z810⟩,⟨(R u44 Z1832 44),Z5127,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2855,(R Z5960 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z275,Z3848,Z6940,Z275⟩,⟨Z1236,Z4722,Z1236,Z1236⟩,⟨(R Z2105 u42 42),Z5469,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),Z6118,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4066,Z7105,(R Z482 u42 42)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z4860,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u110 Z2378 110),Z5585,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3248 127),(R (R Z6284 u83 83) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z679,Z4358,(R (R Z7280 u82 82) u116 116),Z679⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5002,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z5762,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,Z6599,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R (R Z6845 u68 68) u116 116),(R u65 Z68 65)⟩,⟨Z1023,Z4580,Z7747,Z1023⟩,⟨Z1917,Z5151,Z1917,Z1917⟩,⟨(R u49 Z2921 49),(R Z6000 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,Z6990,(R u15 Z320 15)⟩,⟨Z1288,Z4747,Z1288,Z1288⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5498,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u63 Z3136 63),(R Z6159 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z506,Z4108,Z7150,Z506⟩,⟨Z1493,Z4889,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5668,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z6348,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u110 Z712 110),Z4406,(R Z7360 u83 83),(R u110 Z712 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R Z5790 u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,Z6669,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3739,Z6888,Z159⟩,⟨(R u22 Z1084 22),(R Z4616 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1998 u40 40),Z5181,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2966,(R Z6036 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3994,Z7015,(R (R Z378 u24 24) u40 40)⟩,⟨Z1321,Z4803,Z1321,Z1321⟩,⟨(R Z2237 u108 108),Z5536,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3195,(R Z6192 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),Z4152,(R (R Z7199 u82 82) u116 116),(R u79 Z557 79)⟩,⟨Z1510,(R Z4912 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z5716,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z6497,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4458,Z7459,(R u79 Z742 79)⟩,⟨(R u106 Z1758 106),Z5045,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,(R Z5815 u102 102),Z2755,Z2755⟩,⟨Z3561,(R Z6721 u68 68),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R Z6756 u68 68) u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4518 u102 102),(R Z7609 u116 116),(R u15 Z765 15)⟩,⟨Z1812,Z5101,Z1812,Z1812⟩,⟨(R u63 Z2814 63),Z5870,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R Z6919 u83 83),(R u65 Z239 65)⟩,⟨Z1171,Z4696,Z1171,Z1171⟩,⟨(R u104 Z2075 104),Z5452,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3018,(R Z6092 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4044,(R Z7066 u83 83),(R u65 Z446 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z4837,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2317 u46 46),Z5562,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u110 Z3222 110),(R Z6234 u83 83),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z645 79),Z4326,(R (R Z7254 u82 82) u116 116),(R u79 Z645 79)⟩,⟨Z1545,(R Z4970 u102 102),Z1545,Z1545⟩,⟨(R u49 Z2545 49),Z5748,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,Z6563,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R (R Z6815 u68 68) u116 116),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4552,Z7706,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1845 104),Z5134,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2880 u40 40),(R (R Z5968 u68 68) u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3860,Z6960,(R (R Z296 u86 86) u102 102)⟩,⟨Z1247,Z4732,Z1247,Z1247⟩,⟨(R u106 Z2112 106),(R Z5473 u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3071,Z6128,Z3071,Z3071⟩⟩,⟨⟨Z486,Z4076,Z7120,Z486⟩,⟨Z1464,Z4866,Z1464,Z1464⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z5608 u102 102),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3252 127),Z6298,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4368,(R (R Z7291 u82 82) u116 116),(R Z694 u46 46)⟩,⟨Z1606,Z5007,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z5775,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z6619 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3704,(R (R Z6853 u68 68) u116 116),(R u1 Z89 1)⟩,⟨Z1049,Z4588,Z7768,Z1049⟩,⟨(R Z1922 u102 102),Z5155,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2935,(R (R Z6019 u68 68) u116 116),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z6995,(R u79 Z340 79)⟩,⟨Z1296,Z4753,Z1296,Z1296⟩,⟨Z2189,Z5505,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z6164,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4116,(R (R Z7173 u82 82) u83 83),(R u15 Z519 15)⟩,⟨Z1497,Z4894,Z1497,Z1497⟩,⟨(R u110 (R u104 Z2494 104) 110),Z5696,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u63 Z3269 63),Z6411,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u110 Z716 110),Z4415,(R (R Z7395 u83 83) u116 116),(R u110 Z716 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5026 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z5802 u102 102),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R Z6704 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3759,Z6895,(R Z165 u20 20)⟩,⟨(R u22 Z1094 22),Z4632,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2003,Z5189,Z2003,Z2003⟩,⟨(R Z2988 u42 42),Z6050,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4006,(R Z7034 u116 116),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u92 Z1330 92),Z4810,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u44 Z2247 44),Z5540,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3201 u46 46),(R Z6199 u82 82),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u44 Z574 44),Z4160,(R Z7217 u82 82),(R u44 Z574 44)⟩,⟨(R u22 Z1514 22),Z4919,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2528 113),(R Z5721 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z6526,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),Z4468,Z7578,(R u79 Z746 79)⟩,⟨Z1783,Z5049,Z1783,Z1783⟩,⟨(R u22 Z2768 22),Z5826,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3574,(R Z6729 u68 68),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R (R Z6768 u68 68) u83 83),(R u65 Z22 65)⟩,⟨(R u79 Z785 79),Z4524,(R Z7630 u116 116),(R u79 Z785 79)⟩,⟨Z1817,(R Z5106 u102 102),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z5887 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z256,Z3829,(R (R Z6929 u83 83) u116 116),Z256⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4706,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5456,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3031 63),Z6100,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4048,(R Z7079 u116 116),(R u65 Z452 65)⟩,⟨(R u92 Z1432 92),(R Z4850 u102 102),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u110 Z2327 110),Z5575,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3234 63),(R Z6252 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4334 u102 102),(R Z7259 u82 82),(R u79 Z656 79)⟩,⟨(R Z1550 u86 86),Z4977,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2549 49),Z5752,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3410,Z6568,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z6830 u68 68),(R u1 Z39 1)⟩,⟨(R u22 Z881 22),(R Z4556 u102 102),Z7722,(R u22 Z881 22)⟩,⟨Z1885,(R Z5139 u102 102),Z1885,Z1885⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z5986 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3866,(R Z6968 u116 116),Z300⟩,⟨Z1260,Z4738,Z1260,Z1260⟩,⟨Z2135,(R Z5478 u102 102),Z2135,Z2135⟩,⟨(R Z3093 u28 28),Z6135,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z496,(R Z4088 u102 102),Z7127,Z496⟩,⟨Z1479,(R Z4871 u102 102),Z1479,Z1479⟩,⟨(R u110 (R Z2398 u102 102) 110),Z5653,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u127 Z3256 127),Z6311,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4378,(R Z7305 u83 83),Z702⟩,⟨(R Z1630 u24 24),Z5011,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2664,Z5781,Z2664,Z2664⟩,⟨Z3465,Z6627,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3725,(R (R Z6871 u68 68) u116 116),(R u1 Z100 1)⟩,⟨(R Z1070 u86 86),(R Z4599 u102 102),Z7806,(R Z1070 u86 86)⟩,⟨Z1934,(R Z5160 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2947 113),(R Z6024 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3895,Z7001,(R u79 Z346 79)⟩,⟨Z1306,(R Z4759 u102 102),Z1306,Z1306⟩,⟨(R u44 Z2198 44),Z5509,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3154 127),(R (R Z6172 u82 82) u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4132,(R (R (R Z7185 u82 82) u83 83) u116 116),(R u79 Z539 79)⟩,⟨(R u22 Z1502 22),Z4900,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2511 49),Z5707,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R Z6440 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4424,Z7422,(R u15 Z728 15)⟩,⟨Z1712,Z5031,Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z5807 u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,Z6710,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3763,(R (R Z6901 u82 82) u83 83),(R u1 Z200 1)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4640,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u104 Z2010 104),Z5419,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2992,Z6060,Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4014 u102 102),(R Z7038 u82 82),Z406⟩,⟨Z1355,Z4814,Z1355,Z1355⟩,⟨(R u44 Z2251 44),Z5545,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3210,(R Z6204 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u92 Z594 92),Z4174,(R (R Z7224 u82 82) u116 116),(R u92 Z594 92)⟩,⟨(R u22 Z1518 22),Z4956,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2532 113),Z5726,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z6532,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R Z4480 u102 102),Z7587,(R u79 Z750 79)⟩,⟨Z1787,Z5053,Z1787,Z1787⟩,⟨Z2774,Z5853,Z2774,Z2774⟩,⟨Z3579,(R Z6735 u68 68),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R Z6784 u68 68),(R u65 Z26 65)⟩,⟨(R u79 Z789 79),Z4536,Z7691,(R u79 Z789 79)⟩,⟨Z1822,Z5112,Z1822,Z1822⟩,⟨(R u127 Z2847 127),(R Z5955 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z262,Z3837,Z6935,Z262⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4714,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2095,Z5463,Z2095,Z2095⟩,⟨(R u127 Z3050 127),(R Z6107 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z471,Z4061,Z7097,Z471⟩,⟨(R u92 Z1436 92),Z4855,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u110 Z2331 110),Z5581,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3239 63),(R Z6260 u83 83),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4350,(R Z7266 u82 82),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4997,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R Z5757 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3418,(R Z6591 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,(R Z6837 u68 68),(R u1 Z43 1)⟩,⟨Z935,Z4568,Z7733,Z935⟩,⟨Z1894,Z5145,Z1894,Z1894⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z5991 u68 68),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,Z6983,(R u15 Z309 15)⟩,⟨Z1283,(R Z4742 u102 102),Z1283,Z1283⟩,⟨(R u106 Z2170 106),Z5486,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3124,Z6146,Z3124,Z3124⟩⟩,⟨⟨(R u106 Z501 106),Z4104,Z7136,(R u106 Z501 106)⟩,⟨Z1483,(R Z4875 u102 102),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5661,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6340 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4388 u102 102),(R Z7343 u83 83),(R u110 Z707 110)⟩,⟨(R u92 Z1645 92),Z5017,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R Z2671 u20 20),Z5785,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3493,(R Z6664 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,(R Z6883 u68 68),(R u65 Z129 65)⟩,⟨Z1075,(R Z4608 u102 102),Z7842,Z1075⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5164 u102 102),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u113 Z2956 113),Z6031,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z3978,Z7008,Z364⟩,⟨(R u92 Z1315 92),Z4767,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2230,Z5531,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z6182 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4140,(R Z7191 u82 82),(R u79 Z550 79)⟩,⟨Z1506,Z4906,Z1506,Z1506⟩,⟨(R u49 Z2517 49),Z5712,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3293 127),Z6448,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4448,Z7442,(R u15 Z734 15)⟩,⟨(R Z1736 u42 42),Z5035,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2744 113),(R Z5811 u102 102),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R (R Z6714 u68 68) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3771,(R Z6907 u82 82),(R u65 Z221 65)⟩,⟨Z1141,Z4676,Z1141,Z1141⟩,⟨(R u104 Z2061 104),Z5427,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3003 106),Z6066,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4028,(R Z7044 u82 82),(R u1 Z421 1)⟩,⟨(R u92 Z1371 92),Z4820,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u44 Z2261 44),(R Z5551 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3214,(R (R Z6222 u82 82) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z619 15),Z4182,(R Z7239 u82 82),(R u15 Z619 15)⟩,⟨Z1529,Z4961,Z1529,Z1529⟩,⟨(R u113 Z2536 113),Z5739,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z6540,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),Z4500,(R Z7594 u116 116),(R u79 Z754 79)⟩,⟨Z1796,Z5090,Z1796,Z1796⟩,⟨(R Z2801 u86 86),Z5859,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3595,(R Z6746 u68 68),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R (R Z6753 u68 68) u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z4514,(R Z7602 u116 116),(R u15 Z762 15)⟩,⟨Z1801,Z5098,Z1801,Z1801⟩,⟨Z2806,Z5865,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R Z6915 u82 82),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),Z4688,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2066 104),(R Z5445 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u106 Z3010 106),Z6080,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4038,(R Z7055 u83 83),(R u65 Z434 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z4825,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u44 (R Z2268 u42 42) 44),(R Z5557 u102 102),(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨(R u110 Z3219 110),(R Z6230 u82 82),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z631 15),Z4318,(R Z7248 u82 82),(R u15 Z631 15)⟩,⟨Z1538,Z4967,Z1538,Z1538⟩,⟨(R u49 Z2542 49),Z5745,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R Z6559 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z6809 u68 68),(R u65 Z31 65)⟩,⟨Z811,Z4546,(R Z7702 u116 116),Z811⟩,⟨(R u44 Z1833 44),Z5128,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2859,(R (R Z5962 u68 68) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z284,Z3849,(R Z6943 u116 116),Z284⟩,⟨Z1238,Z4724,Z1238,Z1238⟩,⟨(R Z2107 u42 42),Z5470,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),Z6119,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4068,Z7106,(R Z483 u42 42)⟩,⟨(R u92 Z1443 92),Z4863,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5586,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3249 127),(R Z6286 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4362,(R Z7281 u82 82),Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5003 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z5763,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3454,Z6600,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R Z6846 u68 68),(R u65 Z70 65)⟩,⟨(R u22 Z1025 22),Z4582,Z7757,(R u22 Z1025 22)⟩,⟨(R Z1918 u102 102),Z5152,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2929 49),(R Z6007 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,Z6991,(R u79 Z328 79)⟩,⟨Z1293,Z4748,Z1293,Z1293⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5501,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3137 63),(R Z6160 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4110,(R Z7170 u116 116),Z512⟩,⟨Z1494,Z4890,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5676 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z6406,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u110 Z713 110),Z4408,(R Z7361 u83 83),(R u110 Z713 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5023 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z5791 u102 102),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,Z6672,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3741,Z6890,(R Z162 u20 20)⟩,⟨(R u22 Z1085 22),(R Z4618 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1999 u40 40),Z5183,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2972,(R Z6038 u83 83),Z2972,Z2972⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3998,(R Z7024 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1324,(R Z4804 u102 102),Z1324,Z1324⟩,⟨(R Z2238 u108 108),Z5537,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3198 u46 46),(R Z6194 u82 82),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z562,(R Z4154 u102 102),(R Z7200 u82 82),Z562⟩,⟨(R u22 Z1511 22),Z4915,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2525 113),(R Z5717 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3316,Z6512,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z743 79),Z4460,(R Z7476 u116 116),(R u79 Z743 79)⟩,⟨(R Z1761 u102 102),Z5046,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u22 Z2762 22),(R Z5816 u102 102),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3564,(R Z6722 u68 68),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R (R (R Z6761 u68 68) u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4519 u102 102),Z7611,(R u15 Z766 15)⟩,⟨Z1813,Z5103,Z1813,Z1813⟩,⟨(R u63 Z2815 63),Z5871,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3823,(R Z6921 u83 83),Z244⟩,⟨(R Z1181 u83 83),Z4698,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z2076 104),Z5453,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3019 63),Z6094,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4045,(R Z7067 u83 83),(R u65 Z447 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z4838,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2318 u46 46),Z5563,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3223 110),(R Z6236 u83 83),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z646 79),Z4328,(R Z7255 u82 82),(R u79 Z646 79)⟩,⟨(R Z1547 u86 86),Z4973,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2546 49),Z5749,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,Z6564,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R Z6816 u68 68),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4553 u102 102),(R Z7709 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5136,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R Z2881 u24 24),(R Z5970 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3861,Z6961,(R (R Z297 u86 86) u102 102)⟩,⟨Z1251,Z4733,Z1251,Z1251⟩,⟨(R u106 Z2113 106),(R Z5475 u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3082,Z6130,Z3082,Z3082⟩⟩,⟨⟨(R u106 Z489 106),Z4080,Z7122,(R u106 Z489 106)⟩,⟨Z1470,Z4867,Z1470,Z1470⟩,⟨(R u110 (R u106 Z2387 106) 110),Z5614,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3253 127),Z6306,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4374,(R Z7292 u82 82),(R Z695 u46 46)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5008,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2634 113),Z5777,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R Z6620 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,(R Z6854 u68 68),(R u1 Z90 1)⟩,⟨Z1063,(R Z4590 u102 102),(R Z7773 u116 116),Z1063⟩,⟨Z1923,Z5156,Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R (R Z6020 u68 68) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,(R Z6998 u116 116),(R u79 Z341 79)⟩,⟨Z1297,Z4754,Z1297,Z1297⟩,⟨(R u44 Z2191 44),Z5506,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3151 127),Z6166,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4118,(R (R Z7175 u82 82) u83 83),(R u15 Z524 15)⟩,⟨Z1499,Z4896,Z1499,Z1499⟩,⟨(R u110 (R u104 Z2495 104) 110),Z5698,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u63 Z3270 63),Z6412,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u110 Z717 110),Z4418,(R Z7397 u83 83),(R u110 Z717 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5027 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R Z5803 u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3527,(R Z6706 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3760,(R Z6898 u116 116),(R Z166 u20 20)⟩,⟨(R u22 Z1095 22),Z4634,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 Z2004 104),Z5190,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2989 u42 42),Z6052,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4008,(R Z7035 u116 116),(R u88 Z393 88)⟩,⟨Z1333,Z4811,Z1333,Z1333⟩,⟨(R u44 Z2248 44),Z5541,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3202 u46 46),(R Z6200 u82 82),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u44 Z580 44),Z4168,(R Z7218 u82 82),(R u44 Z580 44)⟩,⟨(R u22 Z1515 22),Z4920,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2529 113),(R Z5722 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z6528,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z4470,Z7580,(R u79 Z747 79)⟩,⟨Z1784,Z5050,Z1784,Z1784⟩,⟨(R u22 Z2769 22),Z5828,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3575,(R Z6730 u68 68),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z6780 u68 68),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z4530,(R Z7631 u116 116),(R u79 Z786 79)⟩,⟨Z1818,Z5107,Z1818,Z1818⟩,⟨(R u127 Z2840 127),(R Z5890 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z258,Z3830,(R Z6930 u83 83),Z258⟩,⟨(R u88 Z1218 88),Z4708,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5459,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3037 63),(R Z6102 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,Z4049,Z7080,Z455⟩,⟨(R u92 Z1433 92),Z4851,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u110 Z2328 110),Z5577,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3235 63),(R Z6253 u83 83),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4336 u102 102),(R (R Z7262 u82 82) u116 116),(R u79 Z657 79)⟩,⟨(R Z1551 u86 86),Z4987,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2550 49),(R Z5753 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z6570,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R Z6831 u68 68),(R u1 Z40 1)⟩,⟨(R u22 Z882 22),Z4560,(R Z7730 u116 116),(R u22 Z882 22)⟩,⟨Z1886,Z5140,Z1886,Z1886⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z5987 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3868,Z6969,(R u15 Z302 15)⟩,⟨Z1268,Z4739,Z1268,Z1268⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5479 u102 102),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u92 Z3101 92),Z6136,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z497,Z4092,Z7129,Z497⟩,⟨Z1480,(R Z4872 u102 102),Z1480,Z1480⟩,⟨Z2401,(R Z5654 u102 102),Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z6315,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,Z4380,(R Z7321 u83 83),Z703⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5012 u102 102),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2668,Z5782,Z2668,Z2668⟩,⟨Z3467,Z6628,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3726,(R Z6873 u68 68),(R u1 Z103 1)⟩,⟨(R Z1071 u86 86),(R Z4600 u102 102),(R Z7815 u116 116),(R Z1071 u86 86)⟩,⟨Z1943,(R Z5161 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2952 113),(R Z6027 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z3903,Z7003,Z349⟩,⟨Z1307,Z4760,Z1307,Z1307⟩,⟨(R u44 Z2199 44),Z5521,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 Z3162 127),(R Z6174 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4134,(R (R Z7186 u82 82) u83 83),(R u79 Z543 79)⟩,⟨Z1503,Z4901,Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R Z5708 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z6442,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4426,Z7434,(R u15 Z730 15)⟩,⟨(R Z1733 u42 42),Z5032,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2738 113),(R Z5808 u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3538,Z6711,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3764,(R Z6902 u82 82),(R u1 Z201 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4644,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u104 Z2013 104),Z5420,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u106 Z2994 106),Z6062,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4016 u102 102),(R Z7040 u82 82),(R u1 Z414 1)⟩,⟨(R Z1364 u28 28),Z4815,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2252 44),Z5547,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u110 Z3211 110),(R Z6210 u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u92 Z603 92),Z4176,(R Z7225 u82 82),(R u92 Z603 92)⟩,⟨Z1519,(R Z4957 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z5728,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z6535,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),Z4492,Z7588,(R u79 Z751 79)⟩,⟨Z1788,Z5054,Z1788,Z1788⟩,⟨Z2781,Z5855,Z2781,Z2781⟩,⟨Z3589,(R Z6737 u68 68),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R Z6791 u68 68),(R u65 Z27 65)⟩,⟨(R u79 Z790 79),Z4538,(R Z7694 u116 116),(R u79 Z790 79)⟩,⟨(R u44 Z1826 44),Z5113,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u127 Z2849 127),(R Z5956 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z263 22),Z3842,Z6936,(R u22 Z263 22)⟩,⟨(R u88 Z1228 88),Z4716,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2096,(R Z5464 u102 102),Z2096,Z2096⟩,⟨(R u127 Z3051 127),(R Z6108 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z476,Z4062,Z7098,Z476⟩,⟨(R u92 (R u84 Z1437 84) 92),Z4857,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2347,Z5582,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z6264 u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,Z4352,(R (R Z7269 u82 82) u116 116),Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4998,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z5758 u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z6592 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R Z6838 u68 68),(R u1 Z44 1)⟩,⟨Z936,Z4572,(R Z7738 u116 116),Z936⟩,⟨Z1896,Z5146,Z1896,Z1896⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z5992 u68 68),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z314 15),Z3876,Z6984,(R u15 Z314 15)⟩,⟨Z1285,Z4743,Z1285,Z1285⟩,⟨(R u106 Z2171 106),Z5487,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3126 63),Z6147,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4105,(R Z7142 u116 116),(R u106 Z503 106)⟩,⟨Z1490,Z4877,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5662,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6344,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,Z4400,(R Z7351 u83 83),Z708⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5018,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R Z2672 u20 20),Z5786,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3495,Z6666,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3733,(R Z6884 u82 82),(R (R Z139 u68 68) u83 83)⟩,⟨(R u22 Z1081 22),(R Z4610 u102 102),(R Z7852 u116 116),(R u22 Z1081 22)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5166,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u113 Z2958 113),Z6032,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3980,Z7010,(R Z374 u24 24)⟩,⟨(R u92 Z1317 92),Z4799,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2231,Z5532,Z2231,Z2231⟩,⟨(R u127 Z3166 127),(R Z6184 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4142,(R Z7192 u82 82),(R u79 Z551 79)⟩,⟨Z1507,Z4907,Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z5713,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),Z6494,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4452,Z7443,(R u15 Z735 15)⟩,⟨(R Z1737 u42 42),Z5042,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2745 113),(R Z5812 u102 102),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R Z6716 u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3773,(R Z6908 u82 82),(R u65 Z225 65)⟩,⟨Z1142,Z4678,Z1142,Z1142⟩,⟨(R u104 Z2062 104),Z5429,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3004,Z6067,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z423 1),Z4030,(R Z7047 u82 82),(R u1 Z423 1)⟩,⟨(R u92 Z1377 92),Z4821,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u44 Z2262 44),(R Z5553 u102 102),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u110 Z3215 110),(R (R Z6223 u82 82) u116 116),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z620 15),Z4184,(R Z7240 u82 82),(R u15 Z620 15)⟩,⟨Z1530,Z4962,Z1530,Z1530⟩,⟨(R u113 Z2537 113),Z5740,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z6546,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z757 79),Z4502,Z7595,(R u79 Z757 79)⟩,⟨Z1797,Z5091,Z1797,Z1797⟩,⟨(R (R Z2802 u86 86) u102 102),Z5860,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3613,(R Z6747 u68 68),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39186 ok39186)

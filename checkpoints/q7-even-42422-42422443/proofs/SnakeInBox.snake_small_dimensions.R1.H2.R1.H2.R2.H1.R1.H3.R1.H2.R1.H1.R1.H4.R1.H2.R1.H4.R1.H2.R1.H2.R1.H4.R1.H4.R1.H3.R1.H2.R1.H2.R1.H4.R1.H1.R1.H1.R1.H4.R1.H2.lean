import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s26654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 9298140877041540218896) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137682572) (lf 882810539720867852) (lf 129757137682572) (lf 129757137682572)) (node (lf 13577380161132323242088) (lf 882795691481989156) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1122437) (lf 774708755769425936) (lf 1122437) (lf 1122437)) (node (lf 33538124849165) (lf 8043555127638289121320) (lf 33538124849165) (lf 33538124849165)) (node (lf 794711) (lf 15571083368) (lf 794711) (lf 794711)) (node (lf 113643749955258445950943288) (lf 12348686392) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 1135001672419213347) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 9298023798844391161900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 9127460872) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 8560280143281303289912) (lf 2105535) (lf 2105535))) (node (node (lf 120957017759884) (lf 1080987066810892384) (lf 120957017759884) (lf 120957017759884)) (node (lf 106115624272032) (lf 9298086860234290741312) (lf 106115624272032) (lf 106115624272032)) (node (lf 16712081641) (lf 12348489748) (lf 16712081641) (lf 16712081641)) (lf 3195173))) (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 9297915703657241051164) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412305) (lf 90166329114644) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 11140562982) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 783715955829489692) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 8264961092519480180776) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810525) (lf 1044942872669577284) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 13153992772) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838921751) (lf 981884785264377910) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 8264961095818015064110) (lf 16711622839) (lf 16711622839)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 1044950569250865212) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 9150287701274697891856) (lf 1564827) (lf 1564827)) (node (lf 1613957) (lf 8043744299713359953998) (lf 1613957) (lf 1613957)) (node (lf 16846250187) (lf 1044936275599491092) (lf 16846250187) (lf 16846250187)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3260781) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 8855274910680699322396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1089990970752647314) (lf 90166329311268) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114419) (lf 1062940778772791334) (lf 16712114419) (lf 16712114419))) (node (node (lf 11611021453) (lf 837761900606865448) (lf 11611021453) (lf 11611021453)) (node (lf 11289920813158002606098) (lf 9150512894450206359592) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101304989) (lf 1099000918181838922) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 14764703824) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101165808402568) (lf 927848738507571264) (lf 101165808402568) (lf 101165808402568)) (node (lf 102816351084699) (lf 9298239972726016966702) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 9002776796880513089548) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 15100813469) (lf 8043555114444149587984) (lf 15100813469) (lf 15100813469)) (node (lf 15570878660) (lf 8855446079352376918102) (lf 15570878660) (lf 15570878660)) (node (lf 16980484331) (lf 1099005860212703252) (lf 16980484331) (lf 16980484331)) (lf 3473723))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 9150548916650155622428) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241689621) (lf 1564732) (lf 6241689621) (lf 6241689621)) (node (lf 16712130791) (lf 828755795293700138) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 1134999476013858856) (lf 13892706439) (lf 13892706439)) (node (lf 134152768077988) (lf 7600842279266732589100) (lf 134152768077988) (lf 134152768077988)) (node (lf 141302345474209) (lf 6051162634893771505672) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153060609606975708) (lf 990889780730888242) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1286173) (lf 1008919577168183374) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 9150449853951027707962) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266164902) (lf 945832893065166860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457297)) (node (node (lf 10773096719422698307588) (lf 7084387473004291375120) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15772246155) (lf 12818907144) (lf 15772246155) (lf 15772246155)) (node (lf 7449927727) (lf 11006345252) (lf 7449927727) (lf 7449927727)) (lf 3260741)))) (node (node (node (node (lf 548869) (lf 3227987) (lf 548869) (lf 548869)) (node (lf 6715398561535624495238) (lf 9298239956233342550032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523139655) (lf 909832137485139980) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132188991568) (lf 8560172045895129923620) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11342585993) (lf 864770297587589136) (lf 11342585993) (lf 11342585993)) (node (lf 11068532865973856059404) (lf 9297933724652820332584) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1794139) (lf 16375513183) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 134152767569976) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 864786796906020910) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 9150512896649229615148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 134149546344456) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 1098986069003108412) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 1135030264486920288) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 9150548936441364922432) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063144) (lf 13556596756) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326245))) (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (node (lf 10920940896786378440740) (lf 8264916049926136627228) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1513262256791076880) (lf 122608700391444) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662547) (lf 115459861659686) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 878307490923020316) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 8855274917277769089064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8389369947) (lf 909835982755938374) (lf 8389369947) (lf 8389369947)) (node (lf 16980599019) (lf 129755526299716) (lf 16980599019) (lf 16980599019))) (node (node (lf 1761431) (lf 1135007172595253302) (lf 1761431) (lf 1761431)) (node (lf 16711622825) (lf 8855301942174068244526) (lf 16711622825) (lf 16711622825)) (node (lf 7852564517) (lf 738667310071709708) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 1062970465587003452) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 6715371526736136437776) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 8265123242996786741326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 134148203708436) (lf 1941613) (lf 1941613)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962452104) (lf 7896071240443822080028) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 679957) (lf 990882084351082532) (lf 679957) (lf 679957)) (node (lf 16712114405) (lf 8560280133385698639910) (lf 16712114405) (lf 16712114405))) (node (node (lf 11611119757) (lf 981877088682983464) (lf 11611119757) (lf 11611119757)) (node (lf 16308953267) (lf 8855401018067335692328) (lf 16308953267) (lf 16308953267)) (node (lf 1826911) (lf 129755190755408) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 120960372670546) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 1008911876090232867) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078618) (lf 8855301946572114755638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 107761535320076) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 12953329809) (lf 9297933711458680799248) (lf 12953329809) (lf 12953329809)) (node (lf 15570878600) (lf 9150593986731289870426) (lf 15570878600) (lf 15570878600)) (node (lf 16175177957) (lf 747687703466000420) (lf 16175177957) (lf 16175177957)) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 9298140883638609985564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761367) (lf 14966882372) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 8707854088174666743850) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361898509) (lf 837764099630121004) (lf 44531361898509) (lf 44531361898509)) (node (lf 16376070308) (lf 7084369473998944649260) (lf 16376070308) (lf 16376070308)) (node (lf 1153045214564941984) (lf 882780298318872584) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056891) (lf 990893079265771576) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 981902379597906006) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 9298086856935755857978) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 11006148628) (lf 66528037642281) (lf 66528037642281)) (lf 3227925)) (node (node (lf 10773348923200854310916) (lf 7896071233846752313360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906463941) (lf 891817738707189768) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 11006509092) (lf 16175194319) (lf 16175194319)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 6862945485923151052828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 122604942393356) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 8707854084876131860516) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5033271307) (lf 927831143100301328) (lf 5033271307) (lf 5033271307)) (node (lf 130303739076749) (lf 7895990182247599030312) (lf 130303739076749) (lf 130303739076749)) (node (lf 104576584825608357357895706) (lf 120952655151164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 655420) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 1008913530592428078) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 9150548925446248644652) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 738667307118788620) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 111056043720764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 6198808649475800924176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 9150566950839874437184) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 15570108436) (lf 7315742763) (lf 7315742763)) (lf 3424553))) (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 7600842270470639566876) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438020456222074355730) (lf 6375997460) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 134151559610406) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652990688889487364) (lf 1008895937198424092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 7896071247040891846696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510321693) (lf 1062958376529264710) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 127556637229126) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 963877535123947578) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 9298086850338686091310) (lf 16711622825) (lf 16711622825)) (node (lf 15638241477) (lf 91268860657676) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 945863679390908484) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346525) (lf 8043537100045640073232) (lf 4362346525) (lf 4362346525)) (node (lf 13893165191) (lf 9150593980134220103758) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930605) (lf 945863679390810132) (lf 68727060930605) (lf 68727060930605)) (lf 3227955))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (node (lf 58827026571307) (lf 9298023790048298139676) (lf 58827026571307) (lf 58827026571307)) (node (lf 7852417045) (lf 14966636582) (lf 7852417045) (lf 7852417045)) (node (lf 8121147507) (lf 107763548586026) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 1008913530189774888) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 8855419032465845207080) (lf 133602945163411) (lf 133602945163411)) (node (lf 778319) (lf 1062972121699680338) (lf 778319) (lf 778319)) (node (lf 139105067245789) (lf 127558113624156) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 1080969474624847936) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 8855401025763917086774) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 127552744914956) (lf 16577798375) (lf 16577798375)) (lf 3227913)) (node (node (lf 319523) (lf 7600842263873569800208) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 9150666047623862812768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 765702100633337892) (lf 16980484325) (lf 16980484325)) (lf 3440961))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 9298239962830412316700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7986667543) (lf 655423) (lf 7986667543) (lf 7986667543)) (node (lf 9150697582724241866934) (lf 115460666966066) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512728588) (lf 963864889196724268) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 30239992635415) (lf 8855274919476792344620) (lf 30239992635415) (lf 30239992635415)) (node (lf 942181) (lf 7231862342004387381256) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 7748515317645549535288) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 1080981571400237142) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 9298167921729048674362) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044840) (lf 11140382740) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3391773)) (node (node (lf 15369347237) (lf 9150449830861283524624) (lf 15369347237) (lf 15369347237)) (node (lf 15906463885) (lf 1004418174752014344) (lf 15906463885) (lf 15906463885)) (node (lf 16040911055) (lf 129753378816036) (lf 16040911055) (lf 16040911055)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 8043537106642709839900) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 1044912086343999500) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663525096) (lf 7453250308979743342630) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11476770955) (lf 1080953530431176720) (lf 11476770955) (lf 11476770955)) (node (lf 129753983303820) (lf 9150368779262130241576) (lf 129753983303820) (lf 129753983303820)) (node (lf 8191345281055680184474) (lf 909834883244310596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968632) (lf 15838576700) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1946329093) (lf 864791194952532022) (lf 1946329093) (lf 1946329093)) (node (lf 12416639145) (lf 9298167914032467279916) (lf 12416639145) (lf 12416639145)) (node (lf 8929278100447367282850) (lf 882782497342128140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 120952453726268) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 7084252365015470014480) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 909824986230177812) (lf 15906726091) (lf 15906726091)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 9150404801462079504412) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605361344659) (lf 129755190755348) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131123) (lf 882796790993616934) (lf 8121131123) (lf 8121131123))) (node (node (lf 10537246859) (lf 1116999920441557020) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 9298023796645367906344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16980353243) (lf 1004418179181199434) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 120959835799626) (lf 2072701) (lf 2072701))) (node (node (lf 101165808402568) (lf 1080966176089964602) (lf 101165808402568) (lf 101165808402568)) (node (lf 32439015923739) (lf 8855419035764380090414) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676901) (lf 93467883945996) (lf 15906676901) (lf 15906676901)) (node (lf 17248952513) (lf 990907372917112912) (lf 17248952513) (lf 17248952513))) (node (node (lf 6510092321) (lf 9297915697060171284496) (lf 6510092321) (lf 6510092321)) (node (lf 15637995717) (lf 8265123247394833252438) (lf 15637995717) (lf 15637995717)) (node (lf 13429788191944845590572) (lf 1044946171204288532) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178809))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 96218878664843) (lf 9150512887853136592924) (lf 96218878664843) (lf 96218878664843)) (node (lf 958533) (lf 105014769614890) (lf 958533) (lf 958533)) (node (lf 7986896951) (lf 127554758180906) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892722831) (lf 1116985074618007587) (lf 13892722831) (lf 13892722831)) (node (lf 16443187379) (lf 9298167911833444024360) (lf 16443187379) (lf 16443187379)) (node (lf 1827023) (lf 1062977068226936936) (lf 1827023) (lf 1827023)) (node (lf 141304224653533) (lf 134155988795496) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111123) (lf 1135012670153392192) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 7600923351756606799930) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 828739301277106188) (lf 16040911015) (lf 16040911015)) (lf 3244301)) (node (node (lf 1368227) (lf 9150368766067990708240) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 120959097626716) (lf 15772278987) (lf 15772278987)) (node (lf 9298240007368016167084) (lf 8117333094534983532580) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3547567))) (node (node (node (lf 11342520455) (lf 3539327) (lf 11342520455) (lf 11342520455)) (node (lf 59926403964965) (lf 6862963506918730334248) (lf 59926403964965) (lf 59926403964965)) (node (lf 999917328870719638) (lf 14765514844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621122665) (lf 12348522552) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 79724123619464) (lf 1008913530458210348) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 7896071249239915102252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106994141370981130044981282) (lf 97865662087176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 990893079265935416) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084556) (lf 1008926176385433690) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601592) (lf 8043708263219759530048) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016103) (lf 882798990016725012) (lf 16712016103) (lf 16712016103)) (lf 3473695)) (node (node (lf 30239321546759) (lf 9298086833846011674640) (lf 30239321546759) (lf 30239321546759)) (node (lf 15906611341) (lf 76972189450252) (lf 15906611341) (lf 15906611341)) (node (lf 1974385) (lf 828752496758816804) (lf 1974385) (lf 1974385)) (lf 3359055))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 9150593946049359642640) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970471896088716) (lf 882782499154460684) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577312605488510992464) (lf 90165322678308) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11342520453) (lf 783715955024183312) (lf 11342520453) (lf 11342520453)) (node (lf 59927477723173) (lf 8264916056523206393896) (lf 59927477723173) (lf 59927477723173)) (node (lf 991319) (lf 15839256684) (lf 991319) (lf 991319)) (node (lf 136905775554793) (lf 120958627840056) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1543675923) (lf 1135001675037114412) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 8043708252224643252268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 120955406614536) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 9003002001051137835064) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 1080987068958376032) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 8043744292016778559552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803241) (lf 491540) (lf 136905372803241) (lf 136905372803241)) (lf 3227941))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 7084324429206577840156) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434513) (lf 1564692) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 107763280150566) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 819744752848519196) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 8855256902879259574312) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510321755) (lf 1062957271447494724) (lf 6510321755) (lf 6510321755)) (node (lf 8255332411) (lf 115461874925636) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237139) (lf 1008906383028650038) (lf 1237139) (lf 1237139)) (node (lf 1581241) (lf 8264979110216524578862) (lf 1581241) (lf 1581241)) (node (lf 7852630117) (lf 6789140486433576091660) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 1062964968028782652) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 9297861653864642740240) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 8265105228598277226574) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 107756703416340) (lf 16846250155) (lf 16846250155)) (lf 3359023))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 9150422815860589019164) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929206034056095482002) (lf 882795693293994020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 8707745999584586399782) (lf 16980549875) (lf 16980549875))) (node (node (lf 95118293049477) (lf 864783498371137576) (lf 95118293049477) (lf 95118293049477)) (node (lf 11289920815357025861650) (lf 9298086847040151207976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103322218653) (lf 115461539381328) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419804) (lf 15570108496) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12349341832) (lf 963877535526600768) (lf 12349341832) (lf 12349341832)) (node (lf 138001260109995) (lf 7600923349557583544374) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449944167) (lf 97865930522636) (lf 7449944167) (lf 7449944167)) (lf 3219847)) (node (node (lf 1319057) (lf 8264916043329066860560) (lf 1319057) (lf 1319057)) (node (lf 13289160840) (lf 9150593984532266614870) (lf 13289160840) (lf 13289160840)) (node (lf 139104127639725) (lf 91270471270436) (lf 139104127639725) (lf 139104127639725)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 8265123215508996046876) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852498965) (lf 778300) (lf 7852498965) (lf 7852498965)) (node (lf 16712130775) (lf 93463857561642) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 1134999473396146216) (lf 13892968591) (lf 13892968591)) (node (lf 16376070322) (lf 8043564137036567134252) (lf 16376070322) (lf 16376070322)) (node (lf 140752589668572) (lf 76974940848136) (lf 140752589668572) (lf 140752589668572)) (node (lf 1153060609606910172) (lf 891813885987225656) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537050976269) (lf 1008919579315667022) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900734477227884572) (lf 9298023806540972556346) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1908841) (lf 1044912086343712780) (lf 1908841) (lf 1908841)) (lf 3490065)) (node (node (lf 10773348923201055662114) (lf 8264979093723850162192) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129207314768011) (lf 860285394489851912) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 107763145932836) (lf 7449731119) (lf 7449731119)) (lf 3293509)))) (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 8486322024707362447522) (lf 6346436651858344083484) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 909804096918732812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 8707745998485074772004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1384585) (lf 864780748316999696) (lf 1384585) (lf 1384585)) (node (lf 95119232770189) (lf 6715398561528040243240) (lf 95119232770189) (lf 95119232770189)) (node (lf 67626206978123) (lf 16376389748) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238713) (lf 13153894460) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 878307492130979886) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 9298086849239174463532) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 828737103596027912) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 108857020432444) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 1117024662070427760) (lf 778267) (lf 778267)) (node (lf 565315) (lf 9298122889031309770816) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 655380) (lf 1925227) (lf 1925227)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 8855211860285916020764) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1728595) (lf 108858027065364) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 120957419880486) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 927831143905607708) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 9150422822457658785832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241869853) (lf 108864469598278) (lf 6241869853) (lf 6241869853)) (node (lf 16980599003) (lf 134153572876356) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 12282159251) (lf 12282159251)) (node (lf 2039993) (lf 9150449847353957941294) (lf 2039993) (lf 2039993)) (node (lf 6778560549) (lf 7748371178268217606156) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 1099005860212703292) (lf 17249050865) (lf 17249050865))) (node (node (lf 8191210140627507527822) (lf 7084306408210998558736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 9150566958536455831630) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 891820483057057812) (lf 68727060930667) (lf 68727060930667)) (lf 3506479))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 6241804309) (lf 1062939679261450276) (lf 6241804309) (lf 6241804309)) (node (lf 16980549861) (lf 8707854085975643488294) (lf 16980549861) (lf 16980549861))) (node (node (lf 6346382602072256233604) (lf 1008898681950502947) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 9150548923247225389096) (lf 12550824083) (lf 12550824083)) (node (lf 794719) (lf 134155384815696) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 127557442535506) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3959644179) (lf 1008911880586788928) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998013082) (lf 9150512902146787754038) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6912794663) (lf 111060070252556) (lf 6912794663) (lf 6912794663)) (lf 3326211)) (node (node (lf 15100813457) (lf 6715398548333900709904) (lf 15100813457) (lf 15100813457)) (node (lf 15570862216) (lf 9298167939321234718810) (lf 15570862216) (lf 15570862216)) (node (lf 16980517101) (lf 8117315080136474017828) (lf 16980517101) (lf 16980517101)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695816810658) (lf 8855446047466539712540) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5839151175) (lf 13289119814) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 101167015591986) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361898505) (lf 864785697394393132) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 8855256905078282829868) (lf 1499191) (lf 1499191)) (node (lf 140752589668512) (lf 74772159561736) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056879) (lf 1044936275599523896) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 1008923975214694486) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 8043744288718243676218) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 90163980304404) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3277077)) (node (node (lf 11611218085) (lf 8043645186436697161744) (lf 11611218085) (lf 11611218085)) (node (lf 13624713357) (lf 909832137216704520) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 115459727441956) (lf 16175194287) (lf 16175194287)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 945832893937762316) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990184) (lf 8707908128071660404772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5033517067) (lf 963877532305375248) (lf 5033517067) (lf 5033517067)) (node (lf 95119165653132) (lf 8043564134837543878696) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510733439179) (lf 891820491177246788) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284664) (lf 14093533244) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 1080959579020197934) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 8855419034664868462636) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990851) (lf 9395404812) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 945866977925742652) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 6346382602065745772560) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 9298140903429819285568) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 15838576660) (lf 7181262891) (lf 7181262891)) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 8264925057125391384604) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361377491) (lf 14965932052) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 7453286337776762372134) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997285959254020) (lf 1008913529384468508) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 8265006128515753967656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057693) (lf 1062958370959122502) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 129755660517446) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 8265105211006091182126) (lf 1531963) (lf 1531963)) (node (lf 15638241445) (lf 6789149493632830849036) (lf 15638241445) (lf 15638241445)) (node (lf 17249018081) (lf 990899676335702084) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830173) (lf 8264898028930557345808) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 9298167932724164952142) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 1044942872669356052) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277107))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 8043708243428550230044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 761925) (lf 1099000915765919782) (lf 761925) (lf 761925)) (node (lf 8121147495) (lf 11409162282) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301723147) (lf 1080956277062172707) (lf 5301723147) (lf 5301723147)) (node (lf 133603213598867) (lf 9150566937645734903848) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843423) (lf 1099000918718709842) (lf 1843423) (lf 1843423)) (node (lf 139105067180253) (lf 129757136912476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550643867) (lf 1080971125838446656) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 8265123229802647207990) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 129751768203276) (lf 15638257863) (lf 15638257863)) (lf 3293449)) (node (node (lf 352291) (lf 7895990169053459496976) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 9298240000213807661152) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104127590573) (lf 7231889378995314442276) (lf 139104127590573) (lf 139104127590573)) (lf 3473729))) (node (node (node (lf 1188972292462395396) (lf 3441023) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1417261) (lf 9298275991627431346204) (lf 1417261) (lf 1417261)) (node (lf 65426781003799) (lf 1564752) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 120958225186866) (lf 2039929) (lf 2039929))) (node (node (lf 10035389081661512728584) (lf 963877534184423468) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 65424633258023) (lf 9150422824656682041388) (lf 65424633258023) (lf 65424633258023)) (node (lf 876647) (lf 738665111048454152) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 9002893914660080746552) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230797) (lf 1117010368419266646) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564847) (lf 9298239979323086733370) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860028456) (lf 882796790993436692) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3490077)) (node (node (lf 8412490009117514285188) (lf 9298023783451228373008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906611397) (lf 990866691188293640) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 134151425392676) (lf 16040911023) (lf 16040911023)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 8264898035527627112476) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998018190) (lf 1062954524816015372) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 8707628905994274553894) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 1134996725959720976) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 9297942731852075089960) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9224371956933029675162) (lf 107764957970500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 16375513148) (lf 2056315) (lf 2056315))) (node (node (lf 1243008891726479364) (lf 878307492667850806) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515703) (lf 9150666019036560490540) (lf 1515703) (lf 1515703)) (node (lf 7315726437) (lf 76971182817292) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 127550328799292) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 7600761199080276983824) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 9150666030031676768320) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 97861903990804) (lf 15906726059) (lf 15906726059)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 7084387479601361141788) (lf 128105521160357) (lf 128105521160357)) (node (lf 1089990970954113218) (lf 134155384815636) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389599349) (lf 909818389160493094) (lf 8389599349) (lf 8389599349))) (node (node (lf 11610988683) (lf 1134996726765027356) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 8043708250025619996712) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 990902975072010314) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 127556905664586) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10738647176) (lf 1116999922454822970) (lf 10738647176) (lf 10738647176)) (node (lf 67623924949035) (lf 8855446057362144362542) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547845) (lf 765688906493804556) (lf 16443547845) (lf 16443547845)) (node (lf 17248821441) (lf 9003002015344788996178) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319069) (lf 6420241635954756255760) (lf 1319069) (lf 1319069)) (node (lf 13356277897) (lf 8855419057754612645974) (lf 13356277897) (lf 13356277897)) (node (lf 13429788193594314358828) (lf 115454224498708) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211577))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 129204361732267) (lf 9298086840443081441308) (lf 129204361732267) (lf 129204361732267)) (node (lf 565269) (lf 1062954526829281322) (lf 565269) (lf 565269)) (node (lf 7986798647) (lf 129753781469226) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222795) (lf 1116985077504344104) (lf 11745222795) (lf 11745222795)) (node (lf 16443138213) (lf 9150666016837537234984) (lf 16443138213) (lf 16443138213)) (node (lf 1843297) (lf 1062977062656868447) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 134156257230956) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627467) (lf 1135014321366990912) (lf 12550627467) (lf 12550627467)) (node (lf 35738221912093) (lf 7896071256936496496698) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781959) (lf 8117396131735627300876) (lf 16577781959) (lf 16577781959)) (lf 3260685)) (node (node (lf 1400995) (lf 9297942718657935556624) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 860264503768612872) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 9002776810074652622884) (lf 1957999) (lf 1957999)) (lf 3178821))) (node (node (node (lf 1122439) (lf 107215269134371) (lf 1122439) (lf 1122439)) (node (lf 33538124898317) (lf 7084324435803647606824) (lf 33538124898317) (lf 33538124898317)) (node (lf 1108007568553951382) (lf 14967079004) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131113) (lf 107764488110136) (lf 8121131113) (lf 8121131113))) (node (node (lf 87970662170764) (lf 1080958479508570156) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 101164197019656) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 1044936275599687736) (lf 2105591) (lf 2105591))) (node (node (lf 120957017759898) (lf 1080983768276009050) (lf 120957017759898) (lf 120957017759898)) (node (lf 96718788228421268288241696) (lf 8265069192104676802624) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257833) (lf 909820588183601172) (lf 15638257833) (lf 15638257833)) (lf 3490079)) (node (node (lf 56628540153895) (lf 8265105194513416765456) (lf 56628540153895) (lf 56628540153895)) (node (lf 129757137682628) (lf 860280996711710732) (lf 129757137682628) (lf 129757137682628)) (node (lf 62129856946281) (lf 8117396144929766834212) (lf 62129856946281) (lf 62129856946281)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 9298167898639304491024) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137633420) (lf 891817738975625228) (lf 129757137633420) (lf 129757137633420)) (node (lf 13577380161132323242064) (lf 945846087204700196) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11342585993) (lf 819744752043212816) (lf 11342585993) (lf 11342585993)) (node (lf 59926403915789) (lf 8855211866882985787432) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967255) (lf 15838576735) (lf 8120967255) (lf 8120967255)) (node (lf 136905775456441) (lf 127555697705016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 1135001672419401772) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 8265069181109560524844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 127552476479496) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 891820483057057852) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 1117015865977405536) (lf 270351) (lf 270351)) (node (lf 140750441922720) (lf 8265105220901695832128) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175145129) (lf 13153894420) (lf 16175145129) (lf 16175145129)) (lf 3260709))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 7600833263271384809500) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192721) (lf 1826836) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 111061815083046) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 837759151358033948) (lf 13624500363) (lf 13624500363)) (node (lf 11142112669538808283150) (lf 7084387486198430908456) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 68725987057755) (lf 1099000917779185732) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 120959433146436) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237127) (lf 1008913531129298998) (lf 1237127) (lf 1237127)) (node (lf 16711688377) (lf 7896071250339426730030) (lf 16711688377) (lf 16711688377)) (node (lf 7315693637) (lf 738667308729532428) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 1098993765584617532) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 6346436645261274316816) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 8855401038958056620110) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 5369200660) (lf 15772246187) (lf 15772246187)) (lf 3408175))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 9297996768450533867548) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 680005) (lf 909817291058266148) (lf 680005) (lf 680005)) (node (lf 139104933028069) (lf 7748542329347709157414) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246853) (lf 878307491728326696) (lf 10537246853) (lf 10537246853)) (node (lf 12550856883) (lf 8043744278822639026216) (lf 12550856883) (lf 12550856883)) (node (lf 16980353181) (lf 122609640030288) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419772) (lf 15838576720) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 981890282822516800) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 7896071254737473241142) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7986815079) (lf 101164465455116) (lf 7986815079) (lf 7986815079)) (lf 3285391)) (node (node (lf 1581217) (lf 8855211853688846254096) (lf 1581217) (lf 1581217)) (node (lf 127556637982856) (lf 9298167937122211463254) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726061) (lf 747687702123823140) (lf 15906726061) (lf 15906726061)) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 129204361715851) (lf 8855419025868775440412) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852302357) (lf 13154902084) (lf 7852302357) (lf 7852302357)) (node (lf 16712130743) (lf 990885382684377130) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 783720904101576748) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134152768077988) (lf 9150368781461153497132) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709958095008) (lf 738665108095533064) (lf 123709958095008) (lf 123709958095008)) (node (lf 1139548161054703836) (lf 909828284765143096) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237020685) (lf 1080977171206242382) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 8265069188806141919290) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 990868890010124300) (lf 66528037642343) (lf 66528037642343)) (lf 3522833)) (node (node (lf 88255274378863047984037892) (lf 9297996761853464100880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 105012487749640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 108862657576996) (lf 16175194347) (lf 16175194347)) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 6420223628153316507676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 1004413776973873164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419347177) (lf 9002893903664964468772) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1138699) (lf 864770297789153296) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 6862972514117985091624) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133398212635) (lf 1099000916571226162) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185273) (lf 13288128572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 981880387217866798) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 8265105209906579554348) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 8560172030501967134728) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 945864778902454332) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 1135039058432458864) (lf 188431) (lf 188431)) (node (lf 581699) (lf 8265123235300205346880) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 14093533204) (lf 8255283307) (lf 8255283307)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 9150359765465805717532) (lf 101716168335525) (lf 101716168335525)) (node (lf 6107619411) (lf 111057050353684) (lf 6107619411) (lf 6107619411)) (node (lf 16577880275) (lf 127554489745446) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957921293) (lf 963877533110681628) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 9297996775047603634216) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 13288210502) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 878307492936286266) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 8265069182209072152622) (lf 12953526441) (lf 12953526441)) (node (lf 15906709733) (lf 8560027917512914272268) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 1099008059235991612) (lf 17249050849) (lf 17249050849))) (node (node (lf 1318945) (lf 7600815242275805528080) (lf 1318945) (lf 1318945)) (node (lf 14430101703) (lf 9298140911126400680014) (lf 14430101703) (lf 14430101703)) (node (lf 62129722712109) (lf 909834881834975252) (lf 62129722712109) (lf 62129722712109)) (lf 3522863))) (node (node (node (lf 882795696314450053) (lf 3482023) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 32438747504683) (lf 8855301932278463594524) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852417093) (lf 1099000915631702052) (lf 7852417093) (lf 7852417093)) (node (lf 1135043461982863588) (lf 101166478721066) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 1008898686447255592) (lf 1171471) (lf 1171471)) (node (lf 16308986035) (lf 9298122875837170237480) (lf 16308986035) (lf 16308986035)) (node (lf 778331) (lf 1004423677276291154) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 129756465823826) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 1008911876090257472) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 8043744286519220420662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118569510) (lf 9395896332) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3178761)) (node (node (lf 15101075617) (lf 6862972500923845558288) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 9298239996915272777818) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 8707610890496253411364) (lf 139104396091565) (lf 139104396091565)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 9150593952646429409308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839151127) (lf 14966898758) (lf 5839151127) (lf 5839151127)) (node (lf 16577781943) (lf 11945869362) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361882121) (lf 878307491996762156) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 1044909887320129544) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 1062950674377441336) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 1008923977362178134) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 8265105217603160948794) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 882795691481792532) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293461)) (node (node (lf 15369314469) (lf 8265006115321614434320) (lf 15369314469) (lf 15369314469)) (node (lf 15906611403) (lf 105012487913480) (lf 15906611403) (lf 15906611403)) (node (lf 16040943823) (lf 120957285662756) (lf 16040943823) (lf 16040943823)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 7600815248872875294748) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998051014) (lf 1004418175020449804) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 93469628776486) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9597722763) (lf 1008895936393117712) (lf 9597722763) (lf 9597722763)) (node (lf 129753983303844) (lf 8264925063722461151272) (lf 129753983303844) (lf 129753983303844)) (node (lf 138003542139083) (lf 891820484734795844) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 14764703804) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 1405189058262908968) (lf 8855446056262632734764) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1990819) (lf 801717702841499660) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 1098989367538040892) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 6420169578360718196752) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 16375513108) (lf 16040960235) (lf 16040960235)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 8855220867485170778140) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953375891) (lf 120952655151124) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 828753596270444582) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997286160605188) (lf 1080953531236483100) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664260750) (lf 8855301938875533361192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389369885) (lf 1099000917913403462) (lf 8389369885) (lf 8389369885)) (node (lf 16846250171) (lf 134153707094086) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416376969) (lf 1008908582051905594) (lf 12416376969) (lf 12416376969)) (node (lf 33539064487979) (lf 8855401021365870575662) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443613413) (lf 747674507984289804) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 8117513256112264724548) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346513) (lf 8855193839290336739344) (lf 4362346513) (lf 4362346513)) (node (lf 14430036103) (lf 9150666037728258162766) (lf 14430036103) (lf 14430036103)) (node (lf 13429734148749317144620) (lf 1044943972181000212) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3326259))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 8265069172313467502620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 958557) (lf 12819185706) (lf 958557) (lf 958557)) (node (lf 8121147479) (lf 115460130095146) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 1080956280485314600) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 8855446054063609479208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 1044956066809110620) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 134155183489116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 1116998271643877440) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 8855446061760190873654) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257831) (lf 134149814779916) (lf 15638257831) (lf 15638257831)) (lf 3326217)) (node (node (lf 417827) (lf 8264925050528321617936) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 9298276029010826690656) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906676909) (lf 765702101975515172) (lf 15906676909) (lf 15906676909)) (lf 3506497))) (node (node (node (lf 1188972292932182022) (lf 3473791) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 33538124898341) (lf 6420241649148895789096) (lf 33538124898341) (lf 33538124898341)) (node (lf 118211661586583) (lf 778320) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147509) (lf 127555295051826) (lf 8121147509) (lf 8121147509))) (node (node (lf 10035389081661512712200) (lf 981879287706239020) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 65424633258007) (lf 9297996777246626889772) (lf 65424633258007) (lf 65424633258007)) (node (lf 942183) (lf 91268592222216) (lf 942183) (lf 942183)) (node (lf 974943) (lf 891813886658396216) (lf 974943) (lf 974943))) (node (node (lf 121506840682637) (lf 1135024766928781398) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 9298276008120105762874) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 1044926379994693652) (lf 136905372803303) (lf 136905372803303)) (lf 3522845)) (node (node (lf 1368103) (lf 8855364976076177129488) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 1044909887320743944) (lf 14832672909) (lf 14832672909)) (node (lf 16040714415) (lf 7305739405685070168100) (lf 16040714415) (lf 16040714415)) (lf 3293515)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 8855193845887406506012) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 1062972117002059788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 97867675353126) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 756694358065217564) (lf 11476787339) (lf 11476787339)) (node (lf 129753983254668) (lf 6863008542915004121128) (lf 129753983254668) (lf 129753983254668)) (node (lf 9224371956933029609626) (lf 945863680263340100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 108864805060676) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 927841589735833654) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9298239971626505338924) (lf 16711622839) (lf 16711622839)) (node (lf 7852597349) (lf 6125057699778824273932) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 129749620490300) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 8264843985735028801552) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 9298239982621621616704) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 101159096746004) (lf 16040943819) (lf 16040943819)) (lf 3375405))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 7600896313666168111132) (lf 128104447385737) (lf 128104447385737)) (node (lf 981902380672499858) (lf 765702102982148132) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936103172250681444) (lf 91264834306086) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 95118293082253) (lf 774711505823563816) (lf 95118293082253) (lf 95118293082253)) (node (lf 63225878437907) (lf 8265069178910537269288) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103053766813) (lf 1044946171204460618) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019261) (lf 134153975529546) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12349341846) (lf 1135009371618508858) (lf 12349341846) (lf 12349341846)) (node (lf 94905178124558541550665754) (lf 9150593962542034059310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547813) (lf 7231889365801174908940) (lf 16443547813) (lf 16443547813)) (node (lf 9482761497348356702400) (lf 9003074085033454960744) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10805813393) (lf 7084324422609508073488) (lf 10805813393) (lf 10805813393)) (node (lf 15637995657) (lf 9150566962934502342742) (lf 15637995657) (lf 15637995657)) (node (lf 139104396091627) (lf 120952453726228) (lf 139104396091627) (lf 139104396091627)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 8043744272225569259548) (lf 102815948431499) (lf 102815948431499)) (node (lf 958485) (lf 12819251250) (lf 958485) (lf 958485)) (node (lf 7986667575) (lf 801734196187250730) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 1116985074618228776) (lf 13892706443) (lf 13892706443)) (node (lf 16443187365) (lf 9298239969427482083368) (lf 16443187365) (lf 16443187365)) (node (lf 6510321745) (lf 1099008066416705644) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345131228) (lf 828760193340211250) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311917) (lf 8265006138411358617658) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781927) (lf 8560117989505461846028) (lf 16577781927) (lf 16577781927)) (lf 3293453)) (node (node (lf 1466531) (lf 7084369458605781860368) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 74773166194696) (lf 15772377291) (lf 15772377291)) (node (lf 7584211023) (lf 97867541135396) (lf 7584211023) (lf 7584211023)) (lf 3195205))) (node (node (node (lf 11342520455) (lf 734172510832263184) (lf 11342520455) (lf 11342520455)) (node (lf 59927477723179) (lf 7600833269868454576168) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553853078) (lf 15570821224) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 108863999754296) (lf 8121131065) (lf 8121131065))) (node (node (lf 87970662170760) (lf 1116987276527599660) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107859607) (lf 8855301941074556616748) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 9127297032) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 1062950674377605176) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084556) (lf 1117012567442522202) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601568) (lf 8855365002464456196160) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145189) (lf 1044928579017981972) (lf 16175145189) (lf 16175145189)) (lf 3522847)) (node (node (lf 88859811120682653817520134) (lf 9150548910053085855760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120959836651660) (lf 12818939916) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129856946257) (lf 8560118002699601379364) (lf 62129856946257) (lf 62129856946257)) (lf 3490127))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 127005338427527) (lf 9150666003643397701648) (lf 127005338427527) (lf 127005338427527)) (node (lf 1695823) (lf 1004411577950584844) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 990882084149493796) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1187977) (lf 837759150552727568) (lf 1187977) (lf 1187977)) (node (lf 59927477723149) (lf 9150359772062875484200) (lf 59927477723149) (lf 59927477723149)) (node (lf 991329) (lf 16376127604) (lf 991329) (lf 991329)) (node (lf 141303956283625) (lf 129754720993336) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 837765199141748782) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 8855364991469339918380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 129751499767816) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 945863679390810172) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 1135030262339436640) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 8855401031261475225664) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712016041) (lf 13288128532) (lf 16712016041) (lf 16712016041)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 7895981168451274506268) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513271053890756686) (lf 6375833620) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846332147) (lf 11140726822) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 8264979106917989695528) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332555816989) (lf 909835989198389318) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 127556503011396) (lf 16980599027) (lf 16980599027))) (node (node (lf 1499287) (lf 1080963977066709046) (lf 1499287) (lf 1499287)) (node (lf 1515689) (lf 8265006131814288850990) (lf 1515689) (lf 1515689)) (node (lf 7315693605) (lf 7231862344203410636812) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 1044956066809086012) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826967) (lf 6420223621556246741008) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 9150548944137946316878) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234301610) (lf 115454224334868) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440943))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468488) (lf 7600923335263932383260) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 958547) (lf 1004418176631062564) (lf 958547) (lf 958547)) (node (lf 16980582645) (lf 8707773021182350671910) (lf 16980582645) (lf 16980582645))) (node (node (lf 11610988677) (lf 963877533915988008) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 8265105207707556298792) (lf 12282388627) (lf 12282388627)) (node (lf 1135030266232520860) (lf 120959097602128) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 16375513168) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 981891934036115520) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078634) (lf 8265006136212335362102) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 9395732492) (lf 7047274567) (lf 7047274567)) (lf 3293443)) (node (node (lf 1843361) (lf 9150359758868735950864) (lf 1843361) (lf 1843361)) (node (lf 127556637982856) (lf 8855446081551400173658) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104396091621) (lf 7453232293481722200100) (lf 139104396091621) (lf 139104396091621)) (lf 3178813))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 129205167022219) (lf 9150566931048665137180) (lf 129205167022219) (lf 129205167022219)) (node (lf 12544308438262308438036) (lf 13154115652) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 16577880279) (lf 1062942977796046890) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 819749701120606252) (lf 1187857) (lf 1187857)) (node (lf 16376021156) (lf 9297942734051098345516) (lf 16376021156) (lf 16376021156)) (node (lf 1153045214564941984) (lf 9126969352) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609204256988) (lf 101160438956088) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51131384569877) (lf 1135020366734786638) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 8855364999165921312826) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 8560280119092047478796) (lf 66527500754985) (lf 66527500754985)) (lf 3195157)) (node (node (lf 10773348921001831055364) (lf 7600923328666862616592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832722117) (lf 882810539452432392) (lf 14832722117) (lf 14832722117)) (node (lf 16175194343) (lf 111061680865316) (lf 16175194343) (lf 16175194343)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 6715371533333206204444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644899552838074382) (lf 105012756348940) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153054011731837160) (lf 8560280132286187012132) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2885787659) (lf 878307490117713936) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125901) (lf 7600842277067709333544) (lf 130303739125901) (lf 130303739125901)) (node (lf 104576584825608357357961242) (lf 107758515421244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 13556596796) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161207443) (lf 1008901984982138926) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 8855401020266358947884) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925315) (lf 8707745983091911983112) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 1098987168514752572) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 1135043458626453624) (lf 778255) (lf 778255)) (node (lf 614467) (lf 8855419045659984740416) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 14764703764) (lf 7315742795) (lf 7315742795)) (lf 3375401))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 9297933718055750565916) (lf 92919941079177) (lf 92919941079177)) (node (lf 63227757748243) (lf 12818448404) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880243) (lf 129753513033766) (lf 16577880243) (lf 16577880243))) (node (node (lf 80999653353768227677749252) (lf 981874339434151964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 7600923341861002149928) (lf 131403384971431) (lf 131403384971431)) (node (lf 8389402717) (lf 990900776048754758) (lf 8389402717) (lf 8389402717)) (node (lf 16846315739) (lf 120959567364166) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 8855364992568851546158) (lf 16711688377) (lf 16711688377)) (node (lf 16443580645) (lf 9002749775282748817420) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 9002902928456405270596) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214830097) (lf 7895963147455695224848) (lf 2214830097) (lf 2214830097)) (node (lf 15503843527) (lf 8855446074954330406990) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930661) (lf 107757508788244) (lf 68727060930661) (lf 68727060930661)) (lf 3162419))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 25841543503883) (lf 9150449837458353291292) (lf 25841543503883) (lf 25841543503883)) (node (lf 5570600981) (lf 12819152934) (lf 5570600981) (lf 5570600981)) (node (lf 2023543) (lf 11408998442) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 1008898681950724136) (lf 3154255887) (lf 3154255887)) (node (lf 16308920467) (lf 8265123222106065813544) (lf 16308920467) (lf 16308920467)) (node (lf 778327) (lf 1044950569250971730) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 134154512400466) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 1008913531800387648) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 8265105215404137693238) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040927463) (lf 120955675049996) (lf 16040927463) (lf 16040927463)) (lf 3211529)) (node (node (lf 303139) (lf 7084333429808762830864) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 9298276025712291807322) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177901) (lf 93469494558756) (lf 16175177901) (lf 16175177901)) (lf 3408193))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 9298167905236374257692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839052823) (lf 13557555274) (lf 5839052823) (lf 5839052823)) (node (lf 16577650871) (lf 11946033202) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035172900632860393480) (lf 927836092177694764) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796951) (lf 7084387488397454164012) (lf 31339772796951) (lf 31339772796951)) (node (lf 876645) (lf 90169080578056) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 1098979471933276216) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 1080981569252753494) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 8855446063959214129210) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 90165322481684) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3375389)) (node (node (lf 11611185285) (lf 8855301925681393827856) (lf 11611185285) (lf 11611185285)) (node (lf 14832722061) (lf 945830694914506760) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 127554355527716) (lf 16040943791) (lf 16040943791)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 7895963154052764991516) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 990868890211549196) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 765703200144965670) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10403029131) (lf 1008913528579162128) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 8855220874082240544808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9224371956933029675210) (lf 909834889686761540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186360) (lf 15570108476) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 945853788618670227) (lf 837769597188259894) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953526455) (lf 9150593961442522431532) (lf 12953526455) (lf 12953526455)) (node (lf 1597603) (lf 828739301008375820) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 115454224498748) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 6862891436130552741904) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 9150593972437638709312) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 882803388063301652) (lf 16846266603) (lf 16846266603)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 7084369465202851627036) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092909203) (lf 127550328922132) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 8117396146029278461990) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 1116982328255512604) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 9150449844055423057960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101305051) (lf 111063492853834) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 13556645962) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416458889) (lf 1008913531397734458) (lf 12416458889) (lf 12416458889)) (node (lf 67624059232307) (lf 8265123225404600696878) (lf 67624059232307) (lf 67624059232307)) (node (lf 15906676933) (lf 8560036924712169029644) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 8707908145663846449220) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830161) (lf 9150341744470226436112) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 9298239990318203011150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314407980) (lf 111056043720724) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 102816082665643) (lf 8855364982673246896156) (lf 102816082665643) (lf 102816082665643)) (node (lf 761877) (lf 891817740988891178) (lf 761877) (lf 761877)) (node (lf 8121147447) (lf 120957688315946) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 1080956277062393896) (lf 11745239183) (lf 11745239183)) (node (lf 12416606373) (lf 9150593959243499175976) (lf 12416606373) (lf 12416606373)) (node (lf 1827031) (lf 1099000919389798492) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 129757942218856) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 1116999922857476160) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 9150593966940080570422) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 801717703512834060) (lf 16040911047) (lf 16040911047)) (lf 3178765)) (node (node (lf 1351843) (lf 8855220860888101011472) (lf 1351843) (lf 1351843)) (node (lf 14698537163) (lf 9298276037806919712880) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 7748398213060121411620) (lf 16980484269) (lf 16980484269)) (lf 3522881))) (node (node (node (lf 1188972292932182020) (lf 3506559) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 24741897609229) (lf 6715389554328785485864) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553951430) (lf 14966997074) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147497) (lf 134152364916786) (lf 8121147497) (lf 8121147497))) (node (node (lf 720655664502898824) (lf 1008900885470511148) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 7600923344060025405484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 747672310303211528) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 945857082321141816) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87971467575436) (lf 1008926174237950042) (lf 87971467575436) (lf 87971467575436)) (node (lf 11806208975238779568160) (lf 7896134310629814681664) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175145191) (lf 11408850964) (lf 16175145191) (lf 16175145191)) (lf 3359007)) (node (node (lf 30239724216359) (lf 9150512881256066826256) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906414733) (lf 1062954524547579912) (lf 15906414733) (lf 15906414733)) (node (lf 8855513644349823500462) (lf 7453313358275015016484) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 9150341751067296202780) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 1099000914021089292) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896947) (lf 101166210285606) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 774708756574732316) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 7600878305864728363048) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 1004418178778546244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 111063828348996) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175955) (lf 963877534855512118) (lf 3691175955) (lf 3691175955)) (node (lf 12416639145) (lf 9298276000423524368428) (lf 12416639145) (lf 12416639145)) (node (lf 7047258181) (lf 6272631652368769122316) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 990907372917112892) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 8855139796094808195088) (lf 1269903) (lf 1269903)) (node (lf 1876165) (lf 9298276011418640646208) (lf 1876165) (lf 1876165)) (node (lf 16040943787) (lf 990893079265738772) (lf 16040943787) (lf 16040943787)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 8264979100320919928860) (lf 128105521160329) (lf 128105521160329)) (node (lf 1089988771729391762) (lf 12819136548) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 990883183661121574) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537279629) (lf 819747502097350696) (lf 10537279629) (lf 10537279629)) (node (lf 11289668611578869858322) (lf 8855364989270316662824) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16980386013) (lf 1062960575552520266) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 14093533264) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12349259912) (lf 927847087293972544) (lf 12349259912) (lf 12349259912)) (node (lf 94905178124558541550600218) (lf 9150666020136072118318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15369543845) (lf 7748398199865981878284) (lf 15369543845) (lf 15369543845)) (lf 3162371)) (node (node (lf 12953329821) (lf 7600833256674315042832) (lf 12953329821) (lf 12953329821)) (node (lf 15637979273) (lf 9298140915524447191126) (lf 15637979273) (lf 15637979273)) (node (lf 16175177963) (lf 990907372917112852) (lf 16175177963) (lf 16175177963)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 8265105201110486532124) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852499013) (lf 12819300408) (lf 7852499013) (lf 7852499013)) (node (lf 16712130803) (lf 828755793951522858) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 1134999473395925027) (lf 11745222791) (lf 11745222791)) (node (lf 12349489316) (lf 9298275998224501112872) (lf 12349489316) (lf 12349489316)) (node (lf 106390194929471084095471648) (lf 630578715964833800) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606975724) (lf 97861904072754) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 981897979403911246) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 8855301948771138011194) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 76971183144972) (lf 15503777959) (lf 15503777959)) (lf 3375377)) (node (node (lf 1351717) (lf 9150404794865009737744) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 860280996443275272) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 101166076067876) (lf 7584210991) (lf 7584210991)) (lf 3227973))) (node (node (node (lf 11342520453) (lf 756694357259911184) (lf 11342520453) (lf 11342520453)) (node (lf 59926403964941) (lf 7895981175048344272936) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 15570108511) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 111063023042616) (lf 8121032761) (lf 8121032761))) (node (node (lf 87970662154376) (lf 1116999921515298860) (lf 87970662154376) (lf 87970662154376)) (node (lf 135801968418983) (lf 9150449846254446313516) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 9002956965054864048184) (lf 2105567) (lf 2105567))) (node (node (lf 120956816408716) (lf 1135026963804553306) (lf 120956816408716) (lf 120956816408716)) (node (lf 11806492703664705568800) (lf 9150512907644345892928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016101) (lf 11945787412) (lf 16712016101) (lf 16712016101)) (lf 3178789)) (node (node (lf 96218610196615) (lf 8265123208911926280208) (lf 96218610196615) (lf 96218610196615)) (node (lf 129755929673868) (lf 860288693293219852) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129722695761) (lf 8707691955289546227748) (lf 62129722695761) (lf 62129722695761)) (lf 3539279))))))
set_option maxRecDepth 524288 in
private def p26654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f223cc4d708f50c061b88300860b0dc418242d583ba0b52138c1db04e10ede1ca83b688830e64220447789ae11da1c0c4d708f10db61b68380a08b17a47ad449f89aa127a24dc4d50935126626a8498893b135424e44e589a61392271c4d309c513a626984e8a0830e54822501386424102808c5392025400e1cc90029fe3076c7f845178a2e404282ac1bf1fb13e1e26b8f869f130dc47c442fd83b20bf2829c5eb0c2d4146030820c856b0824107855905691e4642d8790a09f04a480d813a8f6f216c3db504d8bd61842825c15302ed1e3e7e0878ea09307141c25047838e050234cc05d0d314116034855f076d036e06f80db0055410e00d850103e500862848021041941061b88665024e0c1281fcd8f1d2a058c6a74f4982b63d2281ed0250c1d40ee223903988ba11646d8443f873210fa6b9c45d08b235ca81bc129203940d60eb8043200a40ce27d81f2a06306cc412816b0eeb1f643ba502f8d5a0d1a816c263068d40ae243902989062e12813c48709062b1a812c5e70bca1462811c371024e0c0242cc85b10b140862aa85888f2f14fc3cb46dd8df61c0c36e443f8c6a10fa49dc93b1171407e0a880b702ed407626b866b076611f280dc4d70f1a4014335847ca0333aac6ca844f1d9d405e0e3813c887f045421f493b92ae0d4449d5015872e169428c5013808e0a440f950118a12008410744e789a6071c39684e686930dbc1a4500f888210ec096847ca01b04e4805c1bb033a05ea804d0012009401e0ad834aa00b0174107500389aa135c21d50018aba15643884fff84ae0d1a160c1d5058104e60dd81389ffb0a1c6904ff988ae3fe27fdc6ad06913fe62248f1e9fef0e6421f475390321d4a7bcc1d90aaa082a1c1c36d038a0e0a3d1c0cf06d2177c39184251f5e181c7bc87a29feb033c155434b86de0d2a7f9c36f0d5a0d2a7f8c5a5014a09ba15bc373056d3fbe1b681bf07013fb669c8d4704fa354a7f5c2b31fd317cc2f785189fcf074c047825489d71cdc27547579eee1d5a7f2c7030df21a5a7f1c7170d8d3f86094847a8e930e3c2c987491eb93f7e0c9819d02753d760e9809304a91f8e40c87e28f37064c0ce81408edb20643b64797809607ca3c6c55f1eb91d863838705040e0ae20c0c36d0e76060232cc73b09d1047e21281b70e46132c2ef836b019e0ccc40d881f10de21343bb87a310da1d844258fdd055603c407986050c0e092c2a48053011e00b42c8851b04aa1e6c3cb881910ae1d1c414878d002213e40fe811f0cb2064437b81450d360d2a7eec5df06d6033c1544fdb81ae03ea7ecc72f07093f5e38d837a9fab132c391842509bd3f4e0478f968f5f3ddc3bf468d8d4e1ca438841438e76050a342c6850d1a1c4207fc85f0f5d03e607f819701f1050e26981cd09d504fe09f81950285110e08a844285ef0da417b4fd18a6607ca7d3c3651f4d3f3e019839c80c70e5403180e3076d3f3617d8f5c85a300ac7b082d106093f2e2998fc985163f1e02381f29f8b0d943918fa91f5e3f0e3e68fc190de1e8a7dfc81d0ee3219c3b84fbd838a3eee09481408d4f1aa435385189f7337a471382171a0107ce0eb81f2841b07641064f5d83b23d721c3c36d070d3ede297868b0b113ed635584bd0dc53ece0a484909f63177c3034faf8bbe07dc155441989b2038c20c4fad899606e47d384df1f571f54410c82310413ea61b4830d1f4f06e41bf418d86d207dc2ef82ab031a0be27d2c6a5029a0cf20c0c1cd070d05fe0bf819303013e5627c8f950b713e8e29081e69f43152c02b83aa9f3f07940388f9d8f021d3e430874e9f3717ac30a469980d20f1a34ac6990df61a527ccc83f0f053e5e01680ed01613e5641d885f104d3e2e0e780371f153e4e1428f918bfe163c2da4f8f837604f27c6c7df107f215c41f4f8b850a07a27c4c66f02660c123f7c7ef10be1f6a7c3c66f026611ea7c2c7850ed721143b54f838fde217c3ab4f818d061a1c3884f7f8bd2185230cc5eb056d16ee04c80ca8b6f134c27542fd8aaa08d417e8065041d13be2dd84ef0b6d184e30986fd0c313df62c785b89ef714642fb86270e21001e00380051ef510662fa84189ee30dcc15a4dd989b217d420e46e784fa3762372c6e50df21b9a004c00900063dc27bdc61d05811fd626c84188f2b1fd43ca4f7990de211a3f3c85f0fdd1d063a087e69eef217c3ca4f758fd21fc27b9c129035520d600480010f67151c1d447438e8620d23a2c7450f651fa63a187e89ee3163c1e948098fe6215c404474987a61d243cd4f6f8b721fbc3fac85f10750ac61b982b08e931d243fa478b90be1e2a7b6c7b11ed7215c3cb4f6981ea3d9e40f8f65909a1d827b1c12d026200aa7b0c12f025600aa092c125024600aa1c2c36d07093d7e06780f29ebb01a41074f5b89aa0f5c20c4f598f7a21bc431437d86ca0df27abc0ad01dd3d5669c82851cb53d4e6908df11ea309fc6e74f4f850a35527a6c195033a05f27a5c197033e05f20f2c1cf03c93d2638086f904ba0d2a7a3c7010df2054c1a44f459d3217fc74b4f4380c201940d54d119a22121c2418bb89a232f242408bbc99c311142298dbe99bf338466f802d0062344266fcce119ca00dc66f4ce1805e00d401d8ce081070a1c13e8d3880fb1454289807d010600aa7a0c27d0506373a79fc1b906f5) (q (ReplayFast.packedGroup 6 0x49c09e506f837241ba880c15f069143fe1be816d21fb1dcc3ea50fb81a203c27e9c5dd01a23f4a869c72b0b9a3e6a868d0d304ae0e140c9819721a143e638290ac9fb3051c7ec50cd829e05440154fd986b243320e4c1c91fb143de24784470d851de67b28778a1eb054c7f950e78bbe033c40d881f1f823d944258fdd21ce03c2879c6fb0e061b8a878c24d1c9d43be3338710a1db178c205462f8c5e1c420dfc1bf21d71ce41c250e98bc60952873c27f0c0943962b790e38e861e02870c6b50695437e06785df1fa543761af871b06f9436e0d790d70bc30d642f050d9819e03c286bc4b30e32137a86ac72f2091434e12b86f90dfa0d2c0cf90ac9f63207c4258f6510363f0406785df1f62219410f80f2a1a342b4382834aa19f051c866c69f067d432e2cd826a9ee7135c7b94ffd8e6e3ff2864c71b2189431e39c8616a18b0df436490c390aa1f3a838c72b20e1022605f808889871cb426150c182aa421a807c723201e3e9285fc3cd081542f639684bf20cd42ee15882b70bde09ba85cc7890fc942de12d85a6a16b1adc24f4f5f838a0cb619683868cb7173c30945e18d3e051c1b384b30e3206cc265881b103a1ef43b88855067e0cf40b5816d0d921b1c7af808f0b22187408385b510763ddc07f882704a60b0432d85e1105542ce212906ea163049c18250af819e0df483a80f0a157177c85550ad84ae3dc2855d07b10a218123b7c80d0edd42a62e790a78b0a184a852c77510d5022604480f8a1470534352833ea143092c14b509f832e068c09d509d824e0c1a84dc05d0419426680784dea12f15541065095a0ea0df2261c1c1098613a2849c4bf09d142460aa849ca11f1774205508d829212b4845c69d0921422606885dd01e60894303508787ae1272842c527050a3e2c841cf990b713efe0d98fbea0ef02fc0de9076a1030f5c20c4ffd83823ff283fc3d720fb057c35b849c8c130eb420d870908f5180e30486eb0c0541ee0d890798e4a0df283bc0d901f541d63b187d4a0e71c9c1be4fbf9f4a3efc0b650718b963dfa837c72706fa3eae7d584dea0db0364822506b9096181a834c6ab093921463eb8850a0cf072c27450658292418e34e9061885a123a82fc5dd0c0d417626f905b9042213a82cc5eb1ee1415e2fa8f70a09f178c1555019a076406281accff08b23422817c0f30eca181a816c69d091d406e0d18140a01f1b2442a881ca013087c6f74fff838e16da7fec4c109d13fd60df83868ef7016402d81aa8e8f1d1c3bd4feb8a5a16227b4c4251ed23e927ebc191105d3f4e07886050ecb1d944284fcf8bd2106a7d9c5e90c1d3eb61d6847a9f5303440794fa38bd60aca412c7c510493d7e36385230d91047e1b7811e9eaf0e6480742d186e20b4215ac1d905693cfe0ec904e90f30dcc7f5487783b2402243ac1d9203521ce1b28fac90e306bc7ab486f86e640b23a4c0930e91219e1418ffc90cb0dac7fa486186e63ffa32cc4d30cb1217e1b28fd690b70e2c7e7485784fe3f4a426c7390c29208e2668fb28f670e343d94819839e3e8a1bfc7271f510afe0ea82be83c3073c0f042a986ca0dfa12ac36b0551074e0e9825484a7074c1294815836a3d7a26fc4cb09bd0e961c683a487570e341d542f986d20be20fec1d103f90aae1b582aa854b0dac15243d3871e0f4a153c36b054d079e0e781e683c7073c0f141e9839e07a2161c1d505851f661b28f3e86f70d941bd437986ca0de21bbc36506ed0e761c5839c874f0e341d343a9871a0ea2218c3910861124626684908817134420547778fb21dda3ebc7d90fad1f163ec87c48f5b1f643d647658fb21d920c8c82303211dce41187728ffb208c3fe47cb904620523b1c8230ec500463e580108f131f2c3c447558f961d523dac7cb0f691d1e40c8746900b2064402475d90321d72425c84d10951fee42687fa8f5321343d447a1909a1e823c9c84d0f25153642d854c9017216c405485590ce2192407c867101d1efe43387be8f3f219c3cf482b90de20aa3a5c86f0e952036437880c8ff321bc3fc47bd90de1ef2422c84510a91f2642287c89007215c40147f390ae1fca3acc8570eb1200643088008f7721843dd482790be209a39fc85f0e7d1bde43a86f690db21e437b483190e21bda417c8770ded20b643986f6905721b437b454d9062153227cc82b09f120a641484f8904f209c27c477d905e13e23bdc82d09f106463bd81908ef31de40c847778efa06423a5c777032100463a580108e8f1d1c008473f8e7e004219ec36706790cfe1b3833e891f1334247440f89a2103a206c4d108190f461c783d087ab0e3c1ea43cf871e0f3a670c45b19c140561179034a00b0dbc81744eb89a613aa7fdc1d920093f8626b8fe09fab076c80a4fcd86de3fea7d3c55f1f993e960db8fd49ebb1c9c7d347618b263d7206fc0df0ec1110e31a84429f17149c7c54fa186ce3e9230cc38d1f41125e1b9861885670dcc15942b986e60ae220ec4d9083909a60ed826884db076c136426b83b609aa23fc4d5092d0f961cb83e4882f136420b441589b2105220dc4d908350c0e1b88302860f0dc4183430986e20c2221dc39908750d361b7834c868f0dbc1a3434586de0d12107c1d9041d082e0ec820a84230764108426f83b609ba21ec399087908260ec820888fb135c23f447b89ae) (ReplayFast.packedGroup 6 0x324c60083f1192e0f1464d4bff989e47bc07b803123a200dc00091bb07ee0fa46028c0f078a30225edcc4f23de03dc01891d1006e00fc2908009231a084c0f187810e862ff481991c2801303dc0188037007e47bc62791bb17ce2f6c5f48bf707d62fb40048bea906b2f6c8eb8bfe878b10241d4414181ee00c41ce40f7989e47b407b814118b506a619a8f6c828332c40a08c4f237647bc0d483eb078906a662791bb18de31ac0d480f718e6002620480091eea20d2658d1ed189d06a607b8c3f0352313c8ee8c5b97c200b45fe41a98006050462791bb03520fac1fb8cc9197e33646588409106a1fac3f983d30b26316c14591b48353313c8ee91e881ef47ac0d480f7238731948dec3f7190503de0d480f7042647ac0a08c4f237630fc8ee8c7d18d631945f083eb00aa470c6398c6f106610248de41a981ee05040d48c3f18fa47c464151f597f6472460451f1989e477410991f1106e1d4c8f98be117fa01548e28070a3e7313c8dd8c6aa3e3313c10991bb18d6470e2a390338a3615b42ff8c7297cb151c2b641a981ee47ac0a08c3f18fa31941f48c4f23ba084c0d48bfd189e46ec5f091c500e21d343a08c6b18e631bc20487b28353313c8ee91bb17c2015463540f7a3d603dc61f417d9eea0f4a07bc0f706de0dcc627837104161414104801d04e2315207bd1ef23e2313c819827306e60dc41b7820b0a0a082400e8271238646348dd81a9033203dc14c817d17d22f9c5f18be507d247ca0bec36f033206846328c5d18c22ff41f9833502fa31e48e28169132d47c66279033238605043878701052218448f851f3866a2fb45f584090e9147c662e8c6507ea1c0438386e306de31cc6418c6118f217fc19a86c116e547be0a08c7ca3d7313c8f591eda3ba30fa8f5cc4f073647a60a091bb0789479e6278273236a31946418c5507ee09dc5fe51e59f3a07827bcc6291fed05061b88c4f06e63de411a81a5033208dc0a051b38d8246ca8f1c50d04e147862cd8270a3bf465c0f2503386e20dcc104801306e20dcc819820aa36b0dbc1b8837304d646d413451d98ea647628eec22f2319476e29a86db0c99476602a8072a3af08cc8c651c386de0dc41b982090416007c8e151d5813209c28e9c08f016147468dd837106e615042a3821100ba2fa28e7c70706de1c3c1b8837304e6473428285a70422007413451cd86de0dcc139827904d631528e5c7870fc6216a8e4c36f06e6471e2d280a504e143960188818a1c7438c2b64cc78a42088c8724c2f998e059461751c581da31ca8e1c50705a9470629090e5a1ca20628dfcf9d03c946f63a087b2a3770dc41b991b98abe01a410851b78b021a3a8dac505003a08428d9c52703d23e647be51b18efe1e1c3c187e70eba20fc1e980b1084616d28d7c52b007e46a287ed0fd02d546b62a383a49f2f02447cb51ab812202ca8d4d19703d1469e0bb83f502f54696314864ca347045431a82d4a14302a48504f6d800600140e98f6d05851eb62ef82a70f5a21b28c9c36f06e6464a8d0c36f06e6432a8cfc08f016546763ac8782a337465c0f351999032465e3c391958fc60e728c9c09904d10eae2a38055075546461de847aa31f0cac09e518d86e20dcc8c5c05d041146261b3869f105542e685c81e4a30f076c0ec82b28c6710dc23e462f8c6618ba8c2c69f0d91445e01580db222d078601d81e0a3071cdc83351818dfa16da8bfc1970fe943b606a90eca2fb04a409d517b8df645e63848610813f027c04a83fe837b02fc0de817ca2ef07141b6517580e645ce7ce81e6a2db1ccc8b65093838e1cb48495075a0ea0aa28b8c1470d3e0cf232cc4bf22e107360e68658a2e31cb42eb86e2a2df1c6425284dea2db070427441cb839616da87dc1b7084243ea17cc65d02420be2867c361049a433a8b5c4b302d945a631b82e6a2cf08846f75165864a1cd41c3516399f63a141128ddea2c33d8401582c70609457e1658348a2bb195c17c515b9a8a0a146ef505f8ad2417a8acc13308f93d3e6f98f4f1db5455e0a781768227044c08781aaa2ab1a742548fe2a2a70dbc0a981aaa2a305545dac3dd0939281e05f80f893ef27dc5e88a0708422ed24fbc9f7084a108c5d849f79406107c4fb514f8bea038c20d514d9bc2351c13b8e4ea2970eec1dc824485ef048417b50a3869e09348515149869e43c28a3c33f06fa45163df87cea0e702643d0456f8ade0e723d0c59b04d91e760dc90728dd709341a782890f3a1e847e087d304aa1bac1be514383d60a728a0c1531f9944fe0da8fdd0e4a3f043e682a8a27b03440d784212277435c7b3cf6701e144e612b834a9fa71c8c0db8fd28ef31de407851378082032a89ac05303f944962fa9124a2670ac40d18308a2631a743645119a23205aa897c7fb103d44b6099847aa25704a423d50998e324262894c0db056d449e1cc83970931449607182b6a247054c0bd42f78cba0bda1efc3df02ba127288fc3d7223d44863bb87fea23f1be437e849d223b067c3fa511ba14a05b288cc7730f851dbe3b7816ca22f09647b8511582523eb2889c149091d44460cf849c8297052c19e510f84ae415e07190568adf15bc3eec7430fb944361d6841aa2171ad412f834aa2130eb420a50878d56421a236c7cb02921a740c8846d091d441e1d88416a20b3de43c683c8a207))) (q (q (ReplayFast.packedGroup 6 0x324c6608c1f19ba0a1482d4c538a42305465c8cc519a210248418f92989b069c0cd8c4d05ba04f2626cccd18da0fcc1f383f508ba33046298c1f19ba416c11782730f2d311e2248c4708ba324c6264c6d98da324c22b845d19ad333662883a30ac60f22636c45708923332628cc5118d9438e87181e698a3136426b904118a11f7e3ef883f0b6545e622e8c24a2eb112461250e5844a43928acc2331ff5448604c826c8eab1d543f64bff97fe0f0287fc8330ad53da60db8f68979b2f345384af58216188c57a47758eea21b217dc2fb04112f365e684a717a543162048fe6a0b7146c665905b1f2242e6204908390761f9c617506b82c21ae42634cad8b3609ba5f8cbf1077632b2246d1210815122e246848b1fad416e26b84d918a6410465a50338b361762416c85910593f9e02b854b07513e7e3f98c2e9f3302a41fe4f6f814a16941f24f6d803a032a221c4d709aa110a66cc0d521d133260458ac4998700e48ca4cbf8e1a1bfc3084cb78e4a17740da8423194f329c1544cb18e4610947d2905b0c0d32ae3928378994f41ac3e94c9ba1861b1a64bd1bf00ed324e314900288870e642214c838d6e057c1a54c6f8e361a748624c6b838a0cbc1c34c5b83b2075c12147dd8e621a5a2b6c7dd0ad931662aa8c0e8ed702442c791b08eb71dac3ad4c578e6245e43474c4f8d5611fa05ac0ed016902c604880b09873055424f4c2f8122163c1e94c1b8b2209fc7f34c0f85f6083a604c7030df6301632586de980319bc8ac4bff876e017c1e547998122163c7b783d28e8f09740ad834483f7042c16181fb03d113c601d8335020e074c3cc8f770e8a1dfc16184f103d107ee07f877e83f307440fc81fb0e8d2fee86e8bf78e961f325f6d08303cd2fae0d890fe97d31e240f44be78a5600fc0f44bdf98c230fc5ef8c01007e14ac8d4827304ea0a0c5fd91a118352f7e61f8bdf18c92f9600782c297bf00fc2958bdf0f0e1f8c5f1c52b007e0e725efc1e904e609d48c98c5497b716442dc485d8fae217257ac2c30f6a1df242bc721055120e61af8af4906b16a414a47e589fa0f16286864c83cb13d416041a198ca116c611414180a6085c8ba40f7807e466a004cbed001203dc0a081a1007e479a0d0c14117b603dc8f7852117ee20620a0c00901ee47bc2908141034233240f1877f0f0e1d043ae87e3078a07941ce8c9a83cb0fdc1f98c0f185e467a0d0c00901ee47bc29081a1007630e41e288350fd906868f78009028203dc29081e50efe1e1c3f387e3073a319464183f707d22ffc5fe414181ee47bc2908c4f2376050401881e50efe1e1c3c087410ea61d0c6398c6b0a8e01542b6807108460ea20a0c1a10282313c1b7837106e614142868211003e017416a8be28343050462e8c4f17c20dbc1b8837300ba315410882710a0e008c16a400981ee47bc2908c4f23760dc41b98bed03424724004805d042214148e68c730fca164462b8c59107220d63c481e28fcb47bc2ff80f70a4220d2004cbed03420f3407b87e500120a1413c91f4801316a45f681a10fca00248e480f723de148462791bb03ca1e043a18c7318b22fa43c087430f0e1d7407b91ef0a42313c8dd85ff18b22f9442b8c568fcb16a400491c901ee47bc29083eb0fca09e46328bdf239620623f2c5a9001203dc8f7852103ca2fac3f28be6834303dc8f78521189e46ec0d08cab194e17fc2c7883504e609e48da8c56906b078c383cf990b69068607b91ef0a4231cc62c88390f12078c2d480f7239e313a0a0c0f723de14840e78c4f2376069438381a10e1620d40a08c09180a0fac1fa849d23e60e342a38bed03ca1dfc3c0874318b6316465b858f104e186c3118cc308f610ea62dc141237a301662791bb17da30146354beda3de03dc6278213044a2fb2602d1ef180a302441a80f70a4207943c0874318e631662a385ff0ad930166418bfd02820fa41f98c09106a03dc8f78521189e0dc41b98c05231a0174109821103ca14143bf87870fce1d7462c8c55233e30bc5ffc08f189e46ec6358bff18dd31660a083f3181220d41b7837304e202340598c7902d23182602cc09106a03dc8f7852106de0dcc5f08225238a07943c3875d23a602c462c808d23c12f9607b91ef0a42313c8dd8be518093166604883501ee47bc2908c4f23762fec62b8bdf18b2015411280ed1f3d30260a08bdb873603dc6278c9317b630220a0c14118b62ff4649cc4f04e646d407b827718a9316e41a80f723de14840f4883501ee47bc2908bf78f0e1f8c1ce8c648283050463247e5a3de313c8dd8c930a8e03dc290822500aa07943bf87870f021d043a98743075201c42b68423193505063f2883501ee47bc2908bf7044a42e40a04bf78fca20d407b91ef0a42313c5f581e504262fb68c68be097d703dc8f78521232d1f9641a8c4f18ca1f948c6821301ee47bc29091988fcb20d46328c4f04e646d407b91ef0a4246ec1ce87db0fce1f945f48bdf04f22fdc1f88beb17da024c5ffc59308120f4a3f2c7e50f1220d407b91ef044a206241ac0f7007e00dc41a8c0917fe3192604cc4f04e646d407b8bfb04f2479a5ffc0f7007e313c5edc3f707d6473c8f3483581ee00c401b803f23de14846278bdb078a1fb43c481e30426088c8c6883507ee2f9a1e2cc4f23de03dc01891d1006e00fc00091bb17fe) (ReplayFast.packedGroup 6 0x115c79d4dbf88ba11542238dbe9ba749f457e4d279ba609ec6934dd79bb6374c2268dd69433128c50c529d83b6075c14a4ae986260c4457440fd81fa070c09d4f9d806201bc7ce81e8a53714a476d4f3d8a423cf2709c5250a3e384a79bc5210a4e14ac79b52998ab20832946c219238111d623a849e9b933aac22e8d8499df40246828dc919dd402694690091b854a3611282171c5938d6682822319dd3726112821919e91fbe3f783d29a17192c6854c058e0a1bf436f8c051a17190c8124cf786a24a32110cd0b044233dc6794221843608846e44d0b9c6a37e410b8d0a99ef085467b5297855e493a038c03100e149a631a9268a52b00ec67452919bd20a146a64e5b9cb64a427a0cdef1cb209e476b4e5b9e82396c13a8df0a527393c13f8e98810709ec0418e5aa523393c74c82791bc14a3e38286fd0dc54a360a38beaa517044c21e527da4fa28ac1a78a40a5131c9415452878e4a1812942c7250c014a0e3238692a5030f5c20b527f90a241e293ec35b06a22bc291bd005246e3f321e3c39507260f1a5b8c39507260f0a51fcb7106a60d7c51f4b7196e20d44537527b81820ffa852c69f028e429293cc69d029212b424750a5a14a1b2293bc257052949ae2f992770c8649aa93bc7050dfa1b7c60286431fd1209686b88251fb12dd65ba835306be290a5baca7306a22dd293ac99713e5498e0ce81a3014e0492387c70f0e1a167c1389263013a06aa939c08b0481495e2e79256a4e3076c937c1d7052507f602b81fc932f265c4cc835913c13d667ac8fd8a4db407428c499786a60d7c4cb525581164952935c5950ba7174c28c5269822a11028b9c52b22e5499e38c912ea37f46fc039526580d20f22931c0a124b50dee390837a96bb292c5ae835917312da61a88b68a4c3155c1db525f81b2105a92ec71f0e422e5292dc59f04e149665ce8a4d06b22d7a90cd21f243103f60ca80fca4af076c0eb8296a4ab07ac1938248a4a7175c36f524b8e1e1c1438686fd2495025604b80950355494602480caa49f167c136524d814206aa925d001042149260dd8327201a05ec03f8079029e054401581d703ba0b7a923c2c51f9a06741825245833e0d327accf592309490e08e8308a4831294549523f808e16ea91ec7050dfa1b7c1fc86e0a4770b348e8513383b607640ee9132a46b022c91a523987ee184a164c31b059117de283850d0bed44060ca847886070b34880412f860a0c0c097820ca46f056c1365235864e04fa07ec1a301f92bd60ea8af4a46716542ec523183b20774181522f8b3e4482916c7050dfa1b7a915c8630d8d48a626790650d3a489e40788308a9f153c2c45119a2e20d640a39118a10717c48415225859a0d22911ca2b06be2c72910c3f30795487e1cc839508ed487647e88ff0a3123e647b88f90a310b2616490b0a4371a940a6848e81af076c0ec80d6a4333d8c23d5217838e13aa90ac15502f1484e31d86c6a42303940d5520f83662662906c4b90939482e29b83caa413021c07c51fb88f647ec23b5207813a09b2902c69d02921b1c852d0a502d548062be9200a40712f484852018b92184a8ffc2c51f1104ce0998308a3fb1bf4384868ea06340c426f49bf884a107c4df51fb825a11028fcc43f093d47de0ce83089fef127423f81591fed3eae3938fab0fb147d62a391c0992f00c464b51f382be055c22051df82660c1a8b9c03f23bd45ae40787ce82e3052488d913080e345cc038416f82de060c0b8477589961dd48b551f1814a0ffa8f7c311169147b655a830f154526b64da89ad23d7107c4d951e980ca083a8f3c15f06994786034820ca3bb2df42108b94a3af1d340384f6d80263db2678c02f19e1474e01180ca960f108458351d182a60d2206bc0d70561473e15785f68adb15b41ce51cd95720d845094cc39986210a8e5c10718d947265448a0b06be29ea602c7050dfa301288bc14f022d2bd61c88af48adf147c2b741fb8c4607ea801d187222d3d5e8018f5685a3144c16851b58cce46d28c6c039073902d601680b49fa7108c7e9516b836645aa855c725215542be0da90ae90ef463443b51978a9e465a7b3c1b71ecd47162928f7c9f23146c7c850d9836a4362859c1b72165419625590649f5f0dac7d746338cce18ca8b8c35922e119663568658a2a312ec8a850dd8362437286bc1b321ad421e25c9086a387071c7dd50c189764302437c6b510dd0636188865703191f6639387d89fa3010c7e85073851e41ca07dc193033e03ea8ded1bd238624f41a888baa3870d4c1af88a4a37b24ac4ac8359114d46ee28f885aa17742ec13451b58a2a144c7b1802b076a11ea8d8c3db01ba105a896c66f225946a62a785510e21467e259900ea337026404a8f70a25f137c897840c9fa308f47e8519982aa126a0e0c1c109c9465e2ca852d0a31459e1139166a32b03542f1840e97c3002410b8be09787132c2678bc2a10717b428c505b896e0f5c88f84e90326065c24e87050fe93d9e06784251ece3e92439c72710e53e4e315864c99af02641374ca58e521a3a635c73518d5327e224845d08b632946498c9e999b06dc210916e98db18741604c53988e3092628c5ff081211ac5d24c4d84ae3fca623c45b189a324c6238449193d3136623845b08ba3292623cc5118da0fcc1fa83e7189a311c22e844918a6)) (q (ReplayFast.packedGroup 6 0x1ace394832b0d2504c6644842900fa1acc09883bd09a2132c2678ba30252322498f842900fa1acc1e084cf099613445d1896312c211ec03b8805176218ec5d9880787ba12e42e083fa8d67134426584cf17460eec1df845519aa12e45d9812900ee18ec5d84411833e104424f407d89a2133426784cb00fa1acc5dc8ba9100e2d4e1c0847703461c2420d46b3899a133c3598b53257e2ef25a9c4cf099a424c3598bbf0c763222359d09300fa32245a98ca1075a1aca650d2bd0cc6440203ec4cd099e01f46508f6321262efa7b1c07d099e13346508c891ffe1ccc31d8bbc994301f46448b53075a328495f86b29943424c03e4b53838e4af42db86fb0dfa1cb423d92ed0d652cde1d785f1083504c622c8ca080fb4c7c64484cb099a13445d48807229e2cdc2678bb9225a2d4c4bb8399236232a40d1810f1ec604c420d84410742492c1e1807d159e07dc6b94ca9a6163eb43848667082a32561ec851888fb068c23e4c67882a105c3829110988b11fc24c87052239302e3b58f8a97e7057c85a4789897211fa359c4d1099a1e22357c6af0d66146241bc5e90fe920162a886670a31200e39586148f132eac31d8bac8853322421484590bfe13442658789263611544028837235a200c3f54837992a0f9c65448058a3a43fc65748039006109a3c4cc89085211642ff851d09a2132c33d84271002201441e88370ad615cc22a84f3042616d42d982730d7e323c1dd879718162fcc3c48c489817322428e84290bfe13442658427100220f433d8805106e15ac27985b504e615cc1098459263616cc35f8c8f0f2e0fd41f38c45263a302a60bc047019510a66338c8507ee0fcc1f48c8909a2132c22a8c1719760f443f887e9100246b42148caf01da0eec5f94bdd88ba2f7261ac45d18694c862cc8518900f134426684cf09962ee41d68ba88f1317fc26884cb084e201c3c490e4a6371344265931b084e20043f850ff8a8e46b433d874121fd4c7626884cb0bfe4c74213531f873e319a98ec8070f123e2a633d31d18cd0f4626884cd07a14c7622c8c888137026c015531b89a213342c783cea35b134426791ac87a302441e8526d87260e7c93653198e6e138a98bc62305811cbe3978382a55b0ee4956531589660d7c8594fab83723eaa989c3710cca1c42988c1c709c94c3e37e841a9e873d0c108530d8f5e07a2985c66b08f518b6318862d0e214c2633387110c6211f2983c6270c4a1c42982c1af06c202b40b653038d3a12a4361530186ba0df297fc5810c1d4bf61a481170d6e1ac421d504f81aa413a97dc5e303ee219297cc5cd0c254bde330865f0a31174e2e185d2a5eb161c19481eb04913fd639a83251fe94bce2ee84230c094bae0da92eaa5e306d406887250bba108c81752ef875a3eb4976c1a308353e0e2c087dc816302c47c18c2ea5d741d407952e98bd24b9e39b86168d4f15e42bf86a6a5cb0eb48a74ca58c7e329203bc66308f501d61af8bea800301dc0008074a5c71ccc2714f0188f6486405c8f4c9c6f38dc7808223043a370a2adc55b0e214b860768d54a5bf1ccc27452dda30e00ac06d805d056d4b6e0ec82b888070e5c1c98402a5b306d41be41e78076079c7c2cf8502350f1629a83c50bb14b5e1cb83930a1e14042ec83faa12b18a421d40f5a12a03d20e0c4c10381117e22f92d59d4a3b542328d8ea5a713ec28285d89c6f3a1471b8dde9d973b2c753844f1b214b467528ec9089e363a967c5d70dc94b360d78361015a05c2965c5970bb14b2638286f90c214b1e2bb857d0d4d4b16064817ea58707dc71052c19e8a3a428a3c32b21391e9638286f90c2906161a7824d0e4a177c3d28255030a06248a347a58f4a3f043df87cd067e060c83c4c5398a6320295fc1c7257b1ccc2db45838b064aee3988616a57314b428285970d0a162295bc35314214ad60b281691b05457e05291c722be00aa5aeca4716b20d645c04aa594262ae41ac8aa494e30d4c5384a3f947e2d72959c2af1a554ac65e38bd3095a29aa8e7cacf15b212b450d4a19896228628c6c5252319401e12e90069c27167c8e7452b8a56384a92ec71d24b94a963978f5e86071adc18141cb8e66072a164c669059148ee358923aa4071aac90151df8cde477a8f0c55f23c118ce0968632a2a31acc8a8448b899a122a236c4cd08d91236268848c8f5b0dac3d64f019c5a08546f74e378432387a6e5c21d0446372a6fdce371e0208646fd4f558cfa19fc76c4f5380863aaa13bcf53254a3d5413b8d52a55f086471752ad87ce497a6e4cdc92557116422d8d949ea30fd414e4dd784561e443e84d3b843203da68fcd3b050e09f41418d1e9a77350469282791a7535061428f509a7f04d40d54d3d9f823eba697c3ad225903f604380fc9a57017494c4d279a4e34f46eb827b1a5611346974d3d850209d469f844d1a8103de29580f69a4f349c13a82811a794aa66a882191a614a7e94f8e969d5714e40f9445f9d56365422f8d849d57118c2308eaaa54f37a476182191c4d4a7e6f082191c412d5e94f830d06262d5a2acc55904154176391905d0c09473e2ac91ce843f33ec742821f1c3d01c6290805500e129de53d8a87061e29da952cf5304f23d52951ced72543341c1128df090a3214483c529f972e0c445a3528795662a841878ad690a321449434ddb8892) (ReplayFast.packedGroup 6 0x2ea20aec15d1941026e020809a87a3132c05884d1099e2e8c03e83d10c52189423b43d1899602c4268838712c625842678ba3099a2ea403e8129225601dc37d864d206e1c0c28c84b90b821b8a06fc0b109a213342658ba90976037a0c7c1bb0275037e03e80b109a213342658ba9099e2e8c1c380df12c2258c30d91510a3219ac1d083b31e01037e0bf807d01621344265838701922c1406f85a907f6063c1418c91191e1184613418f899613442668ba9019205540c786b707a210e616d834887a3312462184611841063e26884cb160a3fc40c78c3d04fa31020c7c4d10996258c1e840df89961344058896100fa13345d4861b070e258c8a885190192063c06f83d1a4923f1a06fc4d10996032458280c5017213345d4915102aa258c4b084cf1746312c1f89091093241f421a8b6504de00ac61e80df049a2cb20c7c0a900fa02c426884cd09962ea430d8155070e258c4b084cf1746061c0c79151017203240628519160a0f441f892032122126483e843516ca09bc326802b1fea037c5bd86eb16590f460588ca30a82133c26584d117462f8c1d987db19661d041d2438780fa14d4642807d0a5e2024058807d0a6a14bc26884cb0c262eba058c0b102620f441c380b10dfa01f421c911f07ae1b5c3fa864d032e068c344813c887310e41e880b100fa1bcc0c581870dda133c265853b0a6a1be431b911f07ae430425086d707fe297c5e280a908ea2f0439c8075170910e682d83d1816210e4396847d0ce60e1c03e864d00fa14bc29d80b108721cec1e8847d099a133c0988b83062633241e544398162133426584cf08710f4605884cd099e132c1e8843982622ee21e8c47d099e02c439b84cd07a22eec39d8b83087201f437a853519091bd6058872d08fa19cc1c3864d00f910e603e86370dea061c37685ff087111f605883d1099a133c2658bb90e662ef21e8c13101610e1e058847d0e761cb439983d100fa18ac37d86370de613340c386ed099e0e1c5df8b83177a4c4425087f306f60c2c18790b116991fce26684cf06be0d4c52e8f4716d50dee36390c306f50e1e058807d0c521bf437d838688fb0f4403e862901621bf437d84cd099e132c5dc8387875a0e1a1e8c07d0c5202c437e86f907ae0f42208d0c306f90f4620a84110fe90e1e23e841a831b0f5c1d68c6681633ffc1c38673016201f426684cf09962ee45e1818d07a2297c30d864d0a7614d41eb83fa8c37189c314919887a3133c2658bc5099212d45ec83d10bd24c1c3f9864c87a3133c26584cd17721bcc0c5818717822f1431b83d720fe31145b6862906b21934434853b1f31063605884cf09962f0c5e284cd17720e1c339807d0c6e1bcc0c386ed094206342d491db0d86186c31488630f7a2d3c52f83d707e60fe45f98b6d06b242948b8845b07a12d3e31384cd0996133c5a9418d8162133c2658bc3178a13345dc807d0c6e1bcc0c58187031a14ec2978fb3178211d625083d709760ffc52f80a910d20d645b6815f17e610fc23a4869a2363f8a0c6c4a1070e19cc03e8bc30162133c2658bc5099a2ee431b86f30c9a189c31483d7210212ec24f8bf31666297c0cf8b6d208a0d645e08fe310d2218c43582c90f6e3f043eb8b4f031a43745638f5f17092f0e26684cb099e02c45dc807d0972133426584cf17721aac1eb8ff70c5231124b5c15f08eb1adc1a443879ffe133c05884cb08ea297c5e1807d0c8e0cac5e2838706be0e0c5c2438781623ffc5e184cb099e11d452f807d0c8e2f1425a896d0c8225ac3249083065613345dc86370de61bb4363886b0fae0f5c3fa819701b20e1c4fd92d9170911d67ff84cb0162133c5e1896b12da13345dc847500f92d4e8608bb8901317fc63f44758c921904841896b12da0f5c8608415075e1aba209c6631f5902c620980b1034601f426684cb08ea25e44bb83ad195214ec29783c08fe714d4297860e88eb02c40cb85b688730aa442e86808827104c1eb9108882702c40d18709082611ea219c5030a2a1932218c52f0c990f4626684cf19323274601810b086220241e840b180fa02c488684330c520eb45a944338e120eb48fd4429872e32521e7c3970a6a4c82058cf5b0e0a02c40ce83d708ea105a058c7091f5901f6058931100fa12dc05841318dfa1bec97740b19b9210a464480b102620efc85a40b1991201f405883d708520f3c1dc8415082e1c240d180dd01c23eb4058839300fa4c7c26784cb12d6420c21c83a100550f3e22e8c36874f0eb488a8709082904c6644807d01620f5c21484cf099631141fa8131088e333c5f783b9255a03b45a989fa8263111c60940b19ec632240988bdd09a2132c98f842900fa133c5d1896112c6372461a8c8908ba115435790ff086614642c580b1077213345fa8cbb195e01541d387eb0fe60f3a5fac4d1099e372461a80b107720fd45fc8c2b185a0f4402a8f75074d02c626884cb085201f40988dc9186a32245fa8cbd08aa33541fa83f3183212e466d80ed005a2ecc98d85b1016143fe24f819d07020ee485ac447199d32860ac802a986b01f42148c891942111c61a8cce99434c7c26884cb12c625842678ba300fa32842198f6307ba14627b1c4cf0996134481b8ba299434c7c03e8dc907721344265896312c2133c5d1847707ba201261ac49308aa30d25d8c32b027d)))) (q (q (q (ReplayFast.packedGroup 6 0x256c38c8583103a215464e88a91c12251c252869d0d863ccc2268f38993b12cc64e4583a1ae45bc73445179c12251a110c41d1282223c6668f5b129e10840db80d1094238442d485cf0b9623b44ad871909be207440f88551eca327445484bb1ec6251c4ab913126060d5c31b892d0b06410c110831d058a0b82110c88f118a410c28b80f300da0cac1104c9d836e1c6426f881d0ee20e5c1cc8361260a4b3464e8145128e1a6c24f4f638976251c31d93029c233d8c6668e111eeb1cc497f4e11898a256c7ad894f111e10744a084210a2614044ab864d1c213d8e20e8941111e33347ad894f07260e5c4548f6307fe434c054913d12b53d8e013839300360e5c06583fe9eb7223c39b8f5b1f3612fc4ad84b7128e3ff445484a10b52173c47692cd0e2a4afc4ab4f5b9ffa009c1c9801b072e0fec1fe85cf019533367798ccc878f161c1e34f37872a0e64780c12907013bce0368b709c2318ec7634ccd911e254c66688c501163842778c663243d384620e894108463402666cb7112a6223c20e8941084603440368ccd12b63844849894e9c231e244a381b701e63d9440f84a31f491e261cb83990d561e22666c953199a084c1c983950d120f02666c06d083a25047088ccc883b17d420e4ccd80da33347ff894e9cd724b434e8bf3128d33360688423036e03cc7b2881f1f4a333486b84a11cd3251c70488a89c230e5c1cc86f90dfa1ccc394841d129e256c4a081b7084203440798f65103e3e9466684a108fe251a20ec395072e038c20e46e79cd21b9c7084e6984ea0a0c7344e0b8bd21052704c155224d37667fe80c925ad37060718dd89b5306ec0bd4da1817e34ae1c9839707f915d627d85070aea40f266dc69d20ca1c5431d880d245533560a7817a999f18c421d4cc98642440a65ec78d224932ee0dd9152996706ec90a4caf863a47fa656c4b72621286650c91ce9953192434a4ca38c5a1102650c1b3094e40c264ec4b3036642622cbc5950b2e1c4264cc0952421325631482e68bab17542e2851899232adc555835315bd323e7f485190b363dc25b9c7290d2d124e24984c694e349645388a4106be2dca538c35114e12c1e4e28b071629322655f842115a9321608a8f8698ff096c14a4c678e121bf434b452b9e6e14ac705851b1c11312e31f86450a3131266248da308b236a2624c45b08ba3c22565c48709022b2a622cef1088e3bca621c26d04d2168c1a44c4188b2310416e845b1b41310622d8dc0987b0c8c8bb4c038b36300a1d5c50d075510de7c982de825b0e541d9812d086d30de11781f2986b1874161443788f210dc28c4c2d8a3e15242b64c2b8e56185a4d4c9ab061e26a2613cab3061e2a82610c29d01320a5260cc28b2241304e37d87090c2d302e2e6829497cb0cd45f281d2980732b4135809d056d2fe618b917681b3036441b4bf58252198c23c4bef8d4202c25eec59b051e335a5ecc7310b02414a5e2c5cb0e5641325e1c12723d1020e0418fec90cf219c6f882811aa504ce3378132885f097c35a834c8757096c43c439180aa0e443a0873f085e0eaa5dfc53d03e52ef68ec878697770b2418d901305be0b8c29e864c977319948a34bb5896221ca07ac1b506b602b407a4baf858a404a3cac27d0b721e543b04171895a05c25d6c7d50ffa108c2ee80d1217e034421187d50fa61d8c42580f125e602a42d484009757314c9834ba189ae43ba5b6c62f05a92dae211885096a7393473583351cf12d3e22b84551b292d360cc81a50275297638d8149095a2faa529c739070521a6358922490134b4c7f54807898a1b923f9c269013a49323f7c6470d291cd633286968ddb149c37646f58ad208aa085c10b262d078e29081e28de71c2469583068ddb00dc1428c0a8dd7141427e85888d67102406f46898a1214042c4461b8a16140c2c444c983b64b6a24cc3730e6e17ac388447d8cca0c1223ad0cd02ed10d6045813e87c700d40b180b2870f191c359418ba56a344c0b38d46830f0a3475540df8fde2f8a058c4ab222501f61b985f30e2101d603a8143016201f431b86f309a213340c386ed099e037c5d08b79031612841c38bad038e4af45d584c114a60d7c1bd83dd86160f460949016870f12fc03a418ba62201d206fc07501be12dc27240df838e01d61e883e3077a3f7c26884cb01620e1c2678ba307a20ecc1f1812900ea11e44b08963100a13345d486af07b901d626784cb09a202c45d1807d070e0f441d983e30772258c4b084cd175218a428c8075100e193203ac4cf099613440588ba300fa0e1c06f83d107660f8c1dc8a55077a13345d4896312c21abc264818b0dda1a2c7de8fbb16f606647c0859d0b2a201c1fd83ff17661284054807487bb0f7424f43e388ea01f432084cf099613440588ba3099a2ea423a86631fc210d44b083d107660e1c4b185190d5e0ed406f8a5500fa18dc37986ed08fa2ec4040802b07c61274250864706562ecc34b873516f643741af8c9a88fb05740408fde88eb0f4426784cb09a202c45d183b512c625842668ba908ea064c0ae808122f911d626884cb01620e1c2668ba912c625842678ba307a20ecc357807d08ea126c25c864d0c4a3f8223ac4d1099602c41c384cd1752258c4b084cf17460f441d986af00fa18a428c8bb500fa0e1c314864d0996134405884cd0972) (ReplayFast.packedGroup 6 0x1a262438973064a0aec19582de8a2f0c8c16f43259e6e0c9428b88ad098a25d434488a91fea006c1a988b98f1224c2454c973090e22a2344c4c512ea144c280839307321a244b9864d0c763c942228f08915313044b64689898a25d42508393072a0e5c26084bb12da25a434e83c107860ffc2c080870b5225c480788928a2f0c9434488a910461efc28b48a98902223e26288b28f7f1efc240887b89062612411c48113111efe635801b06a6120445989370f1306ec825468989064afc32cc4c11171143e1e083c301161a22192c32509060c9479b850f090e25b2287c7890a2e0d7c1c843259e6e143c32c89730a2e208c192801a8a2f0e4c3df85171b45208e1af8789897e25d232cc50f0f12050c95f865890430e4c1ca8445088e11ac797465980360d6c1af816111fe263c32c893a8f13181428bc3990f11143e79b83990a2e143c30287898f7e11146d3450f8a261404287850909022614635801b06a20d7c1ad893713121e2447c4517894225cc4b68c6b0036145c1a8835f06b624c44ba88f30f131ab4394864724a5145e635801b0e4e0e4c1ca858312ba1efc3c489690292145c650478983660e5c1cc8bf3126244643c489748f7f0e4c1cc844908b63c1a302c393072a0e64783846b1e09160e1ca83970b06497c4494583a1663ef44b841c383863f6a2a5d0fd25b1145e20f884912e105ae0d8814902d511b634e871b0d8d100e8a291708723050c00d40898f1602221c4c15306890e06635801a863f047c2128fb083fb1c0c37c869281e31ca494140898a9607f2013c7030dbd006e7d6808912b6009c1c9801b072e0e041c480f1199a032a078c0f1129e0224261895a81e302244ad83891cd2251c1c080a904420c7c4a9890b111e033c013850f036e250c7b380f1094e1d7c4548fc101923f7413688ed049a100a1c4c38101520c7c4a9888f0442242c25083891ece253a1c0c08912b60e044a784bf1a550e2604484bf12b50e0618f8953111e0884485839109423d9c044895b070212e44a34381911e088418f8953128606dc48585df094241741c087231f4a439c0448cb10a361e6440d8fc110ca15247ee8591101a256c43d8389098a3e5445486a11045100e87a892c87230c7c4a9808912b639a420189470b52128c3df4381911e250c0db831f12a61c8c110890b0bbe033c044895b10f60e24250905d1f4a32c4897881b103e439c28d85471f821fe44068f651fba423c079808f0b2600b47ca85b9098a12e441d88a9128e0e445f7431f8112256c1c983970b960ffc447808912b6006c013831f097e253c4a184c5115206bc110890b019e02a40658fbd128242a446280f10ebe3f0497d84871236160c3328956863f02244ad85cb07010226044882108da253c18f88a90942129428b4089811216a4236894f07260e5c4a18605111d250e212842112a63ef44a0482188da253c38c82211216208444780cf036e137c40f8f65128602a40784943811216a479c4821811216a41c983970c0b0ffc18f80bf11510226236894f063e22a44a18e09128e1294044907f0e32132c735822112160dac302882f105620843e5886309be1b0c0c18447091d18162368605129d250e2508e6b08da253c38c89430d8602241c9839908b2111c7984943a0fe11b44a78719099639ac110890b06d6218c41586058c9e160e240921f1285022683f860512a611b44a7871909960c7c4548e6b0442242c1b580270a1e0e4c1ca83971f7a2504210888f011202fc1ff83fd0b9e128413688ed2086349c431882b0b0621244ab4d2787260e6436486c30c6e349a424c58107811816236894f1b4212843df8dd90442242c2ef8719063e22a473584bb128e181482e884f1092060c3e5885521ed3686236894f063e22a47048947094a1efc18f8da1115137661ca8397083e3fba3dfc2211216177c44781b7084a4172236c31f11521ae41c98397098237641fe438187260e5c1fd431f9cd60884485836b07260e5c7f189570b061c5483f9045129e40c41ac90a5105620c443187bf219e23b418f81af111e030493d83fd0b521284364431fa0623f8c4ab87151cd641fc110890b06d6160c822894f214a20c43df9171057621b40a3902f072e0e643bb811d0702250c090891b08da251c25b847f0e0642c4184831f004111b6110890b06d63f8c4ab85830e2a39ac83f9045129e42944369031028e40bc3bb8381128620bc256846ca14b1334268894720b62502818d0311fc6255c38a907f0442242c1b5858307320e5c4968bf32452251a1c0c11d070142663a48fdc9cd70e5c1cc869f1cd541167f1904512ad41fe110890b072a0e5c2ed85e3082a2502822c48520633cdc4a1502f8442242c1ca8397019e03544478fefa4be25027f1d2bf129e120477889429f7b0e541cb8e0a9f770304149422184423eb61c98395010e0f0a7ccc0d1084617742b4902e9ec70c8c7f74f5b836e41721c0c39507320e0279cc393072e0ffa799c7392091262e2d891848e3f1c7c4c2872313151c7e38e871f1305088661e8220864b0c940c04e69872e0e6462745e18bc2435a708c4b5095e22ca666c5d707f5088611085eb1999327639f8c018e9a01ca2c1c3950732195c32a891b1802250a110cccd111e10744a08393072e3d6c4a7842104420fec0db8393073216a42e785cb11da)) (q (ReplayFast.packedGroup 6 0x158c05e81db0562033406b8fb91bd2389c03682151d020e649758890921302f406b821310be220c0eb81d912c2260444a88f31f7237a471392a700da086430d8c6b25e2252a448c85f017a220c445893f12961c8c0db832b1f3225521ccc85f017a220c44a88910732222a479c85f017a220c48488f31129242642f80bd110610942118960920f222c443835110f923fe210906e91f342cc83788f3883e2242476c4b320dd23961a988e891a3234444f835111d123461a7835b1149231e475895906ae24aa45cc8ef069e24ba456c8fb12a20d3c49c44c983ba076c1a28347033e1c1426448a1836a0bda44bc35325b1220e07185f50991217e05e918703b2076c15886b9832e460205ec897017a23940eb81db0f021ae472d478183ae076c8a646b9912e02f428180250a22006442f89130bb21ae41fc8e951d22220c45087810195220e05f84c3110610944874897817a239461e8909069e0d74483876f1229217e42f88a103ae076c7fe80bf07ee0fc448788831d22393c6f08e8f1d161084049859301bd217e05e80250032058406583f90b96460c48a890f09663a5205ec1d703b60e4c05e417183ae076c14a82930b5202a40b848238192495a362c0c924e102f605e81dd03ae0b9a05ecc3d121221ec48a80bd06be0d4c4508897120d02f6489887b122a18dc61e89090e4a075c0ed88ad1142225c48388230d3e1b1443587d71166217c0da8883017a0a4a459c1dd03ae0c2c16f48ad90f6245431b8c3d121222cc48688ad115122ce61e8909122621ec48a86370e4a0f1c483869f096a1b1c456c86b0fae4372454c4ad08d9225e0ee81db0711224e2eb829a911f02f4938487b83ae076c424c5d70529208e0eb81db0b52032414d482183ba39b23efc1d91c411efe0eb81db1f751eee38b898a878f057c1e34781922a12c485e890e8edf07740ed90048e5b17bc15c46cd8e4e4baa365c6cd0dd21b2a330c555046e3fea32cc349068a168c89043998372107c2ee83988c0b006c39885812079160e27987de8a2711246f5450f969e363a284c6610ac1140638d8c9b06f1139e25584b509622f2a0c5c18b207d10b66af8f1902ca369220ec1b3036206bc4f643c783ba076c35b834c87331c946534397884a437a1cac731236d0e4e2e7829487231eec3c043818e0a1b82120c1eb048108861b2814917f507362eb9142830712d474a4021858a0b7a00dcf370042088497181cd00360e044c4401b839a008411092e3030622cc00d8393073239a44bc842d09563cd422c86471e750e06010822125c607340c188b300360e6470883810c0a111478f422180424c440e6887b00350736240801b830622b401085130a020e5c1cc822112da07340e384e900364b7c38986f90e5a06c44b9847f12ea19344b4835f096a18ec6ed92048443060c45684b100420e4c1cc92d0830700841c983991c12060c8b6822112d225b425192d0844300848b68e0907260e642408ce112f210b46d884571e69060e110818285ef17745b5422189020084289850107260e642419019130a139c32641838a1207044b640218b063cdc1c881830ede19644c1802107260e54287402181520e4c1ca8397078e23447d68897044222cc0d78c6b07820f0c00d856300da4bc44b1841d082e244401080cd177203bc4928d3d0ebd088647f8221099e0e5c1cc81730f7e31ac492801b0cba1c940da830d05521f443e687b710560bdc34d82bb18720d244bc86a5126d1dbe1c983951092160c79b839110f6196679b84810721160e95f8f370722060c05484a10b06196425b8143097e25f400d898f029206c4832835f0edd160e79b848307230e444b68583003631ac28443918b060e423dfc1751991160e2c187bf097e060c05488a912ea22b41af84b714ba25a23dfd2bf0b07060c1c9839912da14241e3832b118e160c07886470cca1efc186891e8b0725b405484a112ea160c45681751992247c476835d019223ca2c1c35f0b062dc44ae8087227a224a3dfcc4508b2111477f471f837605dc192c19d0279060e192818309023cdc284c48712e50f1e04583c6830731ac00d8ef1064a060c25083930732142480c864705b62eec4ba891f11da0d7c1a988b91159142624083258a120c9479b896c864b060c2418985064a262438f82dd05b62eec6358435124a006c468830d1cf20d7c3df471f87260e6441090391d9d0c962418985064a1a26323860286630cc421a46038e521b7c3818386864b0e4c1cc86db2031060e3448481030614243448393072a0f042c0887a83070e4c1ca832503060f021c0c35f070108861b2836b04422442192c5090d1212044c141c38e4a181a0c1c50911f2070c4888689064a0aec1c9839707fe3eb42d488ff0ac60e4c1ca8397112e033c1e1806d0306108c4b18417082a067c0d187090e0a180c4238601250a0e0438f4603872e0e6424f8979019e0dac47f84cf1f823f74155824b03ea0d341848937124a1a9432e8faf105623442c3871e83071284301884f0ec61f2c0798183035e22cc44784bb1046418c4bc41c38a1223e42b1841d0442258c0e188971de64bc247fc5dd0bbe258c20e891091f31204344cf370d1225b4284d217072614241ca839707fe4afc1e183c101163faa476c58312ba2dc4043808b1126231c210830d1f552316323832b05c1) (ReplayFast.packedGroup 6 0xbd43278309117d05c647288ea81ab00a406a832d067a075c0ed9271052a0fc474740d583960354014832d017a07740ec88eb120622f444f88e90e360d4c3ef81f711ce04cc47884cf02e222040da84d125b105c60ec88bd03ae140c2858ffd02e24a7a0e5c029065a072c4758903117a23a447b871b06a6132c0dc879d09a31f543e680bd06d607740ec81db1c42393c73681f705460a8419c88e7231206441bfc64f2485072e014837f0395123649e84a512650e16470835311810dfe196833d8d8a46f20e5c0d5065a072c36288a6839703540e586c51175072e06a871b067a1f3c42a81cb24e2032425788b0867b07740ec83790f3a0c2c19e88cc83971c6c06a802903ae076c0e588350d9107ee06488a48397075c0ed869f114a032414940d581aa0cb40148161237a072c47588e90e36437434f87cd0f7a3f6445e80bd06d607740ec81fb11fa1f7c0fb82a311ce04cc47884cf0caa20aa0fdc8bd03b2388405e81d903ee2ee447341cb81aa0cb40148161237a060c0eb81db253a0fe414941718396162206ac32d005205848de8903127a03540eb81db052a3a541f68e8e81ab051c1968959036212840b8892903f6261c253897f06fe259c06a842111360306060920886ff0f5c26e8f1083f707740ec84e5032a0c2437d84e281ab02f406a85e306d607740ec90ed091a1ffc08e87d7070a0c020b8c8e1017a07649614029865a07740ed83c7068e0d14424869b0df205140c9815300522564470892912fe22ec18681b102e207ec24884a1094e13a44c341fb902e1f5c7ae9289130e13ac4c64171805223844248929017a07dc0ee81d703b2076c1bf8e20805307740ed834502a6064c0a283470df2212419680bd03ae07640b884d10a0207dc0fd88a70c4600a41bfcdc31c2a38742c9809309e235c2014c0bd078e22bc0fb81d90f5e00a41f7837e80530f1c199851503ba00a40eb81d903b6391c6e38e191c66149c2c881a9088239123d7c3f11c49188e0ee81db068a054c0fd926f113d0dfe27488b1094a0dfc8b5908a83f702f419681dd03b60d140a9817109a2212428081f7078e075c1af88eb128a12b40fd829303b2188c1fc8e2a8c470ccc0eb81d903b6373470d8e4b07de391c3b08f770efe0fd45f38e4283f70cb41af88eb03b6075c41a41a98c4606a40fd450192320d7c45144d191860d7c44e4171865a02f4268850103ee05c445e44d183ba076c1a28153068e1a6c42483c703ae24644738921114606c425684d08a0307640eb8dc503ba076c70b834502a60d1c34d83c706660cb428087af02e307740ed834502a60f1c46188c9113a1c6c0d8817089a3297426890c88f5f0cb419983c703ba076c1a3834502a6076470b8193028a1be405e87af114e22bc38d830d06f21f543e687cb1f82413c42887492115214625084a509d222c23d7c1d903ae37140ed8e1706662144720885f1c7e0fb41f98e3b1c721d843d78be690bf07740ed834503260d1c37c83c7094212cc25684e912ed21460ec81d7065a0ccc1e381dd03b60d1c34d834502a6385c6e288350a0323ac45e88f5113e0c3425681b114ba140463780370a524c3460d484983ba07640ed8347068a1c0c8fb47fd817e1e0228bc1d703b6396a1cbc5a9072d13462d480a90535102e45280ad110d0e4e0eb81db07250e660658780870b0c2c1bb433d861a408c491432d83ba075c28b40d7863607740ec902280ef04a403b40bd817a134419680d711e62254210890911310cb62688399017a0e140ee81d903b6035c8c38fa3056221fc38485db0dfa1c1444c80cd033e065c899834d065a221c39181d703b6222c0dc833d11020d3c7298de904f2214219ec88b0372221c44284cb08161ff2177c69f03720da4265814721ae12cc40d8fab0f7a1d2c177833c8ffb0da40ee81d903b63b7c731890d1c79102e3628906870b102c1cc80bd03b2076c8c382b10dfa065c26483851185132619381d903ae49ca205c4d1036e039c2658399017a220c0ec81db0e4e132420587fd11f21e7442f918705621c242ed80cd2266243c48e47fd8fb2132218cc31906011f660ee81db091739bc19a8e5288170ccc1ba81d703b6225448488d508160d4c45688491319102e06881b703ae07640ed918705621c242ed8705033e068c899892708160c2c939440b8e4e0d943ec8fab0faa12843fe840d08160e8c1e6847b093a25bc4bd865d0242122a264c0bd09a213240ee81d903b6461c7d182b10e0a491449c4895910607640ed8fa312c9132639381b711060774264906f0f3a217c49783c712be129c25288ab2282259a42fc4a11759132644181d703b61324497885f11d249c414a80a90b523f4a42fc1d703b6217c7e9827d0506375242fc1d703b609ec1408dd489a3217c05e888312c20e6446689091302177426881dd03b2076c06b91870562225447987090dfa1c14066819f032e44cc1a68923126a243c196894a921f0da40ee81d903b61c940da8e6f1ca6389c486c33912170cec17882f31fad24260ec81db1f450e6605e81d903b63e8c1cc48918c9e0c221ccc0bd1106035c484839911e622642108964873302f40ed81d90562065c10981d7254e186c8b28909017a461c384913303b6076415880cd01ae075c1cc889912a2249c393830d1f7201b4975439992121c8c0eb81d9254e))) (q (q (ReplayFast.packedGroup 6 0x76c445834f181622020fdc1dd03b600a480281850367075c0d988e90b96396a0e4cd3904ea34820d9c01902c207740ed8029200a075c2e681fb0535061600c802920aa07240d98029030a07740ed9005017a075c0ec824d12560bd413c88c303ee38dc18d891884f30c9c62d424d8992006401484c303ba076c802827901ae093213cc1dd03b600a480280bd04f224d444388c1019e3f1213cc725017a075c0ed834f05ea07dc466887f117a06e4938829501520e5a126c0bd03ae07644918917110a22fc17a80cf084a087480486cc839300a40ee81db200a02f449c84c911aa0bd40fb80d7124d06ce00c8029098606140ee81db005240140eb84c905be0c6c73a8e59066a06ca0c2c1dd0052075c4628184836702f449a8887118224e43d18916830b132430d40d9a17a00a200cc02921260062042c2950bae00a200cc0190052175c94e8019810a07740ed8029200a02f40ec801911d2227c47b8147036609344108e2106760a8c15080d911ce06140e440d9817a0a8415184cb06d607dc48588bd0e4e0362126c1dd03b600a480288d1039343544754185899602f41b581dd03b21c9c3ce87d50f9a06441bf882a803302140ee81db0052401405e824d126a07740ed8029200a02f412688a5049e09440eb8025003206141ad827504f624ac0e480cb1a4106160ed81d71cb6077401490050f02072c1f883f70b963a3c74589391d22107c06f40d9a54a23aa042c02921aa03640ee81db005240140b7808511d505be43d802881b307740ed8029200a05bc0c280d91255061613981dd03b600a48028025003205c4065840b1a7105be0ed816f06aa393a0b8c1c9005105be0148185069e435445340d984e607740ed8029200a02164688e4e8053009400c802904e60cf40b7839902de036425082f3010a00a405e8171230609e412684b5114909e62818511005209cc2ec816f05e60cf4042832d03b6399c2d88939116a25447ec914521b905c60b780d905e6021401480bd02e222942598934830b076c727416f817a00a40b78171849a076c19e8e4e82df00a419682f31256021438d80d909420cf413985030a220e242ec8ffd126a12340aa81bd110e1e0405e80a909ba42ba06cc02903ae076c278832d05e605bc49580d9067a021474a84c1097624d449981b918dd05be19e8029017a076c19440d985e60cf401480bd03b6036487888a481b30614179833d010a00a419680bd01b224ac1268147219e1f0c3e087bd0ee61ea443193050f76222c4a8906d19b224fa06cc33d010a00a405e81d703b643743ea87cd0f9e1dcc7e087bd0f3e433c06c817104fe347c13c816f1c0e0fd422d8e0082e3021486e87cf10aa0cf40b8808481b30614179833d005209cc05e85030a22076c7328cd9125e036473382890bb241b420540d985e60214014827303ae00940ed80190b62347c49c80cb07de03620c2c2f3067a0214014832d017a075c0ed8185078e0cb40148085067a0bcc0c280bd03b60de44958329849a39941c283f90711061605e88a7115e229434e824d214605340c287c30f821ef445a87cb0f521f342488cd906520f3406c88aa878f2514499871b049a3d6467b82851ba10de60a4833d010a00a40eb81db0e3606c42678bea85e70cf4042802903ba075c0ed83c7068a21240a982f306f2248445181b1095a2974267cd4118dd0de627481dd03b60d1c37c834502a60f1c04283790942419c26884b3099d0de60ee81db068a054c014838501520bcc042871b028a0d1c34d833d03ae2fac1bc84f18b52396a1bcc71b21921b240dc886b11621f5c95f8379061e22da274c02903ba076c1a28153067a09cc01280190731134645784a51161133e256897685e70e1417983898a2e00a2179c1dd03b60d140a980a9065a229c04283c7128a12b44248919032605141a386f90d360cf405e836b03b20fe42748ee11cca38fc4a582f305461c643ba4385867a1e04014433d810a00a4139832d03ba076c1ae8361118e0e24453408580520cb40ee81db12b202141a7835b127a0e2445d4085805202f40ed808511c21f7c0fb8929109243c449e4085864e07740ed80bd00520e14126893d068a0cf444d80850f350e160ee81d903b6385c72e8e5f05da408c494433d805202f4196895903b60cf48a4893c867b0cb44ac81b5017a033c073802904e60dac0ee802503b2076c00c83c7068a21240a9897f028a24a406588bb099a0d6c0568d351aae0bb41788bf706ed0ca638d92d921ba21f20e5c1d71bc105c60ee81d722d21b2a014c4c900510356194858718b500a619680bd03ba075c0ed802901aa05c446188eb1256072c17a81f712320e1419a833d1b9d0e160ee81d703b6377419ec21506362d4a17ac1dd03b2076c70a83351c39072e19682f5118505c619e87bf017a072c014832d0a2a07740eb85030a22076428581db120623a40b8871b1c42318c6f08e4f03ee0a8c10a88e706f204cc3e688f1231219545dc921c867b072c06a8029065a0cf448188e9110205c438d81b525b2318c268433d865a49c417a80c923790bd60eb81db052a49c40ec8e211bc2393c94f82170b26024c67e83f7077a3a4474586b31d19072e01480bd06d607740ec81db11c222f446083850e361efc43f8e2118c6393c73680cf036a225c15183390faa1f340c89189023a) (ReplayFast.packedGroup 6 0xdc409381aa8fef320c93447f3867a486226bc4b509ad1fae8f6831323dd1f7e31d84b50d951f6606a82b88f83019403081aa8f7f010c5df47bb814206aa1a6cdf31db2089468442af855e496a008c011069911d600884748ab700442ad47af802232622cbc0110b2d1e8e0088ca28f3f004465d479d80221fca3c0c01116d901f6008807c8ef70044945477980224c2204ac011012918b6008862c8eeb0044983477180223d0a3afc01125711d5600893128e9700448d4462f802218ba388c01122a5044e00881128e1b00443bd46ff80224002366c01110ed1a16008868484a30044128460780223e02127c011049d13ce0088710835700440d544d9a2ce38d226bc715242511ae0dd8f4d0279110e00881d90d9e1b542e0900103f510f67e6864c846f13cc1e94011984a004422782371916324c63b423788ca00420cdc05d046e425a008c60718f631a41f98011088e00443a58c690c0e31ec1f3819b07761b3438686ff09ae136465a8cdd198211ac20483bf1902183c2ff8ba480231d2c634860718f60f9c1fa819b07761b348bc8cb519ba307c6608cd3071a10240488443185e30ec64683bf087a1fdc01a81d51902004402b8c468e971b34665845d18651b9e2128abc8d9b1b3464f8c288d9b181c63d8c9303360eec1fa83f307ce0efc6408c53197e1b348ba819b00da2fc465c8cc519a243142048f9f0fd51b3626b84d9183a30346088c1518a2301a364c3c30aa61622362c4ff0b111ace01891c0805303b4014414180620502357c5bf0c29069e3aa81a68d4f00c4029821700e51a9611a8c588d332b2c56b456f8cfe15ba346c699041d197e2a983b683530cd40d446238a0a426a0d3c46b0c31066e0d3819b0275181e22b8c2489ab00ec946443d89ae13540808109087a334a2eac07b0055174e2578a008b9b034487445758e121bf42f885ed0a321a4a2b9c5bf0b9207ea2b8c5c10ba20c622adc0a1026e34fa28cc6490c8207ea28bd1e12259144611d87968a1702b489d450381b21d2a280c7230c0d13c63b8930489db049409d44e98a5a1762269c57f0af207ea268c4ad259905e61968178899f02942d2826c899706ec3cd81768993038401544bd8636440a0aac155097a36a21cbc39704be30240fd434d869a06ac1569050898747cc7e644c1884647aa035c50b0aaa154c035802a89331aac36f44918ae613b42b8448d805e01ca23ac5570ab5102e04592f48037006c8af43c78036323a1d5c01b18950e6600d85d4872f006c2e94393803615d21c4c01b22510e1600d926a86ff006c1d5409b8036026a1bcc01b0d5d0cf600d880482bb006c0ae433b803611d219cc01b25b90cb600d90cc8653006c353431980364bda184c01b258d0bde00d8d0a85eb006c60242f38036498a178c01b24910b4600d90828547006c8cb42a18036400a14dc01b22c10a2600d8fe884ff006c8124279803621e2128c01b0d19093e00d8f7a849b006c7b0412580360492015c01b005507ee00d8518839704c47ff41c38e0a185a0decd33043235720d9c35f115106162ef81c282e300245d540718a2a01c20b7cbe1187d0536355920c823b1ce47cd40fb836a4a2206fc4d30931036e32f8ca480eb01d461840d980ea31d206ac01b053e02f406d40bf88464222042c4ad240901c633482d080530894038402588ba376a00cc0bd03b603ec06f90f1010a037c07d8019005202f41b581dd03b2131441185cb051209e487984cd029a02fc44080cf036e009405480d511de178c21090fb0ef21d7c08e8fc10f7a0c244328fa105e2239a06ac08520e200a2012c02900321314042872b0b961b8c3828fb5004a14447a580d507ca3ecc20d83b90809035604280290b9600642628400817f00a4042872b0032172c7da84c5004a144483b80bf07ca1002042c0df01f6006405e836b0a2a140c288850b010a05c40b7888f030a06cc0e588eb11f6239c2ef872501b223dc265879d0f9a06f40aa88f50d4a20ac32b80d481b3036404241cb81f602143fe8018836700642628028830b021400c80bf02de07740ec8019005213147a6831882df021400c888f030a05bc07d81d70a06076428588bd11ce4a7c5dc8588830b05bc07d80bd03b2061496188bc830b0064447808482e305c4042c019005241540eb81db010a03ec410816f01be02f41b581dd03b2076c44088fb11d6033c2ef81b50e4a41e47278e2118c61f3419c833b0e96242c415811d1122239a0b7c0df01f602f40ed90f081bf03ec0ee81db0052401405e81d7030a221c0b788e9036624e4196892b0396396c3c08e4f036a16a41fb83f104a2093c17b8e8b01be3a3a0d9c1dd03b600a480281b2830b00640ee81db005240140eb80bf030a224c4744185803202fc3c080fb8032061405f8185003200a426280fb0379035606a921c830b06140fd824d04fe0d3c1c984c911790a26014872b0032208c2e58fb511e909fe1968029030a1cac00c827f128a172c7da427f865a06141c988eb04fe252c00c802903ae076c2e584c509461b9a13fcffd0031093619681fb017a093413f8289123109fe18d88b303f607740ed8b52849b09fc12687d903f50936126842100520614395801903ba076c80288230b963dfc45c428983ee0bd213fc18503f60d3c13cc01910463ff447b424d865a07ec014818503ae)) (q (ReplayFast.packedGroup 6 0x3a1a39ac7330e69165e29a85970d9e1762222c45b088a36325d0c5d705392dc673d85f788b636022d0c5f70ee916762ce85a09313262401e80391a251bce14486f296db086471848cd8eaa2332387c417082a453c0cb81a30e1d2d8e5b18d8496d7263c4fb48e586e223925b2cf191aca058c6de4b6388923a8a5a9ccbd229d2ba65748b4f9d4e3b642328d90963f0d048f182d492f7096c4bd4b0da0ae3fc46e04aef8cda426a574c21d1c4635c42328e30959707c44a14abd9faa0a62556ce9b08ba360a552c45d1d8d29a69578df094cb258422e8f4e924719844914a5d950626942128a8494af1bb475d46c58a0e1b12522c9471d21290e7448d8108ca39ea51dcd711c46113c714497f833625fa347c7290d1d144e2898d688a1f2d3c287845d1da928de7158ed1043237b2509cb7325a5280627f85d892fb25f475349ad884a108c5b2498f9eaa3a1433d8e88906b067c41a43cf879e0ff2373ca57133e108453544c1935a32244d684c10dcd2636168841a93170a2415b49899a9200d46c249879aa237bc1408e96930b1c0c38285609307378407b8e8a930337848d78e8a92ff25648d78e9d1d3e388c75080931ca125f671182191bc525ee10281fa9237246c4bcce7b235e377a4bbc31313ed04ce7c39269026525d667092d112e7115c6c249718ad2290a4b7c19502ed23ee26d88fa8887174422146b3844a1aca110c1b104410f1e00c83c68677006419d4389a30e0e221c2c01907090dfe27e837e84f3006413c49518d6225424b6c28b247d22de14588b68ae700642b945c7803200aa2a5c5c70b7a00640fd451783ea145a266c1af0a950886266822092d3055c97e49678e3a417a3afc4ab19b516562ca875e853748c414d42f580320bd24b2c41923c1258e46a8afe92c335a46c982851a25257e04c91d512bb00ac169c15705a5256e0dd901f10f925666f28de71b8637a40498dce92af388c10a8de28ab702742ad4955921e125a49fc62b127d093618292310499244e48981d906010dee38a837a8e0318b423c425184a20eac38042d380320b4c1a54953822206aa4a8c2cd068d253e5278311146d252e710821d1d2d251e4a38aa506be0d44556494794424adc509494597be2472169c25f05a60d224a1d1c710d23f523d1c1130f4519ae33584f292831cac371493f8c52045a347c3190d1e1b3c279493d9ad208646b8493b8afa07ea398d1e10785191600c87310b02191430b493983620aa249bc35915dd2356516835f163d20e61a8883891831cac61585cb0e0a1b8a37fc6ff162e120c58646ff890e120458846458bca179c46a460595d22bfc1868aec8a2f002437f43b598ae191430241338a2e04ca1d9c3b3076a2302053c19d014e093249ac43f203124ce29a864c92631cc46098696925f021c1e5492d858a2342495c4b1095e2882494c72119ed136626c9162837b06f46914927953e0c3c5574925a3c20f02491c78d07811a469548d2082570b1c09545939c9a3a0470f8e7f012639f2251ca1f141e0c3c50943b7894629a2033c06702520eda0bec4fb0a0e1932051c0a302ba0f92049c593012610240be90c486af37a474882831d890d56092813c869f0d541a78a3b06ae2942308c5a309e50e4e398839322f6184434885e50a31020e04192931fd924866f08e97044a33f21a7c34f06ba29121aac35b06c20d545b1491f8e561b7a26ac54909a924763ba862f05cd07268a681c9050209ec6e7491b9cf235141408dde9233219c6f08d47050a3a6248bc03d1ad12456293929a9227230c1824911918642c2487c1a3121b065c09e490b83460bf415b490987fe101425b8f6e8c670284137412da36a04b431949078d6a1ac426949038e963eda47ec5331f8d23ee5e684b3094a299247cc7090dfa1a4a47bcc851f1123d62a9930a91e71c2c0d2847a91e31c0c478468f86321a3a478c5a7118523be35b91e691d71e842cd92070ab50f6e1ed87f483871be40e14699a04e1a623e0c7c1041123a67fb843a91cf14840f348e5918613ca008c2c500212386030820e803f007400f48d58a3247f2468c31b2161233637f820e919337e46fa84091bed007e009801e8cd72e8433581fa8ba7128c2e948c7a29e3dba249c49307fd231653984af14d9230e336866903f523061bc88bf82ba12722d0c5a109e5223e14f80bd055a098444748bb98060aca45cc11701a922de60c84fd1f8d22d616782e2916717bc144923b04dd22c604e80e4915729341aa8b5e8cfb22ac33f867d1e5522be0dd8176915b0c6434848ab9dde19ec77548a991361c0c5b948a7812e032a452c0190e560c2436f48a3833e065c0bb489d84a2176244dc6470e521b7a00fc01f067122660cf819702f5225e0ba81730355225611a90209127065c66a4891a39a0d6c1ae8a2085a70b4c0fd425186320942447c1250f3d15b636a87748a3f147c2b6488b826e04d404a4887826e04d40d548858fba1a5429a831891070cb40d54881833e068c08b487f86de0b2c04a802a90fb04947c7487ba5223b1224dc15d093521e66f48d4d05023a4243bc37908fd21ae37d87090c29217e8ad8e868e031c2c38086928d5f179435748518b420f923cac5910f2921266eb82a8906b0de424e482385ae0a72410c15b100b055c01544918e861242095c12b022d1ffe0cb901a8ffb) (ReplayFast.packedGroup 6 0x2c7e0148ec08d871c543614b0784463782582d1a5022d299e0be91a506f103be0da907501dd129e0dd84a6900b0d143a3880494c7323c6e449f9947e2f445388997084a3b0a450c9530dce27e44508e94948b130452248b1855a22c2440c43705d11f66399869685730ae444087d894bf0ebc4c64a55890e120c52f487f83b621fa0d4c2750351262e0508b1e92bf00644c540e181c2441a1a1c5a5068523ae38d930086ff00641bf431f8e460c7a1b8c1db12bd00461b88010825b13fc096401b83b6006a459d1a111d521fe459924e8edf077443f43978ede0e5a177c35105dd252e4a58e7889972d5c94343b7876e298a253c17722ae132c0a88cb8859b0b345ef43db97de105c16784c887630ec41ed44a5894e29b453984a514cd0ec61d88c50937f2c1c4d0c9bf1386108c58248c39186029a4cdc38124651b9e3738a55084a266a0b4ccc502d2059c68b499b8dce266c52a43c7a5a628041e344a7934212cc2538bce96cb1664274442d885a2d92662cd9d1dd205946ac40a7814e0c12660c59b246e432a334c115203104be2838669025d32fe06a8cbd85123dc2245c48b1d2132ee0dd8cbb203e030c43e4cbb83761eec80f9157197302042ea470b8df61c2a364c6c9079532d612b8630994f06dc90749e586260c444ee4997a4ea265c4f28351134532961d785f10829328e7fc8d82991f0fcc28743b387420eca62dc41923c2316a645c2d10fe900a66a78ed11bda340c0148eae98cb112422e8f2497c3362c7638de91d862f847134a19943200d401d8d28943335bc01b8d1a885b322c21649ff838e04ea1d9c3c92622006418d878d19de1a641d683b30982286476045d38ba627fa51dcd0925c23b1a11fcc8f147608fc139832b1fd61b146e482dd08622ede36786d50e962edc6324ca1926a0b9a4c2c98503f528ee51d83c098a3132420d4bd584b22f5251dc32b14750f6e01584c907b528ee6478dc905ba022c2eb827306361e3429a91a5193e144c765821914751d8662889ee8eaf1d5c3b0409b8992026c20b495d8526257420b870f05a6132264fc51322e62d8a64dc3f9262132666f98e31042e342219ec33d225532568e3870e98a331444f64c8f8656323a649c9070691323e1938552991b427c15b4c8b82ce05a468d495d8032471c052895c99131b3c36a890296cf10942108b6697ab035415849a193422f52502cadf15ae12cc50f49ff940a12a44ff48c5918a12c425a8bd4990b10ec80c406380c60ada634d1af18d13206019803d19c931ee33d863c98d3378c753822519fd02de05b80c318d131de5e88eca98eb0b9c3fb901898d306ec2764c639ae2058c6984c5b882e1054070929891730ac40cf81a3117131666f48ec3044a340262bc0d51ee1314e6f691731d492cc66f68ed1044a340a518c5dd0bbe2d74518835f1661314620f842513cd228625984ad178e2e345d488a113fd2dee2118b7a9897177c41744c981ba13221c0c6fd0701311e37e85609337107c4cd44798e1611e22a9c553079531163a58fea98771aac6674c3982c6359a619c423170129be37d8c328c63320c9348347068a18c48f94a6394de12a45314c338e061c243354a558dce26742118a548e171c0c384870b0cd51fde3fb91a28b6b381c6b581651a4911069348c9508810d0e052834304e10b16162892d0e060d1a0b9c17502e61eba1cec39d0b690de61bc849e8947253c2514a39896a286a4a7c94f06260c3451c4927924e2b02285c1b70a151de609487788f771eec2654c31a3461adc93442f58e560bd430a4c2f9a8e3a440768cfc8f77030c05b81250271027604e87ba9857319407b8c3e802f005c8e94bc9818a02e40924a7d9452264c2108a2494b3164438349fd93fa2a0a501c9ab13220d7c4dc4611a326184466b439d9f1a0e72053c1a3014d27f62108a7c8b070e742c1851e934312b45e448f59342108452c470191ea07ec19e87008e0f149c38381e88c5b18b421d49fb93fa27ec2418a02985328fc2438850984b30840154ba78bd60e22591cb7513f928ce5198b2306a22c9a5bac421090e12045d349fd890e12044fe485196ea214253bc60514ed307e2938140983b48849884bf18b7e221258bc129225a4c2c107406780ce0f0a4d4c9a9136d271e58b8bf1138d30563a581fa982314c48104c0d91860c1a605c107057d301e27984750ce1301629e8fc69807190400c84d297f714bc2c44bf789a6181e2cf85a30c0d03c644d870301e1043608682d492cb259482045538aa63faa268c5b10e2e13425f9c3eb08292fc62108b088aa7154c1e14bef85a210525f5cad7084a26da5efc347069209844024bd1928e29c45f5856910a12d8694482a924ba2f421dbc4e7095e0eda428cbdf16c20d645cf4495880a0ffc24a8850940314345004beb928e29c42b48b749767152487149f9947e29c4212899692a7254c4fc8a0508462eca4fcc41f084a27e2396c5051ff61cb244ec52d0af222725f0c67b09a92da61af8b689463177c2ee8a3097bf2dd45274bd38daa1b3c4724bcd884a28fa2fac2b90bea4982214c3af085125be2108af6833b06744b74ba5974a3a120aec15d093d2f2e2ff8ed2976f46bc61f4bab8bfe364a504c00918fa319469d8c3e91e31c24478495394122f4c2108bb6821b04344a948aba4fa22ac6e94ba58bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x264c2118395944a072c2418a268483136c12080fd132606dc26d8487090228b4513866300ee04a420983a3144a03441978a2f0af6499c2ee8a2b06563e0a197c663070d090607e832f048229f2197c6fd0e12227c07e88770bb628ac2f285e7242e28a453e88b9145a3e0c1ca830b065e0eac4508873144522e62ed8a2b242e121c51445db8dfa176c7ff8a288bb717e424385da91431284271857a8bb728b451585db114121de384911510ed22864508a2c8bb74afc07e89930ac6176c3848a2919620e1c2bd48a18dfa1c24195869690ef289c43b8481145121de37e8ffe90a7050c51142419452214c43b82411456109407e899290ef0fa407e8993084a28ac7ba84871459214e5148415075a12045134241945203f453e85e9048216045168877077a46c420a83d9114109062f480fd113e0f2c1e0808b075a214c5168f7504822fc2450c89f0b0215f4516887701020ef43f9885290ef0f0c1d68853890a289a41bc42b1f0d15d62ba841a8fb316440e947b18b2a13a2201c40321b9061693f81848b67148c3d8874501fe20fc27c88530b661eee2b2863c8dbf1cac3d286de8f3f08f409f426f806246fa136c1db024a09bc13680d50f3d1e7607e827481cb13140bf405980b203923b0ce7519f208946ee440b833e102a3afc19f06911d5e6908ce3044a3542398c26d04d2168c8e8471189162e7c1b08a4e8e0306743ce819d0e211bbe9118afc8d6724dc580468d8a46146c76c465f824604f2312c6ef0d01188e49a82e486030c0457790b08b8b0fd428745a19d023b0c10e8e268b2f1d7c5894391872220622b7c56f099515ee2bd84b1095e28ba034c1d900d200aa2bdcb19096a28a22b7c4b10945154e3558ff68a9704a409e4509998240ca273c7030df2165a269c8f111a1129e8118623122510de21b8dfa891723541ae835b14e506a62c881a8885f00641a4842f130910de70782151c91102e0d1811709910ede25684b3159d0ece0cd873086130c24964423f847e3a821ccc3ad17dd0ad63b091dd084a2dea13ac32704830cac01082b5073237241208f530daa1b3c29a83b30b1231148d08c55187e318413a8bb6876737241cc86d50d9e008415a87bf0a6a00641e085c10c8607ec5048474873309040108373878a3722169c6fb1ffd0ad62a9824180320ad429a82410e1217a42f3860b04fe18a47f08bfe84830ad4120872b0c86185c2bb854a84830ad416e853500420064169921706e615dc30683bd0b7e15cc19e8775128a4684054824086e70b4c18d8923010201ec09a9217056a0b6416e85350042006460981c306e622cc8d2817d1fc22ffc37f83b10392045c0a7801686e72f7c45d42d3856a0b741e585770c1a15cc3ba816f18550ad62e582b50636020449180211ea60b4c5d388b318e90b4e33482e6856b0f2c15a81290c1618342968019169a1abc38042b5879600841e19217213e3f7c6508eab2022004c457865f106e0fb41eb818b076e4b52127c96f15f509060e486fe847f116c6c542119d8637a41118e80840f24ac51c8ad8825f01ec27640218bae0082032c02305a609c2010c23f14c60064103802100ca04bc1cc862b05bd082e4d68b6e825f15ec100824280cb008410982070b8a08fc2e78a630a6a09cc00c812f0116102c12087bb0c9a05f40fa86250592002410891b900ca0184823873d049e4a0407084c707d2314c0b8c4e7076d04be11f91768043081c2e2823f0b9e298c2d4801906e6008409783e907e60fdc14991772622082c1cc85190c52189439e8fe102e238dc34c420b82fe45dc14982570832141c0be90371fca3fdc450842d086d04be010801914c6173c2e28373047e14d415a86410a32243c1d9895e8043006453185cf0b8a0dcc103823f0a6a00841f483f307ee0e840978673063214643ec8541194a082c03d817f1fca22fc0c586e7086f0edc760420b89b213046f48ec30d663402097c64d02fa46947c98625025e082c71b8fe126221a621b9c3730c82134a1b9c17d1fd5008611f820704e60ad463589791302006453185c50a320b7c1b98021197640dc4a3843f1d96088c289437385be09cc5d89037231610fc71b8c9e856b081c11f8a630a6a10da13cc4831561081e2e2823f0b9e298c29a827300320a3416d82910ade0c64320851909a61f6410383e907e632940bf818b0dce362c6a6848b1ca63adc01a808f0eae02ca103c23f14c615bc32080190b8a14d428c81eb05b60a3480984a706e609e4103890f056911867458d8308c23a52253c1eb0ade31ac2e7823f14c6190400c85c509a614d418c87d90a320a4416d828d0b522ec42538fe518ce462c1a38509075e29144a5899714e228fc51884251eb6114c750456f94c607bc0f5829105b60a342e2823f0b9e14d400c864d02fa46947f589510ade0fa41f988c302fe45dc0c58ca309462f44742456f8b9e07ac531817d1fd614d48d2864d03de0a4416d828d047e30f42b788b905921a322b7c951003204bc1058989094e31dc4a58e8b1d2e39e471085490add0ece2af83c086df1bec623423f864e298c2e7823f07ee0fcc1f485350b520cac98882dd258a469432686c5064600640be88770c4e18941d0829305b21cf40b883b31fc201ec1dd836f10c227e494f869886df189c00c895d0b420dbc4508c7282e307d462d8e1302e1) (q (ReplayFast.packedGroup 6 0x36bc3cc81d5071e163c7be84091f2a210c6d585410eba3e5c67483bd0f7e35cc2a48db2800f001416e8d951b061afc01980071b1236546c585231a263df4421875d1f2e339a003c3bf07760b746ca80071b061afc0198d890b1e0e3c30e81d50a463e542dc8541107621043df8741108a18f428e84831b6a18646ba400785ae35fa002c1ed07ea0b746ca8d8300660b5c00286591afe13d422c8d78800b054c02382dd1b2a360c35f80330a4616a40b688070a3e13d40028db91b6635f48e2828b0b76210c04387e310b633b2002c2dd1b2a00cc6c1851f09ea16a40b68807008e00146bc828b01fa16ea002c2dd1b2a00cc6c1815303da147c27a85a902da201c03a84a1008e00146bd828b125e16ea002c38b0c3a075435f85230b1e47142d98f95107621042a185450fce211431e844d0cf2159c2b285830006001400383d5186a0da419b92272435147e16e8d9505ae11646cb416d85ba36546c1803305ae05b41458d771afe13d635f85230b222f6c41d8f7701fe147a0b6c15305ba36546c186bf00660b5c18585ad02da31046d9416d80660b746ca85231b061afc2dc883d0e860b5c0b684f50c3a366c2ff86390ad505b629185b91082211448289010b523e5431e85670aca2a240b68b1c8b5b16a42c5858f0b2236e46db8d7b0bfe026460c8cd7163a03f48268f47182d07b60a981ed0b1e36220f6c2dd1b2a0b5c0f6861d1afd07b601982dd1b2a148c6c186bf0b72210442281ed0b521b9414589051202054c7ca863d0b5a0fea32cc23b1f9516b62888613163a15946c841ed85ba054c6ca8d8300660b5c6bb86bf0a4616445ed883b1eee03fc28f81ed1b31147e30e8be483db1e5419a8d7e82a70b741f783eb08bd00ce6c1827300660b746ca82871a261d647e3403385ba365435f82870e0209cc16b8213045a08ec0f682391afe339c6c88d131ae203f40ea861d013215244b6887f006636141fa889921760adc0a98658806700cc2d6851e8e03360c13e8d768b5b0e2c29185ad23761f6c3f08827108a1eea374c8a30e01174e2e98d6f005e33ca155c5df0555189637486248ed3243c15b47678a0e0b24107409180aa02423acc39f08b236123a7c61313ed02be0f5894680df00b408d87690ece1d643a7800100de084c005879704e602ba0d4c527035104b6286812c910b0b844424231895608c20ffc29103fd15ee16e857a9257048c88b48b180c222c2088c11113152476107850703b213ec65e8208913b06e407e8ca6863f06dc18f45838a36160a28acf5d16c10f6e2c0889c86e30dc489041dd83ba0f6a053d231014d026e020809a825b145409648fb803232fa479c0191925147628e8c7a91ab076c4bd47799596133a2b9c53517a504c62f49037074e0eb488a813111e60f643bc870b0ae615f48bd48cd81fa2692461c4bf259d1c561b487150cae1bda416c82d0d012006435912a8fd314b4905416982d233146ad81631b3d1d9673c8b071d2d14060dd817881e703cc3b285008ba700c401d8cea89bb059c26e85ff14d512a644c83f91145121629a80210bb1109e4a984af0952174c5d48423178d08de2ff84091f220e9441e4091812200b4076823723ad0e962a387e90e8620041d2856b090a109a0b6c16d0c2510de0bf8436917745fc0bc43a982fe090211bc7e70e820154204823707511aa647d92b08bdf17bc35448b987ea3b4a450c2e10c290af61fb827482971a8c15e814a816f006405b44538656227a0bdc45b08a6363a0a7c1bb003222bc8ab8cb91fbd025e0dd801902f605fc7ef8097029e01042ea489f803206ec44f813c876300641d884c0913f2f2438f489383760cac09e87b5209501361d0804c90ef063c3dac01917911df66fe85ff1bf107e630e81d503f21df43da8c6c90a7083c283810c8c5f43e4430460d804203c2305cfe518ce2332059cf8b0f0e1d743bf87e7006e163c04883d5210a02cc244906a85c3161430686af01fa008417087970aee214c306860b0a5a006448e81fa88ef29bc23b42e18aee03f401088530c1a182c13a813f1fa215cc317877505c1214e07e819904ea06961df8b4c833306940cc813c801b00340f347bf86364562253c22500aa09ba23ec127094d07c618e847c83df075c0f881ef04b201c44bd479f9fa2184a292c0fd00410e76292839c8e77023c7b58759107e306c059835917b51aa635490b6804f1bec013467180420a722edc6d70da2191c3a5858886530064194889a8b7b0324072456d8e421a02095c671087604aa10bc053042e09ba0b6c23b0f3d03a60c480e902d910de0e4818b04810e066fd8dcb086d0b36395852f0d9e16f4305856d182908c60a4906084033d4c09f41ff8a720064808804704620e045ee859b01321ab40ff80fd182e0fe443f873a83ff07fc10082cd03f508c602390110a72176c8cd80fd07ee305c1fc82310e770e2444982b68bb717ac919438181fa0fe429c80190bb60a243218380846308bc11883ca8bb7011c8cd8f7118ae224c60b457b8f7e04fa1cac6370d2909061208a290bb6090451488530af617e41208a29257e1cec1ca8a2d0116282c1898e808e77090451483952386289c24192bf14590e56193830b145609045148a0b1ffe090451480fd13261ccc39d8a2d144615a465b83948bb7485c515457b848228a495f8a2d01fa) (ReplayFast.packedGroup 6 0x4dc1b787a1044e1a44374816310ce09021b7c05f0a4a0a74113c05f1bde0cec1a381d300f6010402f8a69253e0cec71b813700320fd41138a37254e139430984dc86c700241b7832900be4a7c0e980fd1c6e156c10c838506c6066401088b2870b09cc14187a11dad0d8e1b7821900be0cec0e981e90efe1d0422b8a3706c60eec1f38eb11d764314953436f80120ca402f929f03a638dc2ad833b1b8638b401d8521070a07a43c3876d06de041c16c8e1c870b09cc14187a11c5d0dbe19d805f1b8600ec22b811b146e116c63183f51c450ca602f8e370656017c19d832908ae28da194d12506521bf42f5836300be4a7c07e83f307ea0a744338fff137e4a9a194c00900be38dc16c81d30ab6006415b819f06de185c37c86d706920d8c022853b065219321b7c2b7033e017c71b82d906de21a41b1853b08790dbe00481d3003e017c71b8323224a4a7c07e855b026e00641b180450a760fcc1fa82270652193414e8867254e424c4d088aa86c7017c19d834788b625f219dc05f127a364202fc00500bd054e6a481631d15017e02f815318ce1da20a9c3470426074c07e8043177e008416d805f034a252c61e81530ed20cec2d08613070a11621a3c15300be449410980fd06c61e5c010898f0e9e16820a9c05f1ffe1bf43b4405f83a6010c1098019000a017c3cb834702a60dbc0e3865f1ffe3d242ea436f8426017c3cb83470a7e074c02183bb000a03f400c85a100f62084885886903f610bc1b782db059622b44c7802b236227da0a9c1530c250d1e0a9861302a60d1c8e38213000a252c0e9805f187a1e5c1dd80fd0b421c3c19d83af08b20ad4373860d06a227dc07c848713c50ebe2d0821301fa4afc8498851132e29c45e884231d0a0c4c5ae41538426054c02f4347800a252c0e9821300be30f43cb8043077603f400c82990b42184c06483f507d602ec988807b0a1e049422c802b05b604f487981932256045c0a6909480bf001402f83628677010c204405f8676001429e8c3d068e017c1d7849489eb045c24e9094892b252c2d0864d01fa4afc44f845994e22f344cb43af868e084c0e9800505b6252c0218bbf187a14f419d80fd0032191c1e085a1212610241d780bb024a04f40cb842913ee0ad41898b70885310a464543afa0462dc44a78c63043a3a9c22d8d9080bf11640e9821305b6010c5df8747068e14f407e80190e061c1435a81fb0ac2017c1d78805004222dc24a445983a6006402184f508710d1e10981d3000a0b6c4a58043177e30f419d80190c4e18a43208643068e116443484f580f6208222ccc3d18ee01ec10d4347916e0d1c0648c76881300644ad436395d2290a19dc1d30086084c07e861300423aaa113c32d234d087e08381630235086e0dd833a83a733bc10f81d3044e086c716421f99de33d4682821d03a7001410f4003866a149c360859106c61f1c3e48f770f0a074c00181e8868b149440442e785ce00141714065803207ec13886b100c9079e1b58c4a834b095c1a2819f0c5d068676185471d59066629385211dad05be47b806882db06ec8c740098332317c0028009187e05b410c816f18f905b62048c87034230fc611819918be0b6462e81a518fa148408381e708ae05b463c83f517f906960d281a0889b0efc09d440988ba308a0b7c1a1077e05ba1eac0fd0ce10666185819882db05b4611439d8b220e721c7c41b0dcd0e2636886d70a2d0cde392893886531434092827107120adc0cf893e85af132420b423b9aa603b4762423984960a62105c613136901be2ff8ec0804f0fd47684005804e11740024027804e01bc11c83ca80df001416e806f0476058c6aa800500de08ec0b382dd041508ee16e8e9a80df0b7411d806f04170fd476a406f8416001416b82dd1cee041c6aa806f01da3b1a11dc4570009082e16e82391a1107e60fc816702ca358a0fccc391e4d009e01383b9066d03e65b3820a811b296c1a98a3c80eb17146e44027804e08e416e806b8b8a0f0a013c323004e01d4226840905ba229411c84590009009e22683d50a2214cc11d823900ea001416b82dd03ae01ac01386e501ca230c25c8fcd06520f9c37586c50b1240845f791fb0a8248b414c80f9071e30bc34c8c8d04e202340fc81630dce2a921c7c0f913f501ae191806a83f3352c6718d551aa6350c698838f0b1e00bc291810703f101ae0eb82d7047208ec29983d500961444226806b000a0b7422c406b91e621a488587470b1204949368969213e01aa22cc8af01f22ab44cb845d1475113611c8fde881301d416b87a506910f561e1823985ba372416e823907ce143a11cc23907760efc1398075000a0b7422e838b9d7a3b6c75a8ed91d8e08de28d8236866f0b746e4423985ba08e43cb8dc883db04dc2db41d585c24aea0b6c16318c1054e2928796800b00146c98075864e03f413a80210f2d001e50889711481001616e8153000e001468940339fe2133c4b588c6800f00cc6c28007000a0b746ca8d830d7e16a41df83e702fe1b941958d91031619ec539403399ce3614003800505ba36546c186bf0b520f9c37280f91b1605fc076818b1345001e00282dd1b2a360c35f80330a460b5c003807509ee18742dc8d151986365a03ac07505ba054e22c8d9480eb0b746ca8d830d7e001400380330a460b5c68c8d971b5a))) (q (q (ReplayFast.packedGroup 6 0x4549348635087e41f489682d485e3453c64a41e58f1603fc0f29134803f17ac17082f10c1615dc2be801904ce001414a825b03f6007c1508611059f0b3c17346118bd615dc2be801903f6242c49f819f0f7e125a305c04100860a72178cbd90c16485c37f80fd17b20b842f5801f04ce182c040857d1f361cac1df890b003218448cd80cb00560cb417882d91269184600289188c17099c2f5890b05c221ac8c84267827e182c37d89550cc215542f5801f003215f404082668c170b847cd433f828e06443e1833e81e706dc07945bd86be23b22d9c9b713e20c344ef439383ae16041c9459585c2185a2b9c8a10c2d099e164890f053607ec132905882b70d3c0ad886903f6099c870432583260c922adcfd1027d147e85c8f90856f0a8462b82b704c240542ca82e48897247402f4441869e2602183c17b12e50bc658282e6806300c494a42cd9e3a380c6af887b01663c42144c099226d04e61ec8bee80f301e409c41a9803209fa05ec29f017a0a220aac527020e0542084c6cf0daa0b342ad40e59ad2364c1418d828007039430586430d0a000c16f8109098a06ec879900b1132448c8068095021a010414d805d060d0426342800305be06ec305864b0c860bc400c86db20162264891900d021a1bcc2e08572800703942d982bd0c160b648a0831b02aa06ec072868505e216f40b081090dae402c44c8cd5012a11040018cd7217614147fd818e8213182c16c914102aa06ec07286850b7a0584262928f21e6226428f86110007396c0d481091bd63a4c7668e7100063952084ce5b0d1e04242258d688d1f112c6c941098a4e04246bf8d83000635da084c10902a106a66f68ec91da6395c74a81a91ce51a1617885bd0c16301407241e7a01a402c44c807881b303640f3467b81b21c5233cc0d9105919c606c91888cd703643d6419181b20642332c0d90eed196606c86f68c7b0364436463981b220c2317c0d9105d18b606c882a8c3b190c32582d08c1b183448b8de28c1b00fc01d8d8485e31314178460b898a0bc407284c50c161b942d982bc8c170ba480888068c0f2f240c745db82ce05422eac52f08b207ea247c5350daa170423a81fa881b1fe4406840d0de2123a2ddc08110f916e62ae8a128b6f31946c1417788ba111c6dd412f80260074097415180763e140f4414f8032035412c817680ff22bc0a8814e80f3006403f8079067505de09281aa816f3f7c0dd80b702ed0ed62df8884872f0f248f0805e81b7160406d83b4858b0b24162839712590dbe2b1836e8b67021c503447f87d611fa2a2c00505390aae1558fc3066d00ce19385b300661b4436b82f50a89093e12789bc8b67172c2a4403387720b7484984010d160b648798033053a09de89586fe806709cc01982768b5b149c5f64025804a36fc6ca45a1848206c40d789bc843b43940188bbc837b06f410e8215044634da10ecd2d043a3472004c009111516760048886821b002408645958012214a2c1c0090f610b3600482cc8acf00242ed4477801211da2b0c0090c15156e0048c448a93002464445458012240a2a1c0090c5905ce00481728a83002444b45338012301a273c00909cd148e004859c87b700241ed451f80121e8a28ec0090cd5145e004868e8a2300243e04475801211d2279c0090ab5137600487ae894f00243c0449580121dea04ac009012911660048774888700243b8442f801216521c8c0091ee50bfe004874a8227002408942cb80121a12136c00909e506ae00481aa844f190414741db98523a520aec13f0132076c0208125202e09b414582df0082026411381db0c5601ec015828f05960572147c00903b62fda0aec0990082076c03d802b022a089c07e839100da09b48bb828f01523f946338f7502ba126c0b882ff147e265c7b48a7085ff0bfc0aec4c707de057217fc49b02e23a52113c13f011609b41c8817d0516220429d852f0132031c09f82df22ee10bc1138ffb00ba0bfc14d442f81320a2c14781db0c2601ec01582cb022a31dc4c1436380120d8a1c8c0c904db03f404c826d226e04fa136c3910fca335c04c80c504da48ec165864d0a7a0b7a1c8c1db072206ec1d7cbc902790e4607e8099226e2ec21c2c2bb0c6e0b9a190cd691b0e36446738199094d066e004844282db31ac1649013058e2ee41d7816d0aaa066c1c28fd106420ba21c2c0090032192428c80810c0e23ea0b6c665125a049c809832105d619cc5b9869505b605b41a78e791d2e360c3b28de1062a00ec1c8434f869e0e121d7c321027d0e1612088390d650ca66f782831dad005600a8328868f190c32581fa813b002404e8354867700240dd88828653008c5ea40939232062c1d4405f80be0cec1a3836f03a60eec758832900be0e147a08def1cb238b419d92a701263aec1d783eb052d0ebe0498ebb0c2603f41d78407137e10261f39310875f066401d8fe717d21fb21c2c32906de3964716805f03a60e1475383bb1d624a9c04983e91d750e1602f8e3701fa0e6c13a436f8676017c1b78691006a0ca41c281d308b6115c4be8a3707760fcc1f392a704ee29a42ff8a5912b10dbe19d805f08b6115c1b7897c870b385410c8dce86df0fd451b436386821c343b743298676089c22e805f1be62db476c42278676089c01d8362844f0024194805f253e074c71b855b0676) (ReplayFast.packedGroup 6 0xefc1f383f307ea0684044c4490111068603b843e821f0cac087412b8042145c2ec410f821e019c00283bb077e184c96081ed26221bec89583f5053a246458784831635043e045810f077e0b9c29d812b0c260fcc2e591a5194504ae08782e71b0600141dd8087077e04ac02f87bf02fa0e2422b8e94825714ec00c86991e0244ac8d286290df61c0c38585c102721b8c26083f507ce0b3208dc4231781043e16c8045063601ec2db80190fee0454279802a81673c6c70182231dcd02266b08f231e423c347028f171e260a1428f4055827e00642dd40359dce19fc78d400d9b1604ac763800d047e0b6c737810708ae046c7608035040900360958ec7001a0b6411f808907763ab46c58de9007601547618e81042219fc8fa4089801a04ac76382d9027d00366f4800d00aa3b0c0958ec7047e14ec6c58c711cde041c0448e2703b202cc6808c5921ca239c22b8449043a1dfc3c38ec11d7e3ab47bb80ff0ea60fd4314855f23c21e3424680011a9a07ec14f82eb0016014402781af015a058c2c58253057e0b04351833e816737a40448e271b1600340958ec7047e0eec02e8b1708ae11247608ebf07ea0fcc1f39095096e3534762887b01663ada044cd8b00aa3b0c01d821910321e1c3a980890d4e3402044cd8b00aa3b0c26a803b043220643bf8741047e0eec0878eac801b0154761823f1b16084c0068e27011237a4122803b07763ab440c84d50efe1d04087c4830c3102260068e2702563b1c6c580051d020b6c044400d801a08b411781e51d01003610980551d8608fc6c58de9007614840878d011d2220643c3875308ae123476082510019043e6c5803b04260154761823f077608cc0d08e810cfe470202ac0550d2208fa02ac23f02563b1c6c582dd0d160efc6f48d010ba6073c08783b91d5a0e3402a81a718220b641708e6f1d8a041c293835703d205447ce877f0e7e02ac6a684570485069e11f83bf1a0204ac763810f07723ab402a8d8b05ba37a47138fb9183e0bcc762827305c215242c1410f9b1608fc1df8d0102563b1c16e8de90d16084c11a85851c4e014c17986a7183e09cc3a68ec50e8208f4273914b1d5a18640d384691d7e18a47bc91db087e10ec0ac810f09e909460b1820484870fd4760423d87e221e2102c3f51a99080e1c4817c83cb0c2c09f411b88ae3b041fa83e707e6353475b8ec51d22058c143811b0eb646aa044ce6f020e084c17680891a0200bc02981e5180102260fa830b0112090c1df823e811339bc11e8ec304260bb411f867f07760c5475680890f7107be32186d50d9e1b6c2e885c100320b445f7851d07d20f5c2a18974833701ec0408820830f19a4173417787e61b6c6e440d58bae03541fc83f30796022c7a9891a829b1b9c4df835b056903562e580d481f3227420e8a4a81ab1b6436982ff01aa10d47f540d58db21b4c17f852d00321b6c2c388f904a21d542cd8599027e3fec1de8592817b080c0f7407d833e035449f82ce802b005461e807c802b0064487807b002a1bf43b48767008a424c98884e10c9a12f41aa865f056d01f61df83bb002a1cf4001807b0dfa1da43b3890f1ee21bec895914f01fa011405e807d07ce12e436b843b05d21acc139898f071627dc0bb40bd8336061c174407d8ed2243c7b880fd07760efc34c807d04221acc7e481ef085a128c740407d871e0ad44fb83130d5e360200ac3bb073e01141df8fff2092414c00a807d00be1da4384912b0d3100567ff83bb229e01ec1cf80fd008a0efc00a8797131e27dc1088be1162e1a6200ac07b003202f43b38015116a00aa05ec0fd004209cc8248fff229e243c00c895f017a08147b890ad004603e412d85bb0d9a0b9c61885b7185212641f2898f071627dc095c45d1b1503e646a82c70d660b9203ec90f040a0c9402e81d9004616ec0918fff0ece02f47b8914f162e03f4326819b00fa3fec7ea829b029a04aa03ec0230a0a157403e83890d5a30ec355811707ca0b6c20080a90d3227ec108838f056a27dc07c8d11095624a2102c05d0ece02f47b881d906720a8413082650d6607ec10284a705bd1ace0218c368d631ccc2b0440d881a211a357ce7902ce3a0a348c3bf027d1a1605e8f70874f0f5c1d346358d2a13ae1de813e88f300fc640403d807a00ec67844598e421c6c5eb4093853a024a179c03b23ca01ca0d3c057034e123213acbcb1da1065601d82832365027627386d508b2123a033c06701fa18d2033d21721260bcc3f4931107f20fb4033801904e9019e07e9311096e008417987e900ce4b4c0e081950d2a00640e3808b0102263c04e805f143e2b6c56989b7150e134456f409d97860272179c067183a03f401085d90b3240cc00c931107f209d60e3808105e604f20cac5350032019c849827518264b9c98c84eb0e6e4ba435786970bce0fcc8d2819508f22ffa13ad09301fa008450092bf126507ce388896280cf03f498883f304ea0b848498021257e2024033808b0ffd019e849852d05c2008491985d90b321fd498883f304ea20240e3806701161e6a033c02125a606ac0458066806f18d401085c904ea0e840f983f307ee0b842fc868500be353c7688ded1c56148401b8bb28d1f22448e4468580be081a31ac27507e64c422d9c9a913ca16ca308c3f507d60ee416a457d863604fa16ac2e7004a)) (q (ReplayFast.packedGroup 6 0xcea097c31b0535043e18d8b46809b017c4c780c0807f020401f804d010221da065c019025d02e62218246806b056c087804701fa184c86381c30c2e4aec0ff87370e56001483980b90196229c1fc834b07be0d3c74a8035094902e60238005003202e20adc10f2472043c0ad8613202200141fc81e682b7179c37e804701fa006406582390a7a30140d482f71ebe18a40ad82939d26360c2278e8a847303f491e87050bd648bc02388a706961bf40028383069e3122087c58511f902a6054810e80f30c9c03c423589f608e2096c667025900fe0028234806300fc0184287800a156a13fc5c30bdd09f6149843684db09f439d40d781ae134a132c43314cd09861ba851481d306bc07440bd800a02f2128c127060108f600c88048473141c52f41bf87ae316a0dbca0125a60f3a0d9c7670c99047e3be8dfe8183030456b8143023e06cc06081c115ad06ce0d980c121262b5a08fc0c1242e2b5a060c1bf036e030408f41898a16435c0c484f1103903060db8adf037e287c06082bf15b603f44db8a87015a44f411e40c1837e287c0db8adf09b628140608aab04c22b6c128869f028e0d647df919f084a02a42d482391049098613081bf143e030455581b715be09cc46e88d90bf21ce42e782870bc109860db81bf023f2adc0d981bf09b606dc5028adf023e287a060c1bf09b606dc5028adf143e030455b81b3023f09b41328ad28183236446e81bf09b606dc502827304c22a6406089b7023e2b6c875819311b60084900884d10d209fa130c1b715be06fc26d8a05143e434412b8ab706be03f44db905704c10a861509246836f06dc56d82bf89b6003407e8bea856f109400641b7837e287c2588f33156e136c0db419b83361e6a150c66d05890a1e07e89b708423dfc560423d95821ce411e41bf837e003212fc0c907a906fe0018adf09b603f45f58adb037e2adc257825f242e2b5c25780fd136e236c83784210d3204c4560425f836e2b7c1ba835f06ba324450f8a8701921e220dbcad70e4e03f44db81b7050e097c26f88731036207c1858fc11eca41c45608fa900da000c50f835b06a22a1c555879b1fe6313412585cd1531097e2e5872b01fa26dc46d842115820c242f48fb30dc6247c17f84c50baa287c1ec835b06a2169c543825f15550a1e3958ad701fa26dc8378421047a2b02142c0fd136e2b5c2108ac111b604c434c426d82921c9c07e89b7036e0d7c0f2845d0999099656b80fd136e099456f835f20de108456085e907ae10541d6869884cb172c25c86ab1281098647f8ac08367098456d8adf156e287c1af81b10e3603f44db90dd0faa1f3c3b987cb10aa4c4413284a115a649e40b584510365099625b905b175a2b02130cadb15be2adc50f8ad7262a03f44db4251818226da122c31d01e1090e62d805e847f0264928423d8bd216547bf40b9817221f211ac043027d047e08f8fa484670df483c8458845f167c2d182ca845b0e7c1e0421d8aee24ea10cc01905ad0846394857104d9082e1fe83ff02ee131a102d0972532183a0fcc1b503c9074e0e983b1001905be8ef816f243107b6390871d15f9079638d841108d907764df8c5b00be29720ecc0cd0321073e8f08559083505961948e96821f12840b283a88113065c98740359cf219fc74b401b892220f200ac3bf002a0fdc1f583bb039e09cc74b8e8d001a3a6411b8e8e802b00d404380150042069a00ac035021e0eec04383bf0112073c0f580150d2a0e4c16d92e318ce05fc00c890f202601dc635857500363b9c0b4838e8037360c22b8f191e523c9c26082b50bfe0c340ee4015806a073c0f58089021e0eec04383bf0036005498c917b14a64be4487912b1f9e27ec5ba81d909962eec16d8aac83b3360c22b8ee8802b043c0448035039e07ac200853f0029006e6c184571e310056022801905320054052807b064a006c8e38943005604941a1903712d1073e01a81a781161e5a044c0350a7e069c849810f01120b8c6c192bf234a112474940a791e2029a0d3c019008a0eec01a853f07ce043c04482e30166021c1df92c10c26069c04583250e3e45dc3cb8273039e3f9445490130692076474882b503ba0c347768eeb1dc608dc77241dd96aa12045a841d989822b7455f8ab515aa082c5518a1d1552034417741cf80f6022c1df8699002a017c23e8208834f0efc30983bb010e022c03d8b170343017c260800c8113011401a853f07ce360c08783bb010e0efc0ee82db0cfa1a547488089096e49a42db408993ee11743cf8f2b1e1e3cb478a8273046d00d66c1810f07760efc0d082e90a76220401a84b907e60fd41f3808924d20b7a01ac3bb021e011417481a10a76220400c803501660fa494781d881672fbc20b86290c56102a01ac045077e043c0d082e9034e0eec6c180350a76220484981cf07ee43cc7fc853b110200640f282de806b00d405941e5a4d210fc35583df2431069e29d88c1110106866c1810f07760efc00c867318ce068497180b3034e0fdc1f48415076a073a0d3c3bf0776043c6c181a1008a1a547f281a707d60792059cf1b1c063c2c059803b23e9079600c8ff900f601dc45f9094834f319c7ba92e30ce6069c0e781d9921e106a0e7c17f1b06021c3738cc50b6a07e4111808b0981069e78d8e031e1602cc50c91f48343043c6c182df0776) (ReplayFast.packedGroup 6 0x3442ee80f28123024450e81c115aa07fc0488453143902460488ac9012a120c060409581222b2495f848115a9024604892bf018203f44da81af0122050c55a809515ba12d431d80a9195a2b42054c35f0d3a0f741bd4095a12602460488add15aa121c19780c081232b5438c84b1025203f44da81af11ae234c24380c108262fd403b8abf09820e8c068912f0122436c2f18a8515522a5c65782570fee0692048c4b3031101f6212872501ea01b409f406385a644aa02cc1e317ce07846d94035852a004a019c0130b9e001400c8013052a0a7401985eb17b215dc01a873905b2242c02c92c5002600cc5ec85eb12160b6400c8577006a1ce414e829500b2096c10e86290df206940ed817108fe25d202cc01904b608740d2827307ea0164614898080b3030c03e8540806b17540028c7e80270b8401a80130ac6016403180b507fe133c90b86df080a131c2498c8305263ccc1a7406385c216040028063077221ac90b827680b30b844358581000a018c02c83b907ea4c6413b406b801244da02cc563016a3722019c5cb0ac600cc36f4035803200d45e4819c806b063c0dd807f012a160403f80410026001417080630382006437f813100b1004e2f5801f191a004c2f5801f1216063a009c03501fa07d400282e100c6161400687a510d6037c035824f0bd618543898013003e2f6418585630b420aa43e887910126036c11491af01520ee413b40358b0a453c82b912508320ee47d385a50121004e2f5801f191a17ac00f8013006a0312009c5eb003e004c062d09f1ee101ae170811c8027006400980c4806b0ab407e8bd901324a5c17e803509fa14342cd85a504c6018c401811d00d615041fd83b90c9a0b52035c23f0881004e07e8099252e155400c8cd700261a94035823f01230b9c2aa80190a5e07ec314809080d73d1c2ea82e6802703f4009888f1ed9018e07e82731232396c031912119ae17ac485806b0682039415686a5035606ec7b640e59cb624641398063003203160a9821c80d7396c48c827300c6335c89085eb121603f43d2861506923d1c0c982890275018e72d891904e6161407e850509fa143411785e50b4a200c062806305fa185462d8739116203940358f6d047e083c10682eb10de0d3c7368e8b1bc22f8c3ed80ff0216472c74991a51d3501ae48c8e5b013209cc3988541003e0fec1dc864d00d5031613989190a0a161407e80c51eda303c0d440c59cb6246416c85a50c220fec48c817501fa006472d8099018a0494139818f01960ef400f8363038a05ca0d4ce5b00c6246413982d901fa08fc6e4406384e624642f28e5b1006026407e81a90e6208fc144806305cd06a600f85e51919054e286912119ae125c0cf886880c7396c48c827305b2018c28686272242335c3af849680c7246472d852f035209cc16c852f0d16469404c886b0aee3f841e180631fbe310a019c03305e902d601982f50a5e1a2c8d28090815324646f18d851a92054c7548cff1f16467405a4091888a2d8a019c79d07e6024401980fd004200141fb8d51130e02a46c840338d1603f41708021078a0fdc01940919da20efc681800d07723abc00c83e905663ae404883f71a9d0ace345821302120b841a2411b81fa27ec5ba811b17450a6e52a8a6d09022982142c16d027e01ec1428c670566243c48e4285827e05b4330828511f20aca142c579027e05b400c890f0e5a1462134c25123150716586826882bf149c79e412d874204b49364011838a2c740af8b15257e2c6c0e0824100222c3c0a193110dde12dc2cb41c582be424c58a415f80220a1206ac42913190046008815f048203540e2415f83820b0458a4011962a050c00892bf1635004657e90930382090458e90dd0f9a1ef43e7885505360044185830f057d00460e38afd03da424c0e08241163a43743e687bd0f9e215414d80fd138a06bc25a86ef0c760794589815f07221b1c35b87d110b204a43128563206e08e40458a8500be00444704239825227fa06ac0d5070e08e206ac4b1038a19bc3318aeb1636035486a8afc81ab0c3c06a42c18006071658e84af09b604a407e82c505820c2c0e28afd0dde41bc4df890f0c110b061208b1d05822bf40e2c1c50646152a162c2c5061603541918afc858b06ec2a542c18966035215fd1ff15d50a6e1208b1d096a2bf438d86ef15e21a7c8b883850d8d035606a828589022c3a06ac0d50473121c58d40d589b60dd433180fd222a26fc7d580d50471091e07e89be81ab224c37786ad01a908e61ba88ab15e2000c1a98b1c81ab0cac44d87290c8e03543704187830e1664010822d09d20f02116c3e9030f10542f685f10042006407381fb054608b2073c4ff140205dc4cd40db81b6061c54180e7134a10944fe8a8507ae382c1d6848114fd039e07388cc830f036c54184a1187a29ec83784b90d1d036e46680db15060adc54240db898e2a0c45e84a10b96061c53d823920de121c06d8284847329ec120835114f21ab444d81ff890e03020c3d0d5098d025e0c980ca80f3070404b8ab30116070404b8ab300f20c9c3ff40798382025c559807f00322f2403c409780fe0064303889f063601fc44f81350082084c0048453003201ec04b8003065a00ac1fa8923030e017c49f843083cf06ec00c83ae82b7084c225405981fa0064092807b00b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a44010402993ee006419e8024804300a402d80210776037a02dc05b00e21bf438480292126007404e83bb0d2e022c04e807b0311027600e824909b2130202dc071005217042929093003a001c02d809d00320f242ab83470189027629b85250032028407382d080e30e8401485c10a4a0fa400c8537003a03540038797013a10640708ca50fea03740fd819f032e01c405c409d8052424c292801d0b82035402d800700320f2404e80c481ab035406fc01d027d0356014909307d2037c3fa80d50b820fcc00c8537003a0eec09589f700320c94834926908ee009206fc01d121d00a606f80670051037e292853724660fa400e80df082a1fd41dd87fe81bf0fcc292806712a626fc3738361030500a629b852520664b2c91983a107ee0fcc1f48019212200a44df842701bd039647a8a6c81ab007416f405b83ae14e418c8b730bb100ae195802b202601dc97180fd0032227c0658331027a04fc0918129008a001c1df869518ce3f947bc849b00b6035400683b10fde05c41c0918b1ff616e4142815d0801035602d813f008a01dc00c80e506a9016e09f804500ee0efc00c890f0776319c20d8355000e00ac1f583e9014a0a5c09f833125c603f41428269034100ae19580a90c5614ec664807725c603f400c813d027e243c02d8123008a0434015889318d6046c00a80d5200e053400640a9865602a409f40f18a52057a03bc32b0d2204fc00380f107ce3f94192849f077601dc21f82de81e30fcc44f92bf01e2131a0c9c6570c5d062e31d915482ff3b6c22e8d9282b71c940f68afe81af120c57c40af80ba4992054c3bf0d29021e12480c080ab149c0f4404d860a244c0f890f30fc9012e48782b10d0a0b243304033856a25dc2604007834e07ac1df853f000a001c34a8525010e0eec01981d70c2601ec487804d0ece24744c68127202e0312019c033077e001400381a7051a184c07e86950116003403d83bb121e0c940eb8189229e035c20b40338116001419281a700aa45dc00a83bf03ae424c80b80a9038e049c12c825d0a2200ca003c1a70a7e00141df804b0776021c045807b121e0c9400a817f000e196c057815b001a062626089f700be2c5c012415b83ae453c05980d7846a1de2057c005011630f402a82db00f6075c84980a903661d1c019c05f015d001e61e8189000e069c29f804b0a4a001416d807b047a05fc02a8015010e243c1dd83bf03ae4c4461492f90c8643cc4c6912b0065001e025853f011601ec0d382db047a05fc0028055002a14941dd83bf01ae3bec77a8edd1dfa39846c0851b0a8e164419a8af51dee469497c80070312059c77c40d7834e1494002808b05b6035c0bf890f00f60efc61e81892622132c243815b018106260d3852507ea0a6206bc53f11a2035c5dd83e721e505fe0d3800500aa005419280870a4a0efc6338fe5257e1fbc6358f75087228fc53882b7132d0226271808909c905ee193869881474aac6b6845d1c19028600c861d013a07ba04bc7290141013634a804c81272d2c1868b7e806700944fb4013806614bc3458013064e159c362864c807f006406a4033806600fc1dc83bf1fbe0c9c988868b0a5e0b640098895000a03f400c801d0d8a1bac049895f087a26348ea82951cb626fc006403f8d1614bc009803f026e0c9c364403f803a0fec01980cb064e004c00c868b0a5e1b1437586c901aa0204051859c8067065c0d1844d0169004e2bb803f263205ec002868b003a14bc01a801307aa308401987a5018e1f94326827106e2025c434403fa42e00fc0bd80050d16007429787e50c9a131c01a8013184200cc1818270807f05ec16c800500321a2c00e852f03764694495803f01963094009417b80321cac17b857282f315b442e885682eb06d40dc89c282e714341ec839882af001400e829c82a700742a28012826306d40d8899e807b00f46b64035803a00d208ec90f0fe9046e4838fe4814323e434981fd04221b72034c129082500de185889e804b120c08d402183de08b200ec32700ce003407e879d004214dc00e82e10b060fcc2a4899b01fa0074170879d077200842c185490a6e10bc1f983e900320f6c2c486c50aa20cf42a98f570049007600e879d07ee0fcc0bf402981c222ea00ec02901fa00843ce8537000a00641fb83a107d20fcc01b81dd039222cc3d08509003a008c17d805f03a61304168862b133500de07e80210f3a00141f983f70b9616fc01483e9006e05c483e826b04f900de01b879d07e60fdc014800504fa03f4010800511662cc201bc79d0b960fcc07e8021040e3a54799868e80531e7400283f707e609f408e8131178a1e7407e802107ee0fa42df83f30742070c002817f006e00a4050863302ae41f40348171163d00a624e817106361e3401441318f3a0fcc03d8081026e04742f580fd0f3a14dc00c82bd0b9607540bc80370366143a08ec0fd0f3a00641f4841907ee13041d083f300be047402e850103161b9a08ec0fd00421e741f48419187a13041f98537000a2cc408e8003029a248208ec41900324b4c1e38835084d045e2928688821717f435d863c81eb2d4c03040f38246045a030c20900c2073a072c5250176100206fce571a9e09ec74a40db8546319a062cb6b0019030e0c98264816b05ec1838ea480ab06ec80f8054815302040e38354812b) (ReplayFast.packedGroup 6 0xffc90b858102c603542fc814d04ce0ecc09f909d077a01ec04080df22563a1c6a28e7d1cf6387c0e1829b231a00e4055838d00ae074405687db073a1cfc7268101014a171a06fd2170b02003410280d509960af421080de82a7007c0a94163817200a444f41118aba426a00fc64501aa058c102801f242e02e41df800d1e66099c1d9814d213a087403680350566132a01ac5f701cd007e05c8013000a058c102805b0636007c01a807b026e04d417381110479058e0b1813f058a02e20b1c0b905d604fa0a5c079149500960128210801f0a040b183e3001e0542073ce7b001733ec0038cfb01ce00340a5800a832719d4085414b8116052c1fa82e326220fac1df81930ce60094121902683270fac1dd83bf225a44ac37d87030e121b3420a819c82970b8c0a58409032604a41dd847b0cce44b443a83bf046a0f640cec05f04c9064e3398025204e05a61dd914f077e017c84d890f166d052e6ef8e7f0dda3512072c53b0365002e0738cfb0016052c73f819302d208141df8c130fba030444f92170776019c1f3839f225601ec0e180e5033a06cc4628f0308ba3602072c0e5037a0e0405688c525f20b820b4c193033e0f9c235931102d20a120cfc3bb077e019c42f8ba500220f9c1eb8ba1011211ac3548e8283270fac0058e7e8297022c67d400b877e019c2c7814b023e37f428d83bb079a23246fa8547074a15ac3f8883307a61d0400587b28297052c1dd83bf1d0a08dc73e414b8506005200dc5ff00363e42073c0671d0d023e12484d901cd01ce2f685a6805b1644047802d00e632743a687511eee209c136814b0fb1063e37d8fe0830f191c0338602805704dc015409d86b202720adc5f902b505de292824482e70074411416f8a764692050c4fd0141053602d886a80cb008c0324139a316441208ec52f0acd03e6337816e8143143409c407f831e1ed403f40298656004c0e08021000a00a44358dc9077e0ee430880b714ca09da014c3270d8a1bac0098dc903820efc1dc8531213e00341468028806b00d4309409786d2064a01ec23f113a00f407c40718e3a1802033c067004300340108071016a372402d85250006280422991da80e30034010807107f202d2038c00d00b6025c61e8285047e14940a682b5048e00842d480a100e212840bb829311d61f3c42a86cb01b718dc6e44071801a008402d83fd08be16640388b648143003402d8c3d050a08fc292814d056a091c01083c1014225d422f84e70c520b4c0db40a180b600742d484a102ee0a4c47587cf10aa1f7c36583950421025e00680210a4a025c06d845f00b6028206dc097001a0084292805b02ee0dca050c0a10789025e00680210a4a025c4ba852500b600740bb83ed1402036c20a863507da0074292805b02ee280406d87f5033e4b4c1fc8535056212a4105409780b6007404b817707da280406d811c812f016c00e81730d2a025c275818682e7016c29a84e703de0b2c314859902e623a20f7c63f0d9e0b4c0f740fd81fa3642175c0130c210b968a78264859f0dac0678664843b016c09f83bd1001081610e909f1f9e081409f83cb058b004c6e4421d8bd2020405c83bd1f9e382c162890f00260f64167821c85c70efc05c4205877202e20cec72b209a081207ecbab001900f60da819c806311e4018803c8033006465c40dd81fa0372170c0fd138d039607e80e4805303f4014417581fa05d2098c0fd026105ce00c8172806703f401940db8032036a0cdc0190335046e00c811a818b03f406240978032025a0dbc019036d01ae07e806a825b006409642d780320d1a0c3c0fd030d029e00c80a682df00640b740b3803202ca10ec019043904e600c813881f303f407c414d81fa053216ac0fd0b410b4e00c848e85a3006419d42cd81fa4942165c0fd09090b1e00c8574856b03f415a42c58032314204dc01901350b0600c84c8857f0064385401781fa005a15ec0fd0b650ace07e8b22856300641bc42ad81fa280a151c01917dd0a5e07e8996852703f44a9428d80322632144c01911c90a1607e86e684f7006428e4271803223c2135c01906a909a600c891084cb03f42604263803221f212ec0fd114d096600c87f2849f0064276423f81fa107211ec0fd09b908d600c926c84670064196422f80320b42116c0fd226d084607e89f6824b0064092420d81fa2732104c0fd1119080607e888883ff03f44d741fd81fa269a0fdc0fd132107c607e89aa83db03f44e441e381fa26f20f0c0fd13c1077607e899483b703f44dd41d781fa276a0eac0fd139d074e07e89d4839f03f44e841c981fa27d20e2c0fd13cd070e07e89fa837303f44f741b181fa26ca0d5c0fd138106a607e89d2834f03f44ec41a581fa26e20d1c0fd13b9068607e8998833b03f44ce418981fa275a0c1c0fd13d105c607e89ec82bf03f44f8415d81fa27ca09ec0fd136104ae07e89ea8227044c7bc4123836208ca086d1f911dd042630d86eb20423032073c0b9012103862ff8c2c8043016c07e802081bf249c049c09306220c4c5a140dd93960c344e740d580b6429a05cc05b0c25027634f84d680e3006436786d5246a0bfc1d5810880b70b842e7801d00e2080402d808b079501c600e85c90b9616fc00c88851101016e00e82e11262016c2e785cb0b9200743cb888080b7007421a4021803a)) (q (ReplayFast.packedGroup 6 0xf347b7840f232a034c1298fd90c62078207cc3ff018e02ec18d80f882cb10ac25684890ce60e6c0b792690c7602742338c0b1ced05762ee863901b20d9c0ea8cb503c105660e081a102161a7408685690ce61c5c93c842b1f0e068c15e83690cae111c33c411b8d3a213c42587cb0cf649e441b81a28217424c086815d03824c447ff92bf14a2128425b86fb173e2e4c0a4811b1716072c7f0912b1702042c21583a301a210344b3411ba1264afc2418b9e821b0034086811b156602440f88423155e072c13c41218846003208dc091056e07c2086c0c1065601f2053c4b92126008488f80a681e7032465940bd8b1a1a743508f94814f0f5c84384990972313c0ac818d1ef1020e86e87d706be1c941b284ad18de064c0fc403980720a62026c01b1b91001e086800705ba0292003c11b021a14f416e8067014e19cc09081eb000e0c941289023024e42c413480bd04e20f8400c80f3009a020c8d24095884a19fc04a40438782248c2fa4007823607ac021810d05ba029c339802f000e019c61e829902ca132c80b91f10249059633982bd056e0672090c2db0219029e08682db187a04340908043023600bc29e82dd00ce0594128901320460b2446a90b1014e193404190f282cb04840038923021a046c09082dd005e019c0b2864100fa017c147829882cb043409082dd0236243c017853d000e019c060805f05320ef400681d1051a2424019412183d6046a086c0071b910266024805b0021008e011800c80eb0124008402380b63a9a00bc02304c6005a024c12104e6043448c8e5b013201d40b2813f0092004c1e54165801a01d4090810d1232396c04c802b04e608b4001889f002605942ff808b08a6024402f817d0f7d012602482cd0376093a03ac121021a01d448c410d821a326c0104145805204fa086c10d0243001409f82730237001c045857b1b9104360338918805b1f343de87d50ec6205486c802d2155042e0438c3302b903a60f784b503fd0296036803480fb061c44f92bf040e029455c889f144203a495f810b0122069403e8a8911be238c391803d09be41bc4a3831f0336046c89c8a9a81d3029495f80e90217061c56c40e9812210940c381a4814b227c04892bf001a0294559842503e102961b2803d01221c5c0e48069014a07341af907b0faa1f347e08481036203a40df908107ae2ee454a8aa10bbe033c12a81210cba19c40c8824b0c5a2a9c0a2869b021903a60d8835f012241ec3ea87cb0ee61f5c1b28717076e2b3c07481e518de088493c8473021507360488a1b084a07ea041c0830c86192c1f786db157a1b6c36b86d1097e0fbc0e683e70431020e36d83ef07ce1b5c36884bf039a020c10cc4750781020e321864b01050736321864b0c8e0bfc10881cd01070b5c7ea83d90106070c006401f803e0b92084c01f0211048e00f81228263007c0984033803e00ca048c01f0121004600f80108423007c5fd420b803e0ad2102c01f04c107fe00f829283df007c14241d1803e1b120e4c01f04c9070e00f8246837b007c37541b9803e29c20dbc01f24b9067e00f854e833b007c3f54189803e40820bfc01f165105a600f8b7c82c7007c5974153803e07220a6c01f1669050600f81b8823b007c5264119803e2d22072c01f1735037e00f8b9481ab007c5af40c5803e2e3a061c01f167d02e600f81888167007c59d40ad803e28d2055c01f170d021e00f8b9c80e7007c5a04065803e2ce202bc45d1aa9011e10c80a1229e3294032401b8b8a002e00d8047131e1a5402b806d001610d4060822308ba3b6200dc98f0d2a015c039801f00ae006c34a8213262205a4062401b80ae00344c7806d0016019c02383e7003501ce04580c0803700ac0ef8d9112c23624111801a80af011c0ef8695131e015a02dc5ff0055011e0238df308ba35a202bc4d9010d011e003813e80730a54017c04700ea14f402d802f00ae360c002872f03d60b6c0c3803905160a4413980bb01560fd4039800c815739e40c3800321e63a54126856e80af0fac1f78460805f015c1398291051601d401c805b03d6003429e818705b6001439780ab008e00bc039c01f0c861cbc001802b07f61b4436b811d00e60a1401981191c9a39ec5d2839c80e708bc059807304f60a2429940ab9aee35fc6c08335001a007c01984070e92015c6c4405b807201d4145805700b602ac00680c9098e320c056853d000a31ac061836c815b007c5388a3f084a0a5a055c05b07ea360c22d8e8a80b702d4017c007005d015e1f583ef016900e603a8047038e0b7405d826a805f001409f402b807200ac76b8d93005e3aa400984651db500ae0178ea900ae37c401592a101ed015e0028038805f00e4002802b1be2016c9518ed71b26341c01788190f0e1d4c02b800080b7007c02d8ed30072004c48a85310056341c0a08e2f00ee225202dcd930072004c2318eda80af115c45c823a807304fc015c02b1d52116c6c9402b803e0efc76b8d93011601ec1dd80071d6637c42a380391d0e00ac0bf8d931dae37c4759854700723a1c02d805708923b32052c01f012207fc2128ac680b707040a1931121260fd4072829d1d320dbc34740578a760034314816f05b2130c01282a305e20fac1f3827c804b007c1328025162e017a01cc03b0cfe331a00fc0b902a61a44799805b003e) (ReplayFast.packedGroup 6 0x1cc1d3869880a703040178091055a06940d881fb02464c443e784b710aa062c09e4003987a000c034402d819e1c940c292d90cfe146c2b2913f05564bac029802c8007000c849803d0a4a00340e480a7018201cc03ac487036101ce006802b012217fc0e480c1084a409c0178133184e01ca034c04900ea01a48499235119a0adc5414069987a48d40248a89005e01d4024806904820216229802880d323340da9315010e2a0c6568a80807f19dc2fd862c8037006c91a803e8037084c00d406587ea0f0200dcc3d010a114c032801b005e021401f8069007e0cac02580a5072d01a6185830d00962c8434a9013175e0b6c519876480cb0214032802f009200fc04e81db00d203748098baf02ee114c15d820d03ae100c0ee406988a607745da8481083e06a403481ce813b0adc032408580ca021424382b7034d02160178065003600fc0e98b3d036a15a41898cb7165a120c5998073875a02848d891150252193c09680db02f1019600d80b300ca121c06140658092004400d80b3017200bc006842102c6019422980ac80cb019408b807280cb02e40da8087090201941d3814c8037006c01781c1015a02e40da909300e64c4404384b700c9006e0069093005e012400d81db15ce06d42118ae120b62b8c95f8ae50052020c120401ba57e0034292805b212600fc042809701260e7c00d805f015e06ca04bd093012e07442188dc8810b4c44006803f010a0b1404bc92500bd0216292802b010a0fd400283e71aa2295c6f7403f807e2a5404b81c11419025e04b802f007e050c54a4097801a00fc54a9093153643743ea87cb03fa02442118a8f0396416c5489065152500fe04e81fd0122109461e802f012e030401f8a9b00062834054906f10e60d44185830f151a0a8454540a9807e2a6c00184b1141900fe61e802f03fa0244212809d0b7a283401b803f248221ca04bc1fd0122109404b802f015228340018a9b095e41bc1a98893151902a60fe8091084a16f40c38a9a813b012453a40979ec6061c54d81fd0122109450685bd18d600ba046cb690119012e09f804b000e0ba2025c13f077a001c024857f01261a1c3418c03044e148c025897e812702143484089857e11ea042c0890026021430881728113004c17340858d22004c05483b90a62003404280490742070c8d880a104b21bfa042c1432126012404281ed03c6070412082d5010e32b40d54087a1ba1f543e5877306be12d434e81e502d6114405840858382021400680490022108c1dc8089257e021c58440898092090400884232126021c585835f096a18ec0fc8cad1605021e04483e7082e1ae420a4085801a01240088423028600bc57b85870396035c57f407fa29e070a03cc2a519b20a9c06785df02a501c618986f4805300dc0388029014a0512038c03700e2029409f4071838200840388099001901c60e08021005605840248d9100e20b6416e8e7502aa37ba038cd91006e0124008815b005e07040ba82a90faa0084015816106ca1a34002807f1bde020403d813502a20b44082810303b100fe25d80f2805f01c4017820b001900be017832b027e0cac040803f032e197c160403f86560b1c1de8ca90d2a190401f402f801a00bc0728071090e037a017c02f084a121c0af402f80e2082c5cb802f099634bc8144061873e243401f402f80e2082c017912500e2082c07a808500da15f2017c07102e202140758079007a052c5cb81b7021a15a44a68949041600840248b2700560dac2ef802f03ea01840df88651a5e2e343d387ab0f522e140a487910caa0644114865908de149c2a680bc805f01c40b8808501da01b40868b9700922bec105805f037a021c6988e1f005e031c05d8013193201c401084830c762e145cc83ad222a302412c4087821a01c45938b97041607dc5a38d2f205502160388171021a2e5c01a8085164e021c0fb810e810f177c37a878f10c9021610592e5205101c60868071195a3ffc95f86fb0df2039424180ab010a01b411c4085838204748498087018a05040e58fe102d210ac93480d124f22344409880d02323d943d4886325f621c404e817f0022218406a407180e2072c82d92bf010a2e442418b82810b4afc0e08071039602145248483149d0216085869d00e2072c82d81c1257e025c98881c70e2e424c0d7814909a202145c48aff0462205c40687cb10c6034c0498b2a81a7038c20c849507ce40ec887885122a90216085869d0e2e043403881cb257e3ffc04b86fb262212842b4863b09060214431809d0d862d6c4968b45001a0da418886570bfa19e2042c4d1035e101c38b8fc1101a49e48468449079a021420c835921322c9204bc1830906057a049c2cf08e20362038c07101262ddc95f848316fd024e00680710846024c95f815e8127120c0c1407180e24afc0af812116fd01c60388cad025604845bc40718382042c0388a47012e024c93c842b031e3ffa049cb430cae19cc08680930ad2042c38b881110b218ec340409780e2042c0e08a47095a05247c3842b205a203443181c509a22bdc2448133013a32d45ac40718bba042c34e8489021a15a403381c10e2e424c09082090342080408d80710b6216bc2d581e302b220444098817101a1f2c407880b0ff61f144318097034644b47c383a302ba194432984f910521d147b5816501f2))) (q (q (ReplayFast.packedGroup 6 0xfac29d80470049000e292803907aa0c6c92a83cb0792002c3c6805f0006003c0048c288037171402040018a4a006c0528001011d006e98892550a4a0c6c7a883cb001a004e491802b002600b4306802900be0382004c0090035000e14f8002808b0a7c04b4043853e0442000c001023d010600080a2807f1a1400d403d8ed2006a01dc8d5003500d6000851280630a7c8c5402d800237ba014c0011bc5009e0008d68804700046f6401f8002377a009c0011b85003e12b801a801700046f040098176031c09283eb04fe04b40bd400180ce007c01b800f009200240ef8c69001e002c000802b0092004400481df07ea0fac00680fd166202647a281951d75002e0ef800f0046002c004800100261d843ab89210092337c01580550f0e1db4008821f01f9008e01180931b91008e004800f00462d3c11290348047003c004800103be0d340248cdf00560154008845516620f9c013400f80d20006000800b05ce004c02f800f00460c5c3c680090791008e000800b00120b9c00981df0ec2017c0fa92a30072092c024800f005e008c199927700364784190803b020e01543bf80ff058613dc30f86210e0e1c943354023801e00bc0ef80090002002c17380131242017c01c824b053a0324610830b055e008c14b81b9036a03ec392913f0faa1f4c00d8763109602fc046914f06361e32011c00f005e0004005800905ce004c0ef87612546149c490805f0072092c14e80c90616012484986470c96190c01e82050f9a3f04011825b11aa0b5c3c6820306422cc408385da804707d400d91e1054a01e4066841a8003077c14e832b06360c8c0638c21024a0c2c024800b00120b9c0098029006201643c38753027606b40e3800f005e077c14e80c9007202440248009040a03dc3e68cff00463f0401680008053003c04883f501fa115c13a8ec08047077c295800f005e024439280c106ca002401e82050fa21f343db802919fa343c6868023007d00a610b8365001e03041378c97009e01440da915d0a062a740a38a0e8047163435e85ac801f0c9c00f400b801e008c2e2800b001f0b6400f400b8046024c00580490046024c00481df003a03c466f81e90f0e1d740118049003a077c14e8011012603c496080fd001e015a011c01f05b2372200fc009027d005e297804b031100260048069001203dc00f83270656000c03d8091026a007400b802307760e7c014817b26220fd40ab4029962e0dfc0444027801a0074078804901fa016c01d80570ed63aea00fc00900d2005c02680270a76011400f90930012071c1e8843500f60c944878fff257e000c32f81b302261bf47c9814f0571009e00f8181002e00240e383d1086a020403d8325121e197c25e807d0006053c021401f80da00d4004801f0776022c8bb809100fa00bc0608003061e453c01382bd0996025454f4027811600248968698803f002407b801700ce022c0118090802f00240458015812600341de80150006074400f90932622018c25b843119090056195804a801300241098049002a01b40ef8017006a088c01386610aaa012c1de912d0422188a013d1af1d4d005e00b80098012077c00e829d0426009c0248011002a04dc185802f00da0c6c195802904820cdc3e887910f6e0104162805e8083004410981f51e7e01c458882f915d9009e00a806d0646010402980271d4e2fe43304053844600d2020c323002f005c013c049235d005e00a806d03be255c0734015808a084c1dd8067001201b40ef8015002e07d4024805d04360034020802f00a60a74013801105aa424c95f80990e4a212418981f280a7084c017804903ea01b40888139053a02640b6801102b6090416a8351109224b41898af280830eec0338143004e2fe409c402780920a7403f40178126017a004c01700da00d4109800900d60c8c0424009802e01b401a804100be04d461e8009203a1efa004c213002e010402f802f004e00bc036803500120064080807b003a0184988806500a600e49598049235e0cac18d8d850f1a2fcc012800c80cb018400a80b480c301941f7896480a700ec00e8199005601240a881e90636059c1af87830f1a20fc032806f09dd009e00b806d006a0074020819900be07d40048019020201246c8822b0f261f4c0648053235e05447538167004d014e1bb8cab0261010600b806d006a00de04982c4802f005c10a82230616084c0248e2d00f600dc3f7889f18ce158439991af1d4e01dc1dd8bf3001a03a47684037842601ec00b8223042a38b402080532316083c2f9919b024a00da029c127006f084c185807b002e088c10a8e2d009246bc3b38ea700c20fd41dd800d2622009200bc2150616010410981df01260ef4033804b0092003400b80bb024a00dc084852f05d100de0248093124646bc71140178616079c03d8041002e08b412e809b013e070c0e381430ffa1812016c24b04ae3f7400d400380d230f400d8003006e06ec0e08525018200bc04880b7019601b40038081014a08cc2ce80cd00ea1c9489f90a101dd000e0018c3d018200bc048802d09b6014c039800d08462b0c24181cb159901ce00681b50122108c0398083142a072c2418a1680e74c4425b84831576072c562402d8182121c61e803d000601a4292802b018200bc04880490036014c56c88cb119e286c1af802d0392) (ReplayFast.packedGroup 3 0x42009c001050d003e000848a801b000453b400b80021bfa004c02d0007016c0064001987a0024045800900020034005852f000602941de804b0126005c0cf803d002a243c20d80450065002e004800700060ba2004c13f000700dc000cc3d00020cc4004889f0d2a1fbc09f890f00fa001c03d805f004e1d9c3588649000600fc01d845b005201dc006802301ea03a2004c32b0001000e02f92550a4a136403d8081008600c4610812e80030004292830b027e002461082df0032045401a400180060004004c007027d000e002800184be007c000852507aa0c6c92a801b000600340098525001a01ec30580390776)) (q (ReplayFast.packedGroup 2 0x404982c5000248d40248013027e007c025800d077a44b40054003809600060248001000e0014016801d0005001e0049093246a00bc09f81c1000e00b400f867f002203040078b06802348d409f87350e663f94366805f00f9002602480010042004409f80050011004602480010042001c00440018002) (ReplayFast.packedGroup 0 0x61e800101260b140008013000a48d4024801f000600340939016800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26654 : (runProg 6 (evenMask 217) (s26654,get4 s26654 0) p26654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h44 h74 h76 h88 h90 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z950,Z4897,Z950,Z950⟩,⟨(R (R u102 Z1974 102) u104 104),Z6062,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2881 u24 24),(R Z7238 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3986,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1093,Z5203,Z1093,Z1093⟩,⟨(R u44 (R u42 Z2243 42) 44),(R (R Z6392 u24 24) u88 88),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3093,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z406,Z4309,Z406,Z406⟩,⟨Z1388,Z5372,Z1388,Z1388⟩,⟨(R u113 Z2528 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),Z7682,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4710,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5731,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u100 Z2690 100),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z5072,Z984,Z984⟩,⟨Z2039,(R Z6103 u74 74),Z2039,Z2039⟩,⟨(R u49 Z2930 49),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4130,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,Z5243,Z1141,Z1141⟩,⟨Z2348,Z6559,Z2348,Z2348⟩,⟨(R u63 Z3136 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4450,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1430 76),Z5439,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2545 49),(R (R Z6903 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R Z7720 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4766,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5823,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2743 113),(R Z7115 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1017 u88 88),Z5135,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2134 u106 106),(R Z6191 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u90 Z2995 90),(R Z7351 u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 Z289 102),Z4206,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1259 u26 26),Z5290,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2389 102),Z6628,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3197,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4524,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1490,Z5507,Z1490,Z1490⟩,⟨Z2594,Z6945,Z2594,Z2594⟩,Z3318⟩,⟨⟨(R u79 Z788 79),Z4794,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5857,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u102 Z2787 102),(R Z7171 u74 74),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,Z5181,Z1063,Z1063⟩,⟨(R u42 Z2154 42),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3049 127),(R Z7427 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4250,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5319,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2496,Z6714,Z2496,Z2496⟩,⟨(R Z3226 u94 94),(R Z7584 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z671,Z4634,Z671,Z671⟩,⟨Z1520,Z5661,Z1520,Z1520⟩,⟨Z2645,(R Z6986 u94 94),Z2645,Z2645⟩,Z3395⟩,⟨⟨(R Z885 u26 26),Z4838,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1907 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2824 63),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3701,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z964,Z4902,Z964,Z964⟩,⟨Z1978,Z6070,Z1978,Z1978⟩,⟨(R Z2885 u24 24),Z7254,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u100 Z186 100),Z4005,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1100 u24 24),Z5207,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2295,(R (R Z6399 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3110,(R (R Z7511 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),Z4326,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,Z5395,Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z7696 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4720,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,Z5741,Z1659,Z1659⟩,⟨Z2695,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2695,Z2695⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z992 u24 24),Z5084,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6132 u74 74),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,Z4148,Z247,Z247⟩,⟨(R Z1153 u24 24),Z5255,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2354 42),Z6571,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3152 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4466,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 Z1435 90),Z5461,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2550 49),(R Z6910 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),(R Z7728 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4771,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),Z5828,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R (R Z7127 u74 74) u94 94),Z2753,Z2753⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1022 u88 88),Z5142,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6219,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u90 Z3006 90),Z7392,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z293 102),Z4234,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1265 90),Z5300,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2401,(R Z6646 u104 104),Z2401,Z2401⟩,⟨Z3201,(R (R Z7553 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),Z4537,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1496 u94 94),Z5605,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3326⟩,⟨⟨(R u79 Z792 79),Z4798,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5864,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u102 Z2791 102),(R Z7181 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1070,Z5186,Z1070,Z1070⟩,⟨Z2189,(R (R Z6364 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z7484,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z357,Z4266,Z357,Z357⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u94 94),Z5341,(R (R u90 (R Z1340 u74 74) 90) u94 94),(R (R u90 (R Z1340 u74 74) 90) u94 94)⟩,⟨(R Z2504 u104 104),(R Z6738 u74 74),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3232 63),(R Z7639 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,Z4676,Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5686,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R (R (R Z7039 u24 24) u74 74) u88 88),Z2665,Z2665⟩,Z3415⟩,⟨⟨(R Z889 u26 26),Z4853,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1956 102),Z5994,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5061,Z969,Z969⟩,⟨Z2016,(R Z6076 u104 104),Z2016,Z2016⟩,⟨(R Z2907 u88 88),Z7288,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z201 1),Z4018,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1121,Z5216,Z1121,Z1121⟩,⟨Z2319,(R Z6519 u94 94),Z2319,Z2319⟩,⟨Z3119,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z449 65),Z4356,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,Z5406,Z1403,Z1403⟩,⟨(R u113 Z2536 113),(R Z6884 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R (R Z7705 u94 94) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4751,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5745,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,Z5094,Z1000,Z1000⟩,⟨Z2109,(R (R Z6143 u74 74) u104 104),Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4174,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),Z5262,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2361 42),Z6594,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3163 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4492,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1440 76),Z5487,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2570 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),(R Z7748 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4779,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1798 100),Z5833,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2768,(R Z7131 u74 74),Z2768,Z2768⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1027,Z5147,Z1027,Z1027⟩,⟨(R u42 Z2146 42),(R (R Z6240 u24 24) u88 88),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3019 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4240,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,Z5304,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6668,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3209,(R (R Z7561 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),Z4542,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,Z5640,Z1503,Z1503⟩,⟨(R u113 Z2622 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4805,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z5869,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2796 102),(R Z7191 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3616⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3882,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1075,Z5191,Z1075,Z1075⟩,⟨(R u44 Z2199 44),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3068,(R (R Z7495 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z377 u24 24),Z4290,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1355,Z5360,Z1355,Z1355⟩,⟨(R u49 Z2511 49),Z6754,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z7646,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,Z4684,Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5704,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2672 u36 36),(R (R (R Z7054 u24 24) u74 74) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3452⟩,⟨⟨(R u90 Z908 90),Z4857,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1960 102),Z6008,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2849 127),(R (R Z7213 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z5068,Z974,Z974⟩,⟨(R Z2027 u104 104),Z6091,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7299,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z226 65),Z4038,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5220,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2343,Z6539,Z2343,Z2343⟩,⟨(R Z3123 u108 108),(R (R (R Z7520 u24 24) u88 88) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u42 Z477 42),Z4426,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u90 Z1422 90),Z5414,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2540 113),(R Z6891 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),(R (R Z7714 u94 94) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4757,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5749,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7099 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1010,Z5125,Z1010,Z1010⟩,⟨Z2128,(R Z6162 u74 74),Z2128,Z2128⟩,⟨(R u42 Z2968 42),(R Z7343 u94 94),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u102 Z282 102),Z4184,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1181,Z5267,Z1181,Z1181⟩,⟨(R u102 Z2382 102),Z6608,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3177,(R (R Z7542 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4502,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1464,Z5500,Z1464,Z1464⟩,⟨(R u113 Z2574 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3299 127),(R Z7819 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4783,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1847 100),Z5853,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2778 u38 38),(R Z7149 u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1052,Z5170,Z1052,Z1052⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z6322 u104 104),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u63 Z3031 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4245,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1318 90),Z5309,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6702,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3217,(R (R Z7565 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z657 79),Z4550,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5655,Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R Z6971 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4811,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),Z5939,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2801,Z7198,Z2801,Z2801⟩,Z3620⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3886,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1083,Z5196,Z1083,Z1083⟩,⟨(R Z2237 u108 108),(R (R Z6386 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3082,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4300,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1366,Z5367,Z1366,Z1366⟩,⟨(R u49 Z2524 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R Z7669 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4696,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1628 u24 24),Z5727,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u100 Z2681 100),(R Z7072 u74 74),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3464⟩,⟨⟨Z925,Z4882,Z925,Z925⟩,⟨(R u102 Z1970 102),(R Z6031 u74 74),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2859,(R Z7231 u104 104),Z2859,Z2859⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,Z4899,Z960,Z960⟩,⟨(R u102 Z1975 102),Z6063,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2882 u24 24),(R (R Z7241 u94 94) u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u100 Z183 100),Z3990,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1094,Z5204,Z1094,Z1094⟩,⟨(R u44 (R u42 Z2245 42) 44),(R (R Z6394 u24 24) u88 88),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3099,(R (R Z7508 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z408 1),Z4310,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,Z5392,Z1389,Z1389⟩,⟨(R u113 Z2529 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z7684,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4712,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),Z5738,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2691,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),Z2691,Z2691⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,Z5077,Z985,Z985⟩,⟨Z2040,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4138,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,Z5244,Z1142,Z1142⟩,⟨(R u42 Z2349 42),Z6563,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3137 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4454,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5450,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u49 Z2546 49),Z6905,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),(R Z7721 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4767,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z5824,Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R (R Z7118 u74 74) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1018 u88 88),Z5136,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2135,Z6195,Z2135,Z2135⟩,⟨(R u90 Z2998 90),Z7360,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z290,Z4210,Z290,Z290⟩,⟨(R Z1260 u26 26),Z5291,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2390,(R Z6630 u104 104),Z2390,Z2390⟩,⟨Z3198,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4532,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1491,Z5600,Z1491,Z1491⟩,⟨(R u49 Z2595 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4795,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5858,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2788,(R (R Z7174 u24 24) u88 88),Z2788,Z2788⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,Z5183,Z1064,Z1064⟩,⟨(R u42 Z2155 42),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3050 127),(R (R Z7437 u94 94) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4251,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u94 94),Z5322,(R (R u90 (R Z1337 u74 74) 90) u94 94),(R (R u90 (R Z1337 u74 74) 90) u94 94)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6717 u24 24) u88 88),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R Z3227 u94 94),(R Z7634 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z688,Z4636,Z688,Z688⟩,⟨(R Z1525 u26 26),Z5662,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2647,(R Z6989 u94 94),Z2647,Z2647⟩,Z3397⟩,⟨⟨(R Z886 u26 26),Z4845,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1917,Z5978,Z1917,Z1917⟩,⟨(R u63 Z2826 63),(R (R Z7205 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z965,Z5057,Z965,Z965⟩,⟨Z2001,Z6071,Z2001,Z2001⟩,⟨Z2886,Z7255,Z2886,Z2886⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4006,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1108,Z5209,Z1108,Z1108⟩,⟨Z2303,(R (R Z6400 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3112,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),Z4328,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,Z5396,Z1394,Z1394⟩,⟨(R u113 Z2533 113),(R Z6822 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),(R (R Z7698 u94 94) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4724,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5742,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),Z2700,Z2700⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z995 u24 24),Z5085,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2083,(R Z6135 u74 74),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,Z4158,Z249,Z249⟩,⟨(R Z1154 u24 24),Z5256,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2355 42),(R Z6574 u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3153 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4470,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5462,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u49 Z2551 49),Z6911,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),(R Z7731 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4773,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),Z5830,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,(R Z7128 u74 74),Z2755,Z2755⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5144,Z1023,Z1023⟩,⟨(R u42 Z2143 42),Z6227,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u90 Z3009 90),Z7393,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z294,Z4237,Z294,Z294⟩,⟨(R u90 Z1267 90),Z5301,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6652 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3202,(R (R Z7554 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z630 15),Z4538,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1497 u94 94),Z5630,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2610 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3327⟩,⟨⟨(R u79 Z793 79),Z4800,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5865,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u102 Z2793 102),Z7184,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z1071,Z5187,Z1071,Z1071⟩,⟨(R u44 Z2191 44),(R (R Z6366 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z360,Z4270,Z360,Z360⟩,⟨Z1341,Z5349,Z1341,Z1341⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6741 u74 74) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3234 63),(R Z7640 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,Z4678,Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5693,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R (R Z7042 u74 74) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3417⟩,⟨⟨(R u90 Z901 90),Z4854,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1957 102),Z5998,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),(R (R Z7209 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z5062,Z970,Z970⟩,⟨Z2022,Z6079,Z2022,Z2022⟩,⟨(R (R Z2908 u88 88) u104 104),Z7290,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z213 1),Z4028,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5217,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2326,Z6534,Z2326,Z2326⟩,⟨(R Z3120 u108 108),(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4358,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,Z5409,Z1412,Z1412⟩,⟨(R u113 Z2537 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R Z7706 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),Z4752,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5746,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z5098,Z1004,Z1004⟩,⟨Z2121,(R (R Z6144 u74 74) u104 104),Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z7324,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4176,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),Z5264,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2364,Z6595,Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5495,Z1447,Z1447⟩,⟨(R u113 Z2571 113),Z6920,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3296 127),(R Z7750 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4780,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1799 100),Z5834,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2774 u38 38),(R Z7134 u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1046,Z5167,Z1046,Z1046⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6292,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u63 Z3023 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4241,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1280,Z5305,Z1280,Z1280⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6672,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3211,(R (R Z7562 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z647 79),Z4544,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,Z5643,Z1504,Z1504⟩,⟨(R u113 Z2623 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4807,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),Z5870,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2797,Z7192,Z2797,Z2797⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3883,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1076,Z5192,Z1076,Z1076⟩,⟨Z2205,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2205,Z2205⟩,⟨Z3071,(R (R Z7497 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z378 u24 24),Z4292,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1356,Z5361,Z1356,Z1356⟩,⟨(R u49 Z2514 49),(R Z6757 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z7651,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z706,Z4688,Z706,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5706,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2673 u36 36),(R Z7058 u74 74),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3456⟩,⟨⟨Z913,Z4858,Z913,Z913⟩,⟨(R u102 Z1967 102),Z6015,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2850 127),(R (R Z7214 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z5069,Z978,Z978⟩,⟨(R Z2028 u104 104),Z6094,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z7305,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1127 u94 94),Z5221,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2344,(R Z6542 u104 104),Z2344,Z2344⟩,⟨Z3124,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4428,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5415,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u49 Z2542 49),(R (R Z6894 u74 74) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),(R (R Z7715 u94 94) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4760,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R (R Z7100 u74 74) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1011,Z5127,Z1011,Z1011⟩,⟨(R Z2130 u106 106),(R Z6168 u74 74),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2977 42),(R Z7345 u94 94),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u102 Z283 102),Z4186,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1235,Z5287,Z1235,Z1235⟩,⟨(R u102 Z2383 102),Z6615,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3182,(R (R Z7543 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4508,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1465,Z5503,Z1465,Z1465⟩,⟨(R u113 Z2575 113),(R Z6935 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3300 127),Z7839,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4784,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1848 100),Z5854,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2779 u38 38),(R (R Z7152 u74 74) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1053,Z5171,Z1053,Z1053⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6342,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u63 Z3036 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4246,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1323 90),Z5310,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2454,Z6703,Z2454,Z2454⟩,⟨Z3220,(R (R Z7566 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z658 79),Z4552,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1514,Z5657,Z1514,Z1514⟩,⟨(R u113 Z2634 113),Z6978,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3376⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4812,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5954,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,Z7201,Z2806,Z2806⟩,Z3632⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3930,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1084,Z5197,Z1084,Z1084⟩,⟨(R Z2238 u108 108),(R (R Z6388 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3085 44),(R (R Z7502 u24 24) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4302,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1369,Z5369,Z1369,Z1369⟩,⟨(R u113 Z2525 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R Z7670 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4698,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1629,Z5728,Z1629,Z1629⟩,⟨(R u100 Z2683 100),(R Z7074 u74 74),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3465⟩,⟨⟨Z926,Z4890,Z926,Z926⟩,⟨(R (R u102 Z1971 102) u104 104),Z6042,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2860,Z7234,Z2860,Z2860⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,Z4900,Z961,Z961⟩,⟨(R (R u102 Z1976 102) u104 104),Z6066,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2883 u24 24),(R Z7242 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u76 Z184 76),Z3998,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1095,Z5205,Z1095,Z1095⟩,⟨(R u44 Z2248 44),(R (R Z6395 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3106,(R (R Z7509 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z411 1),Z4311,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1390,Z5393,Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z7688 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4716,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5739,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u100 Z2692 100),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,Z5080,Z986,Z986⟩,⟨Z2050,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1150 u24 24),Z5247,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2351,Z6568,Z2351,Z2351⟩,⟨(R u63 Z3140 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4456,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1433 90),Z5458,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2547 49),(R Z6906 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R Z7722 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4768,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z5825,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R (R (R Z7121 u74 74) u94 94) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1019 u88 88),Z5137,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6203,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3002,Z7371,Z3002,Z3002⟩⟩,⟨⟨(R u102 Z291 102),Z4212,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1262 90),Z5298,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2394 102),(R Z6632 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3199,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z618,Z4534,Z618,Z618⟩,⟨(R Z1494 u94 94),Z5602,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2596 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4796,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5859,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u102 Z2789 102),(R Z7177 u94 94),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,Z5184,Z1065,Z1065⟩,⟨(R u42 Z2156 42),(R (R Z6362 u24 24) u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3051 127),(R Z7440 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,Z4254,Z349,Z349⟩,⟨(R u90 (R Z1338 u74 74) 90),Z5325,(R u90 (R Z1338 u74 74) 90),(R u90 (R Z1338 u74 74) 90)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6731 u74 74),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R Z3228 u94 94),(R Z7635 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z689,Z4638,Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5683,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,(R Z7018 u104 104),Z2652,Z2652⟩,Z3399⟩,⟨⟨Z887,Z4848,Z887,Z887⟩,⟨Z1923,(R Z5986 u94 94),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R (R Z7206 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,Z5058,Z966,Z966⟩,⟨Z2002,Z6072,Z2002,Z2002⟩,⟨Z2896,Z7256,Z2896,Z2896⟩⟩,⟨⟨Z194,Z4007,Z194,Z194⟩,⟨Z1109,Z5210,Z1109,Z1109⟩,⟨Z2304,Z6448,Z2304,Z2304⟩,⟨Z3115,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,Z5404,Z1399,Z1399⟩,⟨(R u113 Z2534 113),Z6845,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),(R Z7699 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4726,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5743,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2705 49),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,Z5086,Z998,Z998⟩,⟨(R u42 Z2084 42),(R Z6139 u74 74),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2952 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z261,Z4168,Z261,Z261⟩,⟨Z1167,Z5257,Z1167,Z1167⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨(R u127 Z3154 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4472,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1437 76),Z5484,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2568 113),Z6914,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),(R Z7732 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z758,Z4776,Z758,Z758⟩,⟨(R u100 Z1796 100),Z5831,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2757,(R Z7129 u74 74),Z2757,Z2757⟩,Z3543⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3830,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1025,Z5145,Z1025,Z1025⟩,⟨(R u42 Z2144 42),Z6232,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3012 u106 106),(R (R Z7399 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z300,Z4238,Z300,Z300⟩,⟨(R u90 Z1268 90),Z5302,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6660,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,(R (R Z7555 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),Z4539,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5638,Z1499,Z1499⟩,⟨Z2619,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2619,Z2619⟩,Z3351⟩,⟨⟨(R u79 Z794 79),Z4801,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,Z5867,Z1871,Z1871⟩,⟨Z2794,Z7186,Z2794,Z2794⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1072,Z5188,Z1072,Z1072⟩,⟨(R u44 Z2193 44),(R (R Z6368 u24 24) u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3062 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z366,Z4272,Z366,Z366⟩,⟨Z1343,Z5350,Z1343,Z1343⟩,⟨(R u49 Z2509 49),(R Z6745 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),(R Z7641 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,Z4680,Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5694,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),(R Z7043 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3418⟩,⟨⟨(R u90 Z905 90),Z4855,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1958 102),(R Z6002 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2846 127),(R (R Z7211 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,Z5065,Z972,Z972⟩,⟨(R Z2024 u104 104),Z6080,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7293 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z4034,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5218,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2329,Z6535,Z2329,Z2329⟩,⟨(R Z3121 u108 108),(R (R (R Z7518 u24 24) u88 88) u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5412,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2538 113),(R Z6888 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),(R Z7711 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4753,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5747,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z5099,Z1005,Z1005⟩,⟨Z2122,(R Z6155 u74 74),Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z7336 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4178,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1179 u88 88),Z5265,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2367 42),Z6600,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3165 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4498,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1452,Z5496,Z1452,Z1452⟩,⟨(R u113 Z2572 113),(R Z6921 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),Z7755,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4781,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1800 100),Z5835,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2776 u38 38),(R Z7142 u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1048,Z5168,Z1048,Z1048⟩,⟨(R u44 (R u42 Z2148 42) 44),(R (R Z6294 u24 24) u88 88),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u63 Z3024 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4242,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z5307,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6691,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,(R (R Z7563 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),Z4546,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,Z5647,Z1508,Z1508⟩,⟨(R u113 Z2624 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4809,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z5871,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2798 102),(R Z7195 u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3884,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1081,Z5193,Z1081,Z1081⟩,⟨Z2230,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2230,Z2230⟩,⟨(R u44 Z3074 44),(R (R Z7498 u24 24) u88 88),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R Z379 u24 24),Z4294,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1357,Z5362,Z1357,Z1357⟩,⟨(R u49 Z2515 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),(R Z7653 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z712,Z4692,Z712,Z712⟩,⟨Z1606,Z5707,Z1606,Z1606⟩,⟨Z2678,(R Z7065 u74 74),Z2678,Z2678⟩,Z3458⟩,⟨⟨Z917,Z4880,Z917,Z917⟩,⟨(R u102 Z1968 102),Z6019,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2852 127),Z7229,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z5070,Z979,Z979⟩,⟨Z2029,Z6096,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5235,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2345,Z6547,Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,Z4438,Z512,Z512⟩,⟨(R u90 Z1424 90),Z5416,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2543 49),Z6901,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R (R Z7716 u94 94) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4764,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5751,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z7107 u74 74) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1012,Z5130,Z1012,Z1012⟩,⟨(R Z2131 u106 106),Z6175,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2987 u26 26),(R (R Z7346 u94 94) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z287,Z4190,Z287,Z287⟩,⟨Z1254,Z5288,Z1254,Z1254⟩,⟨Z2384,Z6619,Z2384,Z2384⟩,⟨Z3186,(R (R Z7545 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4510,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1470,Z5504,Z1470,Z1470⟩,⟨(R u113 Z2576 113),Z6936,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3316,Z7852,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z786 79),Z4788,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1854 100),Z5855,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2781,(R (R Z7154 u74 74) u104 104),Z2781,Z2781⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1057,Z5178,Z1057,Z1057⟩,⟨(R u44 (R u42 Z2152 42) 44),(R (R Z6350 u24 24) u88 88),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u63 Z3037 63),(R Z7412 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4247,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1329 90),Z5311,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u44 Z2465 44),Z6712,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3224,(R Z7571 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1515,Z5659,Z1515,Z1515⟩,⟨(R u113 Z2635 113),Z6979,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4827,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5959 u74 74),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2814 63),(R (R Z7202 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3978,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1085,Z5200,Z1085,Z1085⟩,⟨(R Z2240 u108 108),(R (R Z6390 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3087 44),(R (R Z7503 u24 24) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4306,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1375,Z5370,Z1375,Z1375⟩,⟨(R u113 Z2526 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R Z7671 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4704,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1630 u24 24),Z5729,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2685 100),(R Z7079 u74 74),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3467⟩,⟨⟨Z941,Z4892,Z941,Z941⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6046 u24 24) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2862,Z7235,Z2862,Z2862⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z962,Z4901,Z962,Z962⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R Z2884 u24 24),(R Z7244 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4002,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1096,Z5206,Z1096,Z1096⟩,⟨(R u44 (R u42 Z2254 42) 44),(R (R Z6398 u24 24) u88 88),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3108,(R (R Z7510 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z414 1),Z4322,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,Z5394,Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R Z7691 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4718,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),Z5740,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2693 100),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,Z5082,Z990,Z990⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6127 u74 74) u94 94),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,Z4146,Z244,Z244⟩,⟨(R Z1151 u24 24),Z5254,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2352,Z6570,Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4458,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5460,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u49 Z2548 49),Z6907,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),(R Z7727 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4769,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5826,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2750,(R (R Z7122 u74 74) u94 94),Z2750,Z2750⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1021 u88 88),Z5140,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6212,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u90 Z3004 90),Z7375,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u102 Z292 102),Z4232,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u90 Z1264 90),Z5299,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2397 u106 106),(R Z6638 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3200,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),Z4536,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1495 u94 94),Z5604,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4797,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5863,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2790,Z7180,Z2790,Z2790⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1069,Z5185,Z1069,Z1069⟩,⟨(R u42 Z2161 42),(R (R Z6363 u24 24) u88 88),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u127 Z3056 127),(R Z7442 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,Z4262,Z353,Z353⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u94 94),Z5326,(R (R u90 (R Z1339 u74 74) 90) u94 94),(R (R u90 (R Z1339 u74 74) 90) u94 94)⟩,⟨(R Z2503 u108 108),(R (R (R Z6734 u24 24) u74 74) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3229 u94 94),(R (R Z7636 u94 94) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z690,Z4646,Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5684,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,Z7031,Z2656,Z2656⟩,Z3413⟩,⟨⟨(R Z888 u26 26),Z4851,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1955 102),Z5990,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2837 127),(R (R Z7207 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,Z5060,Z967,Z967⟩,⟨Z2003,(R Z6074 u104 104),Z2003,Z2003⟩,⟨(R Z2906 u104 104),Z7287,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z4008,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1112,Z5214,Z1112,Z1112⟩,⟨Z2318,(R Z6495 u94 94),Z2318,Z2318⟩,⟨(R Z3118 u108 108),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4354,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5405,Z1401,Z1401⟩,⟨(R u113 Z2535 113),Z6846,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),(R Z7704 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4732,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5744,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5087,Z999,Z999⟩,⟨Z2099,(R (R Z6142 u74 74) u104 104),Z2099,Z2099⟩,⟨(R u113 Z2953 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z268,Z4170,Z268,Z268⟩,⟨Z1168,Z5260,Z1168,Z1168⟩,⟨(R u42 Z2360 42),Z6587,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3162 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1439 76),Z5485,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2569 113),Z6916,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),Z7740,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4778,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1797 100),Z5832,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2764,(R (R Z7130 u74 74) u104 104),Z2764,Z2764⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,Z5146,Z1026,Z1026⟩,⟨(R u42 Z2145 42),(R (R Z6238 u24 24) u88 88),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3018,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4239,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1271 90),Z5303,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6663,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,(R (R Z7556 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),Z4540,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,Z5639,Z1502,Z1502⟩,⟨(R u113 Z2621 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4802,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),Z5868,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2795 102),(R (R Z7188 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3881,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1074,Z5189,Z1074,Z1074⟩,⟨(R u44 Z2198 44),(R (R Z6370 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3063 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4282,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1344,Z5352,Z1344,Z1344⟩,⟨(R u49 Z2510 49),(R (R Z6750 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),(R Z7642 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,Z4682,Z696,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5702,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),(R (R Z7046 u74 74) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3451⟩,⟨⟨(R u90 Z907 90),Z4856,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1959 102),Z6007,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2847 127),(R (R Z7212 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z5067,Z973,Z973⟩,⟨(R Z2025 u104 104),Z6087,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7296 u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1125 u88 88),Z5219,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2342,Z6538,Z2342,Z2342⟩,⟨(R Z3122 u108 108),(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z455 u74 74),Z4422,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u90 Z1421 90),Z5413,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2539 113),(R Z6889 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3266 63),(R (R Z7712 u94 94) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4756,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5748,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7097 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,Z5116,Z1006,Z1006⟩,⟨Z2125,(R Z6159 u74 74),Z2125,Z2125⟩,⟨Z2965,Z7339,Z2965,Z2965⟩⟩,⟨⟨Z281,Z4182,Z281,Z281⟩,⟨(R Z1180 u88 88),Z5266,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2376 102),(R Z6602 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3166 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4500,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1454,Z5499,Z1454,Z1454⟩,⟨(R u113 Z2573 113),Z6929,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3298 127),Z7766,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4782,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z5836,Z1817,Z1817⟩,⟨(R Z2777 u38 38),(R (R Z7145 u74 74) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1051,Z5169,Z1051,Z1051⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6314,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u63 Z3025 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4243,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1316 90),Z5308,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6700,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,(R (R Z7564 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),Z4548,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,Z5648,Z1509,Z1509⟩,⟨(R u113 Z2632 113),(R Z6960 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4810,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1899 102),Z5872,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2799 102),Z7196,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3885,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1082,Z5195,Z1082,Z1082⟩,⟨(R Z2236 u108 108),(R (R Z6380 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3079 44),(R (R Z7500 u24 24) u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z400 u88 88),Z4298,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,Z5365,Z1364,Z1364⟩,⟨(R u49 Z2518 49),(R Z6772 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z7667 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4694,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1627 u24 24),Z5726,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u100 Z2679 100),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3460⟩,⟨⟨Z922,Z4881,Z922,Z922⟩,⟨(R u102 Z1969 102),Z6022,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,Z7230,Z2855,Z2855⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z5071,Z980,Z980⟩,⟨Z2038,Z6100,Z2038,Z2038⟩,⟨(R u49 Z2927 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4126,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z5239,Z1129,Z1129⟩,⟨Z2347,Z6548,Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4448,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1428 76),Z5417,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2544 49),Z6902,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R Z7719 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4765,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5752,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2739 113),(R Z7114 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,Z5134,Z1016,Z1016⟩,⟨(R Z2133 u106 106),(R (R Z6178 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,(R Z7349 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u102 Z288 102),Z4202,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1256 u26 26),Z5289,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u102 Z2388 102),Z6622,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3195,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4522,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1471,Z5506,Z1471,Z1471⟩,⟨(R u113 Z2577 113),Z6940,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3317⟩,⟨⟨(R u79 Z787 79),Z4791,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1860 100),Z5856,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2782 102),(R Z7159 u74 74),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1058,Z5179,Z1058,Z1058⟩,⟨(R u42 Z2153 42),(R (R Z6354 u24 24) u88 88),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3045 127),(R Z7423 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4249,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1335 u74 74) 90) u94 94),Z5312,(R (R u90 (R Z1335 u74 74) 90) u94 94),(R (R u90 (R Z1335 u74 74) 90) u94 94)⟩,⟨Z2478,(R Z6713 u74 74),Z2478,Z2478⟩,⟨(R Z3225 u94 94),(R (R Z7581 u94 94) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4630,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,Z5660,Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R (R Z6985 u94 94) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3392⟩,⟨⟨Z864,Z4836,Z864,Z864⟩,⟨(R u102 Z1906 102),Z5970,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),(R (R Z7203 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3982,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1086,Z5202,Z1086,Z1086⟩,⟨Z2241,(R (R Z6391 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u44 Z3091 44),(R (R Z7504 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4308,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1382,Z5371,Z1382,Z1382⟩,⟨(R u113 Z2527 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z7677,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4706,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1631 u24 24),Z5730,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u100 Z2687 100),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3488⟩,⟨⟨Z949,Z4894,Z949,Z949⟩,⟨(R (R u102 Z1973 102) u104 104),Z6054,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2871,Z7236,Z2871,Z2871⟩,Z3688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26654 ok26654)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s35279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 8707908119275567382548) (lf 57349)) (node (lf 990879889489084556) (lf 981868287690637336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663171) (lf 7600923348458071916596) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 122610311200828) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869320014209030) (lf 3391821) (lf 7748542335944778924082) (lf 79791760605869320014209030)) (node (lf 127005875364007) (lf 900805692213231644) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033730061) (lf 8043744296414825070664) (lf 5033730061) (lf 5033730061)) (node (lf 16175194287) (lf 1062977070374420584) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143082815497) (lf 3219847) (lf 9003074065242245660740) (lf 18143082815497)) (node (lf 1089973376620331187) (lf 105557411594280) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134154513055892) (lf 76972189777932) (lf 134154513055892) (lf 134154513055892)) (node (lf 974953) (lf 1044909887320457224) (lf 974953) (lf 974953))) (node (node (lf 12282159239) (lf 927820693310373904) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495992472) (lf 864790088797028396) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980386013) (lf 1004411579695415334) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 990868890009960460) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1098969576328626214) (lf 1089541)) (node (lf 1564833) (lf 7896017195049270280216) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 8855401024664405458996) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957033582820) (lf 1004423676336767044) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2885902347) (lf 3277145) (lf 1062950674377441336) (lf 2885902347)) (node (lf 90068884532267569981440010) (lf 1008892084880769052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12322920488879339913230) (lf 9298239990318203011150) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 7748263089678137262088) (lf 1974511) (lf 1974511))) (node (node (lf 1204243) (lf 4496654376) (lf 1204243) (lf 1204243)) (node (lf 12416622771) (lf 900818886352863272) (lf 12416622771) (lf 12416622771)) (node (lf 6510272585) (lf 1044957718492545036) (lf 6510272585) (lf 6510272585)) (node (lf 16980599003) (lf 8707809033486695284744) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349909) (lf 7896071233846752313360) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998013082) (lf 1080966172666970156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17248821469) (lf 909820589593149482) (lf 17248821469) (lf 17248821469)) (node (lf 8657969217) (lf 8707809035685718540300) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1613957) (lf 3424567) (lf 990885382684377130) (lf 1613957)) (node (lf 4362346521) (lf 7896071238244798824472) (lf 4362346521) (lf 4362346521)) (node (lf 4899512329) (lf 8855401025763917086774) (lf 4899512329) (lf 4899512329)) (node (lf 15772246187) (lf 1044957722384859206) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 3195235) (lf 909834881834975292) (lf 1946296333)) (node (lf 61026049810471) (lf 7084369465202851627036) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079569) (lf 1004400582565707784) (lf 16175079569) (lf 16175079569)) (node (lf 16846332147) (lf 9002677715489687502856) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004497941) (lf 7379382255796850196496) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 900825483422728232) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 105013293056020) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 9002677717688710758412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 702645107706527768) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311917) (lf 1080977167783411756) (lf 68723839311917) (lf 68723839311917)) (node (lf 1089999768121016514) (lf 909824987639660594) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3318163) (lf 8117333085738890510356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 882803388063383602) (lf 13356032135)) (node (lf 319523) (lf 8043744270026546003992) (lf 319523) (lf 319523)) (node (lf 5302214667) (lf 7600959383852160712768) (lf 5302214667) (lf 5302214667)) (node (lf 1135039063399416036) (lf 990907373118521426) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301739535) (lf 3482023) (lf 1062977062656868412) (lf 5301739535)) (node (lf 16107552912) (lf 8043681221830785957916) (lf 16107552912) (lf 16107552912)) (node (lf 16309248211) (lf 1044957718224109576) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 7453286321284087955464) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876933) (lf 783705503087001616) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558553) (lf 1008923970718318632) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 1044957719029415956) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204256988) (lf 8117369110137863028748) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85835946946058649289785356) (lf 864774695634141208) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 7896107279136445759534) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 945860937456959544) (lf 2007269) (lf 2007269)) (node (lf 3490065) (lf 990873288056471572) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 548869) (lf 3522847) (lf 8707628905994274553894) (lf 548869)) (node (lf 270359) (lf 6715398552731947221016) (lf 270359) (lf 270359)) (node (lf 15369576645) (lf 9298023803242437673012) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243881) (lf 129749620613180) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 84122371432581) (lf 3440975) (lf 9002920932959310135346) (lf 84122371432581)) (node (lf 126456052375686) (lf 1008892084880736284) (lf 126456052375686) (lf 126456052375686)) (node (lf 7315628101) (lf 8265123239698251857992) (lf 7315628101) (lf 7315628101)) (node (lf 16040911023) (lf 1099008064269221996) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784712) (lf 3473789) (lf 9003074066341757288518) (lf 1224996691971784712)) (node (lf 1482805) (lf 119852807585832) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 1004410478438940684) (lf 5839151175) (lf 5839151175)) (node (lf 958521) (lf 7453367386077380771848) (lf 958521) (lf 958521))) (node (node (lf 1253401) (lf 7084360451406527102992) (lf 1253401) (lf 1253401)) (node (lf 105565532881048) (lf 1008905279020367916) (lf 105565532881048) (lf 105565532881048)) (node (lf 1135030266232520860) (lf 1044940128051331110) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 7305793435686459179020) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 8707908129171172032550) (lf 1409392645)) (node (lf 1564827) (lf 9297969744653746339864) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 8855446060660679245876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957033566408) (lf 1062957277017636932) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11476770955) (lf 3473755) (lf 8117450199120411656248) (lf 11476770955)) (node (lf 128654538793098) (lf 7600842270470639566876) (lf 128654538793098) (lf 128654538793098)) (node (lf 16040714439) (lf 9298167937122211463254) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 9002641686692668473352) (lf 17248952557) (lf 17248952557))) (node (node (lf 82814444134824463330082835) (lf 963880277192015907) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443154611) (lf 1135006070465789992) (lf 16443154611) (lf 16443154611)) (node (lf 5839069209) (lf 1098983321835044876) (lf 5839069209) (lf 5839069209)) (node (lf 16846250203) (lf 8707908112678497615880) (lf 16846250203) (lf 16846250203))) (node (node (lf 720660063086346376) (lf 7896107262643771342864) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026781) (lf 981890277923356716) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 1044957720505810986) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 9003056020057410568204) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 7453367404769078444074) (lf 4764803079)) (node (lf 6510092321) (lf 9298023787849274884120) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147973) (lf 7379562422871689527354) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501035) (lf 1099000917913403462) (lf 8389501035) (lf 8389501035))) (node (node (lf 86321394720907) (lf 3342691) (lf 1062957271447273532) (lf 86321394720907)) (node (lf 11745452199) (lf 7600896313666168111132) (lf 11745452199) (lf 11745452199)) (node (lf 131956429406352) (lf 882810539452432392) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880243) (lf 6789167505832317108232) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836929063844724740) (lf 8264825971336519286800) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 1135012667535654952) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 882786897200971796) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 747674507984289804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 7084252369413516525592) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 1135024762163740716) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 1062972119552196658) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 7453286327881157722132) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 1098976173398392882) (lf 40133852209159)) (node (lf 1474692) (lf 8265123213309972791320) (lf 1474692) (lf 1474692)) (node (lf 99740291233317385788735498) (lf 8855337980866691924032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 1044957723190165586) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731956875) (lf 3178869) (lf 8117459212916736180292) (lf 9731956875)) (node (lf 1466419) (lf 7896134290838605381660) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 1099000913752653832) (lf 16443482323) (lf 16443482323)) (node (lf 974935) (lf 8707664918298619166728) (lf 974935) (lf 974935))) (node (node (lf 12147925125) (lf 864770297587630096) (lf 12147925125) (lf 12147925125)) (node (lf 35737953542169) (lf 1080983764853276712) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 1099000914557960212) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 828739301277106188) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 981868287690604568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 8265069182209072152622) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 1062954527768805432) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 7453367392674450538516) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 828753594928267302) (lf 1106053)) (node (lf 221199) (lf 8043564126041450856472) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 8265042163909842763828) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161865) (lf 1004411581708681284) (lf 7584161865) (lf 7584161865))) (node (node (lf 7379382255801213173892) (lf 3162451) (lf 9003001997752602951730) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 810733698323677212) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495245658788495372) (lf 9298167929425630068808) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 13577380161132323242088) (lf 6124949611188743929864) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940489) (lf 3383707) (lf 8707908148962381332554) (lf 9731940489)) (node (lf 64325524299827) (lf 837765192095219752) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 1004413776973873164) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 8707745983091911983112) (lf 2056315) (lf 2056315))) (node (node (lf 1677893641) (lf 8043591143241168617488) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550600218) (lf 900819985864507436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 1098969576328912934) (lf 778327) (lf 778327)) (node (lf 1056893) (lf 8707745985290935238668) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 9002812842170206535722) (lf 10000343173)) (node (lf 1826967) (lf 8043600154838469885976) (lf 1826967) (lf 1826967)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1098986069003329604) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3375457) (lf 8707755016679445807160) (lf 11476885643)) (node (lf 59927477723179) (lf 7379508363183486566428) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174932169) (lf 9298240000213807661152) (lf 16174932169) (lf 16174932169)) (node (lf 1974505) (lf 6789068426640514777096) (lf 1974505) (lf 1974505))) (node (node (lf 14161191059) (lf 5756068777307456864272) (lf 14161191059) (lf 14161191059)) (node (lf 16443154581) (lf 1008906378532012072) (lf 16443154581) (lf 16443154581)) (node (lf 794649) (lf 1004393986301149204) (lf 794649) (lf 794649)) (node (lf 2072701) (lf 6272559594774731063308) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635262088) (lf 9298059812248247402512) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570860085) (lf 927851479636181036) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 97860763222066) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563658807279808) (lf 747678906030800916) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 8560181056392919564330) (lf 9597689991)) (node (lf 15100813469) (lf 8265042148516679974936) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147913) (lf 8855301948771138011194) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194661) (lf 1004423676739420234) (lf 7584194661) (lf 7584194661))) (node (node (lf 79174300680324) (lf 3178861) (lf 990902974870536252) (lf 79174300680324)) (node (lf 16040452263) (lf 7379562406379015110684) (lf 16040452263) (lf 16040452263)) (node (lf 63228026183699) (lf 1004411577682149384) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 7453250292487068925960) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 702640709660016656) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 1008916274136809512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 909808494965243924) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719085) (lf 6789167508031340363788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 8043483061248158040088) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 1080987063388209196) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 122607895019576) (lf 15906709733) (lf 15906709733)) (node (lf 3260681) (lf 9002812830075578630164) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541666164741) (lf 3260743) (lf 8117450195821876772914) (lf 22541666164741)) (node (lf 15302295684) (lf 9298167903037351002136) (lf 15302295684) (lf 15302295684)) (node (lf 129207314768011) (lf 9298140903429819285568) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211047) (lf 1099000918718709842) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3252619) (lf 8117477227315245695044) (lf 11745222795)) (node (lf 63225878437907) (lf 8265123215508996046876) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443400341) (lf 860278797688422412) (lf 16443400341) (lf 16443400341)) (node (lf 7986667575) (lf 8560117987306438590472) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 1008885487810969616) (lf 3691175955) (lf 3691175955)) (node (lf 35737953443865) (lf 1135039055815114792) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369885) (lf 1004400584578973734) (lf 8389369885) (lf 8389369885)) (node (lf 909407) (lf 8117396131735627300876) (lf 909407) (lf 909407))) (node (node (lf 121506572230797) (lf 783709901133545496) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559265) (lf 9298167915131978907694) (lf 17248559265) (lf 17248559265)) (node (lf 16040927463) (lf 1099000916973879352) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 9002893894868871446548) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 882796790993616934) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 6715425574329711493144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217785703672605851654) (lf 8043708256622689763380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 945863686705791044) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900803498022609028) (lf 3342675) (lf 891813885987225656) (lf 900803498022609028)) (node (lf 32438747504683) (lf 900805692213264412) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 8265123242996786741326) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706664) (lf 630578718649188360) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187981) (lf 83565836787736) (lf 8707908153360427843666) (lf 1187981)) (node (lf 64325255864341) (lf 1008901980485435432) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 990868890211549196) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332411) (lf 9002902895471056437256) (lf 8255332411) (lf 8255332411))) (node (node (lf 84122774184073) (lf 7084369458605781860368) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260044443) (lf 864793387331960876) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 122606955495466) (lf 1827031) (lf 1827031)) (node (lf 1056881) (lf 8560199054298754662412) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1155205) (lf 3326259) (lf 9002839863767970807850) (lf 1155205)) (node (lf 2214830097) (lf 7379535382582227583000) (lf 2214830097) (lf 2214830097)) (node (lf 7047028807) (lf 8265042165009354391606) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 1004418178912763974) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3490145) (lf 8707908139066776682552) (lf 1155085)) (node (lf 11068532865973856059404) (lf 8264952078723155656732) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16174932113) (lf 666607518017028104) (lf 16174932113) (lf 16174932113)) (node (lf 7852679219) (lf 7453151213295266594824) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 6641512492847125954576) (lf 14161240211) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 981886979388424232) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 860288693830090772) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558077) (lf 7231790286609372577804) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959644179) (lf 8265105194513416765456) (lf 3959644179) (lf 3959644179)) (node (lf 35738221977645) (lf 1080973869248479276) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 882810542271004722) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 6789167512429386874900) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 9003056036550084984874) (lf 11208351879)) (node (lf 12953329809) (lf 8043708241229526974488) (lf 12953329809) (lf 12953329809)) (node (lf 1044945627757707400) (lf 9298059835337991585850) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389500973) (lf 1062960569982378058) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 3375473) (lf 1044950569250865212) (lf 1171471)) (node (lf 16174669969) (lf 8855301932278463594524) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 1004418174752014344) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 9002776794681489833992) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321931657349) (lf 7600761199080276983824) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 981897974504865832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 990873288258060308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975724) (lf 801717703512834060) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537050976269) (lf 83565836828696) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 9297978763947629002798) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 891817741928415288) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 8707691946493453205524) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 7748524321546269409330) (lf 40134926082057)) (node (lf 56628540203047) (lf 810733698323644444) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 8043708267617806041160) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1062972122370768988) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3473785) (lf 8560280149878373056580) (lf 13892968591)) (node (lf 100617462112403) (lf 95660598984744) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443285653) (lf 860288693293219852) (lf 16443285653) (lf 16443285653)) (node (lf 16577781943) (lf 891787497708158984) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 810727101253910544) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719541) (lf 1008901980485435436) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890977949) (lf 122606687060006) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 882782497342455820) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 864774695634173976) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 7379535397975390371892) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 122608834625596) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 8707773011286746021908) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 9003074038853966594068) (lf 90117)) (node (lf 990878240020267148) (lf 1008889885857513496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 8043645206227906461748) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 127556167467068) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760605869320014209028) (lf 3490125) (lf 8117477217419641045042) (lf 79791760605869320014209028)) (node (lf 100067236438150) (lf 927827290380107804) (lf 100067236438150) (lf 100067236438150)) (node (lf 7315628107) (lf 8265105225299742343240) (lf 7315628107) (lf 7315628107)) (node (lf 16040943823) (lf 1099005865245966440) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 8560199086184591867974) (lf 10035172900632860393480)) (node (lf 1089971177462849682) (lf 109955994976296) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1098999269451923604) (lf 122604942229516) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1056885) (lf 1062924286098374664) (lf 1056885) (lf 1056885))) (node (node (lf 14429642887) (lf 981863889644126224) (lf 14429642887) (lf 14429642887)) (node (lf 105565532897460) (lf 900818886352863276) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101304989) (lf 1004413778718703654) (lf 15101304989) (lf 15101304989)) (node (lf 2056415) (lf 1044912086343712780) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3391789) (lf 8707745999584586399782) (lf 872488965)) (node (lf 1826977) (lf 8043591147639215128600) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 8265123228703135580212) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461640) (lf 1044942878508122180) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5033517067) (lf 3342681) (lf 1098979471933276216) (lf 5033517067)) (node (lf 129204361715851) (lf 1080949679992438812) (lf 129204361715851) (lf 129204361715851)) (node (lf 13893198023) (lf 8265123247394833252438) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 8117197971152999383048) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422724115) (lf 138546787147820) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 981883680853491752) (lf 101716973740181) (lf 101716973740181)) (node (lf 794711) (lf 1062954524816015372) (lf 794711) (lf 794711)) (node (lf 16980598971) (lf 9002956938666584981512) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094446217) (lf 8265006115321614434320) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 1135009369000722476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 1004423674591936554) (lf 15101304993) (lf 15101304993)) (node (lf 8657838145) (lf 8560280119092047478796) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1105927) (lf 3473719) (lf 1044928579018129450) (lf 1105927)) (node (lf 6509830169) (lf 8043645190834743672856) (lf 6509830169) (lf 6509830169)) (node (lf 57729259970569) (lf 8265123229802647207990) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1062958370959122502) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020038157) (lf 3228003) (lf 945863679390810172) (lf 3020038157)) (node (lf 11142328850567594852390) (lf 7379517370382741323804) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131956429406408) (lf 1004403881100640264) (lf 131956429406408) (lf 131956429406408)) (node (lf 16443662547) (lf 747672308961034248) (lf 16443662547) (lf 16443662547))) (node (node (lf 83417800140907063963435012) (lf 7600743184681767469072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 963875879145439272) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 81370236289044) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 6272640659568023879692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 6420169582758764707864) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 1135020364117164076) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1004423675128807474) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 8560054943508725055508) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 891810587452342322) (lf 7305658333200028598407)) (node (lf 352291) (lf 8265105198911463276568) (lf 352291) (lf 352291)) (node (lf 7181393995) (lf 7896107289032050409536) (lf 7181393995) (lf 7181393995)) (node (lf 1135039063399416036) (lf 1004423677276291154) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723147) (lf 3506545) (lf 1099005860212703292) (lf 5301723147)) (node (lf 131954281660560) (lf 8265042150715703230492) (lf 131954281660560) (lf 131954281660560)) (node (lf 14698569875) (lf 1062924286098661384) (lf 14698569875) (lf 14698569875)) (node (lf 139104664461493) (lf 7748434226463977652232) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147957909) (lf 810727101253877776) (lf 12147957909) (lf 12147957909)) (node (lf 4362543159) (lf 1080981565829988392) (lf 4362543159) (lf 4362543159)) (node (lf 53332555816989) (lf 1062930883168428052) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 8560090967907697573900) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 900803493189976088) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 8043681231726390607918) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876165) (lf 1004418177973239864) (lf 1876165) (lf 1876165)) (node (lf 3522833) (lf 1044916484390223892) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 801731997163995174) (lf 155655)) (node (lf 270351) (lf 7379481339386699038744) (lf 270351) (lf 270351)) (node (lf 13490495621) (lf 7600959377255090946100) (lf 13490495621) (lf 13490495621)) (node (lf 7047274537) (lf 129757338239036) (lf 7047274537) (lf 7047274537))) (node (node (lf 110511187370117) (lf 3457359) (lf 8117513246216660074546) (lf 110511187370117)) (node (lf 31338833174537) (lf 1080949679992406044) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241689613) (lf 8855419050058031251528) (lf 6241689613) (lf 6241689613)) (node (lf 16040714415) (lf 1099008059235991647) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971768328) (lf 3506557) (lf 8560235117180634153034) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 123151745122344) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839052823) (lf 891789698409218060) (lf 5839052823) (lf 5839052823)) (node (lf 1056873) (lf 7748515291257270468616) (lf 1056873) (lf 1056873))) (node (node (lf 13745439023113) (lf 7379508356586416799760) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 1080962874132037676) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1062954526560845862) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 7453367388276404027404) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3440943) (lf 801734196187250730) (lf 4630618117)) (node (lf 1826971) (lf 7084369463003828371480) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 9298167918430513791028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1062957271447494724) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3490139) (lf 8560172056890246201400) (lf 13624254603)) (node (lf 128655344099466) (lf 8855220867485170778140) (lf 128655344099466) (lf 128655344099466)) (node (lf 13893165199) (lf 8855446081551400173658) (lf 13893165199) (lf 13893165199)) (node (lf 1974509) (lf 6124985639985762959368) (lf 1974509) (lf 1974509))) (node (node (lf 10134659219) (lf 1080973869248479267) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 837769590141796392) (lf 134702322573461) (lf 134702322573461)) (node (lf 712729) (lf 1098955282677751820) (lf 712729) (lf 712729)) (node (lf 16846250171) (lf 9003056017858387312648) (lf 16846250171) (lf 16846250171))) (node (node (lf 828750302635278484) (lf 8043681215233716191248) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311931) (lf 1008911876090232876) (lf 68723839311931) (lf 68723839311931)) (node (lf 827427) (lf 1062972119015325738) (lf 827427) (lf 827427)) (node (lf 17248952545) (lf 9003074034455920082956) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764852231) (lf 3506491) (lf 8560172049193664806954) (lf 4764852231)) (node (lf 10805813401) (lf 7600959361861928157208) (lf 10805813401) (lf 10805813401)) (node (lf 110514274869385) (lf 7600923351756606799930) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 945866978798223434) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321394720901) (lf 3178857) (lf 1098986069003108412) (lf 86321394720901)) (node (lf 11745452175) (lf 8264979100320919928860) (lf 11745452175) (lf 11745452175)) (node (lf 131956429357200) (lf 882780300131205128) (lf 131956429357200) (lf 131956429357200)) (node (lf 16846315731) (lf 765686707470549000) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182836931262867980292) (lf 8855121781696298680336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 927851479636181032) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 1004410478975811604) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 8560036924712169029644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 7379400274593406222360) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 1008926169741606956) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 1098983324385181746) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 8117369114535909539860) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 7305793456577180106802) (lf 13745036271621)) (node (lf 1867956) (lf 8855419023669752184856) (lf 1867956) (lf 1867956)) (node (lf 129207314800843) (lf 9298059838636526469184) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 1062964968028889170) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731956871) (lf 3277173) (lf 8560181070686570725444) (lf 9731956871)) (node (lf 32439284441139) (lf 8265069172313467502620) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832787605) (lf 860268902083624972) (lf 14832787605) (lf 14832787605)) (node (lf 974903) (lf 9002812823478508863496) (lf 974903) (lf 974903))) (node (node (lf 6641530511650192507012) (lf 900799095143464976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 1135026961187029032) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 860280998456541222) (lf 8389402717) (lf 8389402717)) (node (lf 1007727) (lf 7231952416195958210572) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 1008889885857480728) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 8265105211006091182126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 1062972119954849848) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 8117450179329202356244) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 7231952430489609371686) (lf 1138821)) (node (lf 188431) (lf 8264925054926368129048) (lf 188431) (lf 188431)) (node (lf 56630687899719) (lf 8855337974269622157364) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584161833) (lf 909834889686761540) (lf 7584161833) (lf 7584161833))) (node (node (lf 900799099506311300) (lf 3195219) (lf 8707908135768241799218) (lf 900799099506311300)) (node (lf 1333122668064743462) (lf 819740897712635932) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1495254454881517580) (lf 9298239987019668127816) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1657386792662171752) (lf 6272523563778688778248) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731940489) (lf 3408255) (lf 9003056054142271029322) (lf 9731940489)) (node (lf 64324987412501) (lf 864786790262095912) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 945860934504169484) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 9002893888271801679880) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825410069) (lf 8264952072126085890064) (lf 3825410069) (lf 3825410069)) (node (lf 102816351084699) (lf 1008906378532012076) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 1099000915765919782) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 9002893890470824935436) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122437) (lf 3227955) (lf 828755793951522858) (lf 1122437)) (node (lf 8191210140627507527822) (lf 8264961083723387158552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4899528773) (lf 8265006136212335362102) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 1099000917779185732) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3408225) (lf 8560199078488010473528) (lf 13624369291)) (node (lf 59926403964941) (lf 7600869292068403839004) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893181585) (lf 122606687084582) (lf 13893181585) (lf 13893181585)) (node (lf 2105585) (lf 666607515668217864) (lf 2105585) (lf 2105585))) (node (node (lf 12013723795) (lf 684626310882066448) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 864793387331960872) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 598041) (lf 860280997248581652) (lf 598041) (lf 598041)) (node (lf 68727732084845) (lf 6567707499954620760076) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 7896134284241535614992) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 963880277192015916) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 97862910705714) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 8707755008982864412714) (lf 10134560903)) (node (lf 10805780625) (lf 8855337958876459368472) (lf 10805780625) (lf 10805780625)) (node (lf 15638012101) (lf 9298023806540972556346) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 1044946177043005514) (lf 8389533805) (lf 8389533805))) (node (node (lf 85771571798154) (lf 3244397) (lf 1044946171204288572) (lf 85771571798154)) (node (lf 8781505959233624260750) (lf 7600923335263932383260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 909801897895477256) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389566579) (lf 8117333079141820743688) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268876947) (lf 6641530507245635469328) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 1080973869248479272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1004413777510744084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 7231889365801174908940) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537051025429) (lf 8264843990133075312664) (lf 33537051025429) (lf 33537051025429)) (node (lf 516155) (lf 1135030259721961516) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 882810542673657912) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 828743699323617300) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3293511) (lf 8560172053591711318066) (lf 22541666230281)) (node (lf 1368103) (lf 9298239960631389061144) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 9298167925027583557696) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 1044956066809110620) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3408249) (lf 8560199085085080240196) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 9298140883638609985564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 747674510333100044) (lf 16443482309) (lf 16443482309)) (node (lf 16577880279) (lf 8707691939896383438856) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 1080943082922639376) (lf 5838921751) (lf 5838921751)) (node (lf 4362543145) (lf 810743593928343596) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 860288695038050342) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138689183988937637950) (lf 8560117989505461846028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 810731499300421656) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 7084369478396991160372) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 107764957872188) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 8560181044298291658772) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 891803990382575654) (lf 1204359)) (node (lf 1319067) (lf 7084360455804573614104) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 8855364995867386429492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 945863680263340100) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 3424599) (lf 909828284765143096) (lf 1138699)) (node (lf 58827831894059) (lf 927827290380140572) (lf 58827831894059) (lf 58827831894059)) (node (lf 43435743043599) (lf 8855419053356566134862) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107241) (lf 7231754255613330292744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805715081) (lf 83567380365336) (lf 8707908158857985982556) (lf 10805715081)) (node (lf 64325524299797) (lf 1080959575597105192) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951382) (lf 1004423672578670604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 8560199052099731406856) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462613) (lf 7896026197850478526480) (lf 101715094462613) (lf 101715094462613)) (node (lf 855786745484361882) (lf 900822184887795756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 882810541734133802) (lf 1827023) (lf 1827023)) (node (lf 1056865) (lf 8707773006888699510796) (lf 1056865) (lf 1056865)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 882798990016872490) (lf 13221601413)) (node (lf 4362346525) (lf 8264979098121896673304) (lf 4362346525) (lf 4362346525)) (node (lf 4899528713) (lf 8855337975369133785142) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 990900776048754758) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3514795) (lf 9003056044246666379320) (lf 15944059559947)) (node (lf 1351139265865949196) (lf 8855247889082935050268) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 16175079625) (lf 1004384089891045384) (lf 16175079625) (lf 16175079625)) (node (lf 7718199347) (lf 8117233999950018412552) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 6715299469142098378768) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 1008908577555300392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 828743701672427540) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 7453151215494289850380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 8265123208911926280208) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 1135017065582231596) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 882803389875388466) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 765693304540315668) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 9003074050948594499626) (lf 13355835527)) (node (lf 15100813457) (lf 8265069170114444247064) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 1062972121162809418) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973579) (lf 3408241) (lf 1044956066809086012) (lf 1140973579)) (node (lf 16174817425) (lf 9298023790048298139676) (lf 16174817425) (lf 16174817425)) (node (lf 14698602707) (lf 990866691188293640) (lf 14698602707) (lf 14698602707)) (node (lf 16980549875) (lf 801715504489578504) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339658901) (lf 8264843985735028801552) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 1008919572671741992) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1004423673115541524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 7231925394598193938444) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237020685) (lf 783709901133512728) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 8264979110216524578862) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 1004411580903374904) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 882786895388966932) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760533807327459983364) (lf 3260747) (lf 8117459203021131530290) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 819740897712603164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 8265069196502723313736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1099000919389798492) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 8707854102468317904964) (lf 7600842263877932630150)) (node (lf 133602945179827) (lf 98959536521256) (lf 133602945179827) (lf 133602945179827)) (node (lf 134155184259268) (lf 828739303625916428) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577650871) (lf 909801896486076424) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429659287) (lf 837748699420786704) (lf 14429659287) (lf 14429659287)) (node (lf 101717107974297) (lf 1080959575597105196) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353243) (lf 882810541465698342) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 891789696731414540) (lf 2105567) (lf 2105567))) (node (node (lf 720662262378037388) (lf 900803493190008856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 680003) (lf 8855274923874838855732) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 111057050353724) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 9002920916466635718676) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 765703200144965670) (lf 155653)) (node (lf 990879889489035404) (lf 1080947480969183256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 127558314950716) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432583) (lf 3359055) (lf 8560199075189475590194) (lf 84122371432583)) (node (lf 126456052433063) (lf 963856087935942684) (lf 126456052433063) (lf 126456052433063)) (node (lf 6241738765) (lf 8855401035659521736776) (lf 6241738765) (lf 6241738765)) (node (lf 16040943791) (lf 1099005860212703327) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224988445433233416) (lf 3391869) (lf 8707908146763358076998) (lf 1224988445433233416)) (node (lf 1089973376486105234) (lf 113254932512808) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 134155184144532) (lf 882810539720867852) (lf 134155184144532) (lf 134155184144532)) (node (lf 958569) (lf 1098953083654209544) (lf 958569) (lf 958569))) (node (node (lf 14429905047) (lf 1008885487811002384) (lf 14429905047) (lf 14429905047)) (node (lf 101717040857240) (lf 927840484519739436) (lf 101717040857240) (lf 101717040857240)) (node (lf 139103322218653) (lf 1004418176765280294) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 1062926485121630220) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 9002893904764476096550) (lf 1409359877)) (node (lf 1269911) (lf 8264952076524132401176) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 8855419039062914973748) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541542600) (lf 1044942872669577284) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722763) (lf 3359067) (lf 7305793459875714990136) (lf 9597722763)) (node (lf 102266259726474) (lf 1134992876326191132) (lf 102266259726474) (lf 102266259726474)) (node (lf 16040714443) (lf 9298140915524447191126) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 8559919828922833928200) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570207763) (lf 900825483422728227) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025331) (lf 1008905279020367912) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510272537) (lf 1062926485121916940) (lf 6510272537) (lf 6510272537)) (node (lf 16846315739) (lf 8707854069482969071624) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715631349897) (lf 9298023783451228373008) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026805) (lf 900825483422728236) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 1044940128319766570) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 8707854071681992327180) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1098971775351881770) (lf 1006706695)) (node (lf 4362346513) (lf 8265006119719660945432) (lf 4362346513) (lf 4362346513)) (node (lf 7047028745) (lf 8855419040162426601526) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 1062972120894373958) (lf 1941613) (lf 1941613))) (node (node (lf 3020136461) (lf 3260771) (lf 990899676335603772) (lf 3020136461)) (node (lf 11142328850567594852366) (lf 7084387479601361141788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123159128375440) (lf 105012487749640) (lf 123159128375440) (lf 123159128375440)) (node (lf 16443662515) (lf 7231871349203642138632) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182728842672787832836) (lf 7895891089861657165840) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669491) (lf 1008911876090232872) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 122605479100436) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 6567788564747913576460) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 6715317487938654404632) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 1008923970718318636) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 1044940128856637490) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 801722101559345172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1044932977064640562) (lf 1122313)) (node (lf 417827) (lf 8855401009271242670104) (lf 417827) (lf 417827)) (node (lf 6107521035) (lf 8043681241621995257920) (lf 6107521035) (lf 6107521035)) (node (lf 131957302051044) (lf 1044950575089516626) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301723143) (lf 3539313) (lf 1099008059235991612) (lf 5301723143)) (node (lf 131954281660560) (lf 8855337961075482624028) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 1098983321566609416) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 8117369107938839773192) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312389) (lf 819734300642836496) (lf 10537312389) (lf 10537312389)) (node (lf 3825655849) (lf 1135024762163740712) (lf 3825655849) (lf 3825655849)) (node (lf 8389369947) (lf 1062972117538930708) (lf 8389369947) (lf 8389369947)) (node (lf 1056879) (lf 8707664920497642422284) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 927825091356852248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 8265042160611307880494) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1004423675531460664) (lf 1892455) (lf 1892455)) (node (lf 3424531) (lf 1062930883168141332) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 7231925408891845099558) (lf 155659)) (node (lf 778273) (lf 7600842268271616311320) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 7896107282434980642868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161893) (lf 134155384815676) (lf 7584161893) (lf 7584161893))) (node (node (lf 110511187435657) (lf 3490127) (lf 8560235103986494619698) (lf 110511187435657)) (node (lf 57728185999399) (lf 1134992876326158364) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315431437) (lf 9298140907827865796680) (lf 7315431437) (lf 7315431437)) (node (lf 8855513644349823500462) (lf 1099008066416705644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956877) (lf 3539325) (lf 8560280153176907939914) (lf 9731956877)) (node (lf 64325255864371) (lf 131948911886376) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038389123694614) (lf 1004411577950584844) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 860217) (lf 8117450172732132589576) (lf 860217) (lf 860217))) (node (node (lf 18143619751945) (lf 7600869285471334072336) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487979) (lf 1135006070465789996) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1062972118746890278) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 8117450174931155845132) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 7231925411090868355114) (lf 4630683653)) (node (lf 1237135) (lf 7379517368183718068248) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 9298239976024551850036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 1062972120760156228) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3277149) (lf 8707746009480191049784) (lf 11476787339)) (node (lf 1053944579064422538) (lf 6862999529118679597084) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092016033906830) (lf 9298167939321234718810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 6272559592575707807752) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403094675) (lf 1080973869248479299) (lf 10403094675) (lf 10403094675)) (node (lf 12416622741) (lf 864791188308672552) (lf 12416622741) (lf 12416622741)) (node (lf 794697) (lf 1099000914021089292) (lf 794697) (lf 794697)) (node (lf 16846119099) (lf 9003074032256896827400) (lf 16846119099) (lf 16846119099))) (node (node (lf 828746454143238280) (lf 8265042144118633463824) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064504365) (lf 1080969471201902636) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 1099000916034355242) (lf 942183) (lf 942183)) (node (lf 17248952513) (lf 6272640663966070390804) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764917767) (lf 3178813) (lf 8707746001783609655338) (lf 4764917767)) (node (lf 10805813393) (lf 7896107267041817853976) (lf 10805813393) (lf 10805813393)) (node (lf 15638012103) (lf 8043645209526441345082) (lf 15638012103) (lf 15638012103)) (node (lf 7315742765) (lf 1004418179181199434) (lf 7315742765) (lf 7315742765))) (node (node (lf 702640716170477700) (lf 3211625) (lf 1044943972181000252) (lf 702640716170477700)) (node (lf 16040452267) (lf 8855274910680699322396) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1004410478170505224) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 7231889363602151653384) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836931263069331460) (lf 9297843639466133225488) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 100617327796375) (lf 963880277192015912) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 891794096455729172) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245805) (lf 8707610877302113878028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 7600761203478323494936) (lf 14698373275) (lf 14698373275)) (node (lf 95509714816837451367415836) (lf 1080983764853276716) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315693637) (lf 1099000916571226162) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 8560090972305744085012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541129293829) (lf 3211591) (lf 7453367409167124955186) (lf 22541129293829)) (node (lf 1867908) (lf 9298140881439586730008) (lf 1867908) (lf 1867908)) (node (lf 120410416439435) (lf 7896134310629814681664) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 1062972121699680338) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3309941) (lf 8707755023276515573828) (lf 11745239183)) (node (lf 32439150206995) (lf 8043744272225569259548) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443400389) (lf 666609717040283660) (lf 16443400389) (lf 16443400389)) (node (lf 7986896951) (lf 828737102253850632) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677910035) (lf 927820693310341136) (lf 1677910035) (lf 1677910035)) (node (lf 3825639465) (lf 1080987063388209192) (lf 3825639465) (lf 3825639465)) (node (lf 6510321693) (lf 1004396186532397094) (lf 6510321693) (lf 6510321693)) (node (lf 1007711) (lf 7305739392490930634764) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 1080947480969150488) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526433) (lf 8265123225404600696878) (lf 12953526433) (lf 12953526433)) (node (lf 7986798663) (lf 1098983324787834936) (lf 7986798663) (lf 7986798663)) (node (lf 3277077) (lf 8560172037099036901396) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 8560118003799113007142) (lf 1204357)) (node (lf 516111) (lf 8855220865286147522584) (lf 516111) (lf 516111)) (node (lf 98531217821735768226848834) (lf 9298059832039456702516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129453998121) (lf 909834883244310596) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900803497552822404) (lf 3277139) (lf 9003074055346641010738) (lf 900803497552822404)) (node (lf 1333122668064743432) (lf 837755296490553372) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1495254456089526284) (lf 8043744299713359953998) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1657395039200723052) (lf 6567671468958578475016) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10805715085) (lf 3506559) (lf 9003074068540780544074) (lf 10805715085)) (node (lf 33538930286613) (lf 900815587817930792) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 945832893937762316) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 8560181037701221892104) (lf 8389615675) (lf 8389615675))) (node (node (lf 3825410057) (lf 8855247882485865283600) (lf 3825410057) (lf 3825410057)) (node (lf 138001260109995) (lf 1080963973643681836) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 860288695306485802) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 8560181039900245147660) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 8560118005998136262698) (lf 13221568645)) (node (lf 1318945) (lf 8855256894083166552088) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 7896107283534492270646) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 909835982755938374) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3440993) (lf 8707773031077955321912) (lf 13624500363)) (node (lf 59927477723149) (lf 7896017197248293535772) (lf 59927477723149) (lf 59927477723149)) (node (lf 16175079631) (lf 630578720997998600) (lf 16175079631) (lf 16175079631)) (node (lf 1990771) (lf 7231790284410349322248) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 684626311150501904) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 900822184887795752) (lf 1499191) (lf 1499191)) (node (lf 1549291054145536024) (lf 801722103908155412) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 68727732084797) (lf 6789068428839538032652) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3959660571) (lf 8265069165716397735952) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 981894675969933356) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 122607492366386) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8707610881700160389140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 8560199070791429079082) (lf 11208302727)) (node (lf 12953329817) (lf 9298059816646293913624) (lf 12953329817) (lf 12953329817)) (node (lf 13490495625) (lf 8265042167208377647162) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 1044946171204460618) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85771370446980) (lf 3309933) (lf 1062960569982206012) (lf 85771370446980)) (node (lf 12953444497) (lf 8043645193033766928412) (lf 12953444497) (lf 12953444497)) (node (lf 12470404365078690807826) (lf 1004413776705437704) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389566565) (lf 8560054936911655288840) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537312403) (lf 7084252365015470014480) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1135017065582231592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 945860935041040404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 8560054939110678544396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888187405) (lf 8855139800492854706200) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 1135039055815114796) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 882806688410271800) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 7231952420594004721684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 8707746006181656166450) (lf 40133852274697)) (node (lf 30239724216359) (lf 85764860084252) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 9298239982621621616704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 1044957723861254236) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3424633) (lf 8707773037675025088580) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 9298167905236374257692) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832672917) (lf 1004393985764278284) (lf 14832672917) (lf 14832672917)) (node (lf 16577880247) (lf 9002839845076273135624) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 1134986279256391696) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 900815587817930796) (lf 4362543129) (lf 4362543129)) (node (lf 15101305051) (lf 1004403883113906214) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 8707691942095406694412) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 819738698689380376) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 8855256909476329340980) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 107758515421244) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 8707754996888236507156) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 1044926379994873894) (lf 1204363)) (node (lf 1319063) (lf 7379508360984463310872) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 8043744285419708792884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789388489) (lf 1004418178778546244) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3178841) (lf 990893079265771576) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 963856087935975452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322848423038629232654) (lf 9298140911126400680014) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194349) (lf 7305541231908302716936) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187977) (lf 963853888912646168) (lf 9003074078436385194076) (lf 1187977)) (node (lf 11363716799950966136882) (lf 819754091852234792) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553853078) (lf 1044940126306500620) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 8707773004689676255240) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715094462601) (lf 7379535378184181071888) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078634) (lf 927843783054671916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 882798991828877354) (lf 1843297) (lf 1843297)) (node (lf 1056833) (lf 9002920912068589207564) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1220741) (lf 3424565) (lf 891806189405831210) (lf 1220741)) (node (lf 6509830173) (lf 8855274908481676066840) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 8265069186607118663734) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 1004423676470984774) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140957189) (lf 3539297) (lf 9003074058645175894072) (lf 1140957189)) (node (lf 1433647) (lf 9297969746852769595420) (lf 1433647) (lf 1433647)) (node (lf 15101141137) (lf 747672311309844488) (lf 15101141137) (lf 15101141137)) (node (lf 111830139851395719213236274) (lf 8559955857719852957704) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1220629) (lf 6862873421732043227152) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1080966172666970152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 1004403881905946644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 8559955859918876213260) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 8855419019271705673744) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 981897974504865836) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 1004410480989077554) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 7231889370199221420052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 7231952437086679138354) (lf 11208417415)) (node (lf 15101075617) (lf 8855364980474223640600) (lf 15101075617) (lf 15101075617)) (node (lf 6107553867) (lf 9298167921729048674362) (lf 6107553867) (lf 6107553867)) (node (lf 139104396091627) (lf 1098989367538212938) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973575) (lf 3441009) (lf 1062970465587003452) (lf 1140973575)) (node (lf 12886327440) (lf 7600959364060951412764) (lf 12886327440) (lf 12886327440)) (node (lf 16309215443) (lf 1004423672310235144) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 7231925392399170682888) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537345173) (lf 9297861653864642740240) (lf 10537345173) (lf 10537345173)) (node (lf 3825655861) (lf 1135020364117164072) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 1044940126843371540) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 7305712370893166362636) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569877) (lf 810731499300388888) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 9298023799943902789678) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 909832140437930040) (lf 1941733) (lf 1941733)) (node (lf 3440913) (lf 891794094777925652) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79791760605864921497911300) (lf 3293515) (lf 8560181060790966075442) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 837755296490520604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738821) (lf 8855365006862502707272) (lf 6241738821) (lf 6241738821)) (node (lf 16175194343) (lf 1062977068226936936) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3539321) (lf 8707908145663846449220) (lf 1187857)) (node (lf 133603213615283) (lf 100059182366760) (lf 133603213615283) (lf 133603213615283)) (node (lf 120960373522580) (lf 1004403881369075724) (lf 120960373522580) (lf 120960373522580)) (node (lf 1112522164304265398) (lf 945830694041911304) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282159251) (lf 864770297587662864) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 819754091852234796) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853149) (lf 882796792805621798) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 909804095509331980) (lf 2105535) (lf 2105535))) (node (node (lf 8117288054694580748428) (lf 927825091356885016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 9297996781644673400884) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 122609103093820) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 8707809040083765051412) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 7231889380094826070054) (lf 286725)) (node (lf 270363) (lf 1134990677302935576) (lf 270363) (lf 270363)) (node (lf 11953940559313576148996) (lf 8855301945472603127860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161895) (lf 129749620351036) (lf 7584161895) (lf 7584161895))) (node (node (lf 110511187370119) (lf 3408207) (lf 8707773027779420438578) (lf 110511187370119)) (node (lf 126455515504774) (lf 981870486713860124) (lf 126455515504774) (lf 126455515504774)) (node (lf 7315480589) (lf 9298122893429356281928) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 1099005867393450088) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784716) (lf 3416479) (lf 9003056051943247773766) (lf 1224996691971784716)) (node (lf 1089973376620322962) (lf 117653515894824) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 882782499154460684) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 7305793433487435923464) (lf 7852597305) (lf 7852597305))) (node (node (lf 7896026202252887867526) (lf 1080943082922672144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897432) (lf 981883680853491756) (lf 105565532897432) (lf 105565532897432)) (node (lf 16980353181) (lf 1004423674323501094) (lf 16980353181) (lf 16980353181)) (node (lf 2023663) (lf 1098955282677465100) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 8560199068592405823526) (lf 4630585349)) (node (lf 1269903) (lf 8855247886883911794712) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 9298140896832749518900) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131957033582792) (lf 1044957722250641476) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10403029131) (lf 3391835) (lf 7453367412465659838520) (lf 10403029131)) (node (lf 128655344124075) (lf 7379481341585722294300) (lf 128655344124075) (lf 128655344124075)) (node (lf 13893197967) (lf 8855446079352376918102) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 8707493781512778776584) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570453523) (lf 900825483422752832) (lf 5570453523) (lf 5570453523)) (node (lf 12148170901) (lf 1080962874132037672) (lf 12148170901) (lf 12148170901)) (node (lf 712777) (lf 1062972117002059788) (lf 712777) (lf 712777)) (node (lf 16846315707) (lf 9003001974662858768392) (lf 16846315707) (lf 16846315707))) (node (node (lf 6789122479188201341064) (lf 7600959357463881646096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026797) (lf 927847081589604396) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 1044928579018416170) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 8707908114877520871436) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 7305793452179133595690) (lf 2617319431)) (node (lf 6509830161) (lf 8855301930079440338968) (lf 6509830161) (lf 6509830161)) (node (lf 13490512069) (lf 8855446061760190873654) (lf 13490512069) (lf 13490512069)) (node (lf 7584194667) (lf 1098987168514957382) (lf 7584194667) (lf 7584194667))) (node (node (lf 80999653353768227677749252) (lf 3309923) (lf 1044942872669356092) (lf 80999653353768227677749252)) (node (lf 11142328850567594819598) (lf 7379535384781250838556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131955221397648) (lf 122604673794056) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931263069331474) (lf 8043465042451602014224) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107859607) (lf 1080969471201902632) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 882810540257738772) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 6789149493632830849036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 6862891440528599253016) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 1080981565829988396) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 1044957721042681906) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 7231925398996240449556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541129293831) (lf 3293509) (lf 1062947375842558002) (lf 22541129293831)) (node (lf 15369412741) (lf 9298122867041077215256) (lf 15369412741) (lf 15369412741)) (node (lf 58829174300683) (lf 8265042170506912530496) (lf 58829174300683) (lf 58829174300683)) (node (lf 138554573168874) (lf 1044950569250971730) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301985295) (lf 3424627) (lf 7453376426261984362564) (lf 5301985295)) (node (lf 16107700368) (lf 9298059818845317169180) (lf 16107700368) (lf 16107700368)) (node (lf 14832787653) (lf 1098953083654496264) (lf 14832787653) (lf 14832787653)) (node (lf 1135041812513980596) (lf 8560090965708674318344) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12147990677) (lf 837748699420753936) (lf 12147990677) (lf 12147990677)) (node (lf 3825655833) (lf 1008926169741606952) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 1098983322371915796) (lf 6241869853) (lf 6241869853)) (node (lf 1056863) (lf 9002812825677532119052) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 963853888912687128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 8855337970971087274030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 1044957721445335096) (lf 7449944167) (lf 7449944167)) (node (lf 3522835) (lf 7305793440084505690132) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 8707664934791293583398) (lf 77978150488493595035746308)) (node (lf 221207) (lf 7895990173451506008088) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 8043681235024925491252) (lf 1630279) (lf 1630279)) (node (lf 7047258153) (lf 891820484734795844) (lf 7047258153) (lf 7047258153))) (node (node (lf 684626317392527492) (lf 3539279) (lf 8560280139982768406578) (lf 684626317392527492)) (node (lf 57727112241161) (lf 783712100156801052) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628045) (lf 8855446071655795523656) (lf 7315628045) (lf 7315628045)) (node (lf 1974385) (lf 5460866824533992112136) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 3359103) (lf 8707854105766852788298) (lf 1187983)) (node (lf 33538661834773) (lf 138546786959400) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 909804096918732812) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528069060857757752) (lf 8560172030501967134728) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 31337759285257) (lf 7896017190651223769104) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 864791188308672556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1098983323579875366) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 8560172032700990390284) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 8707664936990316838954) (lf 9463472261)) (node (lf 1564823) (lf 7600878297068635340824) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 8264979114614571089974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1098986074036666436) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3318163) (lf 8560181064089500958776) (lf 13624270987)) (node (lf 33538124898317) (lf 7084360458003596869660) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101190345) (lf 9298239996915272777818) (lf 15101190345) (lf 15101190345)) (node (lf 17248952553) (lf 6567707497755597504520) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 1008926169741606947) (lf 12013707411) (lf 12013707411)) (node (lf 16443187381) (lf 900819985864507432) (lf 16443187381) (lf 16443187381)) (node (lf 6510157849) (lf 860278798225293332) (lf 6510157849) (lf 6510157849)) (node (lf 9298289549712696230074) (lf 6124985642184786214924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302635278472) (lf 8855337954478412857360) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504349) (lf 1135012667535654956) (lf 33539064504349) (lf 33539064504349)) (node (lf 942115) (lf 1004403883919212594) (lf 942115) (lf 942115)) (node (lf 17248821441) (lf 6567788569145960087572) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3309885) (lf 9002893906963499352106) (lf 4765048839)) (node (lf 12953329821) (lf 8043681219631762702360) (lf 12953329821) (lf 12953329821)) (node (lf 13490512009) (lf 8265006138411358617658) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 990902975072010314) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 702640716170477700) (lf 3309929) (lf 1098987168514752572) (lf 702640716170477700)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 63227757748243) (lf 891787499385962504) (lf 63227757748243) (lf 63227757748243)) (node (lf 16309182643) (lf 7305676339897124077576) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 702640709391581200) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 981894675969933352) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 1004411578487455764) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 6567806579146423091212) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 7895909108658213191704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899516968988) (lf 1135026961187029036) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7852564549) (lf 105015708975160) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 8707664924895688933396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133315338245) (lf 3227975) (lf 7748515314347014651954) (lf 40133315338245)) (node (lf 15302295684) (lf 8855446045267516456984) (lf 15302295684) (lf 15302295684)) (node (lf 129206509461643) (lf 8265105220901695832128) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211051) (lf 1098993770618060882) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3342709) (lf 9002902928456405270596) (lf 13892722831)) (node (lf 63225878454323) (lf 8265105201110486532124) (lf 63225878454323) (lf 63225878454323)) (node (lf 14161584277) (lf 1004384090159480844) (lf 14161584277) (lf 14161584277)) (node (lf 7986798647) (lf 7231952413996934955016) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691192343) (lf 981863889644093456) (lf 3691192343) (lf 3691192343)) (node (lf 3825639449) (lf 1135030259721961512) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 860285396503117862) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 7453313345080875483148) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 1134990677302902808) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559289) (lf 8855446057362144362542) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 1098979471933562936) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 8707745989688981749780) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 8707691956389057855526) (lf 1597573)) (node (lf 778255) (lf 9297942723055982067736) (lf 778255) (lf 778255)) (node (lf 98530627489893313900199942) (lf 7896134304032744914996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047028777) (lf 1004413780731969604) (lf 7047028777) (lf 7047028777))) (node (node (lf 900803498022609030) (lf 3293523) (lf 882806686598266936) (lf 900803498022609030)) (node (lf 1400875) (lf 864776894657429532) (lf 1400875) (lf 1400875)) (node (lf 1495254456089477132) (lf 8265105228598277226574) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1657395039200723048) (lf 6789032397843495747592) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10805715085) (lf 702645107102547992) (lf 8560280157574954451026) (lf 10805715085)) (node (lf 64325524332597) (lf 927837185984806952) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951430) (lf 1004418175020449804) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255332443) (lf 8707754990291166740488) (lf 8255332443) (lf 8255332443))) (node (node (lf 84626873552489231146975240) (lf 9297969740255699828752) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109979) (lf 1135007169977434156) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 1004403883382341674) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 8117477196528920117260) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 8707691958588081111082) (lf 10000375941)) (node (lf 2214830105) (lf 9297978751853001097240) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 8043681236124437119030) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 945864779774967878) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 8707854095871248138296) (lf 7453250302387237781643)) (node (lf 1351139264859291660) (lf 8043591149838238384156) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 15101190289) (lf 1004379691844468744) (lf 15101190289) (lf 15101190289)) (node (lf 7852679251) (lf 7305577260705321746440) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 6420151563962208682000) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 927843783054671912) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 666609714691473420) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 8043744265628499492880) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 1008916274136809516) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 882803388063408178) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 6567806583544469602324) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 8707908131370195288106) (lf 13355786375)) (node (lf 15100813465) (lf 7896134288639582126104) (lf 15100813465) (lf 15100813465)) (node (lf 15638012041) (lf 8855337977568157040698) (lf 15638012041) (lf 15638012041)) (node (lf 7584194605) (lf 1044957722653294666) (lf 7584194605) (lf 7584194605))) (node (node (lf 85771571798148) (lf 3285391) (lf 1098989367538040892) (lf 85771571798148)) (node (lf 16174817455) (lf 8265006121918684200988) (lf 16174817455) (lf 16174817455)) (node (lf 12470512451469747699730) (lf 945830694914506760) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389566517) (lf 8707628889501600137224) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925139) (lf 7379400270195359711248) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 963883575726948392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 945837291984273428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 9002776796880513089548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537319477269) (lf 9297861658262689251352) (lf 33537319477269) (lf 33537319477269)) (node (lf 516143) (lf 8264961095818015064110) (lf 516143) (lf 516143)) (node (lf 1908965) (lf 1004410481391730744) (lf 1908965) (lf 1908965)) (node (lf 3244301) (lf 8560117993903508357140) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926016521) (lf 3162443) (lf 9002893911361545863218) (lf 40134926016521)) (node (lf 30239321546759) (lf 783712100156768284) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053955576127045770) (lf 7896134315027861192776) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449927759) (lf 1062970465587028060) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706439) (lf 3449251) (lf 9002920942854914785348) (lf 13892706439)) (node (lf 102816619602099) (lf 9298239962830412316700) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482261) (lf 1004400582834143244) (lf 16443482261) (lf 16443482261)) (node (lf 16577781975) (lf 882780298319200264) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893319) (lf 783705503087034384) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 927837185984806956) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 105014501015590) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 9002839847275296391180) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 837753097467297816) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 7084387492795500675124) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 122608700391484) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 8560199058696801173524) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 873778601320824964) (lf 3309867) (lf 1062940778772791334) (lf 873778601320824964)) (node (lf 1319055) (lf 7600869289869380583448) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 8265105214304626065460) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 990899676537126980) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5033271307) (lf 3211609) (lf 1044936275599523896) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 981870486713892892) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920488879339945998) (lf 8855446074954330406990) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 7453115184498247565320) (lf 16175194345) (lf 16175194345))) (node (node (lf 1319057) (lf 2953117731) (lf 9003074085033454960744) (lf 1319057)) (node (lf 93091568025198314593337364) (lf 864790088797028392) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1044912086343999500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 9002920909869565952008) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954912905) (lf 7379562399781945344016) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 1008908577555300396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695200) (lf 1004410480452206634) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 8560235083095773691916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 945849385739583530) (lf 13221666949)) (node (lf 2214797329) (lf 7379562404179991855128) (lf 2214797329) (lf 2214797329)) (node (lf 7047028805) (lf 8855364996966898057270) (lf 7047028805) (lf 7047028805)) (node (lf 16846250155) (lf 1044943972181205062) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 3162467) (lf 891820483057057852) (lf 24740957921293)) (node (lf 25841409253391) (lf 6863008536317934354460) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174882961) (lf 1004393985495842824) (lf 16174882961) (lf 16174882961)) (node (lf 16577896691) (lf 8707529810309797806088) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 7084234350616960499728) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 1135009369000722472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 81368088805396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 8707529812508821061644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 702645107438092312) (lf 10537361547) (lf 10537361547)) (node (lf 35738221912093) (lf 1008919572671741996) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 1004411580500721714) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 7453250299084138692628) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 9002839868166017318962) (lf 13355901063)) (node (lf 8265006124671490523280) (lf 9298086838244058185752) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7181295691) (lf 9298239979323086733370) (lf 7181295691) (lf 7181295691)) (node (lf 139104396091621) (lf 1099000918181838922) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3457393) (lf 1098999263142838332) (lf 3154255887)) (node (lf 16107700398) (lf 7896107269240841109532) (lf 16107700398) (lf 16107700398)) (node (lf 14430134419) (lf 1044909887320743944) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 7305712368694143107080) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190661) (lf 79167790317584) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558569) (lf 981902372551442472) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321755) (lf 1044916484390510612) (lf 6510321755) (lf 6510321755)) (node (lf 1139548161054703836) (lf 7748434228663000907788) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51131384569869) (lf 819738698689347608) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 7600959373956556062766) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1004413779926663224) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 909808493555843092) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605869319544422404) (lf 3342667) (lf 9002902918560800620594) (lf 79791760605869319544422404)) (node (lf 100617059360903) (lf 864776894657396764) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480645) (lf 9298086864632337252424) (lf 7315480645) (lf 7315480645)) (node (lf 16175194319) (lf 1062977062656868447) (lf 16175194319) (lf 16175194319))) (node (node (lf 9346855575561) (lf 3187075) (lf 9003056050843736145988) (lf 9346855575561)) (node (lf 837769598330101906) (lf 102258474057768) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134155184259220) (lf 105012756185100) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986913385) (lf 990866690986704904) (lf 7986913385) (lf 7986913385))) (node (node (lf 14429642899) (lf 900799095143497744) (lf 14429642899) (lf 14429642899)) (node (lf 106115288703129) (lf 837768490630152236) (lf 106115288703129) (lf 106115288703129)) (node (lf 139103053766813) (lf 1004410480183771174) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 945832893065166860) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084564) (lf 963853888912719896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 7379562419573154644020) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 122609640030268) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 8707854076080038838292) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p35279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208290fc01b011d487602a82888bf717fc2fd878e85e70994179521b8496069a90cc723073d465e3d29196a42f1ea41f95215919e1f4e45787d2a42717dc142521187b209541f9516d81be0f5433a879f235e1a5c413d16d104d483e06f82c687430f6c1d0520d87b61c8c1d0520b83820802904c641016a0aaa903c7910dae1d1a902c5e1065209c2901c263013a0a7a7dcc459095210ba7cbc53319053e360ca81911e693e2e7c58f971f1a11fc7d24f979f163e5c23e8f909f37110c2e484069f2f120c7c5cf9b1f2e12247c54ec99d9206447dc5201a25a48041b3837517e548068968a1906c6286a8ffc03d02d547f60bd851aa1f7121424090faa3f7086c11281a8a3f3098c051829e90cf22bc43351f7843608940d751f58bc609be020826e8fdf178437346af915e1fba34fc6af0d3e1e3a8f9c03904d147c601c8270a3df21a43f8c8510fe147b6020826c920712242458ea68e5f16ec2de872e918716d42db872e903b1804481480f8f0a1e043bf828106b208b416947df87b21ebc12e83f28ddb1ea43ae4171848e1e7c2c6867507ae037c1c588b1116e244447087ff104e243c3ef88df23d60b1c08381090d2a1a5c14b85eb008e0274011862f0b8a0a7c40f881d115e23c43df88c3101e003c2d8827d02e21bb410c877303661c441d051eb8cea0f5c06f82c4a3d3241448388daa3cf19d432a8694a3cb1e5c1f351e38b1a1e7c2cf51e1866206c28efc8310fd147761ff859b0b3210ba8edc1910291206e35c81230db2206c17a483191fe20c28ecc6570ca62f4a8ebc32d036300f413741ad835a08740d851d58276139219ec3d50679474e3e68862a3470f448d151d187fe016c07c842ea39f01841688286a39b02ac23a51cb838606fc23a51c98b3219ac00f81bd0465471e42991c59222209a8e1c58d0b3e078c8e0c8b30fef241c3fb51bf84aa46f60bd81aea3431bac8d051bb8f3e163433984a10d2e46e68b6888481af1c7c38e85c081a7034c00980d6a36f174c31051b58422041a8d9c1b70a8146c633a8696a35f19d413a82c6a35b02ac23c51ab8ba218dc33251a98b1a09248d1859f10b622e645d88b8a34f175c8d2c03904d9468e12483eaa3430f5413a8675058e084c19f519f806e01ac00f519d82f209541be81aea3371c6c0dd838ea3330f6c39591978cf61e3a8cac5950b0616928c9c59707b61cb43c7403f807e10328c8c03d0a090816367813b0605080e101821b0409463e1898123029546362f7804f08351f3648087cca317044c22b8092a313046406851878e461e3a8c2c7a50ead460e4358860a3031cec36c517b805e45ea8bfc24b035545f6088809891a723c4469517b822203428bcc5b5055145ce39e86d8903345cc40c47bd8f7a23ac36c51778df606141aa5175823a024a43bc87722e723fc430516f833e06641195165824a052a8b1c6fb030a146a8adc3fb0d6e049426c47ed91ae1fb2400c219114e241c400514780761032895c7210aad3fae2eb826a813302a406640978132004404b412b880204aa40ac5f7101b0d1c096c05d051104ae32080b508ed01b6395839c80d704b40958232800703f4035806d000620348ad8021004e009440a806f1fdd205601080d703f2205240dc83111fe23a240ac02104da00842f085dd220243ec3af90c90e7e09a40ad89ee90174594405480da2b6009c01180211f2201be2ee826c8007037c037806d00d6038407e80d90006451a3b0c59b0d1612b23afc75f0eea1d82003c32b2255000e40a915b22c6009c012802101ae034400c81bf015202ac7de8fe900063ecc003826d0f7316cc1444007800e120c7f547b582f20dec0d340079a96351c0fb8fdb04660ac40bc89d8800717142f58007101620343da87b91196206c30c86570005458e01080d704d2056c4f1826902b6458a40ad15b22dd1f163e28814a2e3204c439c8af10e545be0108025004e45bc8a88feca2df009c01080d701a207e4055826d0bae450c24190f8a28f456c8a3516d922223628b5c8ff10ed451e0138023004a008479c916b228e454c3838f6aa2d7009c011802500423ce47c991698662459e2f0827090d71ed44354007800e00042f5827aa2cb23fc465516393ca276432b84b113d9458647f88188007001c001862f0539457e0bd8232a09318bc3169048912b1ef444a515d8bd210628adc02122b3178c13648cd8f7223328a5c5d5229520d63de8834a2af114c8aac4471f2921b63dc886ca2a70cb413451518bae09b28a3c023004e00848a3514f920220328a6c5d70bc6177487e514b87fa114c20651498d62188a8a3d14104d921f61fe844708191f063e0887ca28b23fc40551438bae178c8794833906623c440e51418bae178c7c7513f821644f645b913b91c21f7a335c17f0306007a333c66b0b6a199a89cc18102fa007a89bc17702ea007a89ac7210386155a481c06105111f26423891112050fa61e883e88f8f19d43cf858f01be091c2cf88b1116e1f243e388a50fbe237c2a08107090e1a52899c323226304bc181512f86d60d741b68b2ca25b0dac1b7835d145544ae09786c5060544a610e8225040142d60df81c308f1429e89490b5091a429a894c487090242b2893c48d218144968928f8509164372892c48d09123e02891c77d0eea07041cf51218efa1dec02c805d0465) (ReplayFast.packedGroup 6 0x19d414c88d9238a211c95182c48d33073439685588d271a643b28692a5a308f42cf52cf84764b22966c8b3116e232446b92c6a597097447b52c98f420fa2963c7490ed61a52962c7e110b54b0e2cc84db226916162c292a4a5831e8c1f452bf806609c28e0d2772382079a95ec7b325771fa40a452798f4649e295cc0e1093d4ade46b8696a56b06d40f352b381560352958c1e7255f47042cf52ad8e421562955c85d11c94aa63d98860a54f096c2d252a584a21692951c21107214a869108092a53f19cc34b529d8b3e4a6e45c88e2a53346cc0845297910a1f6294ac11d012d4a4e33c82c6a52317dc90e528f82124a368d98696a517042c944d13b0ff14a1e44a8864a50b1c4c29f5283806600f40d65281845a06ba93fc74924fb23244595279a4f20fa293dc3e724f3216c45c859ea49b2084403523d807a175c138513f848e030c89f859ea44301440298232a41f1efc40251e78ba218828dad1b503cd479689f9276a3b7086446251c3820e1a548d9c7e311c946a601780cd234300640475197849649aa8c7c41f0a39462e38988baa3030384084515d806609a287dc1850df6458c26e835902760c127cdc2970721245609d86cf060905c61ed8170922708e491e491184c648823e3c55f0f8d206e132881a921f08f48e1490786ca4682482c02523b524063c991e691ff172c8c043d187a246a247bc595249923c624390fa91d7009c7cd48e78e3e465a470c3d7241d237e1e891e49177163c8d948af87ee4572455c02d231d217e017918a87d70f441f542c587ae0b1214fc263053d0a8613182a0853b098c14e446987f211a22cfc58d0b3d10561fb841488370fdc20d433f87aa0cfa13ec26104f909ee130827a858f0f5c163433b87aa0cea19cc3d506710b0e1eb82c285eb099417a43e787a20f9a1f2c3d107c90f8e1e883e289af0fec26b441787ee105a20cc3f7083110761fb841c89a70fec26944d587f6135229ec58f0a7915062c78540893f164c24f453b8b1e14ea3ffc85f0ffd1f0e42f87c290bb217c42e47e390be1f8a10cc8bb04311fee45d87fa910722ec441488d91762232428c8bb11551f8645d87e0801f214400747d590a21f5241cc85110711efe45787be912f22bc44b48d791c2237a445c8e1111520b6470882c904b238441246bd91ee1af2094c8f7025120f647b883c913723dc44d48c9920e2412453c907114d220648388809093241c4244823920e208a460c91111811f9648887e4914b2444452488592222212423c911108d20fe488883e918f235c47548ad91ae22b2450c8d7114121e647888788faf23c43eb489f9202227a404c8ff10111ece47f87b2912323fc448477392261dca462c9150ee5230648787728d7b239c35e45b1918a16c245fc8c10b61202645f85b0900f23242d84805918e16c210cc8070431200e40282188fff202410c47e7900608623f2c7ff043104a63f281288f871f9c094400f8f86003a3dfc7bf001d1eee3dd800e8f6f1edc00747b38f66003a1c7c3d3071d0e461e983908a7f163c29f450d8b22143224ec593093912862c984a089b30fec26c52518b2e494291fc3db247d44ae2cb912aa42f0f6490b52238b2a488a8fec59923f948661ed9218a4230dfc9085277848e478a8d1c7a3234547e631891f8a39710048e551cd880247328eac6cf23a946b620091aca32b09448ca519b87a6466a8c6c3f7231900fe1fe803ea28f0ff48a3406d87b601b289ac57f2269454e01e915285a70f7c16944ad8b3612b2206c3fd0819154e2cb855288f7100423d4475880211d2239c40108e50d4e1ee835286af0f741ab435987ba0d621d1c3db07450e761ed839c87370f6c1cd44e588061392216c3ff0859147e2cc851e8a3b166428e451b8b32146a1a8c3dd06a10d561ee8354885f0ffc217442b87fe10aa213c3ff084d10a61ff842888ef100423b4479880211e228bc5990a2d14662cc851887e70f641f945a58b2a16922adc5970ab5155e2cb85568aab165c2aa45598b2e156285ac401216916e61ff85b8a4eb17748d251e18bc247828b1c59922c545de1ee9176a4e700ec8a552718ba61b9a937c12305e6477c0a547f391ee1fca936c81d051217dc22c526b82ba06a28e7c601239d49a60168406a4cf052c932d1ef080d498e092922ea4c3174c310925f8b7a1b9a40bc8f7102d48ae0bd922b0351210647b8840a4bb07040fd525b90ce23b292cc123245d495e16580ad0551495635788eca4a7197432f85c0a4a3072c895524f80aa018422c45b980c2180421740f581ea03c400f440787ea101a00bc0170b7209b2926c5810b49492e390857f0eb549260bd922ca48f00cc90e92458b6609b2921c011051149062e886248ffb217c3fe523f8e460e7291ec0bf236a078a91dc5f70c4919ee33e867b0b8148e645a88f591ee23d2515ca2b247227841b189dea4730dd41b38b2c94570ddc1b28373145548d67808ea503b23af275dd2351d7607740ef8e8e9d773aec0ec8ea2a46f17dc31052359d663a640ed8efe9f3b11fc2468f9ca3db178c8f6523390622182918c7770efe1d5a917c3f5005a05248f78406a45b166437b84210a3948ae2cc881d243a1bdc28e5229880219042e0439f87b60e7a913c21b044a069a912c03300aa023a911c2570b494886317809d0b620a74464882190a2)) (q (ReplayFast.packedGroup 6 0xfe2ea8453007d4fe604893f78032033a171c3df07b21aac08c82e2a7eb065403f53f3894604aa9f8c5e908294fbe2a191aca7db1a9433353df806a11542064d8f823a02426c5c3db07ba362609d86cf060d35ee31b86609aef00d42064d6f87be0f6435282de85ff0bfc8d382ff007235bc6b9c5e104d935be6c48d6f1ae61c1c6c74d6b82220b72697c3db07be4f7a678c2a7054a0d7e2da801304d90bfe6788d6f1ae60bfc110822907ba0f646bb8d6b1a5e0cc41af4d2f99e235dc6b58d6f1ae6088411483dd07b235ec1afcd2f03f607645498a9706be29d26bdcd8f1ade35cc01e91510e0e36226b5c2b5055e35aa6b7c2ff065e0c841968d771b1e35bc69793ed19e2362c8f68d7a9b17076435c812305fe0c2445587e910620bd4246838d1ad7362c98a8d6aa7db0f7c1ec811905b94c561ed83df26294fae2f191f0a7d31b1418053e78bba47c29f2c03d22cd4f8e1c6862f24054f862208406a7bf02a415253dd887a17a49edc04908350c3635d812709ad0c2e0c9814885ff4d949ea8d6f23ea35ec18583dd07b2363c1868d2f05fe00b49ed8bf30d720bcc41b86af029206241ba83811ae54f6e9ea83131add452e01a914aa7b3047416e42ff87b60f74090812305fe35ba185c30b07ba0f641c18d7306c60d9458f430d9b1e0f741ec803d04e2175c6c483830e0e35ca185c3dd07b24f546b7830b1b1e0c341c18d7286174f546b7822f04420f741ec91e10bc234bc138830b006635cc0d48380a7af00cc8b353d587b60f749e9c30105fe16dc979c01504e10f4e1e9871511812fe612292f28d9b2ac460a83b717f11b2636686c88e931c543a453d184ae05ec2d287770a394cc60739330a79f22542d853cd82f606a29bfd37f0e8503ae45c88510b3e081c2a040e9839a1cb42ab408981d203ac00f4085837e06f40448085003d4b1696283eaa7971be41ac53c9848e4d42378c6f102e60cfa9e3c57125dd21264248772a5df0edc97753c5a272007c17c8354a78719cc34a519f8152467a9e0c6eb06ce1c3a8eccef303223f62658ccb123b22f429dfc52d0a62148c28b8a4ca77b0d9c0b786eb067d32c68ec865919614eee9dd90b90e12447a9ddc7050e1a42f29dccf9714a2149c5314f978a563e5a9dbcbb70a66280a9d7c52d275d4ed69da8bcf0ac62a929dac5610ade2a7a94fc613253d4ece32a874a8a3f061428f53b18ac2275a9d7c5230a622932887c1bd03f543c67c588f121e212348874135827204d411944e389c616229d6c523139d4eae503865314094ea632b8a72a74f136c28b53a58ad615b44eb53a382ce07ea9d0c4570c4d0da612083bd0f2e0da41f3539f87b60704119539d83820e829cdc32703614b0612492c0a67f070490c462991824cfa313c6270b6618a28dac2390fc21fec8da539781824e5a9ccc0e1272f08e498ed31d272b44f4083534f8f3e091c9a7539382a6058400f40cd805e03329c8c4db0a354a2e94581e0a71f011c13e538d847a4c729c5c7130e914e2601880909117222c45b519b85d6466a9c3c8e30d294e1609782fea707061428e538182f6147293fc79524fd4dfe93e859ea6fb22c42cf47ff8ffe223a9bdc7fd03cd4bbe0da871525de079a966c65525994de602385eb241d212e0bd918e87230e442a088511095233646688bea6ef1abc40f537589b6458a9b9c1b9071d4dc6910808ea6df1334280536d8fee079a9b5c17903554da627c875ea6cf070c2bc8200a6cb1784135536384d209ac0099178a6c300cc2ee8270a6bf1c7c155535d91ae1a4a9adc8a711654cd61259334a6b34b148d1535786fa1f7a9aac3e903ce4d4e3fd885aa6a30384083534f8ce603848e1534d8ca64c8a9a5c5d70c49472606591c8a62f06d498b51af8cea46bc4138694a69306f40df801ea62f0edc98b5347838608029a2c61500ee1a4c8d9810aa68708cc1a682d2a683229c443533f91b21a5299ec15d03554cee125815d23f607ea996c1bd02aa07fa43bc877080d47ae33a80df116222dc8e2913b11ae47ac99681068f8f06ec38d87c6a6731ddc3bf875ca497492c27881fea61b1e5c1e0930ca66f1bcc3c7533582ba07ea999c45d266319e424f46c98d921e3a997c6790589482e127920aa65b0acc34a532ba16a12b2994c4db0aae1dfc28d53278e4215dc3ae52cb8f4e4b2a992c7a711ed4c8e06f867523854b8e1e192e2a52f4a5c08352f984724c741db92f8a643037c083531f8f0e0b4a98ec56f26371e542cf5319916e235c89d88b1238a037c33a91b111c20a3c08453178e2a0e4298ac639054d457e2cc915ea6271e5c988c3e90e924c3e4648854a61b091406192f2a61705640a7801ea6130a641c85279849249e2983d1c50fb14c1638d845d0a814c0e89c8356a603039c25052ff8ade470297ec72d0ab5470611e80bf24ee470497dc8b7042244ec08352f9836a15bc11e88b30fee03040f352f782f20d5295cc67325714bd601b80cea5e70fa49628106a5e34aac34a52ef8e921ff63fe890ca513079c9448106a5db1b6c3ab52eb843e08b40d452e982f20d5a973c055050d49fe93f859ea5cb4b141f452e38f2e0fa2970c5dd04d54b7e0e18558a5bb19cc24f52db8c0210b296cc1b70ad24b5e3898540a5ab214448551c1847a4702969c24b02ba07f2966c793259a49da951c7151202) (q (ReplayFast.packedGroup 6 0x1d725afc77b0b2a166411185971b52379c5af8a6114c64cf473a856114ce517c3728a2106d60fcc5205461844608ac8f881fca8bf1e0c3bd875aa8b710c4917533da67a389c2cd859916be295c2cb8a6108ba518c72b533d9b52379c27987091d0d2d7e6d4823104464cf46d48b5f28be389c2ca85970b1251843aa945b1d0d5186a318e5708fe3a02a2fc231044613d40d5545b8e12379a997c0e7265d51662cc85970b2a328c2cd9459192d2d7e11882231b522d7c0d54c1d806648125afce751bce16642cb815d02c6516c60e945f0ac60db45af545f86da2a1260ec5990b2e30742b18ab4a8b7058c6f385950b32307c2ca859906da2d8244fd1ef0289218e29a889f10c536a6a2f8da924d749ac72b86ab1d02121c08c8d20a4d7165c2cd847308ea518c2da80131c4e12fc2064da99b5208c42ca85990446165c2cd84c528b6518464b8ca308ba395c8e694631a42389c060845524d62bbaa30cda928be166c2ca84c528c2115471394631cae11fc3558e80a8c308c411181a928ce39d42af9460a8cf13d471394631cae1204690946583f2034aa31c5970b364734a218d21091a3a02a2dc59b0b2a131411885990446165c4dc89b3136e157c22e8e751cae4734a218d211d021234713845528b5517e2ca859b28be1322a30c5990b2e1654651856d02ba2bb2a2fcda904621654111859b09860234a2ed1530351516e27a81a8a56f1e84339824523374adc1f548498e3621248cd54578f420f926d4c59913fe166c2cc8a570b2e2984a2d945708ba34847408e57056604ac6d452b7a56e2162a2bc59b0b32295c2cb8a612886515aa2dc59b0b32295c2cb8a6128b34734a2bc45d1cad50fe293852d16c13e5e2ca85990a623e5a67bccf723c250faa2ac11d011d50fea1f8d20a8a704c42724cf79a4233dca1fc7051a5933de6908cef005a50fc2e4840710d21fc4202870d19fa0cbc677944f28a633dc68154538b2a16640a4853128a314ac60f4cf799de16642cb830f19ee1b143f7875509fa04ec272544f8b32165c09081250246345c67b86cf09c9513609791fe9a3b1ae4091840710c221a443288310fe23472a25c40323a9512619a82f2a88f00cc03754459a1a16e467a54438b2e166ca20c63708e550fe2cc859b0862110c21a8cb71a1a50f602b84288b0b1e9c2c2543b8e5a07341d054398b4e101a988c7970e264c4296dc06125b54ec64e893b113a5461e3d29186a86f048c35c83130292477e8ef82f4a86b013c13d540f8d56199a9eac5f508554f4e2df82aaa6ab22443f4514f912e20da744c00b08353a0ea0084d29cfb1c842a94e6f8c721992732c6ab0cc9380e31b84769bdb190423c4de98bd210f402484189bc30c6c14d81d911da1abc8b24ddd8c5e0acc9014dd986820a226e7c7230eb136962f5938e9b2b12dc2154d8ba29e1eda6b5c3410605359e44c87f1029135763bf87771aab1b8c3ac451f8df6147a69cc5b50b66128c2158d29803211da68ec8c71a270bd445583b70db133fe11d935499f304640694ceb824e1aec26c4ce5832201fa006c00d05e9316e1d58b8091fb217447e4bdd98b631742b18ace97b320c4426484f90e6213a5cbc79d07d51e1625180ab0a8611d23bec015003a4622185c1d101a90b8e3d987e884f30f6c1ee93d305c635bca1a8d8b05fe0984184832119ca09e46e98d391bc233e46e783f5005a1adc0928d2f0536365447488ed0c5e2244404886709ae17942f784070a0e376423f8431084e128c6ee427999ca0c241718d231ade50d46c582ff04c209e46828e191be634bc1fd86b70536366c474862f101217ac8d38e2284f30c2417f826107ea09e46aa8ceb1a821adc697873d1a661b6431788e91012469c2f58d5c84f30fd43be86450f0a1d6418483dd0e0e344c35b830b1a5e469c6d28e0305621cf414d8bd911d209e41b18b96861704940168cff053623b4357830a97b30f741ef83d917ba0d8c5ec4d139cca469c6894ce586420c246918d6f286a0f7c1ec940f1ace34a46f68e6f234e3a0c68e8d6b19c934760c7943885c7348c68e8d2905c63a22691c3db07ba50da68ecd1d1a464e146f491a70e0e39f268ec2e31a3a33e49c2c32127a935be1ed83dd064e4e1268ecd6f0e0e3472a1cc443245d50d6a1a85c70b9e388c8d38d04a86b0f6c1ee940f0b9250d4a1bc6c506520c02a1acd29234e3a0aa07c2e9281e0ca47175433802a00740685431803203429fcc02f27f145ce00a801d019d39be0908e6e85371adc8b9427985fe09841ed83dd07b22e3c5cc827905362022a17c6532385363e00a801b1b1d50b600a801d0232033a90ac07d242a1862a15c5e3234950a62f486189cdf04941ed83dd1b160c1c3628e6ea3a7474c20342ad813a027c6cd82ad1c255086013840723a601f217fd42105fd509e435942590c2101a926c631249a47e2a11c36706ea2e3aa10c3dd07be0a0c00883dd07be4914142541f8b7619a2a0ec01104d91f9e42087e6a83716ec33054198b6616ec3325417809201faa0ac5bf0dcd504e1ee83d907055046024818f00fd503e1ed83dd1c5e4fa46dc540d893222ba156c3db07be190405a82aca81718bc40454098b7611daa03d255120950162988ca2a807106c2d684d6a803225443853ff8f46157c1e853fd8a5614c44dc53fb90da1eda2eac6372359) (ReplayFast.packedGroup 6 0xcc60d8833124ea33ba198cd4f06624f9c67b84f91a11353e3bd87830eb6503a5eec16701a506c6740944303621d946a781b117ba367c279848d1a95367e5ee81b1091e356a0d8c76517ba1714740946b0b2e166c0d88dc909d65184a498d9f28ea387413182b30c5e0fec45f891110da0af423a8473003216ec8ee8e11087214248c682871afd524e2468bdca8c312342758e1d0d6e13dc7194dc98eca1c143b2870d091e39ec6f285e123ad06c627c87651b56178c0d84dab865a51f25eec7651aca2f742e485c7292e38b25eec7651d023594a4a8e6d28d636aca3094930172165c2cd84730c5616d45ee8e2d005650941fd826310121aec9cd8dc897bb51ac27a8e791b561e0c3bd8595044608ac2cb91e123ea3a343ab83270742382c1008dc9071a1cfc5ee549789f23a32a4ac4f12929524e2cc859b0bd617a4a4954618862518421c8e44a91f2f4c2b18bcea907049c17a46098c122022740ce812906523ca4b84f5091a1d948f08e3322a61c1c6eb54998bd6011c147827aa92f1d9427b94958e0a3a32a49ce450b723632a48ce0d0e0e3742a47d4892905523673887071bc5522e31c82aaa91300f40375487823a1312a41ce811aa6520c2408d4aa9071d942798d4ea9031ecc26888089a9f1c146b44d318b32166c2f585e91a6216e46a7547f9ad249ae38287649d0349ac740848528f551f6382870d1be151ee3b287051cbd1ffe3ff849ea8f317748eb54758b32166c2f585e928c735fc2dc8e10a8b3015404a54538b32166c6c985b91c91507e2cc859728a549ae740926aa80b00f4134526b8eca1c1473d521f9b0e16e471e5165808616642cd85b90852361c227804719b93a1e31c86629d0347846ad84851aa50cae362812f06560c1273ac015243d39a62cb859b2399395e435889109ae13542d6845d082939062ca85970eaa1622713c3f306aa28aa6b0c113011d348602785ef0831338635b8de722c91d966708e2728c6395c2408d210eca14ac298945899c316542cb859b1c8234848e68e571ac23a042418e751d0e33840898455098935862cd85971c8234848e68e570bb64f7c6708d611d0e39d2720ce691cae121c2428e811cea176c9ef8e409cd3165c2cd944308e63a042da848f27be39d4720ce8719c135863b28e41032214e46b084ef1cd13a1e3b284f503223582720c7651aef16542cc85970a5650123b2d26b1cae35dc3b2847f1c4d371e2da82aa96bf015c8ee4765a83e39a4a3e8e871aee19149358e5716be1e0c3bd85950b2e1d9427a8e750eae14e439d852319591d96a0f8e690eca2d7c1188223035214246e38e40a83f35dc9358e5709ce120c73a4dc78b32166ca3c4d778eca2d7c11882231d0251d46908d770bb2371c713914709da13e473481a90a1251ea6e3c4051aee3a049358e570eca2d7c11882231b8e06a4a0f84e908fa39d2a0fc5d91cd213f428487551c82015ca0f91dc9b8f51d46908e8128fe1d926bbd4751a423a043b2947f1aed36a63de88649aef3a1ca408e751aee389c2e794751a423a042cc85971ac2520ca43840323aa371c091922f1b5210cc7205487a90239d46bb8500a90b16cca0f548386124f9a6bbce8109ea139c6bb8e68a90351d46908e810eca08c411194811c4e176c8a3948308aa06a2a41ce812902389c2ed94751a42451c5af84ef1cd214242238e40a90349ac23e8e56a8ff058c9f3547d8eca2d7c11885990446166c27684f91cd206a42848e4128f3015c2258428a8eb3a04a3a8e7528f249ac72b84f50902389a6bbc76516be08c411185db035214246bb947b88963902a3cd26b1cae1d9411882230902389c2ed93df035151de2db81b0a8eb49ac2428e56a8e70c248fa526ba4d639a4a38c5990b2e166c23a8473003a51b62df84e4a4d7165c2cd926b239a3482935d26b1ac2510ca368e80a8df13dc3ac546d891e123473a84f51c4d51ae2cb859b016a190423d54698d8a0c12935c13d0eca2d7c118822303521424720844f28c136a62cc859b08621104214805719c121f602085e310f91d966d48b5f0b2a166ca348e810eca389c2738e690a12390422384c324d613123b2d46308fe395a072c4a10eca167a071c0e301ca1ecaa34d4431cae2d7c2ca859b28d211742918a5aa8d316542cb8a690a462d7a8f8c5970b36274422e89cc9c0b17848f84da99c0a35848a98da89c0b39d42ca85971c0a4ec4111822b027a07faa33c5990b2e512aa30c5990b2e166c21384290b76006423d53e5a3c21d5a702ce7516be1e0c3bd8595044608ac2cb875b0eba38149f282010baa395c2788e690a72148c53453e59c0a4f943c1877b0eb636a45af82310b321e242cd84f11cd2142472085b923fe04bc1ac83849c0b381473a8595044608ac2cb8d6103fe0774a2fc9d30abe27429f2c7830ef64cf6372875aa4ab05246f3d2550db136a63c1877b1b521d6c73a85951bce157c2b28a709bcf39d42ca859714d215ac5364da99cea16542cb8da91bce4cf437293b1a7624f94534856f14d94f962b1856914e14cf66d48de7044608ac0b381fe9bcf39d42ca8597144a288e2af8a229b5339d46d48de706121784a30830927c9379e18485950b2e4ec42f091f11a42076c0d88d609b5339d46d48de7061217848f88d2127ca35840ed836d137d36a618487830ef6088c115820127ce)))) (q (q (ReplayFast.packedGroup 6 0x14c46418cbf194e12fc9124cbf8b2a16643098b60996704f46598cbf0aba13f42cb86c30b32139400a81930322162c6614cbf996632fc274819119b932fe659813d044608c40d48b5f081e181422c84390b2a16640c88cd90a12320c2078789277d32ce09e8223046206a45af840f0c0a116421c859514a216642918a4c92532d7c21c840f046216542cc82230c0a45a409e8dbf1d0233323f2c5e1065e09aa292c02f0a49162e2f0832f04e1149602a8d6081c72d7c11885950b32088c30284391ada038c6bf8331027a387465f81a91c71038e30283310c0a3a242e48d6d16be10e465983f704de16542cc858b0b36101c430886910d622443f885251b0e35c46c18d850a1213544948c771906106c071804d19ea051438581b7047a1f949be4d8389d237e26b8c5990b2e04940918d85289635c267acd6d1f2d14965af84391ada16542cc85970a4a32042af8c828a4b15743028e8916be10e42e4840710d21fc409e84051ada16642cb85091b0a100c8ea8d710a0a048c292852b245e0c2470245258aba04f42ca8223045633d40fe81db15c614940a24d6d9ada360c6c68d7f1b2e1c146c984e908fa361a6cbcd8516be14246c68d7f0b9218146b68d83087209bc6cb8861080e3a2601683309b1b36347448d869b1b35b46c184551b1a13e46fc4d8d997e2d7c11885990446165c3028331035206446fc84ed1b0a142429c8a609adb2d7c1fb826f0c0a51ac6b682631cd233d40d8917d288636342e2862f243a13cc2738d931b0a049428486b7279e135a90ed4431b1a39a467a848d1afd45f63028e6919ea06c46c3917d1afe39a42458cf4a2fb04f46c382310b2a088c11585971cd233d40fe81db08aa32fc0d491678322517a70ece1d1d1313cc6fc4e1d96be10e409e8599044608ac6c387051b2638742768cf503fa36140ed850915bd38767348d830b32165c2798d8708aa13b46c285090a7232026fcc7051b2536fe2f08c1c9a630094a084b5f9a62171ca2985c91bf2170c3028331027a2d7c70e82310b32088c2cd84f30352487c0c884f3008204f474482709a6334c46df8b5f1c3a1814198813d04621664111859b09e606a40c891670b7238f48fa8e898b2a088c11585971d11459e5af8e1d0c0a0cc46df8191027a088c11881a909e6165411585971b0e47d4744c6e503fe4ec26dfcd311bf22d7c70e84430c0a0cc46df8191245e0c249b24e818352116471cc191149a148c5284df98b32166ca314dbf824a048c6df8e390d9e3a026dfc5990b2e048409284e51c71354e2278d5296bf2d7c2d98c1d806609b25afcb5f1d0236fc6ba8c1d0e0e514a6c0c02f22f92d7e5af8d8100aa08c43c482e91bf20d541444df99a62379619793d69af300bc088809284df18142f285eb0bd235e470e8b5f04de0cc26dfcb5f243909be2f585e91af2387413783090bca4afc9eb85b728a60c641898d75288a3a026bcc26f061217a42f585e50c0a35e41488d75066237948ee93e51b7e0c3c6fc4de5866204f48fa85990b2e004400d82710b6e178427285009af309bc18485e90bd617946bc8e811bca36048ee801122d20c4c8b394529bcb111413783090c0a166c2cc85b900ca08c41118331027a06448fa81a908b2278a6bcc5e90bd63a242f485eb1a620194111823122d204f40d485eb0bd2064413783090d8a35e4702813d044608ac6f281fb03b226fa6bcc5eb0bd209bc18485e50b32166c6bc94459b02507e1a08303003637629f2d1dd1bb23602740c5990b363a0290ecd8100aa37628b4c605066109be2f485eb04de34c6382945284df17a42f585a70b5a17942cc859704de38e420191d509e213b43618d3128ea1394016843f0242006c203922f23ba21840c88d8119a236fc418921c84df45a49f285df04dd502e3e687eaa2d30cbc8b4521da89248729f2c5a70b5a51d421f93e509ee34c4092802d245e101c43088910a56135a9f2c4cd0c0a13f48f2c13d066145a62f585e91d131c346ba4e819b7e16e46b84e398b32166c6c285b91c7139062f2921c9c3b16642cd8cd10b7232fa6bcc5b91af135d62cc859b1bb616e46ba4e01873e0aaa6f2c5990b3651126d5c0a90551367e5e78cf69b2f395c6adc86b1d11354e2cc859b287933f63ea887494432884a288a249443148c2988a2099ef33dc6844bcf8b2a166c3558c7086632f3c6a7833128fd31c608c84c886632f3c198876503f231c49f38e411b5531c61988bcf03f21e0c3bd85950b2e51bc2c44bcf866206c467791530eca33f427b87071a592bce12391e48e83098c2e2940a86631e0c3bd83311aa64f946a9833115e600f48b48bcf1d1a39ec3a08e0c979f2f3c39d873f1c152f3e73c873d1c012bce6a9803d066206c43b2916922a62bcc73d87071bc92bce01e916922a61d946ad8af3179e31c46cb948d0a721d943838e691cbd365e6f18e690a72377a638d41f02ce51da5e7c22322a61dec1f98597179e31c46cb8dd10772059c6134d978b2e0dcc5b54af38446454c3bd83f3007a45a42cb8d9f1b2e2bcc63883bf2921365e6cf822322a61dec1f9803d22d238746f58dd1056237246cb4e1d8b2a38742b18c73077e1c1c7064e1d95b60dcc5464d5b9a5a1c1c67e4d53866206c42cb859b19de35946ad91cd0906354a6e4c1190131367e2ca8597291e2a926a7c0391ae5) (ReplayFast.packedGroup 6 0xf9e11d83bb07ce4d4c0f055298c7611daa93c0a7014a08ca07dc011002603eaa92c0b1046553d63bc8787270216942fc94f4aa4714b42918c84aa4308941aa46cf8d9e1402a8fc01305511f263e4874883cb1c4c2b481b703c9026601c8098aa3b15b448755038afa540aa8dc257097619f433f87790f0e4e04a7a85a487cf08ec1dd83e6aa33037c5bb47fd8b7a16fc34641e583ca1ff49034bd997b20f32a8bd51715220ea45bf551787760e9454a551586aa0d4c0c08286a7070e749c1839ea8eb1e6436b865328ea1c3aa89c2252255544620f851682d700dc0b5550f8c66198aa86c1c105ee0e7aa85c7810ef21a1c3ac55098be21882343c6330cc91a0e3438682aa0f2a8c1e18bd4a8c74354a3190c8aa0b0f2454b550389c2397a9e0c8f32781100e20183ff0a2d1b3e20186cf0b8154060f880d4a9ff1c6c0dd853e978b14b42938bc4a9fb184430b8b0ca9f719ac28e44dd89ba47f2a7cc4dd0a2d53de26e9162a9eb1e1ca24842723fa13ac9e654f381f608ca93dc249077649eaa78c17b272153be98293412665533606294cca9db0f0c55052df8afe4b7aa75c0c5028253a2424c6eb0b1e2122a74c6590ae207a43fe874aa9cf030454c54e5803a006c07d54e3a6662ed2a70c18506b121261ea8848a9bf090c11f897099fb01249ee8cfd00f950d64099434a9bb086c2ab54db8a6214cc64754d985ee486295ac0c50ada4ad2a6bc16f111553563e687b6a56b08f41d992b4a4f715b493d54d38f4649ea479c8c911e553462bb8558a99f14c44fc54cd828207a2a65c4431d953dbe8538f751ed611fc7b754c99e523c6c2438ea4883b17bc20e54c7824a135aa62c18506ad441679490fd086e4412081d13d020550d62f79434a98744447d3848121f9237e11d83c311bd53064538854a97f06dc9bd938aa97b4abc78b84331e214abe220843b21d907ae11e8563255e26820f4c1e9040e07aa6aac7810ef23552a5dc4db01d14df62b7938d24fa4df2a5cc377148d52de48a8358874707341d154b580c20a1a405c5eb2932202c30c4f199e323cac21a8f12a96714c45e854b18026006404a51db8dd605bc8ed54af80aa014c1ac53f780224fdaa56ca032957148c4ff54a986de2beaa53c5310a562f12409c81310e64632a52c487093d1bc642b88410de1528e1b189f4a9430d9c1bb8afca93f0d741b58b8ea93b14b44fd549b8ca62e32a4bcfa91e7a0c4c7b1549595fa0d9c4ec5475a8ea23e2a49c58701a5524621e844321d9523e2c184c8a91b04d4272547f8a622a829eac45100ae4f52a3bc457012d51d646b8690974751d41de83a5174551d65cc83b1175d3df67be847f1ef1518e2408f84a8c302a406842e385c6052a88ad101222a12047d55453849a07eaa28cb0d0cb22dc2a24c0570855511641882f4a8272dc41e08b46a8231ae409182f4a7cb2d241e58a7ea7c7048c17953cf961e29d41e18b00a77f0a1c9d9c01905514e0e05882a89bb316dc2d983411bb2006c183524d87f24932488c2b312210a6e18d829a9bc3172c6f0537d8f264eca951c3b52545206e189881a9bf304dc6fc4d83848e360a4d0c563134114e62e48538a30f0f6c8c3536785624f8a999c0e726654c160dd9304a5ff0f2c97f5169856645a2971c32d282536961478da4a43f08ec971521d84a24d9a908c257237923ae1fa88eaa3ab00cc8a8517d8f52484289ac597226945a604e862f0539459e2e793e0a1a3150c23c4f978df64e0a744c5f10be61e3a740c57d1d01222e375833c8943167c44584a09d03136c72fc1c30aad393602f84289c73089410e81fc9c3b17e4215405b80b608ca702c0e1093937e611582291b2f1b241824d8d87fe180406b4d878476091412089309b0b3614244847f21a13616862848321811a0e34185c09b07037c9ca927687a31e8c1e84d7781c219cc2504d7184ba1ebc2d24d618166152c23c4cdd81520aaa66cc7790f021d5a65fc55f24ed32ce12783f2934306dc4cdc23d03cd1c0672f946b1b590bce35c82f28a7310d4934404b809613b4380853909e6398a29ccb5f0a1218141378b5f009614e421c87010bbe08c42cc8223045613cc27c833103fa266c9ef81a919ba06444e7499b9a3600a4060899b27be33724cdc0490322106c67e807a92530644531470196be14e402585950b32088c11585970aba1c0428484f903fa1c2c2b6856719451c2e2ca85990b2e2bb42af8aee8e03157429c804b09da177c111822b0c0a345c0d8813d03fa04f40ed82310b2a088c2cb93df0352459c66c45398c0a012c5af84ed09e613e429c85df0e0239a47268483179e39b229cc5df09da13cc27c8701066239a428493df09f208c42ca85990446165c0d4853919aa0644530855f14c514e62cc85970a7235dc5304701866239a411885990446165c2cd8e631ca214249ef81a919ba0644530845d14ad012e302804b0661038e44884d6809b1424186404b997e038c659805500ca24a45af84390b9200b42038865114221a43f8886110d604f408e804b0a121c346f28231044606ac6f1808f002a3582025c13d16be09bc20d853500160134025870b0e021c340a2823d0ada08c42cc822307a2167c45a88b7108244ec19f8109128a266c4d08d6d86fa06aa6b0c5990b2e33d636184e4997f14ac0c480e319662d7c21c85950b32)) (q (ReplayFast.packedGroup 6 0x163c051863108d1586e2c9858f0b221634651841f19315866055917aac2f39ac2758d62ac2b02ac01b80d0ac2702ac0685611a2d20af41705287a50e101ab07c407250e582ab06c6b709a502560198094ac171adc2c7859109a55826055801eac0f16442c681910a6a57fc448889cac0b5004aff5603832214d29f8c5930b224fc2b00c8a10a6957fe2c78591024a1352afec131003d57ee10e8518abf3012420b55f7a34e34aa050d16101420a7c0dc87b2abeb008c03e55f38e7a172c32d414d81ce0532a69c24929a557c60198055012537b605a8decabdf0184af75047a08e412c21e8ecca9cf030ca7355ef8c0210aaaf6c6f70a3957ae2dd85b50c4950d62849434abd32a0403989caabcf2cd451cc07314711b1e36586c70f1d57962fb828891e723cc90355e38d821afc3c755e184720f2c05f81e685e71ae409382f3229e135a395d1ad0e5619041d0529381ce4a4a470c67904ea2382aefc76b0e89577631c8cdca58b091496255db848a01cc962d2c50211020e3b786968103020c0008080abb3173c45586b91bcd575e1b98ba4ab9f17f43c7530b81ce573a0acce890c3d053e0ac814f07be03d411981bf261557563088b26aba74824169531fa63e0d6267ac50519ea13f2ae8c24507d1209e33a82c7104e5592ae7c6750d2a209c16355658f3255920a6c6792662053416355cda58a041aae5c8f30e89069e0bc81a6ab930ee41e38c6aab8f19cc96452e5a5ca042aae2c15d03fd506e2d9941aab871f7c1734c5b96fe316c5c655c180ae024aa5fc239079602fca5f55bf8c7a11ca30ec5870ebd186e30d861d01ad52de0c28f9722c652d4a5b55bd8b0e56ee372875ea5e34cbc998814d911a20ba025c04b0ec9051e3d092f107c900160a68005028d56e62e885bb0c4156de22e86730f26194c2b287130d22238c428888d0a8256d6108849eab670494091906eaa7b0eac53e4b3394fe2d241db8b3295ef0eac57b4af595ea54f2aacc6150d254f8601293e08537172c14d4de180523782639c79b18e5553611f954ca89b0c9ca2654d18e425342a6bc36729ad53e637994f891ef095c47b53018cf24c028b3c02722cd540e3929502a5bf1c8496f44dd8de61372a62c6fb298952d630094b4a9030feca4047ff8b261ffa8d7c3d7235d4d0e1ef93429f7355647dc4c319ee63db421a8f6a965f2cbc1b28373186155be0b18504a95b50fcab74e1d89523872a53d4a7295956c628884e4ab5f0e34a1b55ad833a08ca346cb610a5627aa2f8c5f10d1956ae20f8f96ab5308942ab55a78166153c0e7550b8d42542aab6d56b2ad95696585853113b1568e0db81b5167130ce1b98c32ab43056c8fd9452ab3f1bac387529d8f3e4a7434a4b2f96820d8c597559d96820dd44f1559b8a62148c4f3549da93a558aaccc2f7247d565e5d283d1176d56565a083d116a13a46752828d1d21564e0b181acab232c041b18afcab1f2c041ba89d89d8f5634794828d1d8d5636148828b205155fe2eb9508aa1755fc6aa950aab172c041e88b0aab133bb4808828f213d2b5e2ee866495972b2c56b5587968a2a241df8b0aa59352749644c3386ca30caac2cb4506c62cc2ac1c23d048626faa85c6e52a15560674e84351d49441e2218437220d55fe2ee8686a93b4aaca4e557daab62eb2abdd2511c0555e612c9216aaef013c9074b8f86e60d945c755758d6e1ae47715573801648baab8c6b70db11b763c087790eb2355436e867aaadf2d442918b4caadb2d4429889e2aad714b4627c53313d52b5e6278ad6aa63559c5688ba50766312262ecc5d2a61508ea1189f8aad31e043bc875c989f313c1d98baaaacf559c1df83a91735559e54c83a7158d528ea1194a2aa6b09041ba9562aa6354d4a98555baab62a8c1d38accaacb184434b55638f420faa637cc6f0a562912ab0c51d275d0cee375833aa5374a6c349555f886e3e52161c33f10860b0a5cfc5310a66319a565cb9f15960e9c550555d83223f4aaadc3bf07522e825cfc3bf07522e7aa4ec7a10d294ede9db8531293955661ff83fd08b13176a9a82410476274a57acaf507560f0c5654af598ba0ea457a413b82761402aabc713036e15a429f5555a7221622aa4c7872a91554e2b5859ea56318ec2528472a1e3222c107838e8eaf15ec3ab4f8b848e4ac2478cf8b21e223c4247848b21e949f693e9206a56303042b692b084fb013c13e555182ce080a98bc5751ae11f263e49316aa9f16043ad4c738f3a31ca421c82d108507961e481e4aa9b090411b8954a4f71e8c93d41038206167aaa5d54b06d60dbc49f554b93120dd449c552185ee54841cf441d809e1072048c02f012155262549380aa8f1404aa2c50509b616225f5c5310a562faaaa1c3b1158d520e35c9482a5db1e043bc92ec98e71e44639554188fa122c7cc553fa1723dcc24690aaaa7b2b5c62783b718e50ce60b7833894cb54f45328a6eaa7b14c42958ca694cb148c532553b8bf210baa9cc4811fdd54de00d842e988331a41ba8a528dd31ba43758c40aa6b092411e8243139154cea99843f088a3bdaa99d0c708823c02a95cf97275d53ee2d9952aa77331d456c83b718a14ebe9d793b88807100ca7d5531948a08dc56b46cf8d8a1b3a7dccfb90bf211625f0c52d0a462f82a97c52d2a5b148c631552b8b6a1a329a9c6e119b1) (q (ReplayFast.packedGroup 6 0x121c836909120d609cc24790712292420c13c8dbd284616ec2fd8d6108ee16843598499094e132c07e811f023a08cc8908edd087a01246f484cf10ea207c3ea94092bea0a0c148834720b9508e84183fd091a121c836909120d609cca11881f099e3b74488c11d2be1133e43985e907ee1714247848d07fa41c4243906d004601246f493dd093205340958475205a150c131809d122241bc26787bea84709cc243848d07fa41b4a048287050a4b9c021801b1dba4f64a11908b2059508e1fe848d090e41b4848906b210637a44368023087a17a41fb85c5091e41c4131809d0c5e1edc45f86b5284650bca518f9709c9528e837851f099e1344640542f8d6a10042a1846b20de170435b85e120ed508e23a854320de147c2678c76a7b3121c24683fd20da12640a6812b27b150261fe848d057a0b249ecd16920594566243848d07fa41b400c80b5050e40b415e9168a29318f42a48478a123128caf7508b816a19041545083891a0ff483986b1091a0ff43139072a1035804438507f815e129c23a507b8a9256fa83cc6b10c4d3f2e83585f522910ff619b845307fa123c83c8fcd1f961c142798fd0a0f3114c24784f909ea4244382908e9dcb34e4251840d1dc30044009940908550ff61fe801322b10ff619b83fd0b6a102c13645af832204941fd8029009210ec2848ee10b5e16b420d88750fe21f540078145017601ea770c191024a00a4024850909ae50bc44c44e1894610aa1fec48f0bc63b849ef83fd1dca139c77143fd890e3b842f1802907fa139c840819108ee12642519079009210ec19b804108a6423483f8de887fb123c2438ee10bc6420c845847908ee138424c84a320f6012421d819100520ff402085c10bca106483fc8750fe21f54138807b061203040024ee18bc6121c24781251dc2420c23c847727be14dc24c84a31dca41ec83ec04908761424a514ee1824a178c24384f3066e10c483e93df08a6111c7758ee11dce3b7c35b84770bd2142424c93d909ad41f619b84f3024a121c247907d29721adc09285092846135ca0093dca0fb0cdc223845309e641f4382907ea9730124844847908ee142421d85370932528eb1484d4a7b34f64449542f8fe21f540a280c100f5508e2188453088e423c842907d21a211dc23c8049211a126429b81250a1258a426c53d990da1052972c245077e02fc97247e782de1f9ca6b474b87921b5c3a541e7836a0edc0f3535b847a158c8f1935b0a7d4f5627981fe86170c2c45553b38b7a16dc31253378b324cda9c2c56b24fd4c563648306a5c71e4ca1752bd8b6e19828b2c0c519fd411628290d10a0140e616782869cf71454217410b806257f2082c1050416042a36ac221045e06a2327c6d50c9e1d0a73cc225073d39463cb81b70ad233fa717c6f506ae0d6417d83888a83167c9ad85409c5303848dd4e238e461bb2710c0c50cb20aea70cc285050616ec9d94e13a53649da6f9c2b32071374e87282b320890c761d8831c9b730a9405695249b370dcc8d14d8b9c42508a6b7c5cd0b92173c88f4d478ba233243304d2386e652e2682c5b523ad33262dd85b50c41187e2dd85b50c3d2cb68b1881c9657184cadb4b139f2e52d4a624abfa69207ea19bc0410bc61032156cd8b04f509e61ec82791b720bfc55f8dd3066e0f6c1ee82ad16562cb46b78afc957f0f7c1ec82dd023209e46dc92e31a8e37cc5898221045234140fd81d9157e0e346cd93151c2638a255fc2ff07b60f7453e8275157d09e613c93851ba52c4e1ef83d916264f646644b1385fe0f6c1ef83d91626348c5884b1385fe0f7c1ec82df0d62388c1478b1315f235be1d38df29a470a3c16f86b11c450ab617f828b051a33248ea8e2284f30bfc1ed83dd1b1209e46918d6f1c320ab47178d4707f6049401483191cf23324a238e291ca237ca73cc261008e063c95e4e6389464f52728c3db07ba36246918d6f1c3238bc6f08d469c270f6c9048d2f1c26121c6824e3d8bd61862710c3e1294537e612082451291370e0bc83dd0f1e4ba41ac837b072e37e26d1c03d22a1346e8f68e211a361d9421f91ed1c42346c198802d0eca09bc2e483f5080e21846e1804b1cf6398c71e8e5128d6510c6d187411cf1370e8f68e210b2e166c6e1809b08ea394471ec48108fe577a6e1d1ed1c42346c198802d1b860fd413087b322ca013c71e563b84c602743d94d1ba3da3884b1d8e511cd2346ca21848d1cf158ee8f68e21234e120468d557784c255daaefcd1b179e39e2a1ac5d10d4a198a6e1c1250246370a731c6b90d6e370e6e194671cc543c63cb86552bbe051a41dd06b20de10eca1a431d86ba0bac38a86d721e220ec18e563984ae06aa878c83f108e43c2b1bc1c304a215e40ff468987be1a243c741cb8bea109a0e3c1cb038d58260179608ac6b02bc23b563382f658c612581a8ac5f0ca41cf537ba6f61d1ab16cae314a2050460856218bb219822acc7250b8211ac2ac4e5f86f21f7a361c6c10d86397a486c1cd0e5a0e7a1f4c90d10ba0fa247ec8fd0e1d53e620085d92c41071e0e3801e8ab7136ca7c93a70a321dfc37b82250cd61704238855aa5fb073497e562b89d6392a392c7250e521702b14d401082d583e2e7960eac4f194c71556258be61bcc2e05623859252d2b10c6370b814e6e9cd8d50ac3f1a743c7561d8b26) (ReplayFast.packedGroup 6 0x2cb42dc41299d064f72050c0bd086212341fe848f20e2121c8368457089a3b7483580490142190405a812b1bda434424c853720de142420b8871112a58341fe848d017a115c76e844d20d6121c836848f20e2028432080b521a241bc2d78fc723c241da050c3fd091a02f4226906b07ee115c76e80490046018c21882791b7a123c838848720da40b413182b30c5e1ac405080fd0182031c80685ef0252150c958907f05a604d417284e920ee172c0ea905d0a921f2c4358809231a1ad4a1741d587c209e46de83ef0d8e418427584e50e7a3f1c283831b0836213c1e7412987fa123405e844d20d640b4063900d0bde028407e86b108ae3b74024843120de142420d810190ea2084b0840c78d6206e2050c62f013a0acc13183fd091a02f4226906b07ee115c76e8049004610c46db848f20e2121c83684d10f961f3c8b0886b01421ecc3eb91691bba048406382bd07160744094900d27b217dc9098101082e3e5ca8a85090dea133c83741299a42463415f82c12662142c28487ff11120754094410180c612341fe82791b7a123c838848720da17dc40a915902020a1a268c48d07fa02f4226906b08ae3b740248023086201ec0ca819120ba3f1c1c0c5d723ad040602c82330a96073a031c48d07fa0e04031900d00c2015405e810108b1133e2a184e4820312341fe838100c64034030906b00aa3b7408081b98bae48da031c48d07fa047c24790710b4602f4218848720da018c835844f089a128c76e90730992008c2e2868f0371018e1398381003212341fe811f091e41c42d1821f043a02f4218848720da103c031845720e61c3482e83ed20c20ad420084b105cd1006264847508ee54a434786b30a8618ac200906e87030ff424680bd07023b7422b9073023e1c3482e81a50066023a200c5c504f236f4382850920ee4634af1886f10d6234c465865b28521cc4146905d065e1fba1c0c48d07fa047c24790710b4602f4218848720da0e042648499094641ac024840100260054267900d09a2502440f8873082e141c284906f0a8651b486844d189a20a0a267c3fd091a121c836811f091e41c42d184c9094641ac0248499004602f42188d2110ea1f542a4905d07da0b9a200c3fd091a121c836811f091e41c42d183810992128c83580490932008c05e84310802348443a87d5099e047c218854920ba0fb4172454985164fd2267c2bd22424544839440187fa1234243906d023e123c83885a307021324251906b0092126405e8431201a100414182892812179440f8873083110061fe848d090e41b408f848f20e2168c1c084c9094641ac8068049099e1004268c21d050e0b942ff83ed06a910061fe848d090e41b4251906b00920fdc24c8023017a10c420082c9281240b440f8263013a21cc3df8de9082e0484839801f08da142483784e50b6e48da267c3fd091a121c836811f091e41c42d184c9094641ac24c80bd0862141c8bb841707da21d4172882128110e060118065017a10c424683fd04f236f42479071090e41b434786b10d4212c435990730b8a040483581b9201a16e493686fb22c61e3c2a195be837317ac023828f0c32232c46791450fa6369403f8335031206540c8905d1f8e0fb4196838082030ff435880bd00ca103c22c40bd891a0ff42479071090e41b484185c5017a004c05a902d04c60acc31781b90202168c268906b07ee10e408f84c50996126434784cf1dba37a4437886b10da234c46588bf0cb61864369829120ee162c82e44cf891a0ff424790710202047c841848720da02f4268906b087202d481682b3099e092c28ad4e712fd13462d184a3023e1312080c3fd091a121c83680bd015e02cc00c82791b7a123c8388233020241ac2518e1d09a210ac28a85bb08e615243c785a10d66130a080c3fd091a1f9c80687b71dba121c83680bd016a40b4841848f20e2103c382907709d241bc28481008fcf0ff424690830f6e3b74243906d017a02cc05782791b7a08cc00987e705224174922880c8fcf0ff424687b71dba121c836909120d60124841844500461f9c40f88730fa64f74295807e8fcf12341fe9083090e41b405e80b5205a1edc76e909120d601241fb8273088a008c05980af04f236f411981b90c5e098c00e8019013617149ec940922b237a45a582830b7a21d4436846d030a139400794a3117d1ede1fe848d090e41b405e80b304f236f4009811d254113462518e4c899f52c405e41b98bd617a4806909120d502f61fe848d017a3b748418445099e4034147848720da45c481682b31605040624683fd20de0fec222828f008e008c04e82611b6e36ec835883b27ba33f415f8875020220843e287d5001e37746d2941703721f9a05ec3fd091a123c838848720da047405e84750aea131205ec48d07fa0474243906d091e41c484184cf201a1264251906b009e52e4a1188af090e12341fe906d091e41c42a5822520de133c806906b009e0fdc8419171205a18bc04e85eb04c2171443688bf0a3210e42848c811352134405e87b6a97313a43829076a85f141c272542387fa1234267900d090e41b4251906b009e129c24c811d210645c4816809d04c2025c1fb82791b7a45bc7e380292b661edc43688af887222ba8b8c12b27e61264835908b057a448476e87051b7e41da890cde922e25262267c3fd091a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c2ac4725802e1c922adc0170ab5589600b9624838f005c0e34abf802e2afa8e4c01723914d2600b9348a607005c981461b802e186a36ec0170db91a0e00b8682810b005c0424089802e02229e2c01727894e4e00b9392a33f005c8cf5253802e494a33dc0170cf5035e00b80d6a273005c89c5137802e44da335c0170cd5007e00b801e8b83005c2e056538aca19cc32987930e264b5c4858742aca315e46b846cb8d961514272469d8d3a1aa49dcc22927711b3e2db86cea9d30f2ca74534d8f264d32836c3b520d9462e2b2918a8eaf1c843ab54f584ae53d273dc5fd1cf502f61be80bc9bf309246fc4ee5888e3b9207ac01701e9476e1ea91da8207091c08146cf8b7a1b3aa75c3c729d553a606294e8a9eb5524a7a537d87964df2926c26324994da63bf8358a64f008c7ad50b58406080485a936911e14bc622e92f0a6471e7c99152c18f4e4c9a8e3d2c1238e0b1ab27c563117559363d59194a5a7070c2be92d2ab8b092cae25347849e4d1ab25c6b10c4159263098696a51b1e7c339928d27911e8612287a0a58b038496256478ce65272b22c2452ac54d769ae88f8ac870dcc30987a0abb70dc4aed501588ba4052b20c7af232958fe10e83f2ac7b1eb41f95629847e01cc0cb506d8f2641b2342c68505a558861bc8cb2a0d71dfc3bb906b073d58463af960da4ea5542b00c2c905bd57f65138655145157d60fc95df81564bd244fc02d113d56d60168125113f227c20355b3806a024aad8c58919e9566e2b783d0aaeb55d477586bb1e4555de2f79576934708f411d8239134503be07c80ef05b9466e16d83868f431e848cd5529aa523bdc21e90c6aa5310dc21a8f00aa4b173c2035323848e4c8aa7bc0c3020d53ce3c0875aa0a3110c82854e784aa485a8b2c77f0eb5445687c8f8f090a43ca86ac1b70ace0efc8b24f9da22a3e7487b84871f2536166c290d5219211f486e54d5a9aa01faa70c22d095953367c580c1062a243aa5cc3c5299952c63d68cb2a5af2234428845d2b6a4b5a071c0e311d1528e1cd839d043650be3ba83f2a853070462f4e5187863942a11c24b03f6508611281aaa82f03bc25654158f2e4b12a04c41126014b7622e92dca1af120486b53f586fe1f7a9ecc0c11b05462e22e918a8e8f1c4c3cb874699ff02fc67f53b984561e3a8fcc6ab05cd20ce1c682f5106647e29cac1c107354c66007887f08d105c698c81709cf30bdc1a983510efe39e29adc5cf284109f62f7827ca6830f841735307a3c2080a947c77f0eb149fe2af94eea4cb091c0835245a666221e22e888711021252909c24722e34e542cf51598ce6195c94e50d18f324342890d13b116e167a868c0e10ce6184c94750918ce64a72841c349051141c6123929ca0df09541be9216a0db19543a4506b84360fca82ec24f242d40b605f9398a02b4b749a088ba83cf03040f34e8382f6146247bc7a711ed37ce112821d03fd36de87c8f0d087a43a26d2d3c9260e4cba3b0c0f90ec1056e125815b03fd33f6a348915026e44aa62fc24f03fd2fce329929c965b092c9cf4af786ee0dcc5244acd86ee275a512c5d90cc9259624090d28ea71d4c3a7878e92bb2574299852d14492576608853114391f261db87c891a7128c70148cf896a512245fc275202918d62b7823d24fd18ce31986350f1d22bea9394f2912f0dbc58f4873877e2572427c7510ea6141241dc5311615207e9dc881f159a0f0c62f481f87522bda40ac5b528291ffea598a04829f092c0a781aa8fcf2a2429889be8faf137c280468dab361a323e9c6fb07091f3e3d48dce8f6f16242a1850087ff0ffc21094f70b81152629889ec8a17173c2e490ba89a325a41b18964801b0e34006829e899f1d54b104471922a45da200c1b726b50ff611e85630b3d0f3e32b856d2539039607080e485cb0d945f942c182f204b215fd265000907560ea82bf12be01e449a42bf80ee01d44ec41d5960625fc03989fa82031beca7040bd84aa069a050d0bd1be63dda031c32f065245da011c2bf00c612341fe82791b7a121c8368023015e0b94119402381420afc1fe848d00463b7403182791b7a121c8368477094e08cc01982c081430ff424680bd0862008c76e80a120e6113c83581d520de14242f4848720da16ec320902d020214dc1e7900d25ce0af48b4881f10e6225c20d800b09a90f3e243848d07fa41b4080847108d6190481682b3017a10c40118edd014241cc227906b091e41c408e857508010406243848d07fa41b413c80631b7a0afc83f8233020211d4172c013058312341fe827900c6008c76e8dbd057e488405090730e1a417408e819d011d04061fe848d090e41b4320902d00463b7405e844f20d607548378509014241cc2f4843102010afe1fe848d017a10c40118edd014241cc227906b03aa41bc28485e9091e41c4243906d0a9602cc6f68475205a040624c84b10966040420a41d5891a0ff40509073091e52e483840238142018c05e848d07fa09e46de848f20e2121c8368065004641bc2a1907f026a1164251847508e602cc2df95b10465008e1fe80a100ca02f422c83fd091a0afc83b83fb099a008c0509073017a10c42479071090e41b49f984a3205a0754131809d201a0a3c02382c10f6656cc27b8fc685831f2c03f819123c23f1a15fc48d07fa0284382907283ab) (ReplayFast.packedGroup 6 0x7ec6638cd18eb21622663c5d70d4a33243324cc18b9e10dc6984623832248ba0e5c62303952d7e2988a04839710c43a08765039633442208e108e8310c421f8e2c8e0301f42798d1a8c6300b4a1342719a1201f468d863104e213a4a338dcc84e318c45af8d09061209c46e68de519822f3c3b2804b0e0247d46de47018f1208c41398359051e39b45af8e451a1234dc0128309088623ac43487d500fe06241c2427186123fac3c1822b0e020e84318830904e247d419880290e821d946638e711b5a33a471983fb024a098c04e8e6d255223aa3a0c30922b909c6184915d0f0608ac38083a10c620c248fa876504de2d7c1848cc71ce234b46d68ce91c660fec01c93e711d609c474688611b2645143a0828f271e1ad419a8300998f0c242f08d448e0318c41849365198e0a5c3808d2d061247d42408e328c632f3c198831b0c62340c663c30923e518c62cb859916be39146b4944b179e0cc418d8dff024a1adc1fd87650b8e09bc18480291b6a3664131809d0c6220143df8e6d198e47d49b08df7091a382a318c5970b3618bc3188e0b288237f26dacbcf06620c6c1848db523ea37da6dacbcf06620c6ca3584811bf935a66848db5063634da5afcb5f061235a46f88dd1063634f491e8330903320642034e0d803a0aaa6b4cb5f1a1236bc36283090f1208c45e7804b04e60d5c6b44d45a5e651a2684c3091a120c3c7f583309a132d7c184807d1a3635141898dd11c1a379466380251fd61d94025828f008e3424222807f0faa21a447584f31bed352e21d8d16928b252429189449a8b2d7c6e88d4507020cc25afcb5f179f0c247f54b5f86121d948f28331063244b40258b5f23ea38cc21a853910d21f548ae835b1a962f3c674512d86b61e24118827306ae47943bd822303560fcc89651dda49e0a226b4c303002a4812698c31324b12f3e148802500fe34c45e74d4b9be235a40c78ce89977352c01680271975352e6a580251999471e448804c9cb70474a3b4d178a12345ca00830c8c4710ec2198ccc8bef17dc3114e45870247920e5c5990b36072a716c4390b32166c7088445287a33326cfc02d057d345e284918c990f14b42918c869a2316642cd85f5089a109a686c3132bb134260c88cc6996f06440c98cc298e3039c33c91c6979f011c5af492982221f2e017943101251e3600c80928e1716fc2db866480fb1f2c3858d1100fa114c3c685950b36130a3e5c78d0b2a166c261847d090612143e58e2d179e34223e5c45300fb1c2c63884851252367c494870b18e212143c6807d0b2a166c2618447179e343203ec9290e1631c4242878d0b2a166c03e84c308aa2f3c65b407d92521c2c63884850eca1e3468b804b066200941478261087a01241fc85950b36132407e807d0f9621ac6f484610f662f3ca274d1786621c2c638878d004a04f43b2843d009201941fc855d046216542cc82230352299427f87050c26519c2fc8dcd0f960994091886b0f6611846f4492992521c2e2cb859b28861c2c2394c7198e2344668b8e171cb6122c5e78d1098e31e342ca859b098624a42ae82310b2a088c115859708aa33545e78d110362076c09e8191035207f4a2f49298f1a16542cd8c7112511e362cb859b0f1a11cc72286ab1252396ca158d169cdb011c0248b5e9c8b1aac2cd85970f1a11cc23e8483125250ac7164d658dae2dba3c6c6ab0f19349e2cc859b084e10bc25f8cef802250c2379c0490de51e363c687830e16190c4948cef1a2e396c23e8e2c9a2f12242418e1699df00ec2da9147097e5182494c9291a4e121472d4929891e120c688470b8b6a16ec2cb859b28e2473423a96710026006420691dd0e1624a42478d2d08a649aa494d6710aba349c22981b1027a13fa385d6710aba088c11584f903fa24a46b28e6d1a4e391428481db0e1524a62ae822b044607f411885950b32123c6868cef1a2e4f7c28481a9196e59bc4945671ace238b42478d08ace312242458d26acdf15b4385563f86ae0d641bd8304ac3f15ac1e855218abe478a400c1b70b1e0384400918a86ab0de4835952106aa1dd4b1f46a98d52587aad6c013003202c404781a52b5959b60179370acd715aca69566987b21eb43635403a96a3e5a52bc5310a46295a379c5090322049429a889d10d62244a0140f78d72172c39e862f0db223a48b08831001903ce07980f7272505fe379817f0a31308e2b5856518454c26162876b26114e1632c824727094c7605f931caccf15ac93c56658ca6527246fc56911bd079e11c857103cd4f662b693d8acc7136c28c55e18fee5782b30c4331f29597e89b81a880b7017c02d54bf8ad252fa968c79f25a146d606091b4a8af1e4c36b836b0e8a4c3ca2b47a186d61e82a86c0bf17f14cf63d4933ca6d3543417b913926d159762ea84790c7a1d72925c6730cae4b2289ac24f0f52070c89a857f2495596e29f9659a90250929b5c37b26d5595e1df9278acab15f40e195c4aa27136c9c8857b2a25237e0db92852982237aae7c1b7047a1502379c5171f2e1bcc18152d78002002c0a444d9824a136294cc5650ce64b5a6ecc7930ca64e2a1e7c23d079d09c61908dd904e133962ba85a5043a4e425f9c56b17e5204e11f80752532559213ec81304f917e60128ce4829f17e4ae74017802e053a085c0170215582600b96088ab3)) (q (ReplayFast.packedGroup 6 0x3a2688294911e2210d478b4e87a08e3a1c8288ece9d0f10d421b8ed49ce3031406189569cdb02fc5684de3aa52378c85f4e69a1461c1484f4dff9d8640648058fb11bfe4082334c6330ea619a2724c6fd0c65391679b8f791f0e3d649f192332a4938ce2ee8e86934b17fc841487390e62692716d55d1dd9389e13982ff0b2a0d3c31985c09c2f029ca804e118df6061436493c49c17425c84d847d213937fe0138cb69bfb089c10f81fe9b7b37dc6de8ad09bef0f041df8ae6913f07dc0f8822290e70f0443945f983224f8444f8869001617e24d2c955079626926f8d3e5077e0f045464deb807651826f1d0cd08863be26efc24b22bd376e2218e989baf1d4434f4dd1895a13226e6c5db0cc9370e01d80d09b7b0f2c6354db9834a06743644db5834a06741114daf808e17ac90a4dad8d9203426ccd3490445365e08a810d0445364e0db871326f535fe89b917e96fb527c5be83631701071e0e385569aeb1c942a94d698266061a057c0b3015e16aa6adc5950605354e97485f30c4935162a8863d08f534f60b183329a6f154423d4c1f8e42073a3c1c7830a5a149c60f41c98392088a5e2cbc51766148c5db41c98392071400f4af595ea34c629695309a5b2e242968b829a4f0f740bc82229a3705440af80f486ab0bdc1aa4d118a4614c45304d09836e1e4c1e5856927164b5494245778f4e15dc2d24d0384ae33de0bd81aa8e6b1e443b487350e1d33a607a82d299ab0b248454cd1894616e202ec05d00b2088a666d3cb02fa1392661c5cf24d132ee18993e2996f22ac8f7952498db1c8c3ad4c398162088a61ac24f24b9305e60b8bb90ca62eea60bc6570cb2324a606c44f0a392f868978b1d06c62c7a025c04b2cd1016e025805a96af012c9b84b2d809659b20a7c04b029d239e02595ac8d53012c35448af809622ba319c04b0c651e3e0258b2c8ea7012c3a940178096005a3c4c04b1b711d9602593148d13012c34447418096370a380c04b1b2d056602581588d93012ca9346c780961b1a34fc04b2bc517ee02592a08b57012c8b7459b80963a222ccc04b0d3d165e02591868b2b012c36444d980964e7a232c04b233d04d602581348663012c9a1427180964882137c04b11cd08ce02585fa8463012c8cc406b809601aa115c04b0f1d088e02582328363012c363948c8207161c3729610818f012c02d842a811b1724203407d880a4dba025c08d0eca040c025850908ca031c03e8d1b066214e443487f1036213a46f2870d1bc506c62328331005a1d9413887051ce2519c6e681230a560522081c08d018e354c3b2870d1bb6031c6f287051c9102362cd80c708ae1654a43404b88ca031c2ca85990866023408182231906115c2328433080a1d941158e6928e2012c280813d0e0a06c4696404b8eca012c232422b8eca1194219947b0097012c8c6886b10c214e4198422384461d94198853104dd088e2cc8595044608ac9d74223818e136422b84650866136411182310b2e06ac1ad827100fa1664606837f07a2318a2cbc465086609c42cc822b02c6303226cc1890eca0cc4137c4650b9209bc21982710a7248bc6ad8860893709d40a6408d8b32166c63b85990b36165464b8271182e031c03e8231044616ac3cd808d13662d5c0b182470356167c1bf88bd18da21746cd410388ca10cc24d84650b32165c240845d190216642cb85951946031c032807d0f3614c40818a61011a26da232c4d908c916ae2ca85990b3616ac64b44d9818e16542cd8455290d119623287410eca10c483c44658b2a166426c93af09b2119471982710b2a16643848dd70e020dec3c1cc110a463032380c4651c661c246eb80c70e0a1d9426c81a30a02165c2cc93b309ca005400d80930b2a52b431392911afe0b643808c3904ea2f92380c52317c209d461a44d9818e115c26c45ab8b32166c52b44d988ca49ac719446589b2119403e8d1b0462088c27b81aa89b337940634465818e37943808dd70b2a16649d7822b0eca012c146868c8457115c06341cb8b6e1882063c5ab0456072c23280c709b210c46f8807d1a3613aca3384e71a7a36bc6eb8cb70ef7173c69845ab8456072c06385990b2a119466184d9086209c4a3e8a210eca34446ed84531bc637c46eb8501004e54941938861238e36ba26cc5950b324eba063c78904561dec23282310446031c1ab84d8818f08ac0e580c728fa1d9226cc3f3145511961158231044606ba0e5c22b03961e0c66141cb80fa346c27981cb09ee32ec274822b04e2165c2cd8ccd1bc6375c69e83fb196e04940a4922f0fd216ac2d485cd1122531c26c8deb0a1251046ba8ddf008e11943d94ccd84561e0e111823100fa346c27b81ab04e216542cc8a21044608c403e8d1b09ee06ac3bd87890652389a2fcc7d50bf10afe19091f2845733a41988e450462088c11585970b3606a48f68783288249d467b81fb057e37dc6668e1703b206448f842bf8f0649d467491ed19ee166c2cb94411c8a32ec198876504e217243a084811bfa33540ec8191057d1e0e3f28d030446391411581fb00fa346c3c1877b0b2a165c6684d038072162c3c1877b0eb201f468d85950b2e162411882231c8a06a42ca8599275e47b4674807d1a36166c22c91a5023216cc693948e99d3469c7f5832f1c8a01f468d87830ef61654111822b0b2e) (q (ReplayFast.packedGroup 6 0x281a421c27510864ef21d5ca07075627da69cd4ed17a531c65dd83c3153112e61de83bb1549069e21581a7097e130458183718a5a2c2a0d3c6b106e2094c08e8c7108560b6c25c8b8f1b9e069a25ccc71023a47b41b8818905b203f4776909f212e0a3c0138443202252d484c804900f61f5443488ea86e31ac408e84bf18e247b416d82d9085612e4355811928ce34e45d2837113f534e669c8de298e30b6c16c842b097212fc260811d023e1ac4a9c8c7102f25172a9cc4bf085613049db415f8f3a0f920a8c15f02a2007a69cd4b5203e47b469c91271bb531c663891ed2a6531c65d28b7517222edc6388bb0a6a746f45e252ed86e60ddc4fc484390864a4a33dd3530cf508ce17f82328cf74bb433d4af596f22c2c5c98bbf15ea2f2aa94cbbb174a2a647288bb4a807500c08043698f2e1d149878368aa4f0ddc1b98a3eaa3f431c7f190e30ef64192a8acef7051e4062809d013051e3bbaa80c201040600c49a4549fa71e2abc1e08abca91b157c2b68a869ab715aca464aad874e0efc55641c5874207146ad839ca923284c13a8a32a91f2d9c2b38a88a91b15c4544442b8d5610aaa43c36d290d180e37b8602a30f1bdc8c3548786ee0dcc50d4c7184ea31c2897c3db04450b9689782e494f729ec1b18a7ea9071ddca3ec35706b20c841c45179802200648bc826ca8ef16cc2dd951f04d9510e03581350a0140161479004a7670acc821539f9b7a07049cf4f69a27244dc1c34daf851e36ba7a8cf5105623da256dc63f054d2b3e9d98acf158a0ed456d4f5385623d4a80dc049008e406aa16c7210ebe161c0e753bf87ee55da81bc63f04553df61b98a4495eb117424d47b5a03e1cb68938f7c8857130425f84b905b2047408786b105b61a84359811f0e5a1ed413582690b66004401e842b2a5647ec69347b5823e043c08e811915ea40dc9df87b528594f9637d818527c950b69d7942d06422c4a9dfd15323c200f4193826d0b6654543bf8d5d073a4e7c7345037a06e4efc3da93aea77f33c48a9803d1cf209b42d993be95eb47b457a81850df640dca2795ef27cb0d5c1908100a06f510c6784af5a3da5074a2f472d823e1acc35082db0d62047416c8119098212fc25c872d15ea40dc1ad915307060c8419793e49dc351dc8724d399a723b841364f4d9f4e3a9c1478f4c9e870ad4158946b1d260a3c7a1547ba8ee449c7ac8f790ef63cea893c487224d51de8648fe50ef6419aa38d0c91e06110c870546b856a0ac47aa541d884e10a4a00c5b328394f968f686d523f606a49e695a124d60e6c0ba8e4d289e5004a98901f0a0255bc9b084e50af64f9280fd01f1e060a3c8705037823a466a819d033056a0abc81b5033a1420acc819544fa42a3a1c1598e88a33706b46e7c03d02c609a257ac72d023e1acc16d86b10232130425f84b923362bd269bc26b04d216d4009847686bf11cc1af847495eb28ac8f6944f15ea3dbca35925d1b9e0ca46b9839b073a01b40098d369b9f14146e787b6a8d70c9c1ce83a32b7d513e8f6826b04d216d42f08013007a4f9e8228f6e95eb28ac8f693af27ce3dbca278d730dca004c23b84750c7a3a0457a9467a1423da42469096a89f14046c48332a7cf47b48f080a10e0a54fa396d1ed023e1acc350810f023a0b64678936327ce513c190832f065a1cb2a2fd2151d120ad46f1472d87b647ec9e6839f0e5a06c4280544fab264d8a9f3c4b9025647b416d811923364f9a9dfc5b5277d510e1ee81850df6088c1cc822aa85b4ebca9595ef02012f864ee836b13c10b965f0837305c950065a08b5115024ff62b683d0a7cf28ac7b753e58cb2321c64853e387324ee29e5c5130a011b2e3658500a78b17cc37e4acf874e0f0456753b3877e0f2c1d98c52a73f4e7c63583b518914ea63d28758a73f0f041d38c58a71f0ee41e283c715b54dee32e865f01ae1bd25cfcb9f14894276116821f03553e367c6909c83d7293c3cd81eaa6e302c415545d18ba219925f5cbeb14251c5659d871516dd4dbe05584aca6c31a7c3638500a3cb15b44ea4d098caa3422118c3db045608c48f253438f1608bc28e514fa906453c18653158c66198a97ec13509c9472606491c887471cb41d152f38bb2205433152d580b610ba954c14103c94a863ab847888e311c48b147ef8d3e1fba948c05b085949ae02e8282a4d309340fe46f58dea08aa90ad2152b02110caaf525984d209ac0098dc68f7309a413580110f7148f6a16816aa46708cc1445221847a08e44b852159f123e3c21e8e9aa40b0d2411551f1868e088a0bfc20502fd47be27592fd0b11479639385c0a38f4cdc37b85c0a33f1e44a5f5199a3323e2421c8f8ea33310fcb3051878842180a8bfc03928c145be2988940a28b12c42dc512d832a064c75f51058e123e727c6cf8d03263a3a851d0011fde110c75f509d9f1a3a5a84dc7051ee53cfea9c8ff89e773ce479f847f1e753fce32c93a89fcf053c2154eb79d6e3fb475e84371fe53ade7f38443086a3ada7f3ceb5087a3f9a37ac6f90dea17024a2d3fd1289420e06881870d91414631e822aa08f16d466e4ecf888a10e474e46398c7217026d5cdab0b6a46926edcf831bb63de2628d50b2a1d2b6656c83b318a139a6734870d0e12438a761c24b03f53a3674690c7087242fa746c433087e43326f3cde70295) (ReplayFast.packedGroup 6 0x1524979905d0a6226fc1e283cf0ada19cc8e089e5096624ca979ce0b0a9259844ee92f30a6255844f74e0bacc227744f58b6d2cd241743708a89078a050432b80c51c163f6491e8f749c17199471686371c1559a65b689dd16de4bccab0566193ba0284b3096690a9214c44f082e70772092492584b313c959a64ee80a113d62db45a283b904820b9c92584b316b559867f589dd2cd2598482e85312ce226fab30c6672cc159a6b34905d151259c61e28e68acd3199cb34566f86de27aa1aec36f06ba277a4eecb250a622772b36d1e707e6087491656618a6227b44f786d72cc159a65b68d6516de598632a90bc86d30da44f5563f85322cea705c4f709f2382a1b4c6d116da2d145b78655077209041b4876b293943c64f090f113dd55861e38655214151f616a8af90cea2fcaa28c653140d4c3e25982e6a5374a6c8f14ef589e2458a45fc6591859046e0698e9681434edcab6895d01420db47f58eee81434ebc9b2811b261e3bd4a3e826923e609ac7f580110b661774a2882d726c6282c050870516260a2445f8a2ca8a32944987855d28a151f6987862714a6184c8f691f304d61774a9f4ef5a61e4d94a3e80852ac23bd47f587051de155860398531135951f6987862729b609a401e861328b33bc40c88fd6a8a30f44138530faac20ddc1b68a1ca347458c40e85170a3217fc096411ba6ca046a878d1a3261e43c216fc3d905bd4da632a869283072c4c14194b5050a060caf64eef9dde111422091ed21553bbe77891ed087e3bba828d05106ee0db44f95191946a195451b4f6982660c126c7c6b105cd2e7e32b945084e351745cf411ba3da46441344095806637948a98c1d23da457416e85b707be0e1c7b480971b1e0254a2c811b27ca52a41384f69823a0e1c16e915d064230742da91ed22a600cca2391a11cea0b9c912947d1ed203d425d93e51aba4c7c155890d26d256c2aecc4bd09760b9a97ec58925fa140aabec5010a861412599cb3318d60f2456842df87be0b7616f82dc96670ef41dd8ae6903f31ac633856118c907d65998613103d07be01881f503de2d5a16fc08505bd0c8e19186ce8c87107c32183feaabb0b4c345953a8573031415c4a418a46290229ec1b70a79526e112949aa9531414a548500aab718dc6b0525f8b66497a58eca19163a0d9c4ee5267805a499a099c1332ab92b66aad8ad92af9575604295d90ccd3a069d3877f1d011cbe397859a94330ddc50c556196420dbc4f14f3f9606184c5dc4f3b9e763cfc243848d1fd151b631d8472a25f140428290450a8651b209bc137026644bc180552baa562c843098c12aa57185caea54a98a8e1392a43c63b08f146de2828581257a563a828d4a913b140463d490108c7718ec8284be1a36e1ea43a6859a912f521c5f08375112d04ee1e583bf181104be097813aa15f5584a9587770efe48ca50cc3651431403e80790ab086642ba852c5832aa1403e21c843f21493d167a28023201d4c4e2b68ae68c3f1dac98945d18c3e1742b08cc7117491bd61ee86f4abc724346f655d9aa161d4aae7c57f040556e6adc85d09a47348c4f68375168d34868c18d20839716f40e555ad844207eaad0c6110c2e2a2a84cd099213e10d484b559daa4e5672ac9c5d90ea218cc33252bd8b7e4af2ac7c5050a0215d4272551787fe3e5aa86c7972589526e10e81fa8bf311042fc538f877e543298cc5632b9d39ee0bc963e81ef0c4407b48cf8976233a710c65729352ab6556951689834e3c26044b9877212e2556c3b9155931460428c50996f00b465b4dd98aca3762393c3cb1c411b3e2df86ce85fb1c9c17e4c6d8f5231b202fc05f1cf508ce1398232855b0fe498c426184c20ab2a66c56d299943c61e090f0a53f1e6494f55818f3e1a5267fc3bf19fd039612380e48c9f1e64327474b8f221d2aa5bc6fb296d202e147880aa8fb0e1c8d08033244a3da4a3e51a180264682976d2ed2b1d239e05688e68b5702b405885aaaaef1404282857d09c91e36009878ca55308dc9544f7d9efa55daa12c7b328490a1e2dd8019050d3df61bb8f7caaef2d141ba89eaaabf16242a38500aabb04dc111464385b2190a17ec2fd07394efe35c93be95830d94560553d9dde12347794b33aa7a2ccc1e183a9167d54f6546953d14fd54e63c886d70e1d15362a68588aa0b30248c58c02a78b4f1411554ed8cd6146aa69c24d0afa0802a2ec5310a5a28faa00ccf51d3e11fc7534cf5891a120478e413589fa04d467a46cb8d9614129bfcab117fe0f0c60a53538f2a4dfa99bcba506c62e428e4c6fb2701471e1de8b0e8cbf197c3d2925301ae4cda6b5ca0306ea2eaa69cd1c70455336696f8bca98b72e34a2e8b808d3b2e8c62d40898e4602221d5c3ab13f1130625c9505175d054e4fc8a030756054a25fc7a50eb910ae01e832704d10b6e142940105050b66059847481970324065801e834f060c8e441539dda534a042c4c105b610ac0428bab0a5a12fc5d240898dca4ea2042c0852a72094c21582db05b212fc5e2817b09ba069c08e9353279a0e0c0a9816107ba500c37d91631ad658fc044915f09e213ac39185970d3a33620d3c25302c604749e64085834e10ac0428d390a5a12fc6384085aa7210ac25f8bc502f605748cb8111010a3b0aa2ec3c315214ef639193a8a0231c841154eed8ad6)))) (q (q (ReplayFast.packedGroup 6 0xb7c18492750d123b247348fd7217642ac7a88f728d1302842ee91ed0666116433385050a02213c2bd944b0d0e143c334439991f2028477a85d31eee47b48a891a70652004c00a8d550c4e332431082ab055217cc2fa890d0dca1a243ba8399212e32cc1f9821d20b1425e17394530966162423a88f08d131b94194890d0d1258bc891822520b357b4ad84f779dea02843728d469deb23e48a88013234e3bd48f68f76a06b3f6485081d9000940ce7b59097056a42b27a8c1d90b9e367a77ac8f90bae47b416f957f0c42351c2f987530a093b263098a529c67046426548f9807a01bc0508da323c2092447c831e9c5b3dcc74b828f1e8d35568198f511ee923e60b38cf88fc714c405a450b82660c1a08ac10d022a01aa232c2e71dea0b7205ac5f9014223e428580b51efa0ddc537861306ca28cc1aa8a3b08ca3b2453883b521c11196abc905d1292274c05f83b31f06353c73440b58a1623e42fc80b514de184c32b90b8816b02d4285888911f247b450c846508b2107c26481191c5a3e32232c65729b502d647c850b016a478465893ba816b00f413680a123c223e48f6850b05be1d7c6aa8d5d09d64eec50c91a329da146c00c821d045a485c16e82d3016a11947b7450b91f217e4050850b1efa49d4037801306ee0d94519835529161f8c37286668fc729bc309870920b23ea41578e688a1723e42fc80a106121f8c537861323da49d40378eef21563dcc01e8fd70a161b9484f8e33055e40d2285c50b1b3e0764734505180e608fc86847e3a4ea01bc01e8f8d0bba1f8a77ac10f05a51f8e73787e29a13342433348f98bf20284adc9151234e175c01e8621246e17cc82886d106520d4c47c909b06ca28ca47cc6051dea29bc51987990dd61c3c47c88d70cae1a4a828d1ed22a200f400991a72b7233248288709208a3e7284dcf8d111206540c982b51d6541468f69151007a004c8d395b91eef33249f34ef59f1a3bce4448e2d856a38b2764ca6f0caa29c2684c6e501412c762958ca89433195c532412d9f2e468c09684eb246214724efcead055e3aca3f1c7e31d91222689691d88bf30284ab6868d163a15244448ef50bf21b9432b93bb13be26fc2c3960c93bf195c2b683cf018a4b443398675116627944ef89da8bf33bd44448b1d0a9255ac050830913de1954333856b27761b449be89bf02ce17e43868e131e524004040860da81600122fcd3bb21723bcc85b8fd90c1a13cc2fc90ac93bf220420f876108b61252444cb1d0a921a34ab680a10c0a3bd444489df0cae2864499844d2af23e5c51549df8e12332430285490d1a55b46a389ef0caa277c2b5937d223a384c22989bf126615f4259811908e63e724efc9ef1992174c31096252a2e17d49168517274e28ac11284cd09d213c44f48c5f1a1226fa444cef50c0a2c742a4956b2ada02844ef86e52b72195c50c844d08a622224efcef50c0a2c742a4879f0d1a55acab68d4713de19542b593691c26113422988dd1f2e222447a89df0da2567a77ac531163b1a344f58b1d1eee1c243868367032a064c75e8b311dea3caa7bbcb1d16da27acab680a11eee1b9432b90512af22d1425982412c8e2d6a828c97105ce030c82e80d3063d3dde58e8b6d0f3227ac0508b6f0caa199c9dd8ef30da20644a748fd902ce2a22760d3c3237235da58ec9eb0d1a55b40508f770dca2c743848f7d06ce06540c98ec10f522cc4b36924b22c52c765b689eb014256e432b8b1c9eef2db46a38b6f0caa2c743848367032a44b45988ef51e592c7677981911fb205a48a84a199c2615b408189be93bb19543c994be91133bcc85890ad217a01249ad47e3855e38b21aeca0300e626120afc531126902860af80a1112e0b5c1ae836d14322c4c510435d8d1a2774589835c8143057c05084b123da09a48f9826b002616d42ee84771edd0c7e84d8f7684930c7c9dd415f8142057c82891ed04d247cc9b2826b1fd6501422c80130b6a1774a53841f0a02136c878415f8142057c444927b144e47b4134936504d63faca028459002216cc2ee87e3112e2c749dd8e0b049257f293dc88924f614c4614527b82be0ddc3098feb280a5162925c4eb0ebd22260af836d1112028453291ed04d247cc9b2826b1fd650142808459002616d42ee84db083e43c623d8f6e9113057c1b6888884931ea41244e0b85aa12cc589842e9113057c3f1d1f326ca09ac7f587e2907b417417347e38bba184c1b4d3bb1ee60c7e15a8e68849309ac2ee85b704d200549b291ed0a021d5c272841f09910736259842e82bf028434689dd02be225c1ae966f2b562c4c7cb8549081e0b5429889e512661c34714415f93ba1a34050815f2b562c4c7cb9375081e073418f85490a6227844f283b90492492a18fc9eb16da2d145ad83b90482492a0e6c68d22ee0ba416a81cd0a921e7c29889e513d224cc339824701c212842b0856313de41744df41cd93d62db45ad86730f3225c4a6f8d7701c222244478885107a1f8c46c9181020e4f0c34b8191056a1c1418f415f93ba1a34b308e0b039a15241b4853113c20ee40af824910b622e493d9521137e4b0c4f443698a921b4429890f0839b277434689eb16da2d1459887990772057c42b885b10821feca6b82e905d62cec1b48723267e2a2486a94b916ce157426d81cd0aad382e4ee80a11c16) (ReplayFast.packedGroup 6 0xc242f091e10dbe0da43b08603245106e64d680bf15c5064e6de958882af355409682d728ee06e412440b7854e02d402f8085016e1a344a280c3025b38b4748829105163d2a05bc12d298a017c35986ab054e0e646aa8a2b1966028402f80b523da1aac2588d5508b2108c3598085032635548f683f30436087410f82f9007a055c136801f0b6a02dc2398757039a14c41b38b30873304b4a62805f0d661aac1538d55145632cc02f80b523da0a9c355812d1aaa116421184b10d6653140c98a2b23da017c04280a107e608d410d821d043e0be401e815704da007c2da80b708e61d5c2dc42f98a020ccc1188d111b11064e515805f010a02848f086e507e6064c11a82f8825b47b405a84590842531402f84b10d661aac153808501420a5c9f983991ede23c451582d7196633c40dc812d0f9e47bc84d4399a98a017c05a91ed0d661aac22c8431054e0284184839902ce32cc5158e2d06d30da48194399a98a017c05a91ed0d56116421882a701420c242fc8a2b073117e602f80b523da116421094c509621acc3558431054e0214050830905ae33c41f98235073206e43e785b986ee0be2118c5010df214120dcccf10d661a842f08329037208c21ccd1ed206638b41b491e104910da60158d091de63bd2153c039054e017a183c039054f021435086b322fe034c0688cb3014a0c1a143c2c914ae0b741aa82a7050e0a921a6d14508b10c1e16982dc85f307341b28a33127628bc51b8399138907364f58933137e27bc81689e4837333c483582dc82d3059c0b4825f1c2104b649989db13d627940618da4816b1ac402fc05f03720da42fc80a10dca02d48f68d4f0652018c5328667025a0d4c1a88777043a0fcc0e6412da75e11642dc84b3128a195c0618ea705223e9a05ac0a100be1b9409681b906d217e405a8d4f0cce0be217dc3650a5a28b217cd09b159902d62fc80b506d2028402f8f7714561b9409681b905be20748f68d731a9e0c1c22c8011275e14c414190af2346136c7c682d5044a087474481fb1d9223e2096d1e100bf06e4050812d00be0ccc8f682f9298a29942808505289615ec32b866727750be609680a100be0ccc17c82fb23da14144e38753069a32cc12795770afa1dd43bc8f971626199c030962305aa0b3c198934904ce190c265434d8ea6271c02f80a123da1414199812d069a0d3c0dc82df2aaa18020c9c1950326222475682b11d6518068f6834d069e028417c82fb275e52a46688459296a18048e883f104451d4e4e3805f014247b42828333025a0d3c0dc836905be55e482e82e101a60b4416487530e1a39a4a3593ba938f017c05091ed0a0a0ccc096834f03720da405a82df1a4628643d889c71d6133469d786cb249e3ee41154a198aba161c62e8657253a19b43a993ba80bf04b40dc80a1143253148f68327275e0d4c1a884590eee087402f83f3261d286609681b906d202848f68327007a45dc0378167275e116466885b90966034c882412d83720da405a85f9014228ac8f6812d1aba199c50c4d5d866614046c487cf1a22277e2ee8e6e825b06e42fc812d016a0da47bb879f1456028401e826d00de277c50c4acd9f1a3b1a50cc5311599277e3af9579242e35742ae84eb043a146c50c89df128904b62fc80b506d206e451580a1103a04b419991ed08b24ebc29891a31b1237ac52b8d109bd70c1c5664d11a42e086c906412d903a17e405a8369037247b401e845904da01bc9d785310b6604b4566cf8d2775295e1648e1893bf563489f49c78bba4c5237cc50f2aa917ce115814f0df9073651582e7298a0d4c1a893af0df206040e68458860f506c921806e83730da405a85f901421814adc8cc90372174c91b86210be645448d38da30652004c1a98a2b0dca0c1c7bb82ab0552243461a82d511f214c47c648f991124ec47a84307814206e42e986210bf202d41b492370be60ca41a98a2b0dca3ddc3cf85f522a2004c6d191a72a12332430288f91f1a1a4c47188b9111a528c1839307049e15f42ae84e9274611e42cf8517044e12b41058a5725ba3442183c1b90ba6188430285f9016a0da491b85f301420ca41a98f770d26238c45c91a72b72368c47c8a2b0dca0c1c9d28f50860f0b549d292d1159a271c95189c28373469c0dc81cb06d202844ef91510bae368c00a8621066617cc6f58c35049e07ec183822506ad37ae1b495b9037247b42eb86210bea17cc0508da30666454400a8013002255fc4ef8cc905be37ac92b82ab072a39e41c987cf04560fc411181872a8a145a7c6c36523213dde298836514693d464448e1306ca24ea6f5c3692b7206e40508da322a2005400991ed13be072c0508deb298a44bc8824deb8a0a0ccc183943b0f9e16224efccc9145639e48a8957f00260aac23248f9832a064c4ef8f8c8fc7009c03d439981c24c721b4c3691a9e0e62344c1191bd50e663448369073223e43f185f9014247b47778f511d9254fa7a8d1ed206634246b980211dde0c2477a84589a1317242e690b88d1334241b4c39911f21f8c2fc8eef0d120da45298eb18cae4eea1b4c8f901420c242fc87e3073247b4777868906d246942db833308b204bc08c8cf90992107cabb4369a06635bc7588ef508b23b241b44eb1804e00b47584ef59aaa101c43487f12c4638b481a82b52b111a260508eef23da)) (q (ReplayFast.packedGroup 6 0xdec1bc80949c9b02dc40e87609c5b057490d4e29890212348884c1f83e636b2457c1f703e222ba119c28504661c8c17fc27305fe0a14141926b0466006400d8c1e9207240c788848f1d3538661d983cb18b1384678c910721de10f487f463fa996410a1cac63f072a38343b24ac1960619645aa4a7b958229ea705c0bf15830dcc560439b844e0e6a6f5c98501822a826decf9908fe3e3a6dbc7090e1a3ea2691c247263906e66919279037109261248b029b4b0b7435082d29873037c98640ad815a30e26c7c6c925e934a67449215091e12346db4429884e10a42dd8d289ae735cc752843f1d3535ce22084451f1d0be617c94948a2b36f4b0841839ce21452031c18300c5357637291849a5f129c11147538ea62bec8e38b009a4739b44cf4d0995320edc5cd4cd1891a3c325c7c0a526dd2cce599937e96fb34bc81b8cdc959b15ac9a94a57856a28de0ec8aa4946703d411147538ea62d241dc8b28945b58fc58c42f785ee28b4245848d216d28b67ba84891ee128669d487572b7d271e54b80c112f925a67bc88f9a0760acc8644889a24a3de4864848f21891ff693293c92a311d4e1e383c1163d1d3e11c89488df3091c11e89308de3299c36fc52314e1190e8b9816a8c1f1b6c37085c08463140428882308c0749949e480df162d17e62c095ba86531b2406742f7a15a42a42478f6a84b7278c2958b4c83070ddc1b9893e81ff060c5a0836b1641017e02f80ff05ee570c12d842085ef1aac07f42a384ae13d42d240ffa3da0ca42fc82a323ee017c12b8d2701fe0bdc300cb8f2b210bde2fc860106520b9c02f8257035e484430182f701fe046425b8e4d201e3cfca9f45f985ee1804301832905ce03fc97681190bf254fc2228f3e8c07017c25e95c30c03017c07f8601035a095c15191f71a4e1f7c301816316f9180e02f80ff05ee12ec30081ad04ae0a8c8fb8d270f5616940d784b5242239341cc87df05ba0af4042868f0bf2403c581897f174a2e445d9879d048a54fc1f5860f10161bc2300c32901fe021402f84bb03aa1eac97685f9232a034a2fcd53d1d2d16e65868653161d0bde17b9078898b1d54333439982325192194c7df00bd0bde02f87df2bb109264b580bf1501064eac787fd036103fe0c991f70442017c12b82a3044605dc69387df05ba092407f86670f4e16943a792330bba09c207fc05f0fbe064c151825723ee349c0d680ff00be1f7c12482e7065212dc1cc424980be064c12b81ad0f56169427a805f03261aac8fb822104ae0a8c11187df0652576490884b51c9a0bdc69381ad0492517c5974249a3c2092418f432980be1f7c0c981ad0232095c17387ab28ca169217bc05f2bb241e20c9c19300be096c04284210326017c25b87df097a0ca4515828b010a348c32b959d05ee47b4744428babde0a2a194c19300be096c19484b7010a0e64210d3250ccd0e666aa812b23da3dba194c11903250bde0c9805f010a12f4313419380be064c3ef964d05cd064e17b805f03260ca41b4c5810ebd0ca637293648327064c17bc05f0fbe47e20c9c36900be1f7c19481931be239a20c9c05f0fbe0b9c1b480d3096a12ec17b81931456549c8f6944d07310ca68f082f786d2017c3ef82e70976034c210832923da064c44b8a2b2a4e0ccc17b8acf2a65064e02f87df0325108602f87df05ce0da406984bb1be247b4a99959d28cd0ca602f87df05ce0da406984b5097647b49b28329032628aca938399a2ee54cca0e8873018648520c9c2dd1aaa3bbc164819286d3017c3ef8d8e86cf3eec79b82b31fc90d762228f06860f0954b1e42fb810a1312117cb1916b64bc45b34221844208bc0d7427f84fe0b72172c68b09910a8e10f928083070dcc1b68bfe81ff058c17240b585460b4a02fd19b00bd0286345876101f2574a02fc0b50142017cad287ff05ce0bec02f92ed014247b408c86132a7e42ac7b985dd0cca120431b90b2816b017c05087ff2b4a529c9db82fb23da11642108423016a55e470581190cce0be4309953e816b529c9db841f081e1ffc1b380b50c263bc41ae807306d227f407f91ba816b103c20f861306ee280c71489fc81431aac02f818325da0bec9db95a5294e0b7c04280a1096247b418391a3016a136c1af8f6e860f47b4183953f025a404ca9e848d051e405a0c1c05f05f602141b395a5294e1eb416b8cb30306034c09680c128fe270217dc3992b720bea1ccc6a505f50da65018a05126a4a344fe436782be261217dd1ed22a2004c2eb91a70d62017c66494a70c4258942fa8517274e11e47b788f109d2441217cd4a106ca27d2153c59b0b810a2ea6284271c9a17f41ab42719cde1a1c16941cd818a030c4a741698cae202a05bc68b016d055e04280d2816f03e4169406392660dd44b4405f80be02dc031956d275e060c16b827106e6028402f808505be02dc03193af03060b5c05a82870d56355205ad1ed1a9e469401c85b328620a240b48e110a0a07dc12f4063814202dc14382df23da02d402f808508b20d3492786ab096220740ab9177064e018c8f693750a0a0d7c882803901a607dc7084157a2ee0c9c03191ed1aaa00e40698e1103ee141205bc0b72ada4ebca62815706ee0d9417d8a3282af017c35580b5016e4ebc153956d025a017c04280a10d42055c16e84c5049247b47778d55025a) (q (ReplayFast.packedGroup 6 0xf444aa44039c8a2ddc4b383b310350a96069896504872b2c1e894ce82fb0d340be422f81ca12c425d816b07ba39b422c832d04be1414280955f0462138c02d86cb085e1acc0a7416b870e03961bc87ad096212ec31c816b2b761f3c3ac8a190eae15742c3861b05ae454c56d87110efe14042668d8901ca113c8d08e750066100c36540e58506034c2188459081e03946ff8f432b4608ba072c0d312ee2bd479d8965048603943fe860303b206444e040e58fb244ec5de8885116e074c0728a9a82d71ac41bc87ad07b212c425d863908621a8416b83ed0a2201948d0917b02d607440b3955118b2449461a855d026611d415289611bff3cec7ce8b7712c92f867ac8cb71ef12dde5bb82af056a40bc65b904c96ef259c65b8b599ea63e424b3cf4f05623d924b0c97715ea3e741238603227622dc381859e8c0746040848e4916ed05ae28883ed097605aa2a7c54f08e905ae1ec8033065a05ac5ab451186f20b5c14186a10f5a18e425884bb086211648a281670a0a15f4b0d81670a0214141f6837907b20c84301803919de22bc2888f4c8c07059c282857d06be1404266855d07b207442078c59186a4e8c0d88cf10366143c115871117c237fc117c22f0c0625844b3896f24fe25b2301c0c30c061f6489d8885114a22dc072853f16b12f864bb8af51e763e741238be1177a1ff4803848d090232dc8434bbd8fb244ec44288a5116e039429f8bbca28b11641bc86a10f5a0f6425d915321074d848a24f4d99de50cc1bc83ed21053916722802d1ef13d0e51687b49bff28b47a4901f1bfe0acc821828f1d9528b67a18a2d055e3d32516d05720120a3c76b422f945a08ba806cf49203e12348064f499e923e0a8cdcd6f245d434699d824b21a14096826809d1f214036a8a8982a00f260c8038f13051e4092803cedd051e37fc806900701ee408a4c1c983218d3b767888edd1dee464607b8ecca30f3cb42448f26930743fc839904b01ee43f24bdccf51d2919f67888f09090e3a6a26fc67d230d007600e84df29d905fe7cb817e8d9b034c0fb8dac82fb0f7411586cb02fa1b3209dc13b293d25de4bd89771302260c93f8984a0173ec4189900aa30b0c4418d8fae983f034c01b8c1ea2ef12ec3334f499d320a3c7a44ef5803e00744738ce89c93037c07389809a8f0f641bc8e4897c327645878af9160a2c2c57e879501be19e48ed46398c7247e2191c5010af60c8c09784e48db71b1c2f946398d56503c6a38be10eaa35c477a837d0bb21aac17091770db618e28bbc6ab28313bd6a078d470eaa35c435582e107b23bd41c285d9099239bcac98349016d3bd6a0786e51a8d18e68ee86391de9351e355827097c30f645f08d46a28b08c428291450a01439e57c8aff160a53bc5844f0787ea0fdc8734d879b0e2722611cc231e0d325e2c685910b26325a896c0872cbd309e3c887429847308c2af8c26a16f42dc60250df9ab644b454650dba1b61c1486f5173a75a274a8b2c9930a46263a8a8c56b0ae22ae28a2c5890a8a17ca896c56d16dd16ae2d59392a24b15f4aa84d1b843e08b468d81aaa1e34e944e9509b87ba43c2808d3f721352e8e0e194d281ef0ac407b416582ca2e8a078c3d9202102d607880b49a8b02cc6a251238aba23c20b8c79f02e1441e391942ca20b08e494450f18f4a4dea6c9c5691b25200611c88009bef02acb2e4c71877a515a619cc332b09314e6fb8c7082cb0ee41d683c718a505560b28155003d389e36a8e269a2345f41734271a91209c237cc0c50186256a138c66704e24b2c1734271ab7209c497094190e16199c2ee91ed288e035c17383d90f520de437c4395872a08aa138d2e106661774037801505ce39bc34394190cce0f643d48d11242e1d9410f827105c1389e8fd8459279a4b5237cc459099212a420f85f284e3389c138424384861be2877c0c312a5435e20f8760a1a3021c55f4a6d8abe29b285ec08b2177021c00f4e718eee39c285bc247131142c622684aca15f1164257842e93330dcc1b28998828f1dac0a34dd19ba2132a856ca890a462a1246fc4cd11bd18360c8860ca1531e9c06b954e9ba3111c6e850a187ba0e0a84fd43b08f1426e8b99608a12f3f6c0c88ef697d72b442b38c64941f283c5f5506b8a4630820acc74d0ea20562306c60d00fd41663b5929ca06f1e6434a4a0f8a4614c45074f7787b240442bd901692cb3ddc3828f8312ca431a7bbcf77219504c628284fb026247fa666c5bd28963332321d2bd28361764a7c950f095905aeaaf8504822b05ac08a8642a06b157c2b68ae098b3089c10f81fa8d9b04bc1ac439786860d141cb93b904450ebe36683af2a862b9a1d7c3c9075e3162102c7990c264d743874007800e081427e439b87364bf2819c77929e504ce0998764a05b5234a4750178eee4592809d57b28812c5e33a8673162d34be6b08d2e9f7739c428d4f8da11212047b34f77a1ae3e1a37ac81d239e1bd27bac59b23cd1d6e06b875a872f088c1cb8f689ee318445b84e979d2e558a779c7771de53d4630986929e3343e47d1848122193c1e6118c2a8aab070c2aa4ef5816e1322779c77f0f0e34e2141d24f05050c0e899830302ea06a209cc1392b4d3bc606081049ddf09d47a54eb18ce64b8a74bd2ab0d253a460ec95a09ce31dfc3c3878b1a7104de09b83029cdb) (ReplayFast.packedGroup 6 0x2f867b48358977b2e0c5dd8b91063a2e6a5d4d57d1bd92e9e0ec8f90973b19f40c88f3a97333a540118ee8964330543298c1295ab1da438747a7aa62145439187a70eb11d3e3a78b20958b1e9c953467da80219f252bc613191528de78c9541222928ce2568961816625849dc497bab422a043098ae492ef424c800911f0ef643f24b3d1171f3e123c88c40619ace456a00fc061003d259639e8a3692c3154423c43a9974e2a6c1d48b9c8c7f28b431f48f992c2378a31fd4711bb60acc31f88f892c33a1c157921487270b4490240b181620e4c9e98f688327047408c819292ab0c4c8714193a676064a457cd6f115e43fc2e590fc915f17142e391008ffb1ff421f84411daa3ca479580f71dcd1ff64c184451dba3c4a3f1c7e31fdd0a9603682a48fc70c6c880413b898204ea1dcc3b915320eec5d247d7878a1b6a3a7cb03078a2a021dcc3b9078a2b421a2d15106891cb63f1802723a5064e08c8192827704ec62d47298e52386457383b5158d1ca66848bba8e071cf452b4193823a064c02f46dba9fa3cfa36acb1515022d4c5a8823516051b1e54c84038a5a2a820c9c11d22a6064a1ffd0331eed0b662a582d887370ffc6de834d9c52121c87942538eee1dfca379338832747b4129808503260d3422c839b06fe3faa1cdc5d7035205e40bb926d02ea47ec9e68cc92afe1b6a1a6c1930966094c0d48177279a10bc2d9872904a606a40c984b3279a05dc21785b30b7654ec0bc91ed24da05d48fd80850db507d639694628327094c0d4817525d61b549e691ed0312021438181f506fe0b5431383ef069a4b84135936526c616dc36581930eb20e6a117d0051d9507d63818253035205d48fd86d5279a0d6c8f68189010a0b743a7832f0642189c28286cb073e157411793252b1e16848db9361059a07d42f986c683eb100c0fa8c171dc108be11786c70eb734c4565422f880608bcaca474f84d609a49b285b7002644bcac7876109851c0e12981a902ee47ec36a93cd23da021496d92911c3a16cc2dd87030e530dfc1354703835205d48fd93cd0db709ac232826d065e0c8400986cb1c011b3e2e78da88d8f378ca8f45f3930617cc301c48d1eaa3ea407b8f628be7415c7d39001223e424c01495ae880748542018de28a23123486344e389c63e3c7d384891f45138e27190fd0916446a271c48f091a43e226fd0e120020c6c88f44039d223ada1ffd14d075f38a47d3439b87fe305c77083af28760e6a1ffce87242a378c7448e1101ee008a0c9c505010a12dc2ba85a1032614021a6c1a902f21b3c181434b85be088a1a2cabd0ada30aa191c0e924120aac394855285fb199ca0c875a854b0bf42e0428382464efa11ac675079d08be11794ad0c26323c2938ca6845f184ca91417d8a5a148c56f85631901020e45a88b711ea235c041870e82d72db40a9c65316dd03ee11b874e816b41fc16c915e81130224a0280890c7203ec2828501099a054c3d287570b0e1a8411790a126c205ac3eb817b2142062435080d30f4a157425884bb0c720d6c21882dd070602d437d859704563034182871102f905ae35081530f4a022407d90a126c218e43ab850109ca005413441538a0a03ec25884bb01121ac40a98589071242848ae816a82a71a8435986b10a02141407d84b1097602242be822f2142054c11a845882a7054c16e42358a0a14042a2822b09b617f4217801104d108be07d80890711054e1ef815281f712c4044863907b21eb4280822f01f61f3c3ab86b10d420fb416b9361046a52dc141838509be4574713423583625394272422f8a0a1eb41ec84b10112034c67794330d420b5c9b088af2aee05ec0c2838481f7140428287ad07b212c425d80890d621a841f682d701f6162461a8c59036252dc1c2816b0116434207dc08905ae0fb435086b10a0214143d683d90962151c2a2822b01f61414280854509b64d842f9915d08b103ee1a5822301f609a20e9d193068a24320b5c24b2c664bac71394430b7a55da05ac3dd28da11d423983490169039609c81cf0a96140a044c6b10d6603940b1808904960dec1bf86a105ba0b7c0b587d72c6648ac043808b1de905ae16f816326c2092cabb9433221d0226359808882a706940ce808b02d5022607281630a021334282855d06f612ec31c815309b616240448d89097618e4044817b01a60dfc0c484b106b610c41af93a90efe1c44606817da79a08d479d8f9d28f62b2c1e887030b3e22c4452817d03a62b4c562930515a9074e0e983b30a7e31320becb99174e4c145d441538c7203940b185050a020dfc0c484bb061210c435082dd05be4d840a981a5033a022c0b58757064606c4272907f059604840698f3b1f3a466c382898282d7557c2718a3282a7058c280837b25d611641a682d321061b6c044871f1c1a1b2a072c6b10d6605ac736845907ba05f40b3850101ca12c425d863908621a84363822f030a0b7473683dd02ce14142be858703a20d6c190835f27ca588c1679395113e054c79d8f9d16ee51ec5f09097032233d20a9c1531e763e740c88edd196e25ea117c4590a0a15f4280834d2aee3334a9b417d865a18e4117816b1cda116425d80890a0a0394350855d0f4a1cc425884310eb228643bf871f02fa0ffc2e1833501a60c241ad832127ca588c1528f3b1f3a100c06180c50df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5603c83770529239654c88e180ee29d23d8c5752ca62a7a3c4ca9d081e4e02250c7b10f12064c4708aa309762a842508a9a91c31ec43c48a9b0ef219b43cc88e11542488c47b8575154a2a7c3299299270d23863d887891536064c250c4a112a11ed6070823f11c11ec63da8aa3138251fc2578a9b0cda12f44a8823f01c21ec455292cb152e23861ba95350ffb527442d87e1111a529408347b1938251fc2578a9b0f6a2a8c3cc866d0ca61a5447188e52532217454f95350f611ed64e084bb28fd1e263c3884b0f111ec698b8a968f4f12bc54d4789953a12bc381c5231541154e54d89c10e06154c5504703895e552454c852715391b1e9fa8a908aa7270454d87870a5a2a6442583008943091c070853113821e6c33687870a462a748fe938109b6103c54f855f09410bae547868b1535020e53a879b0b3a064c12a8951048e154c55187ad01062a942b5859f07e622c416b837d238a1e22041c55315461eb412a917d010615742af8a9f20de0b5c5478a750b3a2a4c11986c704ea0bac180c52315390bae5498a910326034c26e84db249203a49298a9506020bac7a245538326254453a86130e062a94041855d0abe2a7c2918721153a136c9ba951301d2155c2a991a315261e1c113920922da0b4c54740838f36064c4a882470b3e22dc46b88b1238a167453a80831ea22a8ca7382d706fa1e265478a930f121b1a041c64522fa2a441b6879b03262544123859f116247143d494e706fa2a4c2968a9901062a8c16b8a8f0f1323842588a9a810722dc46b879b0c264a7c041852315361b4454e928f10951d6e032805e8e0725442b58795048e167c45b88d70ca63d4453a44c18e62095412b84c1152e59ac55046d58c6e289231fd4b70709180e3cd879916d904560c981f902290a7e317829e8be71b943ab45b9a3724cc22a6c09700bd13862fa844d09c114762bc92a48a2315d426d8ce50b4a1dfca6e42c986265042143c2c9050e4d8a210d2e113be0ebe042837087571a8c2e84093802a006c04943a986fe025a1b8c2350dca503a1b4c4250a39090e220824285ff199c2c284ca848710cc78a42358d5609c426591f9045f097435584208447323ca9941e3847203040f141d38cb21e22099cadd01ce2a9a08fcb9f0b7103b607681190406161c0768119023e42941bc82dd28a6070c0df949b18b2093488781d103260c848f6813303a602143d8931f0692521c11187fd03e904ce076811918b2514c0e1811f06f20b7485291ed064206fca4d824d24ba443c0c9813303a70a1c71793e5295104ce0c980850f624c7c1a4948703ea2e741d5411f81da04641018c59049a49740c9838705aa0d0c08f832123da0b6c2c3945303a204cc0e984310966472c111c1f51f3a2ddc79d41d3832602142a6956c8267514c101855d038604cc25991cb075d04ce04286db026614441b885f312ca01e479441338f4e2c0a08fc0ed02324292076c13306f20b74190822303a6542c099811901da064c1b4837918ba1d7c2ae808523da047c11782350966090c0fa8acb0752456456c424382560b648f88464846b021426182350eb607d211ac4a31f2e3422118d3b321c108be90c923f0e46089414394830eb1088e0e98133023203b43af836903260c848f6811f045e12cc1118101294d088e0c983790aba0d6c04283472c02088cacc82d9048607d2117c193276d04ce0e9875f0aba542c1b48193070e096416a87a90f9e0bfc3ab87590232043c0998adb23da08c421884b306be0ebc11a8a2d203e3d24159822f208508d604281f51e763e746988b7707662cf411a8b10875f2bd4873900d0c0623e41d789828c0723e41b8c603130508c68f6875915b608c41b88a2d20190dc60c9956c8463021436386db246a260c118900d0be6180c03c896484630dc436a41d386d20c848f681d306f20b5416d81190e061ed41188969203e18fc5164969810a32c42988c4a846347b40c982310d191ed68f681930f6908c6118845891f3064c042861316bd1ed622c8231294d144680f85111e911c0e8f687028c7f422c678890d0b1223c22a6c63f145a305c80f41d3a3da0c841b48193010a0e1c3d882dd0232043c08f87030966153408088f912ee074c0958a2d12d2407c2468f4883a73d0c3da88f1059a2b3c0e9858892ef064c34648f98326529a2a6c2dd010a1ec40c98387068e0e4c1118d450a9a23c2381c19318b50da61b4870302320b541bc84bd096e064c042833706420b6c47c8c1712ca2b4c394890d06be2e744f18ec912ed2b4e8708f85018a25ea4b2cb910db62dd45818275205123e625e8337010a23e4a998d73056a428c0ec897b21fa110479448f9897a0cdc4b295330ffa45e4a3b8ad28f4f064c29989d88e070da408c8193070e12f425b8085066e0c843d388f90202507490a8eb71d1238443818de291f35804af788f912cb485475b8e891c2225946f147a78f4e305c870870521c934c659d8b5b163253bc5b34d0983264eba67acf052196110c8714ccd8b6a11da647cad90c2228da63ad219121a16222a2c5050a024d842c4854509b64f1262dd547275d1e2632b8c748687526c3c4949b09b102c61a180b10445312e0c980851fe52b4e25e8d949593541c5d643a98752312c56483a715a5312e1d983bf189531362828501288615f444f866b09c9) (ReplayFast.packedGroup 6 0x29b62b58a6c8ef32f748fa4423872232cca58877908450e466d282e6837706ec1c84a9183aa2e0c8be8ba4951f161466c47198e320bc49b941598bb20a9c0ac478b88a60cda34ec1ad0f16508a1d3c24b1d86443c85e91fa82cb059434e83a694eb092c0ff820323f6029c0de802f21750e9e6048b8d074e2ff234ec7310d3a0ed41e08bf68f17064c3c54a2d88aa56ca512c55f0aca2dba31fc19305aa1f3c31f957886c704741b1805e9383269423249838b9e1b622cacba71fdd04de2ca813692ef18dc6e64969851216f42854951832646543d787ab05cd23e622e92b911cb46e494f48e1845a307c6d6802f25d5223e2b3924490bb3bcc28b434186420d043dc484983b2020a409c35b00bd1ed608e84512b811e9e381917a8f1700bca30475b80aa35e211ac1d119f1008e11a915d00450be60199174846b08d4011c02300bd08d608e875b1ece08d484a9069056a00cc011878b244a023c029835105f2417a3c5c0231a791d6e08c878b046b008c05ad44700bd008e3ad9069065a3f4401194471dd649d47b381d923da108481882af016a080c83b823528a6556c7c6475ba5c2008e011875b23e5008e01190948eb71d6c8f690768eb70cb47e890690f4e3d9c0ec909506121d6c77585cd0f6306442208d9e8f4f04643c5d09523da41dc01c80d1015611fc844415b98be056c04a475ba12a00cc6e5802302220344381cdb92341008e0118f668d8f30d43c780948d3704741d4465f8cbe3cac21f8f128cbf110422290fe8cbb19741e483c3163d197653c83bd14fd130e251845889831ddc9474229845256b225cc7230eb912867e4847f1f8d108e67482e0880700bc08985fa82ab08040df8154834f069c89443df8ce61ed21cbc57f07fd00c601881aa86d708e405f928a86c7064c1c44301823a017a17dc5710ada2f4a09bc397026d0bde2db85b3283d0a9e3d285d30e9a197434d8dd7054d0bae08e822180665702044c0850111071e26c8be0835336fc02f41398b4a1eac26340f385f6130a041c4a11382064c04182e714ea04e40418a97016a12844e0819312a203cc55087a3258a2a6c20188f88273020c1b98a9681e7020c54b80b5094227040c9895111ee12d4552950d1535020e25089c114ea020c54c852d154223dc6b89317154a157454f87910e26149c54e80f31546194caac88db11921d0c36b86c681e729d425089c1096a0b5c54d8a8f08ba126c549837d1625020e25089c101062a9447b8138810712844e0836314ea2a8c25089c10106194c5508f51262e238c2578a9f25322a6a05ac4a11382064c4a880b5154223dc55280f3262e29d454f8077153212ec2578aa316562a6a079c4a1138202d455088f7154a2a5c3cb819312a2091403280f3035a0d6c53a807707d62a6442c84bb11ae204c55140b5816a0c02079c0b5153a1c0c25089c10326254447284a1138223dc552875b06b6058c54884bb154606a436b80f283532a8c25089c111ee2a940c989511ae22a5c25782450aa62a6a079c4a1138223dc55287b10f4d02d603284a11382064c4708a9901e62a8c05a8e83035213c4277808900bd06a625089c111c22a6405a93810efe05ecb3193431f2e03cc55184bb154248b403281a9035a09541c18a9706b60bac1e8855d276a197c6ae40b591c22a6425089c101e62a8c25d8aa102f601940c98951081e107c54d80b5035206b412a835b152e29d46cd83d110b61f8444693c9090a381205ac8e1153212844e080f3154612ec550817b245a01940c982eb02c62a4405a91bf237a088454b80d306d61304552865f07a2111c2ae82f6816b12844e081631522238454c841f153603cc55184bb15421e6c0bd885d152e02d41ef878b07ba0f6c547939115262a54556867910922a7a05ac85d152e12844e081a106b6058c54888e1153203cc55184bb154205ec91684dd0326363c05a9253154a12e4b3540b583420584211841f0326111c04484f109ee47f4478877f038e02d242ec4a11382238454c80f315460d8e25d813981062a82079c8e1153212844e084dd00ca064c4a8885d0efe1e2c37d8a9306c646f49e6913301e62a6c09c840f1aee221446c929f14e904e64708a9910ba1dfc3c586fb15260d8c25089c100ca4f3426e91bd226603cc0c9868f1d0613ac9e884c881e712844e0817b05d6107c0799663095a3a0c8af8ded073a04e21b1c799094227040bd819312a2095412b8a9715420d8c1e8964510b621643f0888f1536107cb31855f153d223e46b84a11382064c4a893c9091e4f0a42ec8e1153212844e0817b00ca064c4a8918f27022a6c2078d77111e21744b481a9035a09541ad9645152d25a625089c12702103c0c9895111c22a640bd918f153635dc44288b127222a7c0b18a9112d22a9447b8cbf154125a636b965291c312844e0819311c225424b2c45d257123e62588a989027194c7a84789881e145a250c4a128fd19b635c81231bcd12862998a99094212ec55145538ce65992250c533153212f44a884af1536414453a42eb89422a64175853313810bae2508a990a5a149c5508a9d05d6546c55142eb89422a6433687872aca238c44688f912a20bac4e085530a4e1e246bb42eb91f2254433684a11532559447187e100ea08fc409918101be0baa47cc66d09422a64ab288dd0c22064c4e0881714ea)) (q (ReplayFast.packedGroup 6 0x20bc414882d08b6118422e888d1046322c980965115ca08dc3938c9329a206cc401852b02da2a6235dcbb90d762b942c28667182e3a9c90e8f030dbf322c15792f08d77031474c83c507660f2ca958c5719261b942c08c6c8d07046483c84ef0326021429989ed0c2e064c0428a050f5e1924062919513a91926965863f810a199c5168fa68b83199c08f8fa68b5f0abc04142318326021458d8b7b17ce285430b80791d4a08c406286670b0a2aaa28bc8170c220a52277c0f3095341e408e805f07de02142778667096e043c16a825903260f649d784a90a1f1f948a980ec89df12dc0c984ef275d12a61c28f97280612a409b44efa0f213bc12c9217023a0f643f2915301da18fa277c259242e1ea40c9808507b2506438585dd0b821a0c3198637282e13bc3e9850f0dca47b4a3c850089df1774042870b2832170412c92170f52351c97044238fca1d7a1eeccb322a630d2118cf2929923a9484582b504610c6630a86571e5104060808384819303240f691391b2d0bce3cc9648853b0f7437d826e82ef1d8c56a40d78b82035c319875c828b0cdc21884231f3e0a747b18177028a13d42798f3d1f52525c1798f9508963a9418a8f8285e7172c093826507f6013468b8509113222544488f4b05e61fc44748335120a55c475286491c8216c20a2c423080a450400286451dca14947ca8ea5028a3ea427784fe853b0cdc14e83190a2e455a18cc4f31f521cf47c1429d866e45542118f9f0a2e13d42798f3d1f5204942e586b70a12135c44888e92ae20c6414e8f728a2f108c32285251d4a145c0a2c4f91e7a00940a2451789fe0c9c8fa44ef8e12475c7b9442389de139c2768f3d1f463ea439d85cb0a4a3a940128191084613b414e8fa90e123dca211cfa91e7a3d8ca4b83288807012421d8418828b13cc2ef84ed1f46259c9ef81250a123a940c886f30abe15b426a9355028905de35c86bb1f5213b47cf4005800a11fc241817723da43e2194c1230d7249520bbc005090e11fc0bb8f8f045a3fb415fc119152508b6002847f090e3e3c6a7800508fe121c7c790c706520afc8bf904b056200e413c90ff0e7a034c3669433045a100c78782c10845100e06990ab027a01940c78587035a281a15fc0390b16431c8bf904b056243fc1cc82bf20e50e6618d81230d7220ca1a6c32112290ca623f848702323e3a18ac1250636501c14d417782ee001214ec32123e905de243942b066e149427384f50862111c7528f9f1e7a3e5409285091cae1fa4a398904800b00147cc848f221a19141a684f5000a3e64247910d0c8a0d347fb85251e360cdc2738447221616bc88140059ca6001487983f50b9a122488683991fee00b428b8193007245fc82a862f155a05dc18a8f1b23f64f8443091610652087489b817901360a7415e840324d6409a201c263008e1ecc09182bf21090ca60c980391ca61b3218ac039032606247298de5033a0694889832921a607440f8831b080610c46cf417783260e647fb81890b9a06b485986df035605dc06981d121a60c546cf843105f11b7e0c980391ca6087436645558d42132a28bc11901a6046400290f3091244341cc8ff70b9a394c0e881f103ee434c28b911306361ec45968f1a8a2f434c28b84e92215145e72981250a2e3c6c0488de5086242cc18a92668a2f11040c895b4800b00147fb84f5221a13e4889873b09de442c20283371526450c2928447097a3c6c88185090a2e06548eb90b28a2f064c322855514e2298c91885168aab064c01d86450ebe2caa002c03b080a191409e8cf903a22c448868337228614942238f1b22060644024855522261cec3af8a75000a1b7c25d84af097a35c45398a5f129a292438492b6800b10c4595853514e2227445184bb095e12f46b8886b0fe229cc52f894d1492106c00286770f412cae536855b14cd15560c89103066e443409e84ed0aaa442c6f98a750de6142428c855f14c12c4627984e72226442c8698337024a1adc18d829b11d223b444886af09ae24142848f1b0896440a556c2b121a528b66258193010a4eaa0ddc71b0375045616f8114803b005400e46f388761bca2a7c11d145911462278aac83531f940d4405980b240e21b4c6f706d103ee11e80fa816702cc2a742eb88a20baa4efc3f91e0d0f6e04289de82e3091c0b841c587b6071250cc7a51431198e16f8d8e80db02144ef806d247e198a57ac9d90326257a396c5cd2ae61cb256dc2111f1522ee12b85750b49078e07081b708ba078c3fa8885114a127c3b588ba95b330544c58ab11706467c60741cd839a020c060895e95a708dc11c823b127d2b2eae38b5a953f1e6c3ce8c66953b05449c442a9a3da2a74154900323da2a7c7f845f78bae17da556c4a328910aa615492751e810aa62ee91ed1fe20aa424086650c6e3fea17fc2ff19f12a9607e84ca9547047426342a98d560aa2550c0ab005e40440489137113d0aa680191ed1fe20aa454fc48d1e810aa68f68a9c8393021447382a905560b5c04a8087034a06740e445258bc64f7a160d1a50b660464292805525ce0b0400b80d2953b00e408c96131ff649d4801847f1fe12a6e0558039231120f631c883c953301249fd93dc952f2a5c2b8856b15c52a5e9898c90812302449fc805100a6227a54ac20301052a4e069835182ce47ca0c0c18106a1) (q (ReplayFast.packedGroup 6 0x1b6439b87330dfe182c46087f510a607a41f28a7e852b350412c4209865a082c69982091d5a096608887a6846716c4463898284130cbc19682a923da3ef410591a50b66469c10285cb0412122415e8fc10cae04642218d3310163eb44068059113e034a104c32d23da3ef410591a7040a110c1fa832f05520c847db86b904ca172c104828f0bd608c407e82e10d1e38f432688cc8463009c22186571b5d082e322836705620ad47984209865a3eb416e837905b508167f182b11f8505b677b82b11d99043e75f8ee91e5a32dc78841018792020a073d1ed00f23fac087807906020fbc03884b3023a0b5412c8193010a0f6422c94b504d209ac00885b329f610bc09b810080f301c425984bd05aa064c042820900f22db464f8bef14de0c041bc8843188d01e608e82330f32082403c8071096612f408e82d5032605b4073805e82db27ac52d8a132922195c98540e786b6082403c8071096612f416a816d162e2d6c58c8b3101ce195c0b7903711ba238c46c8841111a47144459333058a0ba45b38299121a2cea0b6c0790cae0b5403884bd096601e4104820b0dd605bc1ea835b0f3202141ec8f51040a237446c86d1108205b44458be905d2164c33988c10e220a545ed839d27060f6c6648230852b0f4c38d8bf117da542c7bb420b987a2f5c339929f01ce238c46c888d238a4ccc1628c43052e0a64a1d8c2e841314c416a8071096601e414a957906f208243cd811903260bcc161820b047a0bec33982c711c62364446849f08b60c6417e89db22a6560c99995cf13d10c6650489c526664b7c51842fd82da040c4e142fb941a28bc4f28657235d0bce45888b711ae0b1c5068a2f02da2792163c6730cae40da161c7a9010a478c2ae95bb0dca177417e420986b61e6c0c9808505e614c44f68a15146a0b1c33c86eb04ea126c51e929308b6117414c882f14d60b0c45c92df041247942cf42f3832602142988a5c852b14c403c80710966046416a8193010a312c14a835505e627b44ed89e513de2c5c4808bf311c6560c94c912513d10bce1638f5111c6236445c888d0c26064c1798a17141a56dc9c68a111746270a179d1c502da28bc999932f14620a5ca1d42c78326021450a8a5d146a0d9413a849b252611744158a6b10822434174833a852b0a5403880850cce12cc25e811d05aa0f6402f83ef06f208c42298cc90be2368c3f28544852b01c404286670232047412c83d900be0fbc11884531b461f942eb8501040607ec31085470e5d08c608e850e826715b4041407985aa01c425980792af20de411884bd010a52cc16a8071096601e4abc8379046212f441d87990a62184c5bc8b93026646c2118c193010a03f457a8a0513fa27c44fa929f026705b446c407980e212cc08c8193010a03f4099807915ea28144fe8a070c2656dc5d18a0080f301e403884bd0966047416a823104670de402f416da38a20fc483407980e2021425e8078826701c425e84b3023a0b54041805f06f205b40998231846214c45bc8bbf17a62e4c58580e70f2246ba118c193010a1ffa0b6c2fb032602145018a0513fa28b411e90908267021403cc531196101c61188071095241e4277813302da08cc03c867505e623648e288dd1082241c08e8119102e0a54471888d0f5e064c0428657058e199c31f831906ee0d0c5178a5f2c42287c1e390e08687238c446834286ef03144e6834388764c02163c4ef04b24c9203cc119023a0b540c98085058e283403c8ea506320314333858515510b1e08c82d503264a7c46e8817052a59044e180c50c9108ce09982d5032608cc29989f0846704cc2548193046614cc4fe4233846204cc038819311ca4c04207940901ce4a7c41388dd04ea145c4fa8f9713fd08c609980fd046214cc57a423185aa12a40388b17026613bc08c956511c6236444691c5046208cc16387af150616141ee8b5d25462cda163d32f26660a5c14c82c714fa594459c42c78f5e04641ee943b150d08ce3d782d5232a29da118c4ef02da046483c8259010a031499285c082db04cc3088070826701c427784a905aa0214099816d0db60b1c32b80c50ce608c458a888f206e08cc47188d9111a4714998932f08b60a6459a85750d3108c6038861302db01c408e907909520b54118881302d908c6002865708b62ec45818b750b724a7a0b6c13300e20464277907909520b540c9869311ba238c46c8841111a47140b68bb113f62c0c5ba852b120e4ccc5d98b9126ea2ed20b6c085018a3dcc7d394190cce17743f290a8826713bc965807120f212a416a8193010a199c60b879902da2b74041897b154e272c540813315ce0ddc8d792a32b6e42e45618ac715c20de49b1943a82db01c43cc80850232043c2778c170cce1ebc83c84a905aa09640b68231058e19cc34a88e3111a0d0c3098b1486874ccc28e8232858f184c5a5423394ae2d3a118c3d90d2642e4471888d243a08c45d894e316e908c68708fa7055e415c8a9834282db0d6c659407182320474277907909520b5404282310d062ee463e807102da2b942c28667182e3e9c90e86df21c105b60428bb916a61ebc16a825903a203147c183c50796304c6498e5f187608cc777407185aa047408c907909de08c404284a90d0631f407386790b26064c5298bb9125a2d4c49583d70d7601c414782c7029a) (ReplayFast.packedGroup 6 0x2562e781230d72344a047c0f5012a00cc13685b723da39b4923832f065a1a6c08e808f19de067404a83ed07b204745ab8089023a023c0298e7505c233a43c38c0d29510676019826d23da47540368321065e0a9207ac0f5006609b42da91ed1cda491c0368321065e0cb40c9837f033a069416f82231b5a0b1c11482fd24ae239c15581c9121a1b1c9de81832a510bf611182dd0d0233a4044809284530dfc11191ed065e022411441c985be495c0e442c785ba1a040c9803305be36b413691ed248e4754218809319d20a961628f9d0e0a0e6a07ac03304da16d48f68e6d248e4754036800d06420cbc18482c70312064c1bf819d034a0a9445782df04460b746d680f4858f00cc13685b723da39b492391d500da0034190832f065a025416383d907da047417d88af011e39d45ab80430602438c86590cf0c620bf2180c3010e0a4332180c30106331c148634301915e00b4203886110d60bf480e9065231a14ac3bd42fd8bd2106c28394a885f7047415242c78066015ca2a40f581ea431c38290ca81eb1a046cf922f03a2048409180f519d23d640e48182854b10c4ae08e8c84530214019826d0b6a39b4923806d065e45d41d4809700a20b7c6da839126e24ef49cf422385ce064c04a406f9e0a3bdc65b8eda80db088c2ee800d06420cbc1968371010a0f6c628806d23da01bc93a944705be039c0088465134a57541018ebb054a08a477b8e9909163bfa152cecd1d26122c769422981062b3c15787311d363a546868ea884470dc493a85dd18a20f6c0428223065a080c114806f2baa039c00889c0844747b41118639084202142ee80e700de00443328c51065a0b7c23289a50c660214427866684470ebc93a806f00220c842ee8421054a0b1c8f6806506e2199431b85d10d0e0b7c0738465134a575411142c7a3da1774197832d08420b1c037801106e21a1c16f80e708ca2694aea8504858f108493a91ed0bba0034190832f0612021435282a503060b1c394956705f654c4548837f07660b6a163c6451ef23e1c7ac8f830b921dec35c8cb7031206341028791278e0b1a179c6cf2a490b6eaf48956858f18e4af3899c858717740adc6371cc901e62e382f2809f385c6cb86cc801b01e4197832d001a013c0ad82a880f317740378041058618e46288193010a0b7c210801324ea013c197832d055212cc03c8e0308ca0e1c1a495d50e0a28da161c2df084249d42ee832d0586080c1b8808503263144073838708ca0d24aea42c3865a0c8402782c30bba49d403780110026010421082c7065e0b6a152d23f290a0a9217dc99d2a622cd41bf8a3885e71cfc10242db85520c241b886ab00f201b433395310e623f147598fdb1fc61ae42e48204858f0b7c2188eb706e21aac03c8e1d11a6064c036838708ca0d24aea820304450b0e027800d065e0cb4154944702b71c1480040a9a08e4692027ccc720f20cbc02784530111013e196800d009e4e8475f404f801a0cb42eb92371f6a18842fa85e519920cbc1908fcf06123fd42188fe5009e114c7f7404f809e0fdc15486b904ca173c8b38d4b10c221947fe886b1012231c20c845f0db212647fc873f08e6150c7ff400d81aa12341968321001a3ccc19782a902b602a407b8f3081530c8416280a881ab03548f680a902b60cbc19682a906420b0c162cded121a4822161c0f71f790356196832123da3f1a054c00d065a19148f68f3a80b3175cb25400da856469c54d8039065e0cb4154815b0e7a01642e583210612001425082650d720034054917f234a035404285b503a233741c5933f079a2c3c4918bd5109a191c304400d8d72172c18482c31fd23ef4824838d001a493446886072be50b0e23f80f71f7d00368b088310d720032119c0392565056e196815b04662a6c7ef42958c82578c66e4233865a47b423f8fda8463015c225917482b70cb40ad820ba3da3f6a0adc32d04110166197832d0552172c190830902b63f1413286b923da3f6c1fa80591fc647542eb8eb30d62459c4308865118e188436c85e50c9620220b4c625013302243104059865a056c19782a91a8201640b48eb3183a16d4105809919b9082e196815b23da3f6c104c48d1e6d05a61438fb123da3f6c2e5823101fa45fc0618f3682b70164197832d0552172c1908309056a1cf48f682df050e056c7d98f391f8e36ac8d391a50d720af47f685b519ba026475a94990f7a20420adc059050e0b7c15a832f065a0aa42e5832102b61ae40b4415b80b20a1c16f832f065a0aa415a85cb0642056c0b4cf331f5e36ac8d391a5057a3f342da8cdd01323abc2218168840b1b6492d88ea82b70cb40ad832f05521cf42e583090db223b4433916682b70ad402c832d02b608148ea91a71d1d081616f832d1d7a3cf40888703234a02646e3415b80b20a1c197832d05521cf415a830902b63cbc2f5826507ea172c36c88e90c9a20220adc059050e0b7c197832d05521cf42e58309234a02a42da82ab01323aac2f5815b0c5a2a6c75c415b84ca0fd411940999b560b2c1968111013207040ad8db503ee2cb202cc32d041602e419782a90b960c84184835b23da469c8d282050b66082413182b10c5e350c69f8fdb1f8a35041fa86b9052a3acc2448fe111d6218443288090bd617a47d88fdd101a016440e889f06f2231c2f386b90b96)))) (q (q (ReplayFast.packedGroup 6 0x26419b80ed00123bdc037848d1d320a5423f8efa80df03b4004808f1d9618bc04c83371dee0cbc782800d01c6122477f806d04520c84246847f1d323bec01c810f1dfa4acc7828ef707ea1ae4662826503a207dc0f8806f11561fa44488809061a1794283841325223be2087c039011e002404c83371dee03b419784891dfe331419683a9046500260768099066e0034071808f065e00240878f1308fe3c7c2468a9b1d51043e19b83090b961cf48c88d0d01ee04840e88e93007211fc9598ed0801303b404c8337001a038c047806d06420cbc196810f02d2172c39e816d1a1a00247868203054905b60e8839d1d7505a68c38f12821f03b404c8337011e0cbc0878f1302d212347544169811e0cbc0768099066e0c84054917f073a469c042933f0cbe305a087c0ed01c60c2435c85cb0e7a043c47486d8821f03b404c833701c6023c036800d10622244164838b0152043c74d8de1075e3c2a087c48d08fe3a7c6f683010a6e456c75040ed81320cdc071808f00da00341978f2d1e063c440768ed702d23434455873f0fd23c94418889105920e2c054867d1bda0c0429b915b1e4103b6197806d011e3cb40068099066e3c4407186b91e060c241c6819d05923a9c41b883100721abc47488ab130607441e5839925663c7204cc06d011e026408780ed1e5105a60e881d9073a3a9a087c32f00da023c04c87051e5903b6076806d011e02647818431001a038c0918321065e0cb418491a71d4e00a40ec814b021e1fa4273844911223c840268f1681db01b404780991e060cbc218800d06420cb479281dd23da043a04cd1ed065e023c0768f050b96038c35c843104ca00341848ef707ea330c3bd886110d2219444887f1118e0dc42eb852b061a3bf40b48ecb0c5e20242f2809882d3023c77b84891dfe01b48d383ae81db10c4071808f001a0cb418480ed02d21ae42e5873d05e605b41c381211d350ebe180867c870f1cf42e586b90862139c75d80f70db2048433688e91d263a8c000848310d63a7c229844702563a94a068e9c82db0c24006843102d2038c35c873d05e603b4047838703a207741ce816d09ce03dc76942f3805a0bca0b6c39d1d9a05b41cc82331e110e1e0b4843101c6003465b942b00131cf42e580e3011e01b40068321061203dc76691a7052a00220b4c0ed001a038c047832f02d250ac01c8f13070e07440ee8f2708fe3c7c055854308ea12cc067439d807237221c3cf130b9a10c4091830924cd05a6754816909ce123478941699d52123c79341218052076433640ed886203b48f6832f011e0c84aba800d01c6048c0368309115e048439e8f13005a101c9338861076e5112090c32f011e0c84aba800d01c6048c18481211e263c8c016840710c220c444882f519d60e3429b8ed908fe37b478f4121865e023c190957501c6003418480f70db2206c476838b10ce330c7858ecd1bc202a474d40ed865e023c19095750862003418491ed02421cf40764121801a038c091808f065e0c2478985cd24ce07648d38ea881db172c36c88ed10ce330c7858de1234e3a6a071c08f064203b403680e3234e2e62076c0ed01c610c419083370bae10c4220843b1f9503b68f6812101da038c19091a7264d04860068321065e008c07680e30bae0c242028121070e0e742fa8168873b36c46d980250b96101c43288a110c221ac8318049082e4f6c33b85ad0bda122417987370e6623140c887b10a6a22e439682390b3d0e1e0068321065e008c01280ed0b96101c430812110d6038c184873d05e616b41c393db091a469c7ae4387845a038a1bbc5f5089a1892090c0e3024208b62fa844d26950486190832f0046003401280ed0b96101c43487f101c60c240c887b1120a1cb493192d7024208b41bb91a71eb10dde24680ec845b03f42838321065e008c00680ed0b96101c430886b080a0c2439e81dd03b20bcc2d686b5045a3d7c7b08f5d09ca10642ba8499062b03cc04484c88603150c6f6422da34e038a076c06d064203b48f6907481db0c8419780230b9e0034047806d06423ba407183090f62469c18040e386420cbc011806d01c61c1484940e3873a0ddc190832f0046023c00680ed0082178c20684e7088e08b477195751dbe049414d850901c508b6076837709ce0c841978023073a00343828315211903b6190832f073a0ddc047806d001a0cb418483871dce3714839802501da08b42468f62845b3714011873d0b9600e411680ab019e07441d48ce121190ea60fb80ab0a864fbc83f85bf18990e76190832f073a008a1bbc321065e008c1bb839d8e0a41921bbc30906420034036808f065e008c3828376870f0c84197870500450dde84790931dce172c0ee87b123da41ca1b8c831012a08643828f008433048c4824045836a1d2497787c9121658ec022821886530644012832886cf2f64164436590620b2214fc2b1071a028c14f43438246099441c800f1976012419a881d217d0cee1c580a88603419c0ec8f64854b0a94184873b0cda41847ad82b5010500261328d0d0cda1ae400480250db23c447848f0f118e03dc3168ecd0b6217ac1438ec485fb3dc45aa4061824a0182163c6b924dd0a960148025005a3a6a114c5cb0b9e43220e4c23b172d06968668705219d06760ec802902461ae41c691df029503d607b839921e9) (ReplayFast.packedGroup 6 0x1bc759915d1b7e023c055406f80de3f94104806500f2017a055c2a90e0e3f4a054c00d00bd01be03794471d65028e16f825880df47b47ed806500de017a04fc63715ad026e0c18193139603144fd409987722e0c5ff83bf1561025616e80e705c10136026905b055e3eaa040ca8b017e2c32037c06f25c101ee2b3901480f300248f9406d8d020b9202cc5e3228d013e569954d1b0d011e4bb84b11c050116023804f038201149ca9153001247cc1358c59186a514c17b8390809f003402c9075009e440438290fc80b30164022904d219200241c691f316fe0abc7c84047a2a6011482690c90012011a027c009009d01668a98fef2192002418787e320ea013e2c5801528d1011e8f98f910b2a16ba022c00923e6432400690fd050e45748a9826926ca408c7888fef0b2a00843f18047051e1114306404180124572006cfeb00130c2400680e30246002402080450102013c1db82c9106e1abc482404f80de0164022800d00120094071806d009e47b48768191286e01e403d8f90809f47b402791a7001201241fb806f00b2003401280e302460994036832106120b8c7c89025013e0b1487a4081a3da01bc02c804f008a01040068009004a038c091826500da0c841968309234e16547c88081058a0a1c87a902307f2027c02382e2810341341c68367055e469c5ac406f80820114036808f009e175c02c8405061200340718009004a0204218806f0c4902062e78d1c80df17d4a5e4059861200340718009008a172c020873d0651013e07180450082003400480250612013c02c85cb0e7a08d43364069810a064c4f64059809e50ac0278039008a038c036800d065e22bc03780690136016416488370d5e0c2a02cc04f01c6011435c8041001201b4006830907160e340549057088601641db8cb680d30114006804100120094071812304ca01b41848081012a011c034883119760b2419a838d0676414c40e900880d300943f48861029201a4661409587ea048c13287b30f761fa44748835012902061fa8049086e5092037c00d008a038c0278079059220c4036832f115e0104004830900dd01e602080e300da0e2c1c680a9209901be01c86b9004a048c3f488e902961b640e883cb073a413495980f4809f038c02286b900820034004802502460994047806d065e0c248f688af009e01bc0ec807921fa06740a5904d0fd221ac03d90ed07ee01242f48de905c6202424c8467025643d203dc00d008207640228009004a038c091826500da0c240ce82c70296413419a87ed27e6207487a902307f2027c02387ba80f301bc0ec812324ce067474484431c524fcc82b406f8d7200940918fa71f22110c03c9267080e01640eb88610e724bbc1b2404f80da0cbc8f688af01c6011435c8041011e0034184873d009e35cc17987051f1d016622182f2809f1cf4090404d85620ad47ab4045801a00240c8804d008a010401280e3024601b4190832f061247b402780391536046487b946101a6413c0e8829f26ee050a027c1231f2607640a187e922c24d9c82782c51f390136022806d065e47b4880404580820034004802501c6048c036832f061210140228191088248bc0a485a90b4e22bc3f4886b10620bd41c6905b234e3e7409593f30932100c88440458012110400680e300120c242e681230c450106004800d01c6048c047806d065e0c2402090e523da432c2e6804519ea188a022c06d065e010487291ed2196469c2468f868083002402091ed008a1234026804f087642fa027c04d0862023c8f695330bea4d2a026c04123da01142468705218e175c1bb805908b60134184800d01c6002402091ed00da08a4022848d004a048c13290bf07ee012433682e303221cec04e9437218a06ec81d8301009d01668f68041224e0112026d1ed061200340718009008201142468025024609940268705218e4aec4188cbb120a175c01287eb0fda1f3403780bb0d62016491b85f5217e406c1fb87ba80df0cd4040807b04ee010caf29018809f0184861404d801a06440044045a3da0024036800d06420cbc19690c903221104770404180da01047c2942b00da01047038e0901c61ae40068009004a048c0478309219208a41fa804d21c251c410288eb196e1dec3c88861031a062c41882c90ae20112026c06d0082469c7c24041801a00240c8804d00820744071800d001200940918309257608b44188cbb066a1e2c2eb80250246099404c804f004a01bc3e887ed029102667bc8cc11ef5013e01c804e80df03f404292370c4e406c218807a809f033c9fb809b015657944ef901b0f6501368f680e3001a00240478309063254cc66188690fe20862020c09900821e2c8d38f788083172c0068009004a038c091832f0612013c02085e3081a111c336814b0e761fa4448870521b60694273804d21b1013e2e5806f0c5e026407186b9001a0024012812304ca0c2413c8f79218e00e454d90c107f2028c0769019068623bc40388ff0bca4314406804e81db0fe405193788133172c006800906121ec2037c00d00120c2403785cb001a002401280e302460c24336814b0e761fa4418889105920e2c04c80410bc6103438280ed0152410482184e7089240fc026903c81db178c020840d1f023e0c27384491efe01347bd40999ef202a481d406f8b961ec2004c08f0642)) (q (ReplayFast.packedGroup 6 0x2740248043042e00a407984a3094e123c70f854b08da15ec2478e1f0b2216342be80b319522bbc32980c1194e02144dc40b39c1e386cb05889310da147cafd83d91afa164402e834b2bca19ac712803327ba332a04ec217091e387c2ba8217008600a470d960b113220841ed8e151bda36746ee838b20fe123c70f85a30b42164c2c785910b061604185809d194a32545768653096a12dc1ee409d9bda3674958916304de36ec07b8df48053085c014848f1c3d00a61ed8e15042e163c2c68543060236741598bcb07b638541808d9d013a085c31782b30a864ac483f80430b9601242d085a3036213ac6a480290166128c25a8e0f0e0a38940bf85f71b760a0c6be417f9f2e05fc00487df1baa340c6c540b381660bd4289834a87bb03044de43db890e085a1ecc5930b2210721ebc487091a385210bc001042e38ac1dfc049066d085e0248001008600ac38284811cfe39641df8e431cc6085c6718e6b07a71104b0743bf8002010c2c8858d08665494430886510d622841dc853519c60eae0c49294842f164c2c78e630bea128c67184270882136c63c420d8b26164410688710e0a0f5c71f420d912a582c3828e668093085c000804923da38aa024c2170862010c2c98591041a0eac1df845308aa38fc66f8049082e21c444a84532c16399c273848f1ce50f362c8858d2c06357a1dfce2508ae02a21d5c447089a389210bc0430e0a085c01584310002010ca92886110d6123473f8e4308ae0ee4671421780021134106848d1cfd08363828042813f12347354001808608341d58431079a0efc10b800100561204047960f013e392a000c4310b26164468a960f2c1600040138893196a21b422784171a15085e021820d07560f3410b83d30c721c2467d43d38b26163c2c683d2842f0eac10b808f013d0f4e25e84b31932136c64b408f8b261634042808f096212ec06189b4842f1aac02183cd077e0eac21884810056199c6fd952510c245842ee86651cde18ac6d082af2406085c1c680831b8207649cd43cd8bb60eac021845307a6056c1e643d388a6111c21883d30e0a38fa1e9c5db27be164c2c883d327e20f5e20b804919bd0f4e43788792c3a1c142108da6879b1c1472a43bf875610c42c985910bba0efc22b844d1996383c024841710de21e43518e6f23563674b0e8e14877f010c3828e248757010c10682c3066e1c141df83ab1a3d0efe1df83ab1ca90efe24083ab1c490e5e73893a6851b460c9f8420d8232083210bc58f0b1a2a3a106c6ab051a02e43228cf90cce1dc42c7820d042e1d9c2c6858525be32ac8e189ba851b1aac2ea866701a60e5c173427b81e641ec2d082e2811f164c2c684bb09622efa021c0431d1617740ad8e5d24ea34ac24091ed1c61010e021808f1cba3b947188a9b0799065602b844f05f1023e047847f1c61023e43e80439c8e010c0478e85086a10f4718852519cd023eafb8e47008610c40478ce7086e0cdc718408fa29612347184043811e339c021914b0329010e0478ce707a636440198e8500860a346f7800904d1010e0478ce7077e21ac46583d31b2217bc74285c5008621d43e2827b0c320af4347809487a7023c673805507a5010e0478ce700860f4e2a781959c6206541e6c48d1a550efe01985930b22105c9f880431d0a115c8ba4195811e339c2c9859102262a4c154819510c221ac20b93f10086217c7424195805a1734203408f832a34ac047847f15363972047c5930b22012420b88711142163404741958b261644024841710e222842c6848d011f38c429a8191032a023c6f743b98b2616440248437082d0ebe71088bf17150ea600294c2874f046417f439d806e07e46e4439980220064896432182ba29d2071c2452b99022e12581932c62021c045832101c50d7676181bf074d090e1ae843f04850d761ae843b08723c3a1aec35d21d5048e11c8d92806305ec1258123006246f21cac65525390b7e1e2814100dd032616f80c881af0b7c06b439385be0ea21c3c2df0a150dde16f896886e30b7c550415985be0562048c2df012102be16f80ae815b0b7c056436785be23820e3c2df038d0a9e16f82a686cb0b7c42e41a785be069a058c2df016104de16f813686870b7c1c9433b85be16aa199c2df07290cbe16f8f74865b0b7c697432985be227a190c2df1b590c6616f8f6883df0b7c0f7430d85be521a185c2df28850bde16f863a85eb0b7ca36413585be04d2179c2df1a710b9616f87ee85c70b7c7f342c985be377a02ec2df00b90b1e16f8668854b0b7c6cb41b185be06c2063c2df018d016e16f805a853f0b7c5ab429585be2cb20a7c2df029d09e616f86a884ef0b7c319426f85be1d92132c2df0e01096616f86c884670b7c34f423185be17ea115c2df0b3508a616f859884330b7c137406b85be01aa105c2df045508266c686f4840b002497041f785ae52d20eed39109b656a20ebc0571af106eea02800907e506965dc80bf15c9067614082dc831b091433980e10ffa59120c5c30f06220aa20b6c2df0e0603320b4c0bf2791052e1ba83e282874654264412385be092c6cc401782f2005a090c6d10f9d043e3d588ba81eb128c2144035806a08c2076d34927a9038e1258abe81ab00248fa40cf8eaa4fb205dc009066502ae00492be811f03548fa406f841601bc75991d51fc6) (q (ReplayFast.packedGroup 6 0x45dc71580b31936194c64e41299a9204a425784bd0b26056c0ac895882b7164c06280c1130104a62c9858f0b1a04a464c8aeb0182136c4da8e1b023a581c665412989661634094895b02b3030c0414129896616340628dea813b02ac01285910b1a02740948aef192e12cc06089b88253164c2c884bd095e045e57480c11365027605580490b26163c2c8809d022e12bc2bc8c94822f163c2c8858d1946325c2bf84b11952199cb138ca6813b0124046809d1c3d02ae04680250b26163c2c8858d015632046418c77096e26a40608adf016715e40e1825103f902ae04680491a92009400085930b1e16442c680ab022e387c0ed8add15c62b8425b84b5090a123c70a8e2b08d617646bd87510e4202ca08bc0ab004a045c093c5930b1e15d45708c79096e03044d54117815602340248d49004a163457181d91be902ae2c7858d0156160c2be8c888157012401285930b1a387c0558127022e31ea093c0491c3e023401285930b1e09440fe81c318f2045e2518115890a3852055c0491c3e023401280010b26163c055858504a207f411381c318f212d432180f7891e38aa055c08d1c7200042c9858f0b1a322463d86c3038617841b48558813b15741014049811a000427982030002177c01293df0092111c22980f709e613b40558cb9199e335cb02809c815702ac03096071c6d02ae00085df0b1e16442c68d4d1abe35646ab80ab0252045443886b51a6a22b438685731a761cc419286e681ef000427980010bbe4f7c012800109da03da024c0010bbe4f7c27984ed009203de07b8d5903be01ba08ac5930b1e049c83e8d4d1dca12146a840f783b6336cb038e608093000427985df0b26163c2c8858d15ba2b8c56f8ae1009210947728d748167132c2638585094a0bcc56f409da7e202ac66f4025804a33b4046d1e10001010e27b8000804b010c68780251a0e023468c84891a4a010c68780010bb2056a048c63702b250d2046c0251a0e00b400084e91a2a57fc44a886500b2347c0678d250b9a4f8420380b31969016621f808c80870094683802d000211fc69280431a32033c2748d1f1a2a10fc2e492872bfd010e012847d1a0d009600084f309da177c68c8d15024a57fc44c87f10086343c2418d2527be32d401281912c0e052421884450612347c0ac925f2481010e00085df1dca4f7c65a80611a1500fe21a8029851a14e2000c02900b200fc67680011a4a0244021809d1a2a139c68c84831a1e3b94685870500c2347c8a58cb4813b00a402c803f19da010c0008d250b1e456c44888e90536340201fc02900b202440218705007e347a02cc043012201642738705013a024493980011cfe357c73984831caa3b9471f80612c32337a030c5910b1a064421d90810155016604e809124e6010c2c7811500b2357c7338025032203dc030405980ca02449398043088a08342238058822b02440bf8455125103de18493ea813b046404e40ab8b261644afc409d8ef2024605580910002045404e80f7022e1224b0a847d1cb1045e0488115013a02ac07b8037000239dc23f96131c9d04560148d0701562a4c07bc0910a0902ae04880290156046468340ab8232027601480011a4a122468c40918b1e16442c6809d012203dc08a8d490156064c0898ccb0322045c53484db14c5045e0c985930b1e12dc2ba8a58815702ac069809c822b13ac07bc0430002024471585cb013a386cb05889111d203dc6a48df50e7a55c41848115152503de02180911c36582c44888e9000238ac14d8df48157010c00080911c5637d439e80ab0562367404e811922fd02ae2c1858f0b1a2f2c2bf8bd28123024404e8043015606c407b803703f213ac9598cd31c96009c1e940f78362010c10b811719a603dc6a84217804e00b465c4117822e0214021870504ea583ca9288651142085c07b83cd1aae33249f74217842e32e213ac431088210cc66f8ccf094617d416c80c68157010c048809d036202ac66995f519721c1466f8217086210cc66784a309c20b6407985a300b5085e021802d0e0a337c661960f10c2335c435854327de47342da84a3199e0f6465e923b09623322055c043004e459c22080f710c2583c43583b90156085c6a887851aad085eafa962a8363010c000817f004e110407b847f2c1e585a0bfc0430e0a469c66f40ab9c6a57d46a64091813a00bc0558431012210fc219817f1caa1ed471a417f805e000423f8e7f0f6a390a048c113012240441b88951094e03ca055c09d0226519405580011ac605fc23f8d5082ff0274089802f20220e4c28040ab80860274089802f000216442c6813d005a330cb07870510ca228429a81890122115c73f8e6708fe39541c99010813b00a400080431a4a341c04e8ced08fe343c3828d1f0a02150c18092b120fe03dc0558cb481ef16442c691670322110443140ab8bae00a42c7845705d604740558d0b2be2396c6a9843319e60b4c61b8b4f04ea2f8a059c4331cc6342a04ec02909d634540148d010086582c44888e90052000469285cb0e7a55c418b8cfb07021c1468f4029842e12341df802880934e9c3bb851080530f6c02182170b9601242c785910b1a38540148e1b07f61adcb05889911262254410886d013a03cc2518e0f07b235f40598ded125e328c6ce851f0c5e45a42d882bd0bca0a12059c3db1c2a) (ReplayFast.packedGroup 6 0x2bec4b18b2716522774591419984aa05e46b6417f881e1d82085c19302f646f48fe81ab00ae1e34085415b8ad62d9a066c0f3012e1e344a880cc829f0de4a5b4129889e017a093c127088210fc7944127a1fa111478841179d9e3e5421d8ea4822b0144256410d84161c9418640f7976e020c5cd92f9177503d636086bf0451033e55c85231569031e05082e080e312f403840ab8dc2031c3d28587097202acadd93e88157161c06387a509720cac6fe8df30d8a4ce406b80ab019e0c6412583890191033e19280c9833a0d5a063c58705ce02ae362824f0f520fcc7118325265a0c1204fc74d0ea200dc13c85d904ee199204ec19305c100de01b8755260d00de35586bf0eaa02740f981ed006e027c08682a50192069ca0c86fc813f027427c86ab107a0bfa04ec1190d561d546f9875105ce093c1f982591b8618e41d3409183263442047c19b0332017a046c74d0ea20a9c197406189722df2024cc6f0a622902000c0010c51010e0008772807f268c0dc965718d6267c9c68d23116608449b6402b992226b45718c67176e1e5c014d38f042233fa005c77f010a50cc06985b3290a0b1c2cb95dd19d20b4c01b8dfc8003002c6a78000804b09549e6400b807e00a404e8025009200ac2c9858f0b2210cc02184d509a6002c2d49427082d010e0248029013a10cc012802b0b261644449889510da2194a1c8414807f00a404e8001011e13a402180491aae018401f843319ae399c22b80aa80530004046808f0052168c27485a10092009425182d920f6016c17184bb098a027c0008029011a128c047907b0b42168c16c805b05c612ec262804300920094048800100520234251808f20f616842d182d900b60b8c25d814f098a10c42288049004a581c2468ce2813b012404e808d0052009400080ab09761b542468e42815700a404785a1004a4654093409d80920234218808f0052168c21f8275013a38fc0128001091a033c7214091891a358a047c0250092010c047848b1ab1023e047808d0052000425d8116811f023401480490002023c063863701ea0244739803f1c76128c214851128810246024848b0049023e04680010122031a046c0f7004a0124240848d1cb200a4000875522ee160c06781db024d00a62c7858d005202340478c88811b163c2c6811500522bc42c98c99004a12cc046408f805204540558024805306c408a80250b1a031401480851bd500a601281b1018201242468129022a010c00085910b1a056c0bf89b9099610c4262841f011e358c721846b005239fc2e9839682b700940d880c50b2616345df8025036203142c684b3176e0094024848d025200040ee846b0946133c0ad41dd804a012424684810002396406781db887e39520d8c1150b26163457581b112b6064c25989d30a662b8a0d8c0250b1a045407e80c31bd504a608a8049004a1634094808502fe12c40ee81b103b62b8a0eec025022a02140bf84b1009216344d681db8916031c21f86a31ce506c60948025022a02142c680bf1bd505fe2c9858d15d603044da4129800203dc08bc6d5018d04560218203022e00040948755022a000409487550c8a157402486d10ee21db42c787670b1a15f46448cad0e86242446b817f195610fc348417f8b1a163c01280851376030c5e54129822e04a42be817e83231acc105417f809200942c7858d191212042468e590946056e2198e428253010c02480250afa586c2468d631c86161cb0d858d0b1e164465184310aba0004368876d0ece32b427491631d061d0c0148c43278229a208bc5930b1e163464c857d01e6164c2c6858f1932070c021802524d205fa08ac4b10ccd010e021800109ee03de02480250902122c727408f809200940008481091a122c72c84c51c9d010e021808f018d02ce28887770165023e02180250002176431b80f509e203dc04786a5022a3eec1b2821d094616940794115809200942c8858d022a320c245843f1ce5045604280250b26164425a92a5022d03de36a800081eb17643a886a70cc1031e0248025091a122c73b40ab8b1e163457880c11376064c2998a68811b03044dd4049809210c419b8049004a023470f80ab1c4a045470f80010862024407b40ab811a012401280ab1c5611146658e1f086210e470781150c6e128c22880f501e611cc2fe851101671dd40ee40ab804a023470f80011bea077c15a91e115290236000808d1c561d54333808d0d5638aa046c049004a02341eb80ab19960214218878d229202747078001016610e471240b38ba61ab41158624815711143588e24813b128c02b827a811b0124012808d013a332c2188aa2813b02742228e24813b10c42438e1505b241ec07985a30b4210ec11580c71c1d02360248025011a0f5c2518e0f08760474665408d809210c40128001099602342ba84e9013a121c70a84a31c1e3a0c21c843b1c4a396c665409d8b1e164457680c1136d023621885830995012600080490156056c2588191098a38ac0128049011a02ac04e81290166056c25881910b1e16342be8587195a194c655419180920274055815b004a023409480011c3e38e48c783690d7e121470a94f901ed056e05980250156056c0bfc08f0991056e04680490b1a02cc2c98d490326047452d8191199502ce012808d009202ac04e81290b26163c25784bb0b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c940a083c503c20ce44f541e1810a2db45858657018a064c4f582370e4203a42ab8b3b036607843fc882505720a6416a8b18867b064c4f58237010a2db45a28b0b2b0e4b3c062865710b61fec441833d0366078409e8141164a1b9419c8e7d0a06116c2028492867b064c4f5912b0673136c2958b6083cf157456281e68437184408c832e83cf15746b8855d008e09842b3822b05ce0ce40f38b4111ee02cc4f085291685079e11d833911ee02cc0f389e31266279c0608577043612d495689e508b6038420892970939079e47b853303cd0ce65a788f7064714cc4f44261808e2a241308a8111ee14cc4df426191ee26fc25d92cb097a12bc5458a7f129e0f7c54140478b3a15b43f3855d0b3a52342b681b51502011c26d90ac808f011c2918a85267247f2023ce7d24a2404c02384b10da9011e02384fa836b09840c9855d0a5a50fc4b882e9205a356c54484db29e208745b792210182494407491a30f0e089c59d8b0b06460ecc1698b1901be06d499042e98aba0e9a130c8f712a2149c13085670aca2a32130c23d0ae2096e54280b3150d08f65b580b316c9079e5a8825b01662d3a0a4d21f29824b6209fc1491616157409f8b0124f215ec0f9413f829215ec11e895f01062c2c587813f15f6063e1e4879515b64e5a09fc08316162c3c9c688b7227622cc3fb88b510821e5411e895f029224840e6939703ce3bc4108821301ba037c06d800315fe0194a8e8355121a04f457e82e9079a27640c7813f067a0ce43778260879b0dfc0d6423d8292020c585823d010a2c342bd947d161d0526585855d0292257c0c980e716024bb41e8414981fa16240418b0b039a034c3cd8b0b01fa2c240db823d123e24842ae8f8b121e167c45a88b1116622dc44d88a5110244ec08381052792036410980dd01be036c0018b0515f21a2c1e6845b0ec20f4c24b83d7024a003c3d988690fd223ac7098b0d09622c0c297814907760b5c58043d7881e14fc3b4850d160e107c2208b0287a7103c231845b0e622c2c2ae83d30a7e1da42868b07083e14b458143d38c8a04f448f8b0b124204943df800f11aa22641e9868f0962196c58185a90a42135a1e9c065099637442188b9d29a90f3611e859f1166220445888a5036e243c29e8491092a04942e6800f10d214b420341a1832606840cd866287730ee40c983bf82ae0b9a1dcc15d1d8647ec0209422874f05740c982031be629d46778d792c6102b6398940f01590e56481839487371324ad584ca872b3a8c6688f248727070c10e438781b208447cd82d28627062c18891f31f0d0c460c5831300dd0c3e18782a900de0c447e6430f861e419418d8022861f0c3c4aa43718d0233a2160c00900bd05b615a884882af47cc00480a5810a00e406880a502ae52c4a3083910582017a088c11102d90d960c9836485ef0bdc4b040ab822246a204fc09f0155069e00681a6829709040a54369844e28ca1b3c5e30735078e2b381e286cb087c1b34357870e02ea119c23329f10d4e8ae805e84b309640ac80c512f10cbe7d3814509c50cae30f92c88633348c9c682112bc222ca18bc911016d0c360db8f8a86031c842bd933c85ff1e54aa942f593da18444f142f38c2e3b22175c3cb047a15bc32a83950ed618d2171c5751f490b8697093650ebd0b66407860e858f1ea43e7935f0eb10a8e99f808501564ef20dac1b50fb1014e3d580850976153c04b8053054658e215ec45527be153c079878d0b6a177c9508056815b19640698f8480c30b9c03087a9013e405c8198df31bfa02b4169406185ce1ea499c9569040637f403082d28563128c07982d920f6168c2d0805b05c50a9e11d824512a505460cd81a1069502be0578150836b471442381b4816b02d46aa42a5975a02144be429b97762edcacd8ba4852b1e5c1f48746851b19f422283a8850b194c3c986d7051a51d4348876905090a3636b876f0ed6572ca9c4285a3d21d12141c12b0c820cb208ac1930fbe0c1c265405780ae045213fd283032606b40d8823084f72f140b18cf684f306b4a11802f1afd09c608e922482531f7c13c82e104e21764332863702521d8213cc0e7099109de0579392815b09dc92b80ad29160b349f1834a82b303040ac42758d2646cc7784259a1de020a128c257279908ae96595d8816715d40594229849605749e6421d82f64ca210bc1110529083686a897e82b728940ad8b6a83f3001488d41f39be24f3a0aac99909a1044e06c80e281973e743828005277503260898fd702aa032c7ea84f30191044e065878b1fa9032e06580b51fb1032e02f848d1e6a044c0658fd708ae1f2a065c48d1e6a1814089864501961f2a0aac0b51fb2055479a91ed091a3f520aad42b1a9e141206bc03b2311032e7ec84551faa123479a8fd7234a1784064c705055100de57b89ef06ea2d22005c58702aa032c0f9835b20ba00dc16e82e70f4a1a04105871d00161d7c05586e306a60a0406b400b806e1e94340820b20ba426c0648281001644a201bd339006e405a065c587019656ec0aac35b20ba225a065c35b03e6027c2c3905d202e032c008801904fe4c0a065c24d265a032c0aa820283e70d6c82e8103240107b62c386ab2b7506d60da82992611077e3b592c883bb0dfc8ae41db83264d020dcc1630d9506c610d9420834f475402f419d94f2) (ReplayFast.packedGroup 6 0x64c04684f705ce186c25f422b844e03d62e9816324c203d43734227801a115c0d641358f361c3c91c859e81e303c409a40ed80120e2201dc03b01d9088e99c8218843b4a6447193c28437133494241ff82ba0d720fece23040a485a0f3c56b227d07963ca856b22e107863b1876b0d2d07761a881a1247900fe04087de8057145454b802b2b2e00fc1e88ad08323089c995408186fe09a40208080809b07740268f8682c340bc1578f64810309540b093cd002a0dfc8f6826b0fca16dcac7837d06fe09540b093cd0102005413585b70b661bf43f291ed03261b2c0c8408186fe02020efd19702ba37ca0c8c4cb0aaa06420eec04d1ba5063613b87b681230fb409b4081a3da4d94044406981022db4034897301222dc40c6815b000d06360488b7101022db4003818d168e504cb33418d81022db42a48a8b049e07740b3808116da0dfc67b818c83bb02045b68549000e02445b88b27078e01a44b9808116da07745b4871327090776545808116da070c2be821d031b148c5b1415b8ade0c62048c1dd13da02440ee89ed03be063454580810c062c9c0f0806912e62db412380370182056a0c6c15d031907861e28b0c83bf020403484ca83bb02042988b6c810307742c18081151507766b881dc810302040eec06905cd020612e932503a22dc400383cb00d225cc04080ad000d01a603481df097a07720efcb6d0a6201a20eec53316a506662988c90828b05147d340618b0e0b82003c007178e01842958a0482df50a41a8920a80c3064c4c3816f11ee2f543c8895100c22b245d695d110b6020c0b9c571236901860c9898702de254404188f717aa001c5e39317179a01840cc8b9507aa05cc4008bc1095e149c5dc418f8aba29d20c6c58714e905be5e880070a462f1a003d1ed000d02768908ef0800f05bc5028193130e001c5e88951010623dc0598bd5179a02745d681591ca102760038bd101662f340b78a0511ee2f544a8808300c2340c0ee825080c3064c4c38239027a058c0f28b8a800f063c0b78a05000e161c0304007813a05bc502818f0326261c04180070af62f340ac81b70f3654741fe813d116e44ec7788065035a00941ad818c800f020c0c781df179a02740b78a050b3a064c1cd84cb0992212c20f87770efe1e6c74183fd099a22c445290170eba53fc37086e5000e39bc91f8ba083bf05bc50294f109b61ddc3c386f71cfa13ec27e823304a502760b78a05031e1574099806182f6064c0ae824b013a08a40d5822306fa48ac030418f82de28145ea818f0aba15bc2b0808307262f320c7c1df031e2eb45649278831f020c0b78a0504aa063c37d8f9706fa4674227810a831f05bc50284dd04aa2f540c98987048e2e542968bb9031e33dc8de813d02c644c40438b8b06760c740f28ba107462f320c7c16f140a064c4c38bd506fe063c5c541df82de28140bd815d0a5a022c5dc416fa96605bcb20816f175a09041ba8b9710b6214444681df0b0a2f540598bcd0e2646543bb84af097a2f044c3845d01c2159429d849d099a1e220b7c083046e07845ea816f175a2b240fe8b9506c2566c5e881e7243e216c4288e510ad24c4424392d883fb07845ea808302de2eb4298837517a202cc8b188df179905be0b78b8b296607845ea80832552079e0598bcc82df52cc3ef94b303c22f540418379172a0f540b780b3179a01c44c38801178212bc0ef41e18a622f4411581df8a662ee20dac5650e8d06361e88bac82b7167c97d8f8a82970a44147833e81d30dcc309964307d61dbc47e4037808e00dc07487a9049e06ec2ae8047006e03a482e8423008e157493a820282334a5402f40e9829604642ae80e9008d052e023855d077e03a61019551280900de2ae80371ae2011c01b855d02d6056a01bc0370ad6052c0748b51036a313c5a840e981d200dc2b5814b05ce2d144b884b116b603849868b0a829703a4173964d008d00de07480470aba25d40a589511ae22d2401b818d2c9a2dc20c6c95113de14cc0c68b55095e2d720a5c0470296056a0b5c1c3268e093c1a881fe829759540a540e98326079c074814b96de14c44f740e983ce056c023855d0ad603a40e180e703bd03a6042814b16a22db43c9819313d605ac0e1861101d2039c0f0414b81ce02145b6819313d605ac0e18b4503be09042598aca81d3052c42a88c9067203a438a87450da23594592816709fd079e0c984bd03ce27bc2998b5483cf159425e819303ce0c8c5a741e7897a064c05981e713ce149c4f141e78a5614cc5a641e183be0214313824d03262d045a381e102ce07f433380b90435078644b8285163d077e12681ff02ce1d4a023c04721be077c0c984bd03c215942b8825b137e14a454041e1808e437c0ef8193151a27bc2b3852b0479077e02390df0aba07845468565150e35c40ef41e1808e437c2b8856712ea08f45b580c10aba25d46b88b4903e61e745fc852b2ba203844f7885916ba043c46b84af16e2047c17e869283bf253c53f81df137e14dc12d894f03ce2a2c25d81e083cf0dd4299818d150212bc54141df94fe091429b825b04ae043c545865303be058c9b58a7b0aa62a0c25781e18a4e2a020efca7f14f219740ef8c70808f0a64130804703ce157481681e10e420b9c8fc84be853315740f3902d06024d941ff41e1832627ac19e83011616)) (q (ReplayFast.packedGroup 6 0x2a7c12583bd0dae06d464492d3038602e40898d268303039c049817d12a226b41f080e3153e05e41ad8c7b258a01948cb417d812659345a880e7135a29440398df901c60d6c5cb885b0fc204140618bb682bf030c0ea41559de22b8a085c193149601cc5a540e38126039c08c80e302f2042c4d640e38f3a04640a483e10052024c1228155172e12d442d8ae30fc2030477880e300ca08440d6813d02c60f9c608414982f205220aac11902f203cc085c257008e06ba049c10b012605e40a4815e82170464049c15507a2157408583e10d56039c0be80930cf61e9410587212069024e3d286ab05461a8404995bb0711024e105871d02f20dec12591970126099473d94af0eb654020bec15507a2157408586ab2671057e0aa83d10aba042c35593390aba1e9435592e925ee06040af956904161c840be91c91b1a1b848f6956e83031aacab4859682bf1574238817d19fa1d5a0aac3e10051052600b8e2c8217039c3d180d107c200a4b0f40d193620f84014810b01a23234b2693ff1921034608583e10052052464880d107a2321c2ae839282932d544a884b514aa576c0708c7e821709141f0802907d6216c3f08ae7032631fc08584b5152d042e12283e100520fac42d8ae718a646d207fc285020d03f63558587097d03460cc8a54819b091c11f829118ce254451f40ad98d602144cf802918ce091c3c885230056318c06680ad2426517438980b925a63192066c55d2976207a059c81f015b49f498d409b92fe19644d8408781860792038d33f013e1d7a031c0e705cd0126024805581ce132a024c05518d21e740248c8b00c62b9486a800680c703f402a8c6912a2294c12080ff172e216c42887e110ae1fcc2c28c930b060124645852b190a46543bb8063282a041410882130172065c09e8e390aca086c28d406392a208ac52940558092322c02a858300e226bc2c28c931772199c60b856501863e941a8942918ae0ed486e405580922ee412e8c8b15ca02b4649858103fa01c462b8567018a034c1d98f8080a708ec72881490786121c988404980a601240598c850a56294a029c049262e076c6344049954a03f2018d1ed218e00c42468f8315360012018d1ed218e43840188f8309020b0c8694031a4ea438200bd15d008e52c401880170092092c0ae827b17561e74042898500ca12c49b58bbf18664b12024c04717561e74042806500a635ac25881a4802f00c4042801702be00c400b868f29620a940c4804906e62bd2024c24b02ba00c402383d1031e09ea00bc017008e014c125803104f5005e018801729620214355868f00ca12c422a804902ba092c84e8a7526d618042ae858707a206ac1c8812b214d01260188017008e0124a6294a6809300c4a5880651b160124a67824726b24602024c53113f900c6a5882dd010a006c0248031234239d400b94c5296228ac35584b100660dc422a80d102563dba018c15d010e00c2024c04929620ee2024c01b08aa011c00b94b100920154042816700c639d48d08dbf225d018ea5880470d56021403288f11ede448c2c3806280ab02144a2802f28c250cc1b881ed141e30e4129401784e20154a5882dd002e491a031d2ed00c609f47be40599862076484c401b9222014c04283070036014617c8c1d22ba006402885b51cf20aac1c8401b806647b4029830702ae1ac402c808500360574014822102aa29ec05f91988037055c029801b0496497462c826d04d236fc2db8356803747b4029830702ae1ac402c86ab010a026c6df82f922ba1a843598195003602ec13793bd10e614540f98e0b2331026e8f68053060e1ac402c81951d1a00a202cc929019a014c04d819f043e011c079867f0932042c04284ad23da02d48ea80c9201e060c7b68f6b1ee6335401680591a423d1a04dc09b00a602140d880330461042e029815d2845033604282208137373c029c085012d011e6df91d5010a12ec25a80cd012e45744a8825703121e3402987df0216026c02391990302180453d80bf02a90606042936b153a015419381808217021425d809704ae12d4467943d0bfa042a04dd00f01360c7a0d5c2a5175e0414123913d263506965d58985258a2efa0c9c0c126a102b605680fd81ce26ba056c0070796074407e81a5015903fe0148c40808f56740c9802905cd00d6a6c9530805303fcace8163165e05e41ad802900ca075c54f8085006a0ae40d5824b05164b941664029806a5674597817906b638b414581d7153e021415c802906e6011a014c0290599075e597959d02f203fc1ad81d685170dcc5404035965e56740bc80ff06b600d40ebc1632c7100d6633952f165e567407f8c6705161aac1ad870d1f2e058c25181ad006a075c35883a885170d6c1458f972a5d0b36aeb8b0285730dcc4b542af8782599a14dc57105c50a660878c64852308e41228ad0850b037c0708bde80634274018427d98e644fa0b2d33702c903de07b897e82c341649a9411d856a0582073c0e7023a0d8a0b2c29b010504ee09d81c102c909de21882b10485051e1de814684c3195c94d411d823a0b0212dc45901e5094e378853116390936980827d252508f627a875e846f0b3419942338c821a12115c07300d1089e329856b1c2503d600c801328a902a607c90b0811b02a472d9079044e023412a800d242e03d2046c2270456) (q (ReplayFast.packedGroup 6 0x46e073895e8227039c4b1410b81ce253a084c0e712f103fe073893481ef039c4be40e381ce24f206cc0e712d9034e073894281a3039c4a640cd81ce26c2065c0e712d502ce0738940815b039c4c640ab81ce2652052c0e712e1028e0738932813f039c49b409b81ce254a04cc0e71291025e073893a8127039c4ba408581ce24c2037c0e7127d019e07384c880b3039c4c8405381ce25ba028c0e7128d00d62be816a80374a548ae80e7001204541738053001209fc12b80e70f1a09e408a91ed0012006c8ea803322ea039c110891100a200d49fb80830c02059402c80c880a7068c08a819f01ce4574173801b008e09ea027d15300bd012e02f81a700621c143f28f04807f039c263403580be1aac37293a90e3e4ef42fc802b05ba00d4042878d01e60aac18b4035810a1b9435587a50bf21b7415e84c127521874015844f006600d412f8e752342441c14f4035a70206e40978d3c805700ac01a86e506a500d63f2802b8d62024c35587cf0f4a021401580350dba02ec260803f00be00cc73a91a104e24c0c137403f801200d68f6802b05ae1aac3e793a906a60e140a78269002a1b2a015c02b0d5608f2015c6ab004202148a9854d09622864065402180420214a4940298156017a010c0a5010a034c1a88dfd1be61aac3af8085013e1614ab486b1097e1c8411191ad267233bc010824f00761b9416b80a3003e0d64a5a84ad04b50086355875f097e1c8c1118cdd010a027c16e95bb05b2007e1c2808107050076073804f003a1eac25a801f00421f7c12e83790052302c525852b18ee4654992937515ba31fc9548c788053008400e87df06f2039c027801f0056287401484b505ae039c4f187ab03aa00d4147803f0d6200c201fc3c7078a29542c282da806b039c4a080c314164a4c0a6882f08ba1f8452780ff0472147416d402b804200743ef837901ce013c00f80970d5600ac01a898b12fe00fc4d8858501a6060c4ab83c51d3100fe32c83c71e0500d63ef837913161aac0ea80350b0a26c404d83c70dae1f9487240358fbe0de44c581d505b605041e2915300dd00ae010801d05ae039c027801f096a0cd4142823f00562c5401f803501ce057c07f403f847e042401ac7d9238a2214295824c8057007401087df06f2039c027801f00e600a63ef80e7012e12d4355826923da01e41358013199a19f2010c0e7009e007400f8097096a31845a0899f147e01cc07080cd02121f6401488a5004231ac5d286ab018619640ab8ea68043161401083888053039c027801d003e1532010c7ab0d561b942f993bd18ca2fac9828c48803f12d401f899f18c200fc066895115a203049a887d9114a23dc01f895115a231ac8c58298803b039c00e835b003e0524014802116060db45c1917d06aa03da010c01f003a0d6c014825502f2006c0d7401f81ce00741ad854c803b013c01a8c67003a14c451f401d809e00d4633952d009e00d45d2802b02920dec5ff8179009631241d68a9f01ce267c0668c67003a0b240e18c650e36007c0598c6a803f013c0e18c650e3606fc0de81b30df605241bd8bff075a2d04073899f019a249c49287a5053a1a843a091c904e6082400f85c30042030c2af913f2426167c2a0806701b622d44588463102e211c149838f0c160bbc176920e803b1bec63380530f4a1a8416e820b059e1c7400e8e7a80a703640668ba5010e31aa025cbff174a1aac151878f2b9203640564035805600d40408148806b00ac9d791631f2e061437d87ad2c42093c35081f70096071c25580f2805700d4073802b012629445a889ad00e62b8c0aa87dd0fe6025c5db80bf00a60de408d405381ce26b4528807315c658b46089629078a083c1b54035805600d4029809381020c1a029c531139500d6073803522de00d49db802b01ce02fc9d7956d0a9a4dd41bc895d078a014c08287db0fee26842988a4e80a701cc0f540358056020416b805f1626006c5e2402b809e319c568802b227622dc54f83fd2a5e4dd4632402b809e2b44073809300ca014c633899f018249941088a9f2a3a3e2c09e802b06f60262015c053244e039c01580350131024e0738ef1133d014e0278a3f0a62319a027c0e707c2024c071835b02260344027805316a226b4528807302aa44ec42c8a9f07d5014e1f080e70226034402780e306b612d4029810b227621645cb410b81ce042c16d918115b9042e0858ef080a7039c08980d10d56255c029879d258208344d5405392ae1eac4d8857100a626ac4a085110a5626a2068c11301c60d6c073817d096a03444ab89a70392216c42888f71362462c08789aa81a305f447b811302fa0f84071837b16660d6c12283e310b6039c3ce80d103021b5c12287ab2446043c2ae829502e62b820c0c173156105f6071837b02260d6c04980e7135a2b8c60881c90776216c0be8173192105f6049811315c6038c1bd8c1107760d6c0e4885b02fa322407389ad0ace46d20bec6ab0af61c8425f411382fa254404980e306b6039c4d68245172e216c3f0811329ee2eda089c17d12a2024c071837b18221aac0c0811319220a8c62a83a50f4a19fc1ad80e7135a09145cb8853108e216c3f0824b01b2037c6938be5038632245db871b01860e1c082834900ca08641b4822925b5044e4a8835b01ce26b41228b9710aa23241bd8c1107c2) (ReplayFast.packedGroup 6 0x1245aa80cd14aa184c83c8189182a074c648895115ce0764018418983a6324406693f514a903360ea8205031201245aa9295019a41e430981991e5107661e28bba83ab0eac02f41d38b3a01520e7c613019506b63088068803300640d6404980320122034c01900d1001e00c8006837f00640df41cb80322c820cec0190339071600c83ae828700640a1411f8032047a0e1c0191c6506ce00c897a835f006483541a5803206920d5c0190dd1068e00c952a833700640e541998032305a0cbc0191991063600c8a6482cb00640b2418380322aea0bac01917e9055e00c8bfa82ab006451e41518032285209cc019183504c600c8c3e825b006452e412b803229ba055c0190155045e00c8a2681ef006461040f5803230a2076c01913a9039e00c8c2c818f006453540b580323112057c019148d00fe00c803e80ab006402a4095803229ca044c019195d020600c8ca080cf006461240638032018a010c5810032020403384a3004215ec6f6920d018d020600c8067094e00846b082330057006404a40218dca0064370858109e60154033923727ae130a00fd1f5026100760338019803a002400e80d50d6200640ab86ab00821f94146801d0112007a00ec05f0036115c22a80650032055c3558f6f0e1a076200cc0190962046400c84b5096200749db801d003212c40108083010202bc35884b5016a0d6c00d81570d5600ac07393fd0386185c0a240e781ee066403b86171d4902be00c84b1096a007405740b5803212d4258801d016a02be5db93b7015e008409940b5816a006425886b10946006c0ab86ab1a5102d600c84b10d6212d400e84a30036157412180af86b64edc0409596805700dcac540198032002469b401980be34dc1af91ed1b7e00cc13685b508ee006407a80af2af90076073801d0056055c05a86ab058236fc384804c80570d4c00ec02b01ce055c35591ed00820024006826b04d216d400984770962128c253944f003a1ee40d9402b8f5a00ac1f681bb23da00243f2826b04d216d4009904480571f7c01587ad23da0d4c65981190962017c60e8dbf0b6a11dc00c80f5031a55ba073d08b05ae045c09584b1096a04640768021030614b407341178256045c258801b1025045e08b812b0962006c6f681570d62335409691ed22a61f94abe4117a1160b5c01b812b096212d4aca812b0962006c9f981570d62045a08cc01b00bd02762b6809c822b35c42c18cf8821f28a40af80731651023e08a811880d71e44309806b0ede1dac479870e80d71e4434b88dd11b623d446481d4808f011c047806b021e05d419b820507020a32087c08f033625440cb806b008e0cdc1028257021e04e41ca84a3088210ec95790e9091e3e22087c2772bd6043a035c337011e058c0ee820502aa02041be8d710f5e00fc03581a303e901ae0cd825712a20a0c08784a7094a18f4237846b00d605440e281ce8347020483c820512a20ea4a9587d712f50556047816303ba066c12b895102aa23dc5994155840a07d44448d05021f358419696350695023e12b8047011e06ba023c1a3008e018c0d187de802f018c0878c05002e07ca087c017143612ec2998bfe802f005c08784b51801043e0aa801712a22abc0d581930fb222940879504835723dc00bcc0503562ffc3cd8016835714b460240178b3a005c557815509623004060856d01c2484a03ec6530aca1252017c0e11d61005e00b8bff0642161c017855d0172005c5ff815d180a06ac0aa8c09263622dc89d8b81279230042588c0703a60584368855d180a06ac98d88b3110222c445281550afa300c04386590422125c03e9284805f005c0ff8bfe802f00bc0ae801703bd07ce2988a1a83cf1dac20041df886201520d6c00d274206b20b8c1710b3d06fe17982f4832708e40c941a18b9e55c20c8c79503cd063e0ae869c80b7175c02d40a98d1602a20bcc6d1062105d60ae81a0808b0814022413b81ae187207ec15d031d03be06b86ec80e301c406bc58503d5022e0ae808a80b717741b3402f8862018c010c009005e057412580d701de00840f8805b01fa05d40bd842d0b6616f492f91472aed03f606b80ef12a203cc01784ab065103be00d933a81af2544079867f02ba03bc06b8ec3032216d49ef91fa81af03bc4a880f30cfe2e3c06b40ef81020e0c4a880f30cfe057412580ef1d86443c62c81bf032212b431e80fd102a3e5c89740ef82f22544079802f010203bc194402f82ba080c01086b100120204017813b2b8900be0ae820303be00bc8f682fb003d07be0f586ab045e018a0f6cdb7063d07ae355805502531aac102812900c5076e48782112425005e00b81ac83b3532422a83a883af1b5c47d890b03ab05dc90340cd94aa2d5403980cc839b194c6ec91e91ea1007e00e801e81cf039c37c407181ce01c20e4c0e7054d04a60738128838f039c12c40c781ce031a0cec0e70339070e0738dea837b039c0e6406d81ce01b20a1c0e7028506e60738314836b039c56c41b381ce0e4209cc0e7027103ee07380fa8363039c8b241ab81ce42da0d2c0e71ba1060e0738182833f039c124419981ce271a0cbc0e72bbd06560738cee831f039c0f7418581ce25120c0c0e703a905f6073954a82cb039c4a5415f81ce265a0aac0e71311053e073898a829b039c4c7414981ce264a097c0e71271)))) (q (q (ReplayFast.packedGroup 6 0x15748da884501821ebc02b806501c2064c88287db041e06dc3fb81e9027a00940d588bb016a02240a581d68067015c00283c5000e00141e283c9178600660c991b3253d005e6b8855d00ae0d6c0028017009203341e48019005f1b5c035401987922b043a591b51215005e032807720f206f40d6820519f205146b94005805e0064019804512a2060c11c803f027212bc02480b9002e1ebc060922300ae503c03391d50fbe04440d18fa7028a0014158919880cf0064022802f006625440c18239007e04e42578047009202e400b825d279a149c07b4045805e00640198117047e00fc09c84af0a66012201fc02f008a006405c80170f5e00cc24c81431ae2060c2ba80c100ce462c454913b26a100be0438019007e02e400b8d710aea12bc02287910066194c0178c19297e2e12017c033010e03040228239005d021e00c803f0172005c6b885750f5e4654257804515662adc02cd6530e0a56da01fc0190172005c98b8059003202e400b9641007d016600c8057281e0114309907900b2072c60785652236160c0da4059806601dc309801920f2015ca0780450ca6006c7944045803202e400b87af232a006405c801700ae039c5948613157a00cc5c680bf047209743d7940f038a33e413a8fa71ea24d14032810f00e6023483c81970336114c47188bb233a017c7d584af08e60c0c8918f910ff61f847b2877b122500fe00c8057033900ce01f855d003235c400c8017008a044c00b83730156184c01f801900ae057c019873b1d2d00fe0558019010e00fc089861300b200c49ab812f045a14ac7cb814c80b300fc04380190fbe03241c2403f8226006404387df040a0d6c12e87af0156015c0af8613015a053c83c86532ab2446c46e88e311b600fc2c1857511ea2144464809b00b2149c39a8c270a660edcaab814d025e13348a794f51d06424c2558136815b021c055801900ae057c329869311c635c42ba8059095e4a6405640c98032254402b815f0156042432a81ef038e022e67c8f84810f02ac00c805702be005c084865507820cac022c241019100ce00b80ab0032015c0af879301d2044a00cc0450066006429889f28033048400c808b0389006602280f5170e04840198109010e033c3cf81eb01062bec30981c5038e33e42bd81db065e04f400c40f580660114084808701ea020c09993d916e504ce07a8045010604840198109010e033c93b88b711ae22c44528afb0c264a7c0f08b852c9e116c3b0822d0009048601980450212021c0679277116e235c7a88afa81eb022c01980450212021c0679277116e235c57d81c51ea1022e2c3808a819f157406780f501170c8404540f5808a03d44f940cf808a04cc01940b987c2018a045c0451a59021e003804580c6011405580c300d200cc12381eb0f3614c408b80870306056c2b680e70b3e484c89f94e7116a22cc109835b06fa21043fb8175256a1bac0a58157024204d2043c0ab010e22dc89d810500ca08a40d740878f36091c174859e808b195c045855d017201141a28321008a021c07a8a28808b022c2ae803303d64ce429880451442544c511404582d21a4c47187e11172022c2ae81eb267202e40198321008a15b406740458f3e4e04425951302da103c0228ec1013505a6309816882db1e7c4259513008a2aca0b4c037011502e6045855d03d602e43af9339011a068c0f580f30f0625748fe938109da128c87e847d222102e604380330a5a0622045c0870066003c296814f011602e40e3853103fe04ba045c033010e003c296814f0116133429881b1025e3a0c20f801c8117021c019800f02d201640b5809b0a6206c4097817b011505ae0f383ce82d3021c019800f02be07ac0948cf90af63e92094c02125bd003e3cf824724ee41c470980c3227e22d445888b3117a47ac3b7876b0ce619c43379213108e229441188810422084c06d80dd0006125424b83f9088617240a481630a7e11a4156887f0f8204a440282f10e32003c35e4163acb221dc234414984c60ada007c5c908860fe40a48129056e098c1c6800f02c611a443d916b118e21840d08cc30f85058e29f948111d206820a4c87f11de11a40d0853e8253208415082b6810f00cc3cf86550252091c0a4816324ee4b348388e1302c222cc8f583b50cde171c411888101860644043849701b6000c22182b710320a820b1c7310aba0d140b58c22829300cc1578016825300cc175809b01ea04bc1d381b10a5a04a40f881ff029d04a699a8365059103d62988032808b0ff402c8169183100ce00d8129086200cc07a814903d62c948f991f51712018c9b2800d22a609a400986130062011432a816328d5011600688af008a3e9c7949001017e01cc6cf4163858e30aa094c129182203d4592861503d62e2483c803100363ca415a91f31d4904a66088129029100ce02f803300a904a603b8b24819307241228951025d006e019801a80db185c0d640578b0201066b88062806736fc02091d500c600ac019826d0b6e457409493bb23da015c0b18d1b04aa03241858cf72aee33e40f6816d1cd1015e02080630fbe00ac8f6803304e2515400e806d00ae02dc5d4842b05890326064870905510086031813b0042035e06b93392ad244d43d4824f1bee0bdc10041d980121ee20eac0d10caa05920ccc1890caa01220c4c063019b) (ReplayFast.packedGroup 6 0x2924a5f857105c6290a010c02100c500fe2578188804359040158027007e29c489a8a6920ba07ac02886570002030c4f586131ea223e44718a5b0fc21a2c07c810500ee294401080a9034a01e41d4403f80a2195c00080c3004e00fcb2889eb1ea2236c411806514760ed415d4065a8760a5c15b403f80a2009c01f806b00ca019c52d406b807e009c53480678f5e050a01fc0510cae00040618027007e29a44f48f5111c61f840828077095e293a01fc7130aca1cc4a0780510cae000406181d1004e00ac01f89eb0c263d440e688e311b60ed41e387e11106232451d8005020a01f424b864f06aa01dc22d84051b3e393452880a903f20ea41ce9000807f01442b28731281e195c25781bf007d01963c98657043901460138a03005b59040314027800200b40618027140e3bb43298e130c262762013c001005a030c013800b00a227e41e8855f02522802028c02700a2000401680c30b3a44d44ec8a010a5a23e44fd89fd294e008486b4051800200b406189191236009c123879f13e219d45f98a0705ba44d4500855f0f8e05c44fb402d8056167400e802d0cae009c02881d3083e1d8422d80210002019493b8e8114d9019600088b3116e220489d88d709260414349840500ca181422c4051805a148c0288a6700ce14b45264067923a00b432b8001269e009c123879f086204a4530855f197e098489f921320e222c4459821101b60374001876b0ce219bc45288810a8214fc24b85c902c5014632b8001048e0bfc45b88d71ea2279a022c657269e091c3cf927704c244fc90990711166084c06d80dd00061dbc338866f104622040a48497092a17240b1845b02fe1432016c001048e24640168a071dda194c17f934d116a22cc4f8889b1102125c24a845b03a610c402284990ec2103c20f89ff03ca05845f9821301b603742e7876f0ce219bc2868af30006058a022c001048e00b450382ff116e235c329879f278627f2016c0270002167400e805502520084500855f1b0601444f840278b3a07ac000801d004e00b43298657140e020c50093d913e2019c23584a3294e4e9c1cb857b0dc248c2016c0270b3a000467c815900aa0074991802d010627c42b692d11166220424a845b0ec2107ca53402d800200b42b692ff23820f14007402d8b3a015400e81eb13a200b42ae90f1008a1334895822500d639f47c884a30812102c2ad917280d7167400e8055005a07ac20291230946148c28c89ce808b16740f58fa109b645ca016c0012646270c48b84310932091c3cf927704c244fc8389213116a22cc3b786710cde084c06d80dd0006226c4408497092a172422d81630ec2103c20f850d139d009e2ce800102b2015421882470f3e157c65f88b1116622dc45288812276235c0168083122e195c130913f2b02041c24b85c9004e1dac338866f0422036c06e965a805b000465f88b311021fdc0ac855f1b06167402a84310f3e06dc48789a1008a195c48d891913e2019c22d802d0921019e32b859d00aa0074028c761083e52aa016c6470ca206dc65f88b1114a22d447a855f0f3e11fc0168407263214f4430871724c62024a66831b0c0e05da022c00102b232fc45987f713421e7c0db855f121e220467c859d03d6125c24a840508b600cca66831b1ede1f947d54033800a006c160400182ca0004042803300a206dc0338045013203ec3cf91e311661fdc44080ff018a195c0b58261121e266c24b85c9024a0f14a2d8054808b011407f40678066014400080850ac615a404c805701a1011602b80d103aa05943c98001010a0f2c01980510ad24e2c48488d71ea2028a019c0ff0066015c0ea80d10002021467c940f018a0a6a019c03301a215ec04c81eb01fe0004042816519f2031432b856d1f4900ce07f8001010a02641758164800301140b2803301321e7c000800500ce034436b86530ad601ac02887132ca62b3461380d3040e242c42880eb250a116c0c284cd083e544428c878729c101ae019809900ce03442b581650ca6000400286d703d6540c2be911d24e201ac88d406782ca019c035c6130145019e09d808d0b0e01c40718001000a00c41d680fe808b0154019d6410066015c0688001000a0594037865318e100ce02b80d102ca1c4c02896510ca600040be8005028e01ba000c16501fe195c000805701a2503c019965100a2028c2b286132b6e034c257803fa0f2160c88d40338002015ca0780d102ca03fc32b806f0782059c2c1963721ba1594028400183d60004ade80d08003059c0b280990f3e03fc32b82af00de093c29680b300660ed40718355038250a461a80970afa1df40ca83d50dd601443958713000219cc33a80d3013e1d8407c841f030e1362019c09902ca15ac0f5865721ba15f402881cd0145005e6b881d1002e015c01f803300ee01cc0668095095e006452f403f8aea157400283c903a2005c3c886d70182048c01f80c729d6001a019c01700ae00146b885750aba00cc4f78b6b0282078c03a8b5d095e0332019c03f00d1005e6b8855d06fa08e402b835b002e12bc01980690f3201145ae80c101c219cc08f91c2808b01a4002803f879246d4329890b0e9500ce01980051ae2157402b803f005e00648da88e31ea2195c5e1403f9ae2157402b80c1236a211401f80810262075c375814b0426083c882403f9ae2)) (q (ReplayFast.packedGroup 6 0x4401f830901aa0d0422c881d00c646740009365000e184c1874005903a5572001c2cb0161000601b8001003a018c0018a89049e00140058b3a800b00740008b0b0056003c0088069000a054c0048793071641b4484868d11ae4f0c5ad841f0141008600d805e800314c40004009800600740078063000a2dbc546824f006e002459f800b8382002c013820101fa013a004cb0f00560044049806924ee22dc89d88b5113610c41c5800927922d74050841f008a2d92004cb0f0186024a001c005000600740498009161d000e00e8069004200240018b0a804301a405282eb02350076002811f000a01042c1800f0aea12bc00e855d00d200840498b6b16ba03044438964804300140208583001e15d4257801d00d200c401080292ca50086034805300422c22018c06901b2008458240298e261e64339918b2b6e01ec45386ff042a010a00ec069151a2a1c02c8a82801f00bc014400580c6015c00287e70002569429880090149001682e8005070a015c0f595a50d1a004487d85871c450016081806300ae00c402b81bd19f20074184873100d200140858083006e003a002c0390056006c002403980ae07ac09f95ba80632a240188b0a805300345814009803a006c05f823500c600ac002c0f90d16017c0d49153001200140148313078a3d62018c063003606a40f5803900761f3c01894e7000100c60d38031001201e492c8705009900e602f800922a600e201dc3c50582001201cc2df000900b60ae8026801f195c00740038f2a00b49cb800301ba036c06093990ade076c12382ff11662204329822720e2058424b8495087e1dac3378cc310c221a48b588910faa1b4c234807f0a56531c2004017809200c402581b3002e073a017c431001a001c01c803b12a210c40068083007a018c01c803b08620034028802f00ba011c00d8250805f00141b687af079200bc2ae922280bb015c2938bc880a300e401d93f500c500f601c803b00da254402b843120f2047c67c81bd281e3e9a01dc03b08624a54160403b8a6610c401d929500be0e2402580050072015c01e809507925904076403d886241e401c9295007606fc02b940f1e520034a28403b886200340c0403988620152016c247013900a61f78090801b00ac0068062803300c40f7800900f21f948a9800528d6137a006c00d20f2006c00c8115038500668f6802c801b003401c8198801b018c006803b011e0fbc00c81ef00521d3c0cf808a80770034031811907de0dfc00cd56d232a015c00c400d80c641e402481ef0022184c01d90b907de0fb400680310312015c079868b01f200f401fc009000900f600881ef007642e4184813721261f948a9818a803306240658019009100ee00d8ec68073015c02a402d83de35cca9982b5024d00a64a88054804f002c61a400d803607bc008800d001200141e3901e8033008454040118022015ca07801100c609743d781bb050e009c3ef87e506820024026800502f2006408e9067056640aa00cc1791eb20c6c7994011804e07ac0318019103a47b400d8011233a017c00091531739006600880190039009e0318027049e33e2013c2bf0072018c013802b059e0b448d285b31a9e47cc01c82bf050e065470b8289066202ea013d18919f2029c62f40118352006c00882c104d1004654d802700560b3c168806323da006c66a80110026005401e802907de0fc401687b9051202ec2dd909f06ed00b60f78d550056018c05e8001005a02ec1aa80e5066100b61b78004805300f400a801300222a6c01582cf05a2018c0f78cd5005200040168281007609ac2da803f068e0d0c23c83ed0aa20d2a01fc00506de355201dc03d002602ec133834f021900b63dc8289017616ec2ff826f232611e2014c01b017a09540ec83f2804f006c02f8063049e00ac168807907de07641a4915305ee07ea00cc7610055002e00581c119f1002e005805f0032093c65982170eea063c1d040198016017c0148d8104aa50bc1d0400b99f247cc005802b0596002c1f7816f06520dfc1bc83510efa06540c38019073e02ec3bf84e9004e465402a4027aa22050a00cc77d06fe0de40ca81870d120fbc0158237064a4f2a005c24f00320dfc1bc939d0eea00aca1d816f232a4e54192939d0f02002c19482d300ba35a48d1872b09ce39340dc4019a73a1dd41278781272a04dc8ca802b001703e400e4001803200b404a8027025600042b6855f01da04a40634001803200b404a8027025607ac00380010016161c1e88071015e0554127810301de035c002813b0e3e0eb485a8d85032a0d4401d4001803200b404a8001004e04ac0f58007018603b467c9657015e00fc7c0857b0f360c34063403f878a0ecc00281550dca1f3a016c0010032009c0958247000e030c17f856b0cb2079445980df01c222040a8812d092a116c3b08055083e0632013c0010032001c0618057281e025432c8791005a03b467c8571297e3e942ba80c680431e4c2b883cb02e6238c48592c68033008405c80188043009c32986571406015c5034019800200840ac8cf9004e014400c81eb007e27aa00ccd71004200040ac8057281e15d400c800100ca27644f489dd137d019667c803f8c26069c7d3401980ae00044eb823913de00649a2803f14bd01463cc802119f200040ac8027139227e45228057281e) (q (ReplayFast.packedGroup 3 0x116409d800503fe000461a800f069a1402002c3ef0f720a1c1a094b506864e54461826a800700fc18494050fca00fc004800b00c60014000800f005600fc184806307da0e1400091f3001209ac13480030b6a16dc0098015016e0c14a1d847b0022001c309805a802301343828018800b0fb418492eb06fa00948fd8399000a00aa007c30f001e062c011831b230a0a3c757400f80960a3c8059020800b0fb41f780d51f7204dc22c800504d609a42d985b5002642bc63a82aa801700fc1849405007e018c1f683ef00160c249b2801e80170354975802507323ee4005933901e1002e18482e50a09002601f8309280a) (ReplayFast.packedGroup 2 0x33004208145e7801b005e00fc184800300c2000c000800d00c600fc18480cd000a50140c0802700960ec45cd400586fa00b45de40038006000402a400380c6000401f8057019a0c240068101002d000600d807900c6000c01f8309280a1f94184803523da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35279 : (runProg 6 (evenMask 217) (s35279,get4 s35279 0) p35279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h60 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z7170,(R u1 Z3 1)⟩,⟨(R Z721 u94 94),(R Z4947 u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5534,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6520 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z166,Z3672,Z7606,Z166⟩,⟨Z961,(R Z5063 u84 84),Z961,Z961⟩,⟨(R u38 Z1931 38),Z5774,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2841 127),Z6704,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z364,Z3868,Z7768,Z364⟩,⟨(R Z1283 u81 81),(R (R Z5197 u84 84) u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6059 u94 94),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u60 (R u44 Z3079 44) 60),(R Z6836 u94 94),(R u60 (R u44 Z3079 44) 60),(R u60 (R u44 Z3079 44) 60)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4791 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1441 u84 84),(R Z5329 u86 86),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u106 Z2386 106),Z6260,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3254 127),(R Z6988 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R Z7352 u94 94),Z35⟩,⟨(R u79 Z745 79),Z4973,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,Z5574,Z1799,Z1799⟩,⟨(R (R Z2695 u84 84) u124 124),Z6556,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z3729,(R Z7641 u94 94),(R u1 Z211 1)⟩,⟨Z1049,(R Z5084 u86 86),Z1049,Z1049⟩,⟨(R Z2002 u40 40),Z5836,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6725,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z406,(R (R Z4191 u84 84) u86 86),Z406,Z406⟩,⟨(R u82 Z1316 82),(R Z5225 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u44 Z2247 44),Z6092,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3153 127),Z6872,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z603,Z4853,Z603,Z603⟩,⟨(R Z1497 u94 94),(R Z5360 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2494 104),Z6319,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3273 63),Z7025,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3575,(R Z7440 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z764 15),Z5006,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z1833 44),Z5640,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2745 113),Z6592,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3767,(R Z7689 u94 94),(R u38 Z262 38)⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨(R u104 Z2076 104),Z5980,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2943 113),Z6747,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z471,Z4741,Z471,Z471⟩,⟨Z1369,(R Z5258 u84 84),Z1369,Z1369⟩,⟨Z2319,(R Z6126 u94 94),Z2319,Z2319⟩,⟨Z3197,Z6900,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),(R Z4905 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1515,(R Z5394 u86 86),Z1515,Z1515⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6419,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3326,Z7078,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R Z7578 u94 94),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5042,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1875 38),Z5709,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2800 u102 102),Z6659,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R Z7730 u94 94),(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5152,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),Z6020,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),Z6810,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4769 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1400,(R Z5299 u84 84),Z1400,Z1400⟩,⟨Z2351,Z6160,Z2351,Z2351⟩,⟨(R Z3229 u94 94),Z6967,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z692,(R Z4926 u84 84),Z692,Z692⟩,⟨Z1606,Z5467,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6470,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3397,(R Z7124 u94 94),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3467,Z7305,(R u1 Z7 1)⟩,⟨(R u15 Z727 15),Z4953,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 Z1752 106),Z5541,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2654,(R Z6527 u94 94),Z2654,Z2654⟩⟩,⟨⟨Z178,Z3683,Z7611,Z178⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5069 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u38 Z1941 38),Z5779,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2850 127),Z6710,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3877,Z7796,(R (R Z378 u24 24) u40 40)⟩,⟨Z1288,(R (R Z5203 u84 84) u86 86),Z1288,Z1288⟩,⟨(R u44 Z2191 44),Z6064,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u60 (R u44 Z3087 44) 60),Z6840,(R u60 (R u44 Z3087 44) 60),(R u60 (R u44 Z3087 44) 60)⟩⟩,⟨⟨Z565,Z4815,Z565,Z565⟩,⟨(R (R Z1446 u84 84) u124 124),(R Z5336 u86 86),(R (R Z1446 u84 84) u124 124),(R (R Z1446 u84 84) u124 124)⟩,⟨(R Z2398 u102 102),Z6282,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3258 127),Z6992,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,Z7395,(R u1 Z40 1)⟩,⟨(R u79 Z749 79),Z4978,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,Z5581,Z1813,Z1813⟩,⟨(R (R Z2699 u84 84) u124 124),Z6562,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3738,Z7648,(R u65 Z226 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5094,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 Z2009 104),Z5859,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2900 88),Z6730,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z429,Z4565,Z429,Z429⟩,⟨(R u82 Z1323 82),(R Z5234 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u44 Z2251 44),Z6098,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3164 127),Z6881,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4862,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1503,(R Z5368 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6340,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),Z7035,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7445,(R u1 Z92 1)⟩,⟨(R u15 Z768 15),Z5011,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1847,Z5653,Z1847,Z1847⟩,⟨(R u38 Z2761 38),Z6600,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z275,Z3774,(R Z7695 u94 94),Z275⟩,⟨(R u88 Z1156 88),Z5130,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5990,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2953 113),Z6781,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4747,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1376,(R Z5267 u84 84),Z1376,Z1376⟩,⟨Z2329,Z6131,Z2329,Z2329⟩,⟨Z3201,(R Z6921 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),Z4910,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5407 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2544 49),Z6444,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3341,Z7099,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z150,Z3641,(R Z7587 u94 94),Z150⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z5047,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1897,Z5714,Z1897,Z1897⟩,⟨(R (R Z2804 u86 86) u102 102),Z6664,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,Z7737,(R u79 Z328 79)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨(R u106 Z2168 106),Z6028,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 (R u60 Z3024 60) 63),Z6816,(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4773 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1406,(R Z5304 u84 84),Z1406,Z1406⟩,⟨Z2358,Z6168,Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z6971 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,(R Z4932 u84 84),Z696,Z696⟩,⟨(R Z1630 u24 24),Z5484,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),Z6486,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z7129,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7332 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z4961,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,Z5547,Z1770,Z1770⟩,⟨(R u60 Z2664 60),Z6536,(R u60 Z2664 60),(R u60 Z2664 60)⟩⟩,⟨⟨Z189,Z3697,Z7629,Z189⟩,⟨Z990,(R Z5074 u86 86),Z990,Z990⟩,⟨(R (R u38 Z1946 38) u40 40),Z5785,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R Z2880 u40 40),Z6715,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z3881,Z7815,(R u88 Z391 88)⟩,⟨Z1295,(R Z5210 u84 84),Z1295,Z1295⟩,⟨Z2230,Z6072,Z2230,Z2230⟩,⟨Z3124,Z6846,Z3124,Z3124⟩⟩,⟨⟨(R u44 Z580 44),Z4821,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1471,(R Z5342 u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6291,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u60 Z3265 60) 63),Z6999,(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,Z7422,(R u65 Z63 65)⟩,⟨(R u79 Z753 79),Z4986,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z6567,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,Z7658,(R u65 Z237 65)⟩,⟨Z1085,Z5105,Z1085,Z1085⟩,⟨(R u104 Z2062 104),Z5870,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6736,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4733,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u82 Z1334 82),(R Z5243 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6108,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3177,Z6886,Z3177,Z3177⟩⟩,⟨⟨(R Z617 u108 108),Z4867,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1507,(R Z5374 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R Z6405 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u124 124),(R Z7057 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7458,(R u65 Z115 65)⟩,⟨(R u79 Z788 79),Z5017,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1854,Z5660,Z1854,Z1854⟩,⟨(R u38 Z2765 38),Z6616,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3810,(R Z7708 u94 94),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),Z5138,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2102,Z5996,Z2102,Z2102⟩,⟨Z2965,Z6785,Z2965,Z2965⟩⟩,⟨⟨Z488,(R Z4752 u86 86),Z488,Z488⟩,⟨Z1388,(R Z5273 u84 84),Z1388,Z1388⟩,⟨Z2341,Z6139,Z2341,Z2341⟩,⟨Z3214,Z6934,Z3214,Z3214⟩⟩,⟨⟨Z671,Z4916,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5412 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6452 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3355,Z7106,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z155,Z3647,Z7593,Z155⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5053,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1917,Z5746,Z1917,Z1917⟩,⟨(R u63 Z2811 63),Z6672,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,Z7744,(R u79 Z340 79)⟩,⟨Z1254,Z5183,Z1254,Z1254⟩,⟨(R u106 Z2172 106),Z6038,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3037 63),Z6826,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4780 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1411,(R Z5311 u84 84),Z1411,Z1411⟩,⟨(R u38 Z2368 38),Z6244,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3244 63),Z6978,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z706,(R Z4937 u86 86),Z706,Z706⟩,⟨(R u88 Z1652 88),Z5505,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2621 113),Z6492,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z7136,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7343 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z741 15),Z4966,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1788,Z5561,Z1788,Z1788⟩,⟨Z2670,Z6546,Z2670,Z2670⟩⟩,⟨⟨(R Z193 u84 84),Z3706,(R Z7634 u94 94),(R Z193 u84 84)⟩,⟨Z1025,(R Z5078 u86 86),Z1025,Z1025⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6720 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4057 u86 86),Z7840,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1304,(R Z5218 u84 84),Z1304,Z1304⟩,⟨(R Z2237 u108 108),Z6087,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3137 63),Z6855,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z593,Z4827,Z593,Z593⟩,⟨Z1493,(R Z5352 u86 86),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6308 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u60 Z3269 60) 63),Z7013,(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3561,Z7433,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z760 15),Z4992,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 Z1826 44),Z5613,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2733 113),Z6580,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3762,Z7685,Z247⟩,⟨(R Z1100 u24 24),Z5111,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 Z2066 104),Z5959,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2921 49),Z6740,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4737,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1362,(R Z5253 u84 84),Z1362,Z1362⟩,⟨Z2300,Z6122,Z2300,Z2300⟩,⟨Z3190,Z6891,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z630 15),Z4890,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1511,(R Z5379 u86 86),Z1511,Z1511⟩,⟨(R u113 Z2528 113),Z6410,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7070,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,Z7487,(R u65 Z126 65)⟩,⟨(R u79 Z792 79),Z5031,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1868 u108 108),Z5671,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u38 Z2773 38),Z6623,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z300,Z3826,(R Z7720 u94 94),Z300⟩,⟨(R u88 Z1218 88),Z5145,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),Z6008,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),Z6792,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z496,Z4760,Z496,Z496⟩,⟨Z1393,(R Z5287 u84 84),Z1393,Z1393⟩,⟨Z2345,Z6155,Z2345,Z2345⟩,⟨(R Z3225 u94 94),(R Z6960 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z688,(R (R Z4921 u84 84) u86 86),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5442,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z6458,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,Z7116,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z161,Z3665,Z7599,Z161⟩,⟨Z935,(R Z5059 u84 84),Z935,Z935⟩,⟨(R Z1922 u102 102),Z5763,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6696,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,Z7763,(R u79 Z346 79)⟩,⟨Z1264,(R (R Z5193 u84 84) u86 86),Z1264,Z1264⟩,⟨(R u106 Z2182 106),Z6054,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3062 127),(R Z6830 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4785 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1421,(R Z5323 u86 86),Z1421,Z1421⟩,⟨Z2378,(R Z6252 u94 94),Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R Z6982 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,(R Z4941 u86 86),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5522,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6500 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,Z7150,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,Z7172,(R u1 Z4 1)⟩,⟨(R Z722 u94 94),(R Z4948 u86 86),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,(R Z6522 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z167,Z3677,Z7608,Z167⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5065 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1932 38),Z5775,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2846 127),Z6706,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3873,Z7773,(R Z375 u40 40)⟩,⟨(R Z1285 u81 81),(R (R Z5198 u84 84) u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 Z2187 106),(R Z6060 u94 94),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 (R u44 Z3083 44) 60),(R Z6837 u94 94),(R u60 (R u44 Z3083 44) 60),(R u60 (R u44 Z3083 44) 60)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4794 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5330 u86 86),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u106 Z2387 106),Z6264,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3255 127),(R Z6989 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z7360,(R u1 Z36 1)⟩,⟨(R u79 Z746 79),Z4974,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,Z5577,Z1800,Z1800⟩,⟨(R Z2696 u84 84),Z6558,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3732,(R Z7642 u94 94),(R u1 Z213 1)⟩,⟨Z1065,(R Z5085 u86 86),Z1065,Z1065⟩,⟨(R u104 Z2004 104),Z5853,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),Z6727,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4311 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,(R Z5230 u84 84),Z1317,Z1317⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6094,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u127 Z3154 127),Z6873,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z605,Z4855,Z605,Z605⟩,⟨Z1499,(R Z5362 u86 86),Z1499,Z1499⟩,⟨(R u104 Z2495 104),Z6336,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3274 63),Z7031,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z88,Z3577,(R Z7441 u94 94),Z88⟩,⟨(R u15 Z765 15),Z5007,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1834,Z5643,Z1834,Z1834⟩,⟨Z2750,Z6595,Z2750,Z2750⟩⟩,⟨⟨(R u38 Z263 38),Z3769,(R Z7691 u94 94),(R u38 Z263 38)⟩,⟨(R Z1151 u24 24),Z5117,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5984,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6768 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z480,Z4743,Z480,Z480⟩,⟨Z1370,(R Z5262 u84 84),Z1370,Z1370⟩,⟨Z2326,(R Z6127 u94 94),Z2326,Z2326⟩,⟨Z3198,Z6917,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),Z4906,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R Z5396 u86 86),Z1516,Z1516⟩,⟨Z2541,Z6436,Z2541,Z2541⟩,⟨Z3327,Z7079,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3633,(R Z7579 u94 94),Z139⟩,⟨(R u49 (R u1 Z830 1) 49),Z5043,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1879 38),Z5711,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2801 u86 86),Z6660,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3831,(R Z7731 u94 94),(R u15 Z315 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5153,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2116 106),Z6023,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3009,Z6812,Z3009,Z3009⟩⟩,⟨⟨(R u106 Z501 106),(R Z4770 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1401 60),(R Z5300 u84 84),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2352,Z6163,Z2352,Z2352⟩,⟨(R u63 Z3232 63),Z6968,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,(R Z4927 u84 84),Z693,Z693⟩,⟨(R Z1627 u24 24),Z5468,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6472,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3399,(R Z7125 u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7321 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),Z4956,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1753 106),Z5543,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u60 Z2656 60),(R Z6528 u94 94),(R u60 Z2656 60),(R u60 Z2656 60)⟩⟩,⟨⟨Z182,Z3684,Z7619,Z182⟩,⟨Z978,(R Z5070 u84 84),Z978,Z978⟩,⟨(R u38 Z1942 38),Z5780,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2852 127),Z6711,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3878,Z7805,(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,(R (R Z5204 u84 84) u86 86),Z1291,Z1291⟩,⟨(R u44 Z2198 44),Z6067,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 (R u44 Z3088 44) 60),Z6842,(R u60 (R u44 Z3088 44) 60),(R u60 (R u44 Z3088 44) 60)⟩⟩,⟨⟨Z567,Z4816,Z567,Z567⟩,⟨Z1447,(R Z5337 u86 86),Z1447,Z1447⟩,⟨Z2401,Z6286,Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z6993,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3539,(R Z7412 u94 94),(R u1 Z42 1)⟩,⟨(R u79 Z750 79),Z4980,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,Z5583,Z1814,Z1814⟩,⟨Z2700,Z6563,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3739,Z7649,(R u65 Z227 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5099,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z2010 104),Z5863,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6732,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4577,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,(R Z5235 u84 84),Z1324,Z1324⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6099,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u127 Z3165 127),Z6882,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4863,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1504,(R Z5369 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2513 49),Z6344,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3298 127),Z7036,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,Z7450,(R u1 Z101 1)⟩,⟨(R u79 Z785 79),Z5013,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1848,Z5655,Z1848,Z1848⟩,⟨Z2762,Z6607,Z2762,Z2762⟩⟩,⟨⟨Z284,Z3793,(R Z7696 u94 94),Z284⟩,⟨(R u88 Z1158 88),Z5134,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5991,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6782 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4748,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1377,(R Z5269 u84 84),Z1377,Z1377⟩,⟨Z2330,Z6132,Z2330,Z2330⟩,⟨Z3203,Z6929,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),Z4911,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,(R Z5408 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2546 49),Z6446,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,Z7103,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3642,Z7588,Z152⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5048,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1911,Z5716,Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),Z6667,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z7738,(R u79 Z331 79)⟩,⟨Z1236,Z5168,Z1236,Z1236⟩,⟨(R u106 Z2169 106),Z6030,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 (R u60 Z3025 60) 63),Z6817,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨Z506,(R Z4774 u84 84),Z506,Z506⟩,⟨(R u60 Z1407 60),(R Z5306 u84 84),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨(R u38 Z2362 38),Z6234,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3238 63),Z6972,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,(R Z4933 u84 84),Z697,Z697⟩,⟨(R Z1631 u24 24),Z5495,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z6488,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3413,Z7133,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7333,(R u65 Z20 65)⟩,⟨(R u15 Z735 15),Z4962,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1773,Z5548,Z1773,Z1773⟩,⟨(R u60 Z2665 60),Z6538,(R u60 Z2665 60),(R u60 Z2665 60)⟩⟩,⟨⟨(R Z190 u84 84),Z3699,Z7630,(R Z190 u84 84)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5075 u86 86),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5787,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6716,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3882,Z7816,(R u104 Z392 104)⟩,⟨Z1298,(R Z5211 u84 84),Z1298,Z1298⟩,⟨Z2231,Z6078,Z2231,Z2231⟩,⟨(R u63 Z3127 63),Z6847,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4822,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1490,(R Z5348 u86 86),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6292,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7000,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3557,(R Z7423 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z757 79),Z4987,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z1820 44),Z5604,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2727 113),Z6568,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3759,Z7664,(R u65 Z238 65)⟩,⟨Z1086,Z5107,Z1086,Z1086⟩,⟨(R u104 Z2063 104),Z5890,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6737 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4734 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1337 u94 94),(R Z5247 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6110,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3182,Z6888,Z3182,Z3182⟩⟩,⟨⟨Z618,Z4877,Z618,Z618⟩,⟨Z1508,(R Z5376 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2525 113),(R Z6407 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z7058,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7459,(R u65 Z116 65)⟩,⟨(R u79 Z789 79),Z5018,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1856 104),Z5662,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u38 Z2767 38),Z6618,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3813,(R Z7709 u94 94),(R (R Z297 u86 86) u102 102)⟩,⟨Z1181,Z5140,Z1181,Z1181⟩,⟨(R Z2104 u42 42),Z5999,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u60 Z2966 60),Z6789,(R u60 Z2966 60),(R u60 Z2966 60)⟩⟩,⟨⟨(R u106 Z489 106),Z4754,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1389,(R Z5274 u84 84),Z1389,Z1389⟩,⟨Z2342,Z6140,Z2342,Z2342⟩,⟨Z3217,Z6936,Z3217,Z3217⟩⟩,⟨⟨Z677,Z4917,Z677,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5414 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z6454,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z7107 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3649,Z7594,Z158⟩,⟨Z917,Z5055,Z917,Z917⟩,⟨(R Z1918 u102 102),Z5749,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6691,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3859,Z7745,(R u79 Z341 79)⟩,⟨Z1259,Z5186,Z1259,Z1259⟩,⟨(R u106 Z2179 106),Z6039,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3056 127),Z6827,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4781 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u60 Z1412 60),(R Z5313 u86 86),(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R Z2371 u42 42),Z6246,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3247 63),Z6979,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,(R Z4938 u86 86),Z708,Z708⟩,⟨(R Z1655 u94 94),Z5510,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2622 113),(R Z6494 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,Z7142,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R Z7344 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z4968,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,Z5563,Z1789,Z1789⟩,⟨Z2679,Z6547,Z2679,Z2679⟩⟩,⟨⟨Z194,Z3719,(R Z7635 u94 94),Z194⟩,⟨Z1038,(R Z5080 u86 86),Z1038,Z1038⟩,⟨Z1990,Z5829,Z1990,Z1990⟩,⟨Z2886,Z6721,Z2886,Z2886⟩⟩,⟨⟨(R u88 Z396 88),(R Z4059 u86 86),Z7849,(R u88 Z396 88)⟩,⟨Z1307,(R Z5219 u84 84),Z1307,Z1307⟩,⟨(R Z2238 u108 108),Z6088,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),Z6860,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z594,Z4832,Z594,Z594⟩,⟨(R Z1494 u94 94),(R Z5353 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6310,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u60 Z3270 60) 63),Z7014,(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R Z7434 u94 94),(R u65 Z68 65)⟩,⟨(R u15 Z761 15),Z4998,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u44 Z1827 44),Z5614,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2738 113),Z6587,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3763,Z7686,Z249⟩,⟨(R (R Z1102 u18 18) u24 24),Z5112,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u104 Z2073 104),Z5960,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2932 49),Z6744,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4738,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1363,(R Z5254 u84 84),Z1363,Z1363⟩,⟨Z2316,Z6123,Z2316,Z2316⟩,⟨Z3194,Z6893,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4894,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,(R Z5381 u86 86),Z1512,Z1512⟩,⟨(R u113 Z2530 113),Z6411,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R Z7071 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z7488,(R u65 Z127 65)⟩,⟨(R u79 Z793 79),Z5032,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨Z2775,Z6624,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z302 15),Z3827,(R Z7727 u94 94),(R u15 Z302 15)⟩,⟨(R u88 Z1228 88),Z5147,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2110 106),Z6015,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2997 106),(R Z6807 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z497,Z4764,Z497,Z497⟩,⟨Z1394,(R Z5288 u84 84),Z1394,Z1394⟩,⟨Z2347,Z6156,Z2347,Z2347⟩,⟨(R Z3226 u94 94),Z6961,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z689,(R Z4922 u84 84),Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5450,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6460,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R Z7118 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z163,Z3666,Z7601,Z163⟩,⟨Z940,(R Z5060 u84 84),Z940,Z940⟩,⟨Z1923,Z5764,Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6700,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3863,Z7764,Z349⟩,⟨Z1265,(R (R Z5194 u84 84) u86 86),Z1265,Z1265⟩,⟨(R (R u106 Z2183 106) u108 108),Z6055,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3063 127),(R Z6831 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4787 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1423,(R Z5324 u86 86),Z1423,Z1423⟩,⟨(R u106 Z2380 106),Z6254,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),(R Z6983 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4942 u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5529,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6503 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z7151,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R Z7296 u94 94),(R u1 Z5 1)⟩,⟨(R Z723 u94 94),(R Z4949 u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨Z2647,(R Z6524 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z172,Z3680,Z7609,Z172⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5067 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u38 Z1933 38),Z5776,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2847 127),Z6707,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3874,Z7794,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1286 u81 81),(R (R Z5200 u84 84) u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6062,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u60 (R u44 Z3085 44) 60),(R Z6838 u94 94),(R u60 (R u44 Z3085 44) 60),(R u60 (R u44 Z3085 44) 60)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4795 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1444 u84 84) u124 124),(R Z5332 u86 86),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨Z2390,Z6272,Z2390,Z2390⟩,⟨(R u127 Z3256 127),(R Z6990 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z7361,(R u1 Z37 1)⟩,⟨(R u79 Z747 79),Z4975,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z5578,Z1808,Z1808⟩,⟨(R (R Z2697 u84 84) u124 124),Z6559,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,Z7643,(R u65 Z221 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5087 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 Z2006 104),Z5856,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2898 88),Z6728,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4513,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1318,(R Z5231 u84 84),Z1318,Z1318⟩,⟨(R u44 Z2249 44),Z6095,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3162 127),Z6879,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z608,Z4858,Z608,Z608⟩,⟨Z1501,(R Z5363 u86 86),Z1501,Z1501⟩,⟨(R Z2503 u108 108),Z6338,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3292 127),Z7032,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R Z7443 u94 94),(R u1 Z89 1)⟩,⟨(R u15 Z766 15),Z5008,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z1838 44),Z5644,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2753,Z6596,Z2753,Z2753⟩⟩,⟨⟨(R u38 Z267 38),Z3771,(R Z7693 u94 94),(R u38 Z267 38)⟩,⟨(R Z1153 u24 24),Z5127,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5986 u94 94),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6769,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4745,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1371,(R Z5264 u84 84),Z1371,Z1371⟩,⟨Z2327,(R Z6128 u94 94),Z2327,Z2327⟩,⟨Z3199,Z6919,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),Z4908,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,(R Z5404 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2542 49),Z6438,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7096 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R Z7585 u94 94),Z141⟩,⟨(R u49 (R u1 Z831 1) 49),Z5044,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1880 38),Z5712,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6662,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,(R Z7732 u94 94),(R u15 Z318 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5154,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,Z6026,Z2135,Z2135⟩,⟨(R u106 Z3010 106),Z6814,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4771 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u60 Z1403 60),(R Z5302 u84 84),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u38 Z2356 38),Z6164,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3234 63),Z6969,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,(R Z4929 u84 84),Z694,Z694⟩,⟨(R Z1628 u24 24),Z5469,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6480,Z2594,Z2594⟩,⟨Z3405,(R Z7126 u94 94),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7322,(R u1 Z12 1)⟩,⟨(R u15 Z730 15),Z4958,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1761 u102 102),Z5545,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u60 Z2658 60),(R Z6532 u94 94),(R u60 Z2658 60),(R u60 Z2658 60)⟩⟩,⟨⟨Z185,Z3686,Z7620,Z185⟩,⟨Z979,(R Z5072 u84 84),Z979,Z979⟩,⟨(R u38 Z1943 38),Z5782,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2855,Z6712,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z382 88),Z3879,Z7812,(R u88 Z382 88)⟩,⟨Z1292,(R (R Z5205 u84 84) u86 86),Z1292,Z1292⟩,⟨Z2215,Z6068,Z2215,Z2215⟩,⟨(R u60 (R u44 Z3091 44) 60),Z6844,(R u60 (R u44 Z3091 44) 60),(R u60 (R u44 Z3091 44) 60)⟩⟩,⟨⟨Z576,Z4818,Z576,Z576⟩,⟨Z1452,(R Z5339 u86 86),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6288,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z6997,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,Z7413,(R u1 Z44 1)⟩,⟨(R u79 Z751 79),Z4981,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z6564,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,Z7650,(R u65 Z232 65)⟩,⟨(R Z1075 u81 81),Z5103,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨(R u104 Z2902 104),Z6733,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z437 65),Z4579,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z1328 82),(R Z5236 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6100,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u127 Z3166 127),Z6883,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4864,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1505,(R Z5370 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2515 49),Z6348,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3299 127),Z7053,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3598,Z7451,(R u1 Z103 1)⟩,⟨(R u79 Z786 79),Z5015,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1850 104),Z5658,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u38 Z2763 38),Z6608,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3794,(R Z7702 u94 94),(R Z294 u86 86)⟩,⟨(R u88 Z1159 88),Z5135,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6783,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z485 u42 42),Z4750,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1381,(R Z5271 u84 84),Z1381,Z1381⟩,⟨Z2331,Z6135,Z2331,Z2331⟩,⟨Z3208,Z6930,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),Z4913,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1525,(R Z5409 u86 86),Z1525,Z1525⟩,⟨(R u49 Z2547 49),Z6448,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z7104,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z153,Z3644,Z7589,Z153⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5050,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1912,Z5726,Z1912,Z1912⟩,⟨Z2806,Z6668,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3848,Z7739,(R u79 Z334 79)⟩,⟨Z1241,Z5178,Z1241,Z1241⟩,⟨(R u106 Z2170 106),Z6031,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3031 63),(R Z6818 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4776 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u60 Z1409 60),(R Z5307 u84 84),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R u38 Z2363 38),Z6236,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3239 63),Z6973,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R Z4934 u84 84),Z702,Z702⟩,⟨(R u88 Z1649 88),Z5499,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2608 49),Z6490,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3417,Z7134,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z7340,(R u65 Z21 65)⟩,⟨(R u15 Z738 15),Z4963,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1786,Z5550,Z1786,Z1786⟩,⟨Z2666,Z6539,Z2666,Z2666⟩⟩,⟨⟨(R Z191 u84 84),Z3703,Z7632,(R Z191 u84 84)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5076 u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5823,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6718,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z393 88),Z3885,Z7817,(R u88 Z393 88)⟩,⟨Z1300,(R Z5212 u84 84),Z1300,Z1300⟩,⟨Z2235,Z6079,Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z6853,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4823,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1491,(R Z5349 u86 86),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6302,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z7006,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,Z7431,(R u65 Z65 65)⟩,⟨Z758,Z4988,Z758,Z758⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨(R u113 Z2731 113),Z6571,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z7665,(R u65 Z239 65)⟩,⟨Z1096,Z5109,Z1096,Z1096⟩,⟨(R u104 Z2064 104),Z5955,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2912,Z6738,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),(R Z4735 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R Z5248 u84 84),Z1341,Z1341⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6119,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3184,Z6889,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z621 15),Z4879,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,(R Z5377 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2526 113),(R Z6408 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7066,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7465,(R u65 Z117 65)⟩,⟨(R u79 Z790 79),Z5020,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1857 104),Z5668,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2768,Z6619,Z2768,Z2768⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3816,(R Z7710 u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1216 88),Z5143,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2105 u42 42),Z6000,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u60 Z2976 60),Z6790,(R u60 Z2976 60),(R u60 Z2976 60)⟩⟩,⟨⟨(R u106 Z492 106),Z4757,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1390,(R Z5276 u84 84),Z1390,Z1390⟩,⟨Z2343,Z6146,Z2343,Z2343⟩,⟨Z3220,Z6943,Z3220,Z3220⟩⟩,⟨⟨Z682,Z4918,Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z6455,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7108,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z159,Z3651,Z7595,Z159⟩,⟨Z922,(R (R Z5057 u84 84) u86 86),Z922,Z922⟩,⟨(R Z1919 u102 102),Z5751,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6692,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7746,(R u79 Z343 79)⟩,⟨Z1260,Z5189,Z1260,Z1260⟩,⟨(R u106 Z2180 106),Z6040,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3057 127),Z6828,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4783 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u60 Z1413 60),(R Z5317 u86 86),(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨(R u106 Z2375 106),Z6248,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3248 127),Z6980,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,(R Z4939 u86 86),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5518,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6495 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,Z7143,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,(R Z7350 u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z743 79),Z4969,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,Z5572,Z1791,Z1791⟩,⟨Z2685,Z6548,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z200 1),Z3725,(R Z7639 u94 94),(R u1 Z200 1)⟩,⟨Z1046,(R Z5082 u86 86),Z1046,Z1046⟩,⟨(R Z1999 u40 40),Z5831,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u88 Z2889 88),Z6722,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4097,Z7851,(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1310 u18 18),(R Z5222 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2240 u108 108),Z6090,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z6861,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z599,Z4839,Z599,Z599⟩,⟨(R Z1495 u94 94),(R Z5355 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z6311,Z2454,Z2454⟩,⟨(R u63 (R u60 Z3271 60) 63),Z7015,(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3566,(R Z7435 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z762 15),Z4999,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,Z5628,Z1828,Z1828⟩,⟨(R u113 Z2743 113),Z6588,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3764,Z7687,(R u38 Z260 38)⟩,⟨Z1129,Z5114,Z1129,Z1129⟩,⟨(R u104 Z2074 104),Z5967,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2935,Z6745,Z2935,Z2935⟩⟩,⟨⟨Z459,Z4739,Z459,Z459⟩,⟨Z1364,(R Z5255 u84 84),Z1364,Z1364⟩,⟨Z2317,Z6124,Z2317,Z2317⟩,⟨Z3195,Z6898,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),Z4895,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,(R Z5392 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2531 113),Z6412,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z7072,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z7568,(R u65 Z128 65)⟩,⟨(R u79 Z794 79),Z5033,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1873 38),Z5704,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2781,Z6627,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z305 15),Z3828,(R Z7728 u94 94),(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5149,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2112 106),Z6016,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2998,Z6808,Z2998,Z2998⟩⟩,⟨⟨(R u106 Z498 106),Z4767,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u60 Z1398 60),(R Z5291 u84 84),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2348,Z6158,Z2348,Z2348⟩,⟨(R Z3227 u94 94),Z6962,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z690,(R Z4923 u84 84),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5463,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6462,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3394,(R Z7119 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z164,Z3668,Z7602,Z164⟩,⟨Z941,(R Z5061 u84 84),Z941,Z941⟩,⟨(R u38 Z1929 38),Z5765,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2837 127),Z6702,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3864,Z7766,Z353⟩,⟨Z1268,(R (R Z5195 u84 84) u86 86),Z1268,Z1268⟩,⟨(R (R u106 Z2184 106) u108 108),Z6056,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R Z3068 u124 124),(R Z6833 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4788 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1426,(R Z5327 u86 86),Z1426,Z1426⟩,⟨(R u106 Z2381 106),Z6255,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3252 127),(R Z6984 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z719,(R Z4944 u86 86),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5531,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6504 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,Z7161,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,Z7297,(R u1 Z6 1)⟩,⟨(R u15 Z726 15),(R Z4951 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1736 u42 42),Z5539,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u60 Z2652 60),(R Z6525 u94 94),(R u60 Z2652 60),(R u60 Z2652 60)⟩⟩,⟨⟨Z176,Z3682,Z7610,Z176⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5068 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u38 Z1934 38),Z5778,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),Z6708,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3875,Z7795,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1287 u81 81),(R (R Z5202 u84 84) u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z6063,Z2189,Z2189⟩,⟨(R u60 Z3086 60),Z6839,(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨Z562,(R Z4796 u86 86),Z562,Z562⟩,⟨(R (R Z1445 u84 84) u124 124),(R Z5335 u86 86),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R u106 Z2393 106),Z6280,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3257 127),(R Z6991 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z7374,(R u1 Z39 1)⟩,⟨(R u79 Z748 79),Z4976,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,Z5580,Z1812,Z1812⟩,⟨(R (R Z2698 u84 84) u124 124),Z6560,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,Z7644,(R u65 Z225 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5092,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 Z2007 104),Z5857,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2899 104),Z6729,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z426 1),Z4515,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u82 Z1322 82),(R Z5232 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6096,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u127 Z3163 127),Z6880,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z612,Z4860,Z612,Z612⟩,⟨Z1502,(R Z5365 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2509 49),Z6339,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z7034,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,Z7444,(R u1 Z91 1)⟩,⟨(R u15 Z767 15),Z5009,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1845 104),Z5647,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u38 Z2756 38),Z6599,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z268,Z3773,(R Z7694 u94 94),Z268⟩,⟨(R Z1154 u24 24),Z5128,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5988 u94 94),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2952 113),Z6777,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z482 u42 42),Z4746,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1375,(R Z5265 u84 84),Z1375,Z1375⟩,⟨Z2328,Z6130,Z2328,Z2328⟩,⟨Z3200,Z6920,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),Z4909,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,(R Z5405 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2543 49),Z6440,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3335,Z7097,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z147,Z3639,(R Z7586 u94 94),Z147⟩,⟨(R u82 Z910 82),Z5046,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1887,Z5713,Z1887,Z1887⟩,⟨(R (R Z2803 u86 86) u102 102),Z6663,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3837,Z7733,(R u15 Z320 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5156,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u106 Z2167 106),Z6027,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3013 u124 124),Z6815,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4772 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u60 Z1404 60),(R Z5303 u84 84),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u38 Z2357 38),Z6166,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3235 63),Z6970,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,(R Z4931 u84 84),Z695,Z695⟩,⟨Z1629,Z5470,Z1629,Z1629⟩,⟨(R u49 Z2595 49),Z6484,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3410,Z7128,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7330,(R u1 Z18 1)⟩,⟨(R u15 Z731 15),Z4960,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z5546,Z1765,Z1765⟩,⟨(R u60 Z2662 60),Z6535,(R u60 Z2662 60),(R u60 Z2662 60)⟩⟩,⟨⟨(R Z188 u84 84),Z3688,Z7627,(R Z188 u84 84)⟩,⟨Z980,(R Z5073 u86 86),Z980,Z980⟩,⟨(R u38 Z1944 38),Z5783,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2859,Z6713,Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3880,Z7813,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1294,(R (R Z5207 u84 84) u86 86),Z1294,Z1294⟩,⟨Z2229,Z6071,Z2229,Z2229⟩,⟨(R u60 Z3093 60),Z6845,(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨Z579,Z4820,Z579,Z579⟩,⟨Z1470,(R Z5341 u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6290,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z6998,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,Z7421,(R u65 Z62 65)⟩,⟨(R u79 Z752 79),Z4983,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,Z5594,Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6566,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z7657,(R u65 Z233 65)⟩,⟨Z1084,Z5104,Z1084,Z1084⟩,⟨(R u104 Z2061 104),Z5867,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u88 Z2903 88),Z6735,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4693,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u82 Z1329 82),(R Z5237 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u44 Z2260 44),Z6106,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3175,Z6885,Z3175,Z3175⟩⟩,⟨⟨(R Z616 u108 108),Z4865,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1506,(R Z5372 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2522 49),Z6404,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3300 127),Z7055,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3603,Z7452,(R u1 Z104 1)⟩,⟨(R u79 Z787 79),Z5016,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1851 104),Z5659,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2764,Z6615,Z2764,Z2764⟩⟩,⟨⟨(R Z295 u102 102),Z3799,(R Z7704 u94 94),(R Z295 u102 102)⟩,⟨(R u88 Z1161 88),Z5137,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2099,Z5995,Z2099,Z2099⟩,⟨(R u113 Z2958 113),Z6784,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z486,(R Z4751 u84 84),Z486,Z486⟩,⟨Z1382,(R Z5272 u84 84),Z1382,Z1382⟩,⟨Z2339,Z6136,Z2339,Z2339⟩,⟨Z3211,Z6933,Z3211,Z3211⟩⟩,⟨⟨Z669,Z4915,Z669,Z669⟩,⟨Z1526,(R Z5411 u86 86),Z1526,Z1526⟩,⟨(R u49 Z2549 49),(R Z6450 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z7105,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z154,Z3645,Z7591,Z154⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5051,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1913,Z5739,Z1913,Z1913⟩,⟨(R u63 Z2808 63),Z6670,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,Z7740,(R u79 Z335 79)⟩,⟨Z1242,Z5179,Z1242,Z1242⟩,⟨(R u106 Z2171 106),Z6032,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3036 63),Z6819,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4779 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u60 Z1410 60),(R Z5309 u84 84),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2364,Z6242,Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z6974,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4936 u84 84),Z704,Z704⟩,⟨(R u88 Z1650 88),Z5503,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2610 49),Z6491,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,Z7135,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,Z7341,(R u65 Z23 65)⟩,⟨(R u15 Z739 15),Z4965,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1787,Z5560,Z1787,Z1787⟩,⟨(R u60 Z2667 60),Z6540,(R u60 Z2667 60),(R u60 Z2667 60)⟩⟩,⟨⟨(R Z192 u84 84),Z3704,(R Z7633 u94 94),(R Z192 u84 84)⟩,⟨Z1023,(R Z5077 u86 86),Z1023,Z1023⟩,⟨(R (R u38 Z1950 38) u40 40),Z5824,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6719,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z394 104),Z4049,Z7837,(R u104 Z394 104)⟩,⟨Z1301,(R Z5214 u84 84),Z1301,Z1301⟩,⟨(R Z2236 u108 108),Z6080,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3136 63),Z6854,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z586,Z4825,Z586,Z586⟩,⟨Z1492,(R Z5351 u86 86),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6304,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7012,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,Z7432,(R u65 Z66 65)⟩,⟨(R u15 Z759 15),Z4990,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,Z5612,Z1822,Z1822⟩,⟨(R u113 Z2732 113),Z6579,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3761,Z7683,Z244⟩,⟨(R (R Z1099 u18 18) u24 24),Z5110,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u104 Z2065 104),Z5956,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2920 49),Z6739,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4736,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R Z5250 u84 84),Z1343,Z1343⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨Z3188,(R Z6890 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),Z4889,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R Z5378 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6409,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z7069,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7486,(R u65 Z118 65)⟩,⟨(R u79 Z791 79),Z5030,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z1863 104),Z5669,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u38 Z2769 38),Z6620,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3823,(R Z7711 u94 94),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1217 88),Z5144,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2107 u42 42),Z6007,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z2978 60),Z6791,(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨(R u106 Z495 106),Z4758,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1392,(R Z5286 u84 84),Z1392,Z1392⟩,⟨Z2344,Z6147,Z2344,Z2344⟩,⟨Z3224,Z6945,Z3224,Z3224⟩⟩,⟨⟨Z683,Z4920,Z683,Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5439,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6456,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3375,Z7115,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,Z3661,Z7596,Z160⟩,⟨Z925,(R Z5058 u84 84),Z925,Z925⟩,⟨(R Z1920 u102 102),Z5762,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2823 63),Z6695,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z7747,(R u79 Z344 79)⟩,⟨Z1262,Z5191,Z1262,Z1262⟩,⟨(R u106 Z2181 106),Z6052,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3061 127),(R Z6829 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4784 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u60 Z1414 60),(R Z5319 u86 86),(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨Z2377,(R Z6250 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3249 127),Z6981,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,(R Z4940 u86 86),Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5521,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6496 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,Z7149,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3524,(R Z7351 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z744 79),Z4971,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,Z5573,Z1796,Z1796⟩,⟨(R Z2694 u124 124),Z6555,(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3726,(R Z7640 u94 94),(R u1 Z201 1)⟩,⟨Z1048,(R Z5083 u86 86),Z1048,Z1048⟩,⟨(R Z2001 u40 40),Z5832,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2892 88),Z6723,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4189 u84 84) u86 86),Z7852,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1311,(R Z5224 u84 84),Z1311,Z1311⟩,⟨Z2241,Z6091,Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6862,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z602,Z4849,Z602,Z602⟩,⟨(R Z1496 u94 94),(R Z5359 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2478 u40 40),Z6312,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),Z7024,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R Z7438 u94 94),(R u65 Z70 65)⟩,⟨(R u15 Z763 15),Z5002,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z1832 44),Z5629,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2744 113),Z6591,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z261,Z3765,(R Z7688 u94 94),Z261⟩,⟨Z1141,Z5115,Z1141,Z1141⟩,⟨(R u104 Z2075 104),Z5968,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2940 113),Z6746,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z460,Z4740,Z460,Z460⟩,⟨Z1366,(R Z5257 u84 84),Z1366,Z1366⟩,⟨Z2318,(R Z6125 u94 94),Z2318,Z2318⟩,⟨Z3196,Z6899,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),(R Z4904 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1514,(R Z5393 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2534 113),Z6416,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7074,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7577,(R u65 Z129 65)⟩,⟨Z810,Z5035,Z810,Z810⟩,⟨(R u38 Z1874 38),Z5706,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2790,Z6628,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R Z7729 u94 94),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5151,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2113 106),Z6019,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3001 106),Z6809,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z499,(R (R Z4768 u84 84) u86 86),Z499,Z499⟩,⟨Z1399,(R Z5298 u84 84),Z1399,Z1399⟩,⟨(R u38 Z2350 38),Z6159,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3228 u94 94),Z6965,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z691,(R Z4924 u84 84),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5465,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6464,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z7120 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z165,Z3670,Z7604,Z165⟩,⟨Z960,(R Z5062 u84 84),Z960,Z960⟩,⟨(R u38 Z1930 38),Z5767,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2840 127),Z6703,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z354,Z3866,Z7767,Z354⟩,⟨(R Z1282 u81 81),(R (R Z5196 u84 84) u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6058 u94 94),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u60 Z3073 60),(R Z6835 u94 94),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4789 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1432,(R Z5328 u86 86),Z1432,Z1432⟩,⟨Z2384,Z6256,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z6986 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4946 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5532,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6512 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z7168,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35279 ok35279)

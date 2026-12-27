import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s25153 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119857706909763) (lf 90117) (lf 90117)) (node (lf 1333088032240467976) (lf 8264979109117012951084) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16443482329) (lf 1062972121162809418) (lf 16443482329) (lf 16443482329)) (node (lf 16577880279) (lf 129753513033766) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 131952334995510) (lf 13624500363) (lf 13624500363)) (node (lf 32439284424723) (lf 119854821228608) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980353181) (lf 7305757404690416893960) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 120959567364166) (lf 2056431) (lf 2056431))) (node (node (lf 1243008891726479364) (lf 774698308798349328) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 139100905906333) (lf 846753702135431180) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369543845) (lf 7969795157547918180364) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 1098981670956695612) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614215221262) (lf 1008892084880932892) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 12819251250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298240007368016167084) (lf 107757508788244) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490135))) (node (node (node (lf 2483101701) (lf 1134996725959720976) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 8855446056262632734764) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798002144061571270) (lf 1099008066416705644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598971) (lf 972868784883367974) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537279629) (lf 10939727936) (lf 10537279629) (lf 10537279629)) (node (lf 134153036513444) (lf 8265123247394833252438) (lf 134153036513444) (lf 134153036513444)) (node (lf 106390194929471084095537184) (lf 9002893888271801679880) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 120960775323736) (lf 8658034753) (lf 8658034753))) (node (node (lf 1777815) (lf 9297996761853464100880) (lf 1777815) (lf 1777815)) (node (lf 680003) (lf 1564692) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 8707754992490189996044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 909834882237677636) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 1008892086491807772) (lf 2214830097) (lf 2214830097)) (node (lf 15906414733) (lf 14496292952) (lf 15906414733) (lf 15906414733)) (node (lf 16040911023) (lf 1062977062656868372) (lf 16040911023) (lf 16040911023)) (lf 3539297))) (node (node (node (lf 4765048839) (lf 102265520603176) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 1008908577555300406) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133398212635) (lf 882780298318872584) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 8117414162626811232298) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745222795) (lf 123156242038880) (lf 11745222795) (lf 11745222795)) (node (lf 103916399583387) (lf 118760074371160) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 9003056017858387312648) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 882803388868755506) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 8265123208911926280208) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 14966620196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 8707854071681992327180) (lf 7315742795) (lf 7315742795)) (node (lf 3473723) (lf 8560280150977884684358) (lf 3473723) (lf 3473723))) (node (node (lf 417827) (lf 1008901980485435432) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 1004410481660166204) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 11006509092) (lf 140753663541480) (lf 140753663541480)) (lf 3506545))) (node (node (node (lf 9740061023700435124228) (lf 1135001675037114412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877763674252) (lf 8265105217603160948794) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1567305453124927516) (lf 108860778528776) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056887) (lf 111063291478076) (lf 1056887) (lf 1056887))) (node (node (lf 720655664502898824) (lf 774698303698042896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723570860077) (lf 945830694914506760) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 93467883945996) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 8560172059089269456956) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 774704901438930972) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047159877) (lf 1004410480183771174) (lf 7047159877) (lf 7047159877)) (node (lf 68727060930605) (lf 13556596756) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 1099008059235991632) (lf 3342661) (lf 3342661))) (node (node (lf 30239724216359) (lf 1008923970718318632) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512453668770955282) (lf 1098986074036666436) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867109) (lf 8560262117887677497380) (lf 68727597867109) (lf 68727597867109)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 774708755769425936) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1008900880973955116) (lf 1400875) (lf 1400875)) (node (lf 134155184308434) (lf 129757338239056) (lf 134155184308434) (lf 134155184308434)) (node (lf 13872528070710259515496) (lf 7453331373773036159014) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15944059559941) (lf 963872585778118714) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550824083) (lf 131949449314368) (lf 12550824083) (lf 12550824083)) (node (lf 778327) (lf 7969840191345168711688) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 118760812511306) (lf 2023615) (lf 2023615))) (node (node (lf 1243008891726479364) (lf 7600842263873569800208) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516151) (lf 909832137485139980) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 7969840193544191967244) (lf 7047274535) (lf 7047274535)) (node (lf 3506473) (lf 8560262131081817030716) (lf 3506473) (lf 3506473))) (node (node (lf 1564833) (lf 8043708243428550230044) (lf 1564833) (lf 1564833)) (node (lf 15772377291) (lf 13154902084) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 108857020432404) (lf 7584210991) (lf 7584210991)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 89620667088924) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 9298239971626505338924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798001593970114710) (lf 6936606350433440595976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 103365502009386) (lf 16846250171) (lf 16846250171))) (node (node (lf 11611119757) (lf 1008919579315667022) (lf 11611119757) (lf 11611119757)) (node (lf 65424633159703) (lf 1008923972329013334) (lf 65424633159703) (lf 65424633159703)) (node (lf 1013431976714764448) (lf 972852292208951304) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050865) (lf 127558113624156) (lf 17249050865) (lf 17249050865))) (node (node (lf 1777801) (lf 1008885487811166224) (lf 1777801) (lf 1777801)) (node (lf 1728707) (lf 122608700391444) (lf 1728707) (lf 1728707)) (node (lf 8121032807) (lf 972854491232206860) (lf 8121032807) (lf 8121032807)) (node (lf 3277107) (lf 1044942872669454404) (lf 3277107) (lf 3277107))) (node (node (lf 6509830161) (lf 1134992876326813724) (lf 6509830161) (lf 6509830161)) (node (lf 129755929673868) (lf 15570821224) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129722695761) (lf 7969741127546529169444) (lf 62129722695761) (lf 62129722695761)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 123151745310760) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 138546787123254) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410684874907) (lf 1044909887320129544) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 1062942977796210730) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13892968591) (lf 138549404860536) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109995) (lf 122604673466376) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 801717702841499660) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 972875381953134642) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 1008885489422041104) (lf 14698373275) (lf 14698373275)) (node (lf 5973270597) (lf 1004413778584485924) (lf 5973270597) (lf 5973270597)) (node (lf 7181262891) (lf 9003074034455920082956) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 1044946171204337738) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 102258876825640) (lf 1466531) (lf 1466531)) (node (lf 7583965263) (lf 1044940129527726140) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 127554355527716) (lf 7852679219) (lf 7852679219)) (lf 3277173))) (node (node (node (lf 1138699) (lf 927837191689322542) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 9298140900131284402234) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709890977949) (lf 120955406614536) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 120958896275516) (lf 1007727) (lf 1007727))) (node (node (lf 87970662154376) (lf 963849490866176016) (lf 87970662154376) (lf 87970662154376)) (node (lf 68723839311901) (lf 1044909887320743944) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 97865930522636) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 7969885255928744820796) (lf 3522845) (lf 3522845))) (node (node (lf 990895282853224602) (lf 8264916049926136627228) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5973352457) (lf 1004421475300212774) (lf 5973352457) (lf 5973352457)) (node (lf 13429788193594314407980) (lf 15570108436) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244363) (lf 8707908156658962727000) (lf 3244363) (lf 3244363))) (node (node (lf 30239724199943) (lf 123153356161064) (lf 30239724199943) (lf 30239724199943)) (node (lf 16309248211) (lf 1004418178912763974) (lf 16309248211) (lf 16309248211)) (node (lf 1675407238955417700) (lf 6936741474914936373286) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 89619861864464) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 8265069181109560524844) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 1044950569250971730) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199448) (lf 8560172046994641551398) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 9887652997286160605194) (lf 102265521111098) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1466533) (lf 8265105228598277226574) (lf 1466533) (lf 1466533)) (node (lf 1827031) (lf 9002857859474782650376) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 14496235600) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 79169132609552) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702560) (lf 945832893937762316) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16577798375) (lf 882782498147827724) (lf 16577798375) (lf 16577798375)) (node (lf 3260715) (lf 9003002003250161090620) (lf 3260715) (lf 3260715))) (node (node (lf 1564827) (lf 8265105201110486532124) (lf 1564827) (lf 1564827)) (node (lf 14832722117) (lf 14966898758) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 118753162035220) (lf 7449731119) (lf 7449731119)) (lf 3342685))) (node (node (node (lf 11074084997) (lf 963859940924637212) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 8264979110216524578862) (lf 33538124898341) (lf 33538124898341)) (node (lf 8120901719) (lf 8117197971152999383048) (lf 8120901719) (lf 8120901719)) (node (lf 68727732019293) (lf 115460130095146) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1140973575) (lf 1008923977362178134) (lf 1140973575) (lf 1140973575)) (node (lf 1531963) (lf 8855446081551400173658) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 7969939270536971042824) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 134155988795496) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 7896134284241535614992) (lf 6107144219) (lf 6107144219)) (node (lf 1613957) (lf 14965932052) (lf 1613957) (lf 1613957)) (node (lf 8121032745) (lf 1098955282677628940) (lf 8121032745) (lf 8121032745)) (node (lf 3408183) (lf 8707854102468317904964) (lf 3408183) (lf 3408183))) (node (node (lf 15100813469) (lf 927836086473162792) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 16376127604) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 7231889378995314442276) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3260781))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 1008926169741606966) (lf 130303739125901) (lf 130303739125901)) (node (lf 9224371956933029675162) (lf 7969732104954111623176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 107764085456946) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10035172900632860393480) (lf 6862891436130552741904) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9224227824150620029082) (lf 12818907144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 6272631652368769122316) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 8707809056576439468082) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 774704900767809564) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047094343) (lf 1004421475165995044) (lf 7047094343) (lf 7047094343)) (node (lf 15906726059) (lf 11140382740) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 1044950569250865232) (lf 3473729) (lf 3473729))) (node (node (lf 10773096719422698307588) (lf 113254932676648) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 62127843434513) (lf 1004411581708681284) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 846766895268331556) (lf 16577880275) (lf 16577880275)) (lf 3375481))) (node (node (node (lf 5033517067) (lf 95668451344430) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 1135009369001230394) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832853149) (lf 6936777487219280986120) (lf 14832853149) (lf 14832853149)) (node (lf 909407) (lf 108864805060676) (lf 909407) (lf 909407))) (node (node (lf 3422740499) (lf 79172890591248) (lf 3422740499) (lf 3422740499)) (node (lf 12685107357) (lf 76972189450252) (lf 12685107357) (lf 12685107357)) (node (lf 15906709733) (lf 118756651761676) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 9002902924058358759484) (lf 3178789) (lf 3178789))) (node (node (lf 270363) (lf 927827290380222492) (lf 270363) (lf 270363)) (node (lf 12101532535098593296392) (lf 1099000915765919782) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 15906726061) (lf 891810587452260372) (lf 15906726061) (lf 15906726061)) (node (lf 3359055) (lf 9003056064037875679324) (lf 3359055) (lf 3359055))) (node (node (lf 95668720124038) (lf 138546787581992) (lf 95668720124038) (lf 95668720124038)) (node (lf 8929206034056095482002) (lf 1044943972181205062) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 103365233573926) (lf 16980549861) (lf 16980549861)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 981874338628845584) (lf 1335435) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 963864886311043116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 103366625961301253300994070) (lf 1062968266563772504) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255332411) (lf 7748542329347709157414) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731940491) (lf 123151745286179) (lf 9731940491) (lf 9731940491)) (node (lf 1548453) (lf 1008919574282502222) (lf 1548453) (lf 1548453)) (node (lf 53332555735073) (lf 7969876220142187741192) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658067553) (lf 16375513168) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 1134986279256506384) (lf 14429642899) (lf 14429642899)) (node (lf 1441222253865320480) (lf 1044957718492545036) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911015) (lf 891789697402585100) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 891820483728162884) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 8855419025868775440412) (lf 1826967) (lf 1826967)) (node (lf 14832722061) (lf 1826896) (lf 14832722061) (lf 14832722061)) (node (lf 16175194287) (lf 990910671452045332) (lf 16175194287) (lf 16175194287)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 1134996726765027356) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723179) (lf 8265069182209072152622) (lf 59927477723179) (lf 59927477723179)) (node (lf 15101272279) (lf 738665108095533064) (lf 15101272279) (lf 15101272279)) (node (lf 68727329235005) (lf 134151828045866) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956875) (lf 1008926176385433690) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550665754) (lf 1135026961187274842) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843843) (lf 8707836055084459556872) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 7748479285549995622450) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 927820696129224720) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 129757338238996) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638249700) (lf 8117540246923703418892) (lf 15638249700) (lf 15638249700)) (node (lf 3522871) (lf 972886377069412422) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 1080958476085461032) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929432590) (lf 1004410480989077554) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419347177) (lf 103365099356196) (lf 141303419347177) (lf 141303419347177)) (lf 3375473))) (node (node (node (lf 1140924423) (lf 927836092177694764) (lf 1140924423) (lf 1140924423)) (node (lf 130304812884109) (lf 1080966172667019322) (lf 130304812884109) (lf 130304812884109)) (node (lf 53332555816989) (lf 93467615510536) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513899808129212) (lf 129754318340146) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10035389081661512712200) (lf 8264843985735028801552) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35738222026797) (lf 882780300131205128) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 738667310071709708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227925) (lf 8707854092572713254962) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280084) (lf 1080949679992406044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047012361) (lf 1099000915631702052) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 11945787412) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 1044956066809086032) (lf 3178821) (lf 3178821))) (node (node (lf 10773348923200854310916) (lf 8053588008) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192721) (lf 972885278027612228) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 9002902910864219226148) (lf 16309182643) (lf 16309182643)) (lf 3473785))) (node (node (node (lf 13624254603) (lf 113260637044790) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 981902372551442496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101304989) (lf 8560090965708674318344) (lf 15101304989) (lf 15101304989)) (node (lf 2105583) (lf 129755526299716) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 7600833256674315042832) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021021) (lf 12818939916) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 134149814779916) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 972880879511273532) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 8264979100320919928860) (lf 221207) (lf 221207)) (node (lf 12175328519692063694914) (lf 122606955659306) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091565) (lf 1044932977064558612) (lf 139104396091565) (lf 139104396091565)) (lf 3227987)) (node (node (lf 22542605918217) (lf 927836086473244716) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832787653) (lf 122609103142986) (lf 14832787653) (lf 14832787653)) (node (lf 8121147479) (lf 115459861659686) (lf 8121147479) (lf 8121147479)) (lf 10939293736))))) (node (node (node (node (node (lf 155653) (lf 138549404860483) (lf 155653) (lf 155653)) (node (lf 1333122667058085924) (lf 837764096744439852) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16443449541) (lf 1099000918181838922) (lf 16443449541) (lf 16443449541)) (node (lf 16577781975) (lf 134151559610406) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 138549404860470) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 1080987063388209216) (lf 63225878470707) (lf 63225878470707)) (node (lf 1826911) (lf 7453331357280361742344) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 127556637229126) (lf 2056415) (lf 2056415))) (node (node (lf 1243008891726479364) (lf 9297933711458680799248) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1135011022429847708) (lf 1004410478438940684) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 7305757406889440149516) (lf 1892455) (lf 1892455)) (node (lf 3375401) (lf 7969939299124273365052) (lf 3375401) (lf 3375401))) (node (node (lf 1319067) (lf 1080949679992602652) (lf 1319067) (lf 1319067)) (node (lf 14698537163) (lf 14966734898) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 972885277557686292) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 89620666974236) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 1008900882584829996) (lf 102816082649227) (lf 102816082649227)) (node (lf 8191327264458147414166) (lf 630578715964833800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315739) (lf 8560262118987189125158) (lf 16846315739) (lf 16846315739))) (node (node (lf 11611021453) (lf 138549404860480) (lf 11611021453) (lf 11611021453)) (node (lf 30239992635415) (lf 8855419057754612645974) (lf 30239992635415) (lf 30239992635415)) (node (lf 106390194929471084095471648) (lf 891787498379329544) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 127557845188696) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319049) (lf 927820693310537744) (lf 1319049) (lf 1319049)) (node (lf 1614019) (lf 1826836) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 9002902897670079692812) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 8560199085085080240196) (lf 3522863) (lf 3522863))) (node (node (lf 4362346525) (lf 9298167905236374257692) (lf 4362346525) (lf 4362346525)) (node (lf 15906611341) (lf 14967046232) (lf 15906611341) (lf 15906611341)) (node (lf 16040714415) (lf 91270471270436) (lf 16040714415) (lf 16040714415)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 10939269160) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 113254932676662) (lf 59927477723149) (lf 59927477723149)) (node (lf 104576584825608357357961242) (lf 891787497707831304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 8707709972986590625834) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 13892706443) (lf 123158389522528) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393259) (lf 129757338239039) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 9003074032256896827400) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 8560172053591711318066) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 981863891657768976) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 1004410480049553444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 9003001976861882023948) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 8707854103567829532742) (lf 3506491) (lf 3506491))) (node (node (lf 1351843) (lf 4295409704) (lf 1351843) (lf 1351843)) (node (lf 1071978770998018190) (lf 122608163618876) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663525096) (lf 115459727441956) (lf 140753663525096) (lf 140753663525096)) (lf 3539313))) (node (node (node (lf 9731907719) (lf 95668450803758) (lf 9731907719) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 963872582892437562) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1567320846489067548) (lf 111059801817096) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056879) (lf 12617121852) (lf 1056879) (lf 1056879))) (node (node (lf 79724123619464) (lf 79168461406224) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723570860061) (lf 972852292678778888) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 6936741460621285212172) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 8707746011679214305340) (lf 3391773) (lf 3391773))) (node (node (lf 121508719730829) (lf 774704902110019612) (lf 121508719730829) (lf 121508719730829)) (node (lf 5973254153) (lf 1004411579695415334) (lf 5973254153) (lf 5973254153)) (node (lf 68726792429613) (lf 655380) (lf 68726792429613) (lf 68726792429613)) (node (lf 3457353) (lf 8560280160873489334360) (lf 3457353) (lf 3457353))) (node (node (lf 56628003282983) (lf 117655797940264) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698602707) (lf 1099000917779185732) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681444) (lf 8707836070477622345764) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 783715955024183312) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 1080958476085624876) (lf 32438747504683) (lf 32438747504683)) (node (lf 134154915823812) (lf 134155384815696) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872528070710259515480) (lf 8117414160427787976742) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 24740152582149) (lf 981886984287633466) (lf 24740152582149) (lf 24740152582149)) (node (lf 16308986035) (lf 1135039055815114816) (lf 16308986035) (lf 16308986035)) (node (lf 778319) (lf 8117414143935113560072) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 127556905664586) (lf 1958111) (lf 1958111))) (node (node (lf 151734483853316) (lf 8264925050528321617936) (lf 151734483853316) (lf 151734483853316)) (node (lf 516143) (lf 909804096918732812) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 8560136003903971360780) (lf 7986798631) (lf 7986798631)) (node (lf 3522857) (lf 8707836083671761879100) (lf 3522857) (lf 3522857))) (node (node (lf 1826977) (lf 8265069172313467502620) (lf 1826977) (lf 1826977)) (node (lf 14698504331) (lf 13154115652) (lf 14698504331) (lf 14698504331)) (node (lf 7449960527) (lf 972886377069330452) (lf 7449960527) (lf 7449960527)) (lf 3244381))) (node (node (node (lf 4630683653) (lf 837759151358033948) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 1135001672419835948) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1777753) (lf 7231754255613330292744) (lf 1777753) (lf 1777753)) (node (lf 16846119099) (lf 107763548586026) (lf 16846119099) (lf 16846119099))) (node (node (lf 6346382602072256233604) (lf 1080977171206242382) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 9298167937122211463254) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9445746397716005191840) (lf 1044909887320621064) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050849) (lf 129757136912476) (lf 17249050849) (lf 17249050849))) (node (node (lf 118757994446984) (lf 1080943082922835984) (lf 118757994446984) (lf 118757994446984)) (node (lf 1613893) (lf 122608834625556) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 990868890010124300) (lf 8121098345) (lf 8121098345)) (node (lf 3309875) (lf 1062957271447371844) (lf 3309875) (lf 3309875))) (node (node (lf 6510092321) (lf 94561624227880) (lf 6510092321) (lf 6510092321)) (node (lf 129757137682572) (lf 15571083368) (lf 129757137682572) (lf 129757137682572)) (node (lf 111225898279995991999184976) (lf 8707610890496253411364) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342691))) (node (node (node (lf 11208351879) (lf 131952334995496) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 1008919572671742006) (lf 130303739125925) (lf 130303739125925)) (node (lf 138003407855771) (lf 1062924286098046984) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224653501) (lf 8707836073776157229098) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7600842263877932630150) (lf 702640709391581200) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109979) (lf 738665112055087112) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 882782497342128140) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 1044932977064804402) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 9298167898639304491024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047012421) (lf 122606553006116) (lf 7047012421) (lf 7047012421)) (node (lf 16040960235) (lf 11006148628) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 9002983996548232970314) (lf 3375425) (lf 3375425))) (node (node (lf 1351717) (lf 1008908577555300392) (lf 1351717) (lf 1351717)) (node (lf 5436465169) (lf 1062972120223285308) (lf 5436465169) (lf 5436465169)) (node (lf 7986896947) (lf 129753378816036) (lf 7986896947) (lf 7986896947)) (lf 3309941))) (node (node (node (lf 2885787659) (lf 981880387217866798) (lf 2885787659) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 1008908579166224442) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1810651) (lf 127552476479496) (lf 1810651) (lf 1810651)) (node (lf 1007711) (lf 127555966140476) (lf 1007711) (lf 1007711))) (node (node (lf 1204243) (lf 981863889644093456) (lf 1204243) (lf 1204243)) (node (lf 68723570745373) (lf 1062924286098661384) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 103363488743436) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 8117459208518689669180) (lf 3408159) (lf 3408159))) (node (node (lf 8117414157133615939724) (lf 8855211860285916020764) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047094281) (lf 1044926379995160614) (lf 7047094281) (lf 7047094281)) (node (lf 13429788191944845590572) (lf 15838576660) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260747) (lf 9003056061838852423768) (lf 3260747) (lf 3260747))) (node (node (lf 56628540203047) (lf 1135030259721961512) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569875) (lf 972886377539240006) (lf 14698569875) (lf 14698569875)) (node (lf 1675407239156768868) (lf 7453250308979743342630) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 79169334018064) (lf 1204359) (lf 1204359)) (node (lf 32438747488267) (lf 927836089292013612) (lf 32438747488267) (lf 32438747488267)) (node (lf 48934106587207) (lf 1062964968028889170) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 8707745999584586399782) (lf 2056315) (lf 2056315))) (node (node (lf 9887652997285959254020) (lf 1135009371618508858) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2007219) (lf 8855401038958056620110) (lf 2007219) (lf 2007219)) (node (lf 1827023) (lf 7305793433487435923464) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 14764703824) (lf 2105473) (lf 2105473))) (node (node (lf 1237139) (lf 927820693310455824) (lf 1237139) (lf 1237139)) (node (lf 1441222253865320508) (lf 972854491702034444) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15638257863) (lf 8560172032700990390284) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 9003056046445689634876) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 963856090218020892) (lf 1826971) (lf 1826971)) (node (lf 15906463941) (lf 14966931530) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 120952453726228) (lf 16175194347) (lf 16175194347)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 981874339434151964) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1008901980485582894) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120967257) (lf 8559919828922833928200) (lf 8120967257) (lf 8120967257)) (node (lf 70926889558125) (lf 118758665027626) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3154255887) (lf 117658683899990) (lf 3154255887) (lf 3154255887)) (node (lf 33539064487979) (lf 1008926171352268890) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 8707809033486695284744) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 134156257230956) (lf 3195139) (lf 3195139))) (node (node (lf 3959644179) (lf 8043708236831480463376) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 115455096930324) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 8560235083095773691916) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424567) (lf 8707908145663846449220) (lf 3424567) (lf 3424567))) (node (node (lf 1319057) (lf 963864884028997672) (lf 1319057) (lf 1319057)) (node (lf 44535523139655) (lf 16375513183) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 765702101975515172) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309933))) (node (node (node (lf 13356032135) (lf 94568939175980) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 123153356161078) (lf 103915460010125) (lf 103915460010125)) (node (lf 9224371956933029609626) (lf 91268592222216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 11946033202) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10035389073414974177288) (lf 702640711002193936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9224227824150619963546) (lf 14966390792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 90169349013516) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 8117540267814424346674) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569877) (lf 837755296490520604) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436399625) (lf 990896932388569124) (lf 5436399625) (lf 5436399625)) (node (lf 16040943787) (lf 11408850964) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 1044953867785797712) (lf 3506497) (lf 3506497))) (node (node (lf 10773348923201055662114) (lf 117653516058664) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7584096337) (lf 1004413780731969604) (lf 7584096337) (lf 7584096337)) (node (lf 16577880243) (lf 8117414159328276348964) (lf 16577880243) (lf 16577880243)) (lf 3408249))) (node (node (node (lf 9597722763) (lf 1135002774548742190) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 1008919572671742016) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103053766813) (lf 7231925392399170682888) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 13153992772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570453523) (lf 1134986279256391696) (lf 5570453523) (lf 5570453523)) (node (lf 16980091067) (lf 1004392886252634124) (lf 16980091067) (lf 16980091067)) (node (lf 16443580645) (lf 120955675049996) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 7969903270327254335548) (lf 3195173) (lf 3195173))) (node (node (lf 270359) (lf 1008892084880850972) (lf 270359) (lf 270359)) (node (lf 12101532535098593280008) (lf 12819185706) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175177957) (lf 97861903990804) (lf 16175177957) (lf 16175177957)) (node (lf 3490127) (lf 9003074078436385194076) (lf 3490127) (lf 3490127))) (node (node (lf 126455515504802) (lf 783720897457799212) (lf 126455515504802) (lf 126455515504802)) (node (lf 14832836819) (lf 1062958370959122502) (lf 14832836819) (lf 14832836819)) (node (lf 2072821) (lf 107763280150566) (lf 2072821) (lf 2072821)) (lf 3506559)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008895936393117712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 9298122878036193493036) (lf 102816082665643) (lf 102816082665643)) (node (lf 103367511432038939215052822) (lf 1044956072647655516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255266875) (lf 8117477210822571278374) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537246859) (lf 123156241842240) (lf 10537246859) (lf 10537246859)) (node (lf 2007229) (lf 9298167932724164952142) (lf 2007229) (lf 2007229)) (node (lf 53332287299617) (lf 8117450172732132589576) (lf 53332287299617) (lf 53332287299617)) (node (lf 8658067521) (lf 118761349382226) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 837748699823554576) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 1062954524816015372) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 7748524300655548481548) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 7969885260326791331908) (lf 3408175) (lf 3408175))) (node (node (lf 1564815) (lf 981870488727535644) (lf 1564815) (lf 1564815)) (node (lf 15906463885) (lf 14094426194) (lf 15906463885) (lf 15906463885)) (node (lf 16040943823) (lf 1044953867785797652) (lf 16040943823) (lf 16040943823)) (lf 3473761))) (node (node (node (lf 1543577607) (lf 94568939094056) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964941) (lf 8265105211006091182126) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843417) (lf 9126969352) (lf 1843417) (lf 1843417)) (node (lf 68726792364093) (lf 801734197529428010) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731956871) (lf 1080983768276009050) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550600218) (lf 1080987063925211232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 9002983960264349253640) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 7969840214434912895026) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 9298086833846011674640) (lf 10537361547) (lf 10537361547)) (node (lf 127007486173319) (lf 134155384815636) (lf 127007486173319) (lf 127007486173319)) (node (lf 16108036326) (lf 8707836057283482812428) (lf 16108036326) (lf 16108036326)) (node (lf 3359035) (lf 1044943972181082182) (lf 3359035) (lf 3359035))) (node (node (lf 303139) (lf 94566053412904) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 1004411580500721714) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 107763145932836) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3408241))) (node (node (node (lf 22541129293829) (lf 981879287706239020) (lf 22541129293829) (lf 22541129293829)) (node (lf 846771849111306380) (lf 102262634971194) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 68725718605853) (lf 97865662087176) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 134152364916786) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 79724190736521) (lf 8855139796094808195088) (lf 79724190736521) (lf 79724190736521)) (node (lf 35738222026781) (lf 1004410478170505224) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 7969732107153134878732) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8707908135768241799218) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 85769960357916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5973352517) (lf 12819152934) (lf 5973352517) (lf 5973352517)) (node (lf 1941613) (lf 12616957972) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 1062970465587003472) (lf 3227973) (lf 3227973))) (node (node (lf 15369347237) (lf 138546787123240) (lf 15369347237) (lf 15369347237)) (node (lf 1728595) (lf 1004421477313478724) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 972867685371740196) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506553))) (node (node (node (lf 11476787339) (lf 117658683621430) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 1008923970718318656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103322218653) (lf 8707664918298619166728) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 134153572876356) (lf 2105567) (lf 2105567))) (node (node (lf 14161240211) (lf 7895981161854204739600) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 14966423564) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 7305712370893166362636) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 990895278289190972) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 8855274910680699322396) (lf 221199) (lf 221199)) (node (lf 12175256455500754599946) (lf 1044928579018416170) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177901) (lf 103359462211604) (lf 16175177901) (lf 16175177901)) (lf 3277139)) (node (node (lf 57727112241189) (lf 1008900880973873196) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443482323) (lf 945866978798223434) (lf 16443482323) (lf 16443482323)) (node (lf 8121147447) (lf 118758396592166) (lf 8121147447) (lf 8121147447)) (lf 95668450910254))))) (node (node (node (node (node (lf 155659) (lf 734172510832263184) (lf 155659) (lf 155659)) (node (lf 1333122667058085896) (lf 9297996777246626889772) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16443482309) (lf 122609640030288) (lf 16443482309) (lf 16443482309)) (node (lf 135805928259798) (lf 7453286337776762372134) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1155085) (lf 102265520652346) (lf 1155085) (lf 1155085)) (node (lf 11289920813158002606098) (lf 123153356161088) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 794719) (lf 846751502105542664) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 129755660517446) (lf 2056383) (lf 2056383))) (node (node (lf 151734483853330) (lf 783705503623921680) (lf 151734483853330) (lf 151734483853330)) (node (lf 532543) (lf 891789698409218060) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 846753701128798220) (lf 7449944167) (lf 7449944167)) (node (lf 3424553) (lf 8707809062073997606972) (lf 3424553) (lf 3424553))) (node (node (lf 1319063) (lf 85769960554524) (lf 1319063) (lf 1319063)) (node (lf 15772278987) (lf 12819333180) (lf 15772278987) (lf 15772278987)) (node (lf 7584211047) (lf 1044942872669356052) (lf 7584211047) (lf 7584211047)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 774708756574732316) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 9298167914032467279916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798002144061571222) (lf 6051162634893771505672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315707) (lf 8707854085975643488294) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537246853) (lf 981897979403911246) (lf 10537246853) (lf 10537246853)) (node (lf 65424633258023) (lf 981902374564741206) (lf 65424633258023) (lf 65424633258023)) (node (lf 106390194929471083827036192) (lf 7969885227341442498568) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969217) (lf 129756868477016) (lf 8657969217) (lf 8657969217))) (node (node (lf 14563942537) (lf 963849490866372624) (lf 14563942537) (lf 14563942537)) (node (lf 1630403) (lf 122607492284436) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 9002920912068589207564) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 972885277557784644) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 1080949680529866780) (lf 6509830173) (lf 6509830173)) (node (lf 129757137682628) (lf 14765514844) (lf 129757137682628) (lf 129757137682628)) (node (lf 8855513644349823500462) (lf 6936723459416915230756) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228003))) (node (node (node (lf 10134560903) (lf 119857706909736) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 123151745286198) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 104576584825608357357895706) (lf 74772159561736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 8560172049193664806954) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745222791) (lf 1135030262339436640) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393243) (lf 1004379691844468744) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 738667307118788620) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 8117477217419641045042) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 9298140877041540218896) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 891802892548751396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 8707908114877520871436) (lf 7449960523) (lf 7449960523)) (node (lf 3309885) (lf 9003002008747719229510) (lf 3309885) (lf 3309885))) (node (node (lf 1368227) (lf 117653515976744) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 972880879981101116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 118758262374436) (lf 1990771) (lf 1990771)) (lf 3178869))) (node (node (node (lf 9731907717) (lf 837765199141748782) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763625100) (lf 8265123232001670463546) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101305051) (lf 9127460872) (lf 15101305051) (lf 15101305051)) (node (lf 1056863) (lf 115461338054716) (lf 1056863) (lf 1056863))) (node (node (lf 87970662170764) (lf 79169132494864) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738221912093) (lf 1004421473286946824) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 765688907835981836) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 7453376421863937851452) (lf 3473693) (lf 3473693))) (node (node (lf 846764701413228684) (lf 7895981168451274506268) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7046995977) (lf 122606687223846) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314408036) (lf 14496235540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490121) (lf 8707854113463434182744) (lf 3490121) (lf 3490121))) (node (node (lf 30239321546759) (lf 1008926169741606952) (lf 30239321546759) (lf 30239321546759)) (node (lf 16309215443) (lf 909835982755938374) (lf 16309215443) (lf 16309215443)) (node (lf 1675407239156768882) (lf 8707908128071660404772) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 89619861782544) (lf 1204357) (lf 1204357)) (node (lf 58827026571307) (lf 94566053576748) (lf 58827026571307) (lf 58827026571307)) (node (lf 134155184259268) (lf 972892974609006674) (lf 134155184259268) (lf 134155184259268)) (node (lf 13872496543863466164312) (lf 8707709970787567370278) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 24740957921293) (lf 1008908582051905594) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376418857106) (lf 138546787582016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1843423) (lf 8560136001704948105224) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 134153975529546) (lf 1958079) (lf 1958079))) (node (node (lf 1237015) (lf 783705508053106704) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 122604942393356) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 8707709956493916209164) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 9002983988851651575868) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 8855364982673246896156) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 14966882372) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 1044943972181000212) (lf 7449960495) (lf 7449960495)) (lf 3277149))) (node (node (node (lf 4630814725) (lf 89620667170844) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 95661807026222) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510288983) (lf 630578719991365640) (lf 6510288983) (lf 6510288983)) (node (lf 9298289549712696230074) (lf 108863060230186) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 1135020366734786638) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503578646) (lf 1080981566367072342) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1153045214564941984) (lf 1062924286098538504) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 134155183489116) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269787) (lf 79172890787856) (lf 1269787) (lf 1269787)) (node (lf 1459221259480481796) (lf 111057050353684) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642281) (lf 1044912086343876620) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 1098986069003206724) (lf 3326259) (lf 3326259))) (node (node (lf 1319069) (lf 837764092583575592) (lf 1319069) (lf 1319069)) (node (lf 1062970471896088716) (lf 15839256684) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242088) (lf 93469494558756) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 10939727912) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059277) (lf 1008923970718318646) (lf 103915460059277) (lf 103915460059277)) (node (lf 9224371956933029675210) (lf 90169080578056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 8707908131370195288106) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1187857) (lf 6346382602065745772560) (lf 1187857) (lf 1187857)) (node (lf 7010609527555859234970) (lf 1004392885984198664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 76971182817292) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 1062947375842721842) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 9298239956233342550032) (lf 1286173) (lf 1286173)) (node (lf 4765294601) (lf 1004418176631062564) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 882795691481792532) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 8707908148962381332554) (lf 3408193) (lf 3408193))) (node (node (lf 24741763391493) (lf 1080966172666970152) (lf 24741763391493) (lf 24741763391493)) (node (lf 62128917192783) (lf 1099000917242314812) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 134151425392676) (lf 7718199347) (lf 7718199347)) (lf 3342709))) (node (node (node (lf 5033271307) (lf 1008901984982138926) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 9298167921729048674362) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832853149) (lf 129751499767816) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 129754989428796) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 1008885487810969616) (lf 3422724115) (lf 3422724115)) (node (lf 11658900736126696652828) (lf 1099000913752653832) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7852564517) (lf 107761535320076) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 8560181066288524214332) (lf 3473695) (lf 3473695))) (node (node (lf 990895282651873420) (lf 774704905868115996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7047159817) (lf 1044957720237375526) (lf 7047159817) (lf 7047159817)) (node (lf 13429788193594314358828) (lf 16375513108) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293515) (lf 9003074076237361938520) (lf 3293515) (lf 3293515))) (node (node (lf 88859811084653856798556166) (lf 131949449314344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16309182611) (lf 1004421477447696454) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 8707628905994274553894) (lf 16980549875) (lf 16980549875)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 927831143100301328) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 8265105209906579554348) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426915254343) (lf 990910671653404760) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 7969885243834116915238) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887652997286160605188) (lf 113260637044800) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12685041829) (lf 8265123242996786741326) (lf 12685041829) (lf 12685041829)) (node (lf 1843297) (lf 7453367386077380771848) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 15570108496) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237127) (lf 1008885487811084304) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705601568) (lf 990896930777956364) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257831) (lf 8707745985290935238668) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 9003074060844199149628) (lf 3326251) (lf 3326251))) (node (node (lf 1237135) (lf 9298122869240100470812) (lf 1237135) (lf 1237135)) (node (lf 13624713357) (lf 1564752) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 127550328799252) (lf 16175194343) (lf 16175194343)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 1008895937198424092) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 95665565204526) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101272279) (lf 8707493781512778776584) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366109) (lf 127554758180906) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301739535) (lf 117660831383638) (lf 5301739535) (lf 5301739535)) (node (lf 32439015923739) (lf 9298167939321234718810) (lf 32439015923739) (lf 32439015923739)) (node (lf 827459) (lf 9002956938666584981512) (lf 827459) (lf 827459)) (node (lf 3227907) (lf 7305757427780161077298) (lf 3227907) (lf 3227907))) (node (node (lf 3959644171) (lf 8265069165716397735952) (lf 3959644171) (lf 3959644171)) (node (lf 5839118407) (lf 118753631862804) (lf 5839118407) (lf 5839118407)) (node (lf 131957033582820) (lf 8707809035685718540300) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473719) (lf 9003056050843736145988) (lf 3473719) (lf 3473719))) (node (node (lf 1843361) (lf 981879282806915112) (lf 1843361) (lf 1843361)) (node (lf 43435743043599) (lf 16376389748) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188991568) (lf 7969759141945038684196) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 837764099630121004) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 1135030259721961526) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810525) (lf 7231871349203642138632) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 118759201898546) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10035389081661512728588) (lf 7600761199080276983824) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9224227823600260169882) (lf 860285394489851912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 6936714439023520940044) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 8560262125584258891826) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569869) (lf 85766202261532) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047159879) (lf 1004423674189283364) (lf 7047159879) (lf 7047159879)) (node (lf 16846250187) (lf 93463857414164) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 1062968266563715152) (lf 3522881) (lf 3522881))) (node (node (lf 88255274378863047984037892) (lf 123151745286184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510223377) (lf 122608700489796) (lf 6510223377) (lf 6510223377)) (node (lf 16846315731) (lf 8560172045895129923620) (lf 16846315731) (lf 16846315731)) (lf 3424633))) (node (node (node (lf 10403029131) (lf 102265520603190) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 113257751363648) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843421) (lf 801715505831755784) (lf 1843421) (lf 1843421)) (node (lf 2105595) (lf 118760409858116) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 774698304369164304) (lf 12013723795) (lf 12013723795)) (node (lf 103916399599773) (lf 860280996711710732) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 8560199080687033729084) (lf 3227941) (lf 3227941))) (node (node (lf 270351) (lf 1134992876326273052) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 14966669354) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 945853783786012692) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539279) (lf 9003074085033454960744) (lf 3539279) (lf 3539279))) (node (node (lf 1035923583015338118) (lf 8264925065921484406828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564352197) (lf 1062972120894373958) (lf 14564352197) (lf 14564352197)) (node (lf 2007269) (lf 111061815083046) (lf 2007269) (lf 2007269)) (lf 3539327)))) (node (node (node (node (lf 872488965) (lf 1008885487811190800) (lf 872488965) (lf 872488965)) (node (lf 96218878664843) (lf 8855419034664868462636) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311441748167) (lf 1099000919389798492) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 8707773021182350671910) (lf 8255135803) (lf 8255135803))) (node (node (lf 95117487743109) (lf 123151745310784) (lf 95117487743109) (lf 95117487743109)) (node (lf 2007205) (lf 1080977168320561230) (lf 2007205) (lf 2007205)) (node (lf 106390194929471084095537232) (lf 8560172030501967134728) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034801) (lf 127557442535506) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237129) (lf 8264979093723850162192) (lf 1237129) (lf 1237129)) (node (lf 581699) (lf 122606552645652) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 8117459182130410602508) (lf 16577781927) (lf 16577781927)) (node (lf 3440943) (lf 8560181070686570725444) (lf 3440943) (lf 3440943))) (node (node (lf 1826959) (lf 9298140883638609985564) (lf 1826959) (lf 1826959)) (node (lf 15906611397) (lf 14966997074) (lf 15906611397) (lf 15906611397)) (node (lf 16040943791) (lf 1062968266563715092) (lf 16040943791) (lf 16040943791)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 95668450738216) (lf 2617319431) (lf 2617319431)) (node (lf 33538124849165) (lf 1008901982096457774) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133398278219) (lf 801715503818244104) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 7231970447087142141994) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745239183) (lf 1135026963804553306) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124557991190806554) (lf 9298240000213807661152) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876611) (lf 8707854069482969071624) (lf 876611) (lf 876611)) (node (lf 3326211) (lf 8117414167024857743410) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 8265105194513416765456) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 1004393987374891044) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16108036324) (lf 9002983962463372509196) (lf 16108036324) (lf 16108036324)) (node (lf 3391803) (lf 8560262136579375169606) (lf 3391803) (lf 3391803))) (node (node (lf 319523) (lf 1135001672419213352) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 1062972119552196658) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507124990184) (lf 108862657576996) (lf 132507124990184) (lf 132507124990184)) (lf 3457393))) (node (node (node (lf 2751537157) (lf 1008900885470511148) (lf 2751537157) (lf 2751537157)) (node (lf 1062952877763674276) (lf 1135009369000771642) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 68725987057693) (lf 103363220307976) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872510601273245884) (lf 107764756545596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88520417976457) (lf 702640714760290320) (lf 88520417976457) (lf 88520417976457)) (node (lf 68723839311931) (lf 1004411577682149384) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 91268860657676) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 7305793462074738245692) (lf 3293461) (lf 3293461))) (node (node (lf 103914386186381) (lf 1134992876326158364) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047094341) (lf 14966636582) (lf 7047094341) (lf 7047094341)) (node (lf 68727060930667) (lf 13153894420) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260741) (lf 1098999263142838352) (lf 3260741) (lf 3260741))) (node (node (lf 1026915284114751620) (lf 1008919572671741992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12470512453668972421186) (lf 1044942872669577284) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007157) (lf 1062939679261327396) (lf 2007157) (lf 2007157)) (lf 3539321))) (node (node (node (lf 11476885643) (lf 119857706909750) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 117655797940288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2072797) (lf 9002812823478508863496) (lf 2072797) (lf 2072797)) (node (lf 2105535) (lf 13288210502) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 8264916043329066860560) (lf 14161436819) (lf 14161436819)) (node (lf 16980091053) (lf 860285394758287372) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 7453286323483111211020) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 1044938474622943292) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 837755300651417628) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 1062972119015325738) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 972880879511109652) (lf 16980484325) (lf 16980484325)) (lf 3342675)) (node (node (lf 57727112241161) (lf 94566053494828) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443400389) (lf 972888576562495562) (lf 16443400389) (lf 16443400389)) (node (lf 7986798647) (lf 120957419880486) (lf 7986798647) (lf 7986798647)) (lf 102265520676922))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 89619861667856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667058069512) (lf 927836086473326636) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 120960776290500) (lf 122610042732624) (lf 120960776290500) (lf 120960776290500)) (node (lf 66528306077785) (lf 7231970444888118886438) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 24740152582155) (lf 927843788759089210) (lf 24740152582155) (lf 24740152582155)) (node (lf 11289920815357025861650) (lf 1135030259721961536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778331) (lf 7748479262460251439112) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 13556645962) (lf 2023663) (lf 2023663))) (node (node (lf 151734014066692) (lf 783705504295010320) (lf 151734014066692) (lf 151734014066692)) (node (lf 516155) (lf 1004411577950584844) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 7748479264659274694668) (lf 7047274567) (lf 7047274567)) (node (lf 3457321) (lf 8117540273311982485564) (lf 3457321) (lf 3457321))) (node (node (lf 1319055) (lf 1134992876326354972) (lf 1319055) (lf 1319055)) (node (lf 13893197963) (lf 12617244732) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1062957271447273492) (lf 7584211023) (lf 7584211023)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 783715955829489692) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 1080958476622889004) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798002144061472918) (lf 76974940848136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250203) (lf 97867943788586) (lf 16846250203) (lf 16846250203))) (node (node (lf 11610988677) (lf 1008919577168183374) (lf 11610988677) (lf 11610988677)) (node (lf 65424633258007) (lf 8855446079352376918102) (lf 65424633258007) (lf 65424633258007)) (node (lf 1153045214564942040) (lf 8560181037701221892104) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657838145) (lf 134154915053656) (lf 8657838145) (lf 8657838145))) (node (node (lf 1777825) (lf 981863889644290064) (lf 1777825) (lf 1777825)) (node (lf 1663171) (lf 122608163454996) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 945832893065330700) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227955) (lf 990899676335702084) (lf 3227955) (lf 3227955))) (node (node (lf 4362346513) (lf 9298239962830412316700) (lf 4362346513) (lf 4362346513)) (node (lf 120959836651660) (lf 14967079004) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974385) (lf 7453232293481722200100) (lf 1974385) (lf 1974385)) (lf 3260771))) (node (node (node (lf 11208302727) (lf 123156241842216) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 8053588022) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 104576584825607806998102042) (lf 990866690986377224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067180221) (lf 8707746001783609655338) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13892706439) (lf 1135039058432458864) (lf 13892706439) (lf 13892706439)) (node (lf 102816351084699) (lf 74773166194696) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 9395404812) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 945853783786258482) (lf 3260685) (lf 3260685))) (node (node (lf 14698111115) (lf 8855446040869469945872) (lf 14698111115) (lf 14698111115)) (node (lf 5436399685) (lf 1004411579561197604) (lf 5436399685) (lf 5436399685)) (node (lf 7449960491) (lf 9003056020057410568204) (lf 7449960491) (lf 7449960491)) (node (lf 3326269) (lf 9003074066341757288518) (lf 3326269) (lf 3326269))) (node (node (lf 1400995) (lf 123151745204264) (lf 1400995) (lf 1400995)) (node (lf 6510223439) (lf 990896933999181884) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 120957285662756) (lf 7852679251) (lf 7852679251)) (lf 3228021))) (node (node (node (lf 79174032212100) (lf 95668450885678) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 981886981401952314) (lf 1433647) (lf 1433647)) (node (lf 15101305051) (lf 118756383326216) (lf 15101305051) (lf 15101305051)) (node (lf 1007735) (lf 118759872987196) (lf 1007735) (lf 1007735))) (node (node (lf 87970662170760) (lf 927820693310341136) (lf 87970662170760) (lf 87970662170760)) (node (lf 68723839311917) (lf 990866691188293640) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693637) (lf 7969759128750899150860) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 891816085681651772) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489084556) (lf 8043555121041219354652) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047159889) (lf 1004418176765280294) (lf 7047159889) (lf 7047159889)) (node (lf 13429734148749317144620) (lf 14764703764) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162443) (lf 9003002018643323879512) (lf 3162443) (lf 3162443))) (node (node (lf 56628540153895) (lf 1080987063388209192) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134419) (lf 122608834707526) (lf 14430134419) (lf 14430134419)) (node (lf 1675405039932162148) (lf 93469628776486) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 837759150552727568) (lf 1335429) (lf 1335429)) (node (lf 32438613270539) (lf 1135001672419377196) (lf 32438613270539) (lf 32438613270539)) (node (lf 134155184308420) (lf 990907373118521426) (lf 134155184308420) (lf 134155184308420)) (node (lf 13872528070710259417176) (lf 7453367402570055188518) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 9887652990688889487364) (lf 1080966176089964602) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1548467) (lf 8043744299713359953998) (lf 1548467) (lf 1548467)) (node (lf 1827035) (lf 8707709954294892953608) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 14093533264) (lf 1827007) (lf 1827007))) (node (node (lf 3691175955) (lf 837748699420868624) (lf 3691175955) (lf 3691175955)) (node (lf 1564847) (lf 945860934504169484) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 9002857861673805905932) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 8560280145480326545468) (lf 3244331) (lf 3244331))) (node (node (lf 1269903) (lf 9298086840443081441308) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 13289119814) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 1062958370958917652) (lf 7449927727) (lf 7449927727)) (lf 3293533))) (node (node (node (lf 9463472261) (lf 927831143905607708) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1008901980485500974) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 7969624018563054534664) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 11409162282) (lf 2072701) (lf 2072701))) (node (node (lf 1140973579) (lf 1008923975214694486) (lf 1140973579) (lf 1140973579)) (node (lf 11437512784544503480342) (lf 1135024762164019286) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1153045214564909216) (lf 1098953083654373384) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304157569248) (lf 129757942218856) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 3959660571) (lf 1134986279256588304) (lf 3959660571) (lf 3959660571)) (node (lf 1876165) (lf 122609103093780) (lf 1876165) (lf 1876165)) (node (lf 7584161833) (lf 1062926485121794060) (lf 7584161833) (lf 7584161833)) (node (lf 3359031) (lf 8560280149878373056580) (lf 3359031) (lf 3359031))) (node (node (lf 10805813393) (lf 94562295316520) (lf 10805813393) (lf 10805813393)) (node (lf 129757137633420) (lf 15839518828) (lf 129757137633420) (lf 129757137633420)) (node (lf 13577312605488510992464) (lf 6936741473815424745508) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 138549404860456) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884139) (lf 117655797940278) (lf 130304812884139) (lf 130304812884139)) (node (lf 8191345281055680184474) (lf 7231862342004387381256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 103366038880306) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 44531361882121) (lf 702640710331105296) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150620029098) (lf 1004393985495842824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 972854491231715340) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 8560235103986494619698) (lf 3440913) (lf 3440913))) (node (node (lf 33537050976269) (lf 1134986279257047056) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973352519) (lf 972867685841567780) (lf 5973352519) (lf 5973352519)) (node (lf 15906726091) (lf 1044925280483049492) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 9003074068540780544074) (lf 3440961) (lf 3440961))) (node (node (lf 55528357437477) (lf 1135009369000722472) (lf 55528357437477) (lf 55528357437477)) (node (lf 53331750412305) (lf 891820484734795844) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 7231970443788607258660) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 2885902347) (lf 1080959579020197934) (lf 2885902347) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 9298239979323086733370) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353243) (lf 134149546344456) (lf 16980353243) (lf 16980353243)) (node (lf 974943) (lf 134153036005436) (lf 974943) (lf 974943))) (node (node (lf 5570207763) (lf 1080943082922639376) (lf 5570207763) (lf 5570207763)) (node (lf 12685107373) (lf 105012755857420) (lf 12685107373) (lf 12685107373)) (node (lf 6778560549) (lf 9395896332) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 8707755018878469062716) (lf 3490079) (lf 3490079))) (node (node (lf 990895282853224588) (lf 9297933718055750565916) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12101532535098593296452) (lf 1062972118746890278) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16175177963) (lf 882803388063301652) (lf 16175177963) (lf 16175177963)) (node (lf 3342667) (lf 8707908158857985982556) (lf 3342667) (lf 3342667))) (node (node (lf 88859811120682653817520134) (lf 1135039055815114792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361377491) (lf 990900776048754758) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007283) (lf 97867675353126) (lf 2007283) (lf 2007283)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 963859940119330832) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 8855401020266358947884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106488855) (lf 1044953867785855064) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 9002902911963730853926) (lf 8389615675) (lf 8389615675))) (node (node (lf 95117487743115) (lf 119857706909760) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443220147) (lf 8855446074954330406990) (lf 16443220147) (lf 16443220147)) (node (lf 53332555800657) (lf 882780299124572168) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067569) (lf 15838576720) (lf 8658067569) (lf 8658067569))) (node (node (lf 1761431) (lf 79172890705936) (lf 1761431) (lf 1761431)) (node (lf 11806492703664705601568) (lf 990868890211549196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 7453376395475658784780) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 7453376426261984362564) (lf 3391789) (lf 3391789))) (node (node (lf 1564823) (lf 8265123215508996046876) (lf 1564823) (lf 1564823)) (node (lf 15906611403) (lf 778320) (lf 15906611403) (lf 15906611403)) (node (lf 16175194319) (lf 129749620490260) (lf 16175194319) (lf 16175194319)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 1080953531236483100) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 1135002771931004974) (lf 33538124898317) (lf 33538124898317)) (node (lf 1777879) (lf 9002641686692668473352) (lf 1777879) (lf 1777879)) (node (lf 68727329366077) (lf 129753781469226) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5301985295) (lf 1008926174237950042) (lf 5301985295) (lf 5301985295)) (node (lf 67623924949035) (lf 9298239996915272777818) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 8560262102494514708488) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 846774591849726002) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 8855364976076177129488) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 127550328922132) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582820) (lf 9002956940865608237068) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506487) (lf 9003074065242245660740) (lf 3506487) (lf 3506487))) (node (node (lf 15100813457) (lf 1008900880973791272) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 1004406082942500914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 97867541135396) (lf 132507192107241) (lf 132507192107241)) (lf 3285391))) (node (node (node (lf 1122313) (lf 94568939257900) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1008908577555349562) (lf 130303739076749) (lf 130303739076749)) (node (lf 68725987057755) (lf 7969741112153366380552) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 127555295051826) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10035389081661512728584) (lf 8043483056850111528976) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1548349) (lf 1004406080123928584) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 7231862344203410636812) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 8707836078174203740210) (lf 3178773) (lf 3178773))) (node (node (lf 85835946946058649289785356) (lf 1008892084880736284) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5973270537) (lf 1062939679261450276) (lf 5973270537) (lf 5973270537)) (node (lf 16846250155) (lf 1044928579017981972) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 1098997064119550032) (lf 3547567) (lf 3547567))) (node (node (lf 10773348921001831055364) (lf 131948912050216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7583965201) (lf 1004418178778546244) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 8707745998485074772004) (lf 16846315699) (lf 16846315699)) (lf 3449251))) (node (node (node (lf 11476770955) (lf 10939269174) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 1135020364117164096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980386013) (lf 7748434226463977652232) (lf 16980386013) (lf 16980386013)) (node (lf 2105591) (lf 127556503011396) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 774698305040252944) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021037) (lf 765688908842614796) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241445) (lf 129751768203276) (lf 15638241445) (lf 15638241445)) (node (lf 3260709) (lf 945859281344397372) (lf 3260709) (lf 3260709))) (node (node (lf 778273) (lf 837755296893321244) (lf 778273) (lf 778273)) (node (lf 50033081278475) (lf 1004410480452206634) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517101) (lf 972875381952888852) (lf 16980517101) (lf 16980517101)) (lf 3162451)) (node (node (lf 126455045701766) (lf 94562295398444) (lf 126455045701766) (lf 126455045701766)) (node (lf 16443449555) (lf 1099000917913403462) (lf 16443449555) (lf 16443449555)) (node (lf 2023543) (lf 11140726822) (lf 2023543) (lf 2023543)) (lf 89620667195420)))) (node (node (node (node (lf 1409359877) (lf 1080953530431176720) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431499) (lf 981879284820557868) (lf 102815948431499) (lf 102815948431499)) (node (lf 118211661586583) (lf 1062977062656868447) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 9002920926362240368678) (lf 16980599003) (lf 16980599003))) (node (node (lf 95118293082253) (lf 131952334995520) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443220133) (lf 9298239990318203011150) (lf 16443220133) (lf 16443220133)) (node (lf 106389051217826615441096736) (lf 8707745983091911983112) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034785) (lf 129756465823826) (lf 8658034785) (lf 8658034785))) (node (node (lf 14563860617) (lf 837748703581650960) (lf 14563860617) (lf 14563860617)) (node (lf 614467) (lf 122606955347988) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 8560181039900245147660) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 8707755023276515573828) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140627507527822) (lf 8855446047466539712540) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832672909) (lf 14497079384) (lf 14832672909) (lf 14832672909)) (node (lf 16040911055) (lf 1044956066809085972) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 10939187240) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 102258876825654) (lf 59927477723173) (lf 59927477723173)) (node (lf 67626206978123) (lf 846751500763037704) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 846770193803214890) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892722831) (lf 1080987066810892384) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648939) (lf 1135030259722158176) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 9003001974662858768392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8560136024794692288562) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 963849493148254224) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 12819136548) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 8560280119092047478796) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 9002983994349209714758) (lf 3440955) (lf 3440955))) (node (node (lf 352291) (lf 95661806960680) (lf 352291) (lf 352291)) (node (lf 999912930287337614) (lf 1099000916571226162) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 111061680865316) (lf 140753663541484) (lf 140753663541484)) (lf 3482023))) (node (node (node (lf 2751602697) (lf 1080958479508570156) (lf 2751602697) (lf 2751602697)) (node (lf 1062944631225090188) (lf 8265069188806141919290) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1567320846489067610) (lf 107761266884616) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056891) (lf 108864268189756) (lf 1056891) (lf 1056891))) (node (node (lf 720655664502898824) (lf 9297861653864642740240) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064438813) (lf 122604673957896) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 7305658327697637818380) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 882808886426894396) (lf 3326229) (lf 3326229))) (node (node (lf 121506572230797) (lf 6420241642551826022428) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436383241) (lf 1004400584578973734) (lf 5436383241) (lf 5436383241)) (node (lf 68727060930661) (lf 13288128532) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 1099005860212703312) (lf 3293509) (lf 3293509))) (node (node (lf 1368103) (lf 1080977167783411752) (lf 1368103) (lf 1368103)) (node (lf 12470512451469747699730) (lf 1062972120760156228) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867123) (lf 8117540260117842952228) (lf 68727597867123) (lf 68727597867123)) (lf 3187075))) (node (node (node (lf 13624369291) (lf 123156241842230) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1008926169741606976) (lf 1466419) (lf 1466419)) (node (lf 1810589) (lf 7231970428395444469768) (lf 1810589) (lf 1810589)) (node (lf 2056439) (lf 118760544075846) (lf 2056439) (lf 2056439))) (node (node (lf 945853788618670227) (lf 8855211853688846254096) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16980091037) (lf 860290892316508172) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 7748434228663000907788) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 1062952873400860732) (lf 3211559) (lf 3211559))) (node (node (lf 778263) (lf 9297996768450533867548) (lf 778263) (lf 778263)) (node (lf 12175328519691862294538) (lf 1099000916034355242) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484269) (lf 891820483057057812) (lf 16980484269) (lf 16980484269)) (lf 3424599)) (node (node (lf 57727112224777) (lf 837764092986343468) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832836805) (lf 990902975072010314) (lf 14832836805) (lf 14832836805)) (node (lf 7986667575) (lf 127554489745446) (lf 7986667575) (lf 7986667575)) (lf 10939293760))))))
set_option maxRecDepth 524288 in
private def p25153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c3c547698f9e1da2362c7cf0d891e8e3ef87a28d631f7c35847778fbe1dda339c7f50ce51fae3f786728f571fcc33947a98fe219ca3d3c7eb0ce512fe3d384be8f4b1e9425f47a38f4612fa377c7ab097d1bb63d484be83031bbc0c046bd8dda0602003c6bd000d1ae635c80068d6b1ad400346b38d66001a358c6b1000d3f460dd84e51fa10af618382bc85730c1c15c42bb860e0aea223c487088d110e24384428833122420c441b8912106a1dcc48b07710dee18f837a86ff0c7c1bf4379863e0de21f0c32107c1128624284a0893b121424e449f890a127a818c1ab2061311e1868c46a047071481150138922404a813c1c7204d4076186901c9ffb06a47fe4fd58d4e3f52806c54920193fd62ec8ff49f730c6c7dc4fbd89d23ef20b7c30702dd170e18785c284ef0c3c13b427d861e09f21e2c493078908960e382248453071c1144227838e089a226c48f08990e3e193838e877f124c1df43bd89260ef21e1c49307850b5618682d4859f0c3416742cd861a0b320fbc1c503ed07ce0e281f28457071c11543f186520fc20f8c1c503e10d0e19283428853124421444278922109a212c49108490a360e4828c845b071c1164341864a0d0219ec32506790cfe192833e8843124421044238922108a255c48d09553e1e2cb8f8688a3123c228444f891e113a229c48f08a512a624684a8894f123425344ad891a12b21a2c3250689095e27e8256a02f071c80b4569838a15a281fc0e7009607d213cc1f103ee146413c46eb8dd6060236ec7930dba041a382c7d70e0940ae08b902b025540f639b87818f3e1e02399c7d70e653e9e7d38284a07740d42f3503984360b3281bc1b301cd40d63af87caa06740143e5434580a6147c1a240c1818a030400d5031890a1a9c2504cf39ace39a40a78cf2a05f0c3c05e85c2a05b051c05c819ea05313c429c46e98eae1ba2624c1ab2051311e31082ce894b12142524c338a2a14e22c9c5950b261362618c7990fab1f5c3ea4c29991a30cc0a78c48984730a4618815302aa308a618cc47029e30c261fc5150a6930a661f8c2902a2322a801c50120054086810898512fa0b644b6502b89223e248118603084d40a624286a709423f647c15027864e156426c5021a042283416d8a0284af00d412b81dc85a30c3416847158e921c52812c1ad031a05a2811c04703ed147628e85190d210a160e08284a0430b7c1728a5aa03f090c669501d8c420b4280dc543037e08e47e25019864a144c1a04fa1838a14540f947199f421c622e5c0b304dd142e28585cb054a12fc0f786bf0f550b4e18682d2a02f1564040822a84f70c3c13d45a18b42167426c5015837e01ac10c470d84761c32809c11708491aee18f85490d764032808c0272015403e0c1818d025540360df80710431402e273832c8e1b139c2a1831b037e01ac01382190e1a0cb23afc7930ebd402607780291f6a401e7d78106a00b1e4c36e46df8e921b7a801c03903b93e2628f8f88a003162418580b304d91eee3f287e70f750c5e34c830503560b9c18b4fff8b1215842d843158d360c527fec4850d460f642514f9b89ca3e6a7fdcf9d0de13fe62e480ed020e0a14392c6d701d31f7c39240e381d2061c0714ff79b7607e46f94ff581fa0fc2156c30905593fce27b81dc9fab0c147ea4e3b837e070471d4ff189ee3fbe1248fed806a07727eec3050d463f5c7ee8feb8e963fa63f687189fcf352c0fc8d509fcb1e5c371c7e70dc53f8e05e80e69fc337046fb81f918c907760e181dc83eb07140fa4f89838a3e2232cc61f08e619627efc5890b653f762c481e104dd0f0624980c907813f6e24281ab1faa128c7ecc7530f3b1e7c3ce4fd786123f560d5831882df187409b82b882db05b40c1816e9f8b12fc7e2856a8fc303b408446f389c6075a360c6f30fc21b027e9c5990b7d3f4611f81d89f9f18843484fcd8d52194a7e5c7af0de93f262b284bb0bd13f1e25f8fc58f5a1f7c3d14fc38c6a17a27dec1bb004a3ef27e0c5410acd3efe3ad87af8f9e1eba0b0c16101ba02aa7ddc6370bd11c367dd870c8d6f1adc3e485e89f7b09040ec47678ece3eee3ef87589f7313ac015832c9f6f03bc0844fb589da07627d9c3210b8e03bc1f04fb182123ebe37b86db8f6e1b6a7d6c0930ece1f7c3614fab8b2e16fa2e1c59904f515b603b80aa895f123425745698a2a013c0fb44b18ada12c42b445bd8b7a19e42e14fa98a8215aa7d3c7250fbe1f121e0c5a307813e9618782788cbb124c2d183c48cb7196c33a865c8e03124c1e046bf8d7e1c023b6c76d0e193e8e33985b30fd63e863f687b89f3f1f7c3b34f9d8fbe1c327cac5431f293e6e31b856a9f33045c0cf477b8d6e1dea394c6b70e513e5e3038cf89f2b1eb42b546bb86fa1aec3894f938ece1db63ef87ac8dff1f8437f4275861e09d235dc6bb0ed91bf63ef86fc8e1f1c9c3e7870e9f231e6c368c7bf0da1046608c811b00353e3e08a811300353e3605980d69f1716fc27885c09f13014c0fb4f87891e0e0c1e04f858e761fb43f14f83860a0c5a7c0c08d01a13dfe67082411c6d3df66698dcb047636b27bdc24119f107560dd81d49ef319f433a813d05a1331673685a91cd530e6025804f033d30966128c39003a00846624c39984a30e40128c22984b007c011802918493dde11c823f1b59) (q (ReplayFast.packedGroup 6 0x18a47c584d88833063c19983bb08320f6c22750cf88fe433c89c801aa2bf0f2454c4a9d878e2a7283bc1ab0e9641da8aec5a301920f0a8adc233167d45666dc8ceb046638a28abc2d922ab082c85751538576453c7c1515184160b6430e813720ee0aec8a7c73d0e99453603b914b8aa208a27f5cfeb043145260d59076a28f24e44a483cb153124e61ea83c7127144060468cd28a7b1e9c880453b8a76130429e51459f220352885c6a30352442a35ec6bd01a9450e01780aaa2830f8c212512f8b4644ba89fc557045544f60bc82baa277185432051398272059a89bc0a902c944d608b84268e731ce4339509f8d32427a899c0c104f544b689683e30cfe1142898c329064e113a897c0c904f53f6e09e8168822711fc0c68115022642448678fdaa25b0f8c227842507160462895c3c1202e415a881c5870d9a1b4c3b887c1220544a61c19124a0131a5c0d08561011a4022893c437084d449633a86792247114c890c18f0e0142ce859815aa23f11d4256421d843a3e9288ec18f08a5446e28f80530685415e0649056a23306c486f45d3861a174a821d0430941445e0c780e6a22b15e42df5071835641c2889c0b901c91e5e3c28796a2233e0c0ad910f8dce1d4a886c0b501a9442e2c380b5201144160979104a21304e409d801aa20f05040cf510585c64382881c3b906aa16ca35ec6d10d7944063dc85b09fff14bc02f8ffea1eb162405987950f363fa436887bd200243d406a50ff8d961ed287ec69b05ba42ea87dc20b1c5143e63008690876f16441db45d38c4a0b442e98690a1ef164410c50f5847616c2879c7530f3a1292878c3e308a219fc21250ef8d621bc40ec50ed8166162480450eb85d20c522fec1a121ce0b8c2fe50e981660352873c45d0d32128a872c21b0cea19e4169818f216d3f7e3cd87bd0da21e547f480b30b123f7c2e581fd01ad438e09790e18c2e0aea86fc6ad095943762a882269f3312447cc50db8d5a40aa86cc69b21af3e0c32090d58f921d32839c6a920e5434e10582baa1a30fac00d5063a0c616c2867c0a502cd411635190451ff943361ba83b6a18f023486350b58d4a42d2865c6ab08ee41922cec27504f6167411550c99f221292863c0b30416035480090c59fd21b3204ec0b70771025e04e80970035430e2ff811108351fd62bd85bc8bfb185c097830708ba1a640d284850f2a1e5c39d86e30f920aec15c815902b6190431f87f500d6150c2e480ed0ace1eb47ce80e90f46085c14285fd0b1e1e9a06fc1b301bd43061ec9070a0df161c83750bf816a0ee41ac85b2a17b02cc85dcf8320f2035285cc589216942de10d8fa4a16b42043e185b0a1671ba43f450b184823392857c1370c3a0aea673cce70482392a856c1f901a142ae0ad904d01a942a609b8444a14f08b412f50a5830e065409550a3808e07d2850c2351bcd427e82284a2a13b11dc256502b836240aa84dc597017e17047c5904f0785426609f8452a12f017c06b50958262116c849c61508893f2e27482411f7a3f2c2b55091835a059a847c17b211b08cc15d508b817e028407250898f8216ca843c383210b05243158452a1071a1c21345b5814603922d7c5b50cc616ba840c1a320ff1a947c1507d817e039283dc20b043141e63698752a0ef1a9c7c1507582a235a27f2cfe502b541ce2bb8faaa0b302f482c50718d4e3e0c7ec84a2a0df02d41db506d817e3e1a835c4f30a7141a63de85b2a0cf197c7c147c38eaa1f0a832c1b70959418e82d84a4a0c30cd41b8505fa03e019a82ec4a320b71e743e050598b323e9282bc5a31f4941560da84aca0a71644137505189ea413e28985389fff035c7ff85b2a09b1b44372504b8ef61d72824c6150885411e3dd8640a08b1904821c7c90f2d41067fe90399f22035a816c1fd1b9140ae23c84aca03f010c022819e8d731ae4376500b83021eaa804c0d50b623ffe36a87c29ff3165c1e14fdb8136006a7ebc0b501ad3f0e6dd84eb1b993ed62cc82769f03082415d47f58c7e13943204279838a09e23f9c1c52055142e0de850a8fe307047fc47ef803e041a3f6c6971ffd1f9e2728fc28fcb0c147ed47e183423e023efc30d20711f5e247902c8d7701c435d47cf847e407a2e5c30b0b950c5618283148f7f06ec804479f8636402a3c9c0291f691bce0dd86f28f0f1a9c7eb4161805e058218cc02b0fc107460dd81d084db0c1418c4219861609b20dfc1bf0431085e0df821687030c7c1c04757834e3e32251c48509450abe18482ae83df06f40f741ed837a07b2137c30b04dd09ae185826a86fb0c7c1be42ab86120aaa0ebc1bb03ad074e0dd81d283b306ec0ec428783820a1a189c30506250c461828310865b0c6c19643df86420f7a1eec32107b911162438444876f122c1db47558eae1d5239cc7570e711c8e3ab87228e171d5c38546d58eae1b520c0c79f03011b9e3cf86e68ee71e7c3b947658f3e1e1a369c79f0da51d263cf8764800f1d2400347478e921d1a37dc7490df51b2e3a486ca8e5b1d2439646b98f261ae23c7c7930f1d1b263c986c88f7b1efc3de47638f7e1d8a38fc7bf0e3d1c1e3df87068eff1f5c3bf47c98fce1f923c2c7e70f091cf63f3873c8e2f1f9c38b47a78fda1e9a3c1c7ed0f051dc63f687708e771fb439d472f8fda1cba3dbc7b70f911e363db878c8f17) (ReplayFast.packedGroup 6 0x18e45344ab7956e116455e4b75a44a2dd2920d229172148f691e8baaa47f1544115523d86ca0d2c1ae8be724522b7a59ecb3d068a2d1a818c1ab0d4e09b47ec9030a4772eac564cb3106a22cac914836b159148e62468491091e2acc91bc42d154948d61a88c06a46710cc2188aa0a1930f3c05a81a92192035a5b0cb61068a2f42918c441087e402a917c1fb0de52da6248849316d20d145f64b718922124c5b8834517ed48b6351842b20c51ea63ea87a89f6f171c90d8fb69313123c24983b3087a2622618cc310c1d48ae2e485e89f5b3eb41bf52298922124c58352278d6e1d72363c0930d8e1b6c0855225891e124c911c0810ab20e3a8f8c02b23e1488600880aaa43f1244247917ea43b041c90dd0330bd143de05b90f6a43302dc2c88feaa42f41a413652158d460f647fe905ba0b616ca86ac6a5062541a683487509633435431f4ac5958a2c628bfc3291fe92c1e024833e958b1244249834b160e0d9419f8049158911ee355847b22fd435e34d861521ad3efe2a084e71f7d484e179901c9f9f1aa47e7472581da17240838725050d472626f91c8a4230ac4115520f8a2a07da905c2410f25482639e82b8a3ef12ec1f0510f9f7a01b42a0910ea02b08f480a51ef82121b6c36351cd8eee1b5a8e5c3b306f9471e11e81d8a223053c7db5015829e3ea67d881d8971f08a458ac4cb03e92c3e12f826505de08b2047c06d011d2bfe0938121033d0df6036854106f92bf67dd814f0f9640147db46ff8a8608ec80a46b38dfe1aca57ad1f70ef92bbe8038fbc8be317c432a4ad5843e0514166421181e60a1c10881d88e2300a415980ed037e1c447ce87290de20a1c25981d8946f1be43af802d09de0cb20f4cb3f17c22e2401684ef146e0a8456a8afd15de2bfc90780ed03b21bc437c86f50df603a480287af0212054c0f48b15050e0fec2e68b0e95ab2e14277802d2396482a51bcaf9167e2e24277802d17c22d6c51b829b16422e3c2078af502522b540fc91ee95eb0a6c5d880ed04b22d6c2e48af503f204a45684b8f84b20c348e64a37975a28dc277802d23962e3c0ec421181d21bc2107c211041e2c6a57ac02909da2bd40eb4b1b837a07940f386b89613068c8884af5861a1be437b90050f6e04248e385e8946f09348dd464d89de00b40ec41eb89de00b490441e985662c2457a80ed06360c3c0a982e305b62c547d48b1b0c9a292451b828316b606f4186830f03d607a437786b10a7e01a4116520f845e08c411f8af523722c6a906c005050d482e0ec822f046246ec5b95209a3960762903c5430ad548163aa87dc94d329a4536845912fd480e143872d0ddd4806350826ca3ff0ba450251fd8ab609728fdc1090db61d7419651f989d600ac8fc8761065947e607691f6a1fb069c87e4be197c20a4459f51f78dbe041a37ec6fd03d947d601580ef23e3041c36d875d1f712f868f884ef09da0a4c5f051f3805a47ba7dfc32d1f7e159a8f8cb8916422be401691c323e607648f88b9aa3e708bc8dd8b7304620a3c5c251f181de401a7ddc5c71f7547be0eb91cba3961be28f4c7330d9d475e036843d06fd2e3e11a8b7296b72d6c8f491d7171e0d445ca51bf856646fa8f4d1e917512c2657a91e5161147b604990ff1f511c4e38986c9236547ae0778106a3d32d6c1878fa0a3a70c34187822723a6089238cd19d0e32172a2f3c75d0b921edc2f351e1861a0c3c0f881f3002647828f3c07704594796186830f23c71564040822c8f0315241be441b8f02106a8f0c4cd0519477e07691db0fdf40cc3f751db89be476a8eec48b016e06028d7c0ed235d476e2e491c8a3b31a140c883fd080a11428ebc30f23ab147c02981f4a3a7132c00881f4a21f1bc437c86f51f3e1b243d7837d011e0f442b34159a21e05628e8c0490685473e038854906fd473632881630605472e3af832ca393181c2f351c7829a18bc18151c58052041a8e1c30d238303f42ec828ca37f000400181bf0e1e0a1a8dec7230ce546ee186830f236146e6186830f21b946de8198106a36b041c81985e6a36701ac04951b180ee08928d7c1071f5e1bca8d6c0292357041c7d781d6a353173407983dea34f07642f387b70ded46962e485e6a07b40f420d51a39f2245f28d0c30f233f011c0f8519d8b1216c28cdc3070c2e1e9a89bc187031e44da8ccc6a52177069c85d5197838e071413b5195948a0f5448851938c2e190210ec01b018208720e8c02903a146463569064a31f06d408b84ab0cee109a8c6c1b7095f1ab4257518b8ab616fa1dbc0b7076d462608b812a82d702840d7816a8d831b040eb5187829218ac228413b817202ec00d4139827604e48c2c06500c6006a84ec1b50d56427283cd07904d9460e09786170571460634c8457094545fe0d884aaa21b06a41e7910ca2fb06a41ea84a4a2f717fc08882aea1c70bac10590e2a2f311740ad51778e661cfa8bac5dd054145ce07b801aa2e30a24168516f87ee10a254ec3d3153926361e983c713193f960d2813108b23f94250516d99ea09046e44ccf82a60554667496788ae11744b349f18a5627c28b5c433085a2a9422b8aaea2d33714752824119e1427e30a909e9ef737347bd8eb2a2cf04e40b240f781f603dc0cf516587c610828b1cc6d069a3a128b0c13d05e2059289cc30d027a067a7c5c6750c4a))) (q (ReplayFast.packedGroup 6 0x22d2982c43111614c0e13082d104594c0627892cc89ab133c26a52ff8d1a1a2c97ec07500e6067a97dc03701554be647683c711cd4bde026834093c727a421689e2a51f49cc94752f580fa067a556c42b226a10cc2168aaca22f060c88b52f3831e0b5294bc1c70392225c94b8884a5e311ac22652db830a4b6a977cf85232523ae22b88eaa5db154c1134035806a15b2975c1e122f54ba60da911ea5cf0f5495a52e5802a0d02971c1a9079e1292970cfed03ba00c407152df828a08a296cc6810cf24b6296ec19501cd4b6e0ca80e4a5b315dc9414903a0c2240a96bc5770ca5135626a85a486430704190508b835e422a96ac3e907061132969c54b0b014b4623f816ca59f1a0433c847d0cad4b3628785328b37167c2cd4611886e1842965c96b05d228a2962d2c509b14b2609e9212a58f14ac04a526b853249aa08dc4250842046c1a052c586520c9421052c383920ca42ec84d8a5834b04511842d14314b062198431142949e60e381c524f1198622a840e8c230f94809460d8c22198430652bf878e281a95ec13f02cd4aee0d288d2a57311bc229441b8fb60cd4088841aa24f045c89352b7822e10dc8a052878bf61a7c94352b5878e23e2959c07b0451410e8219192a1470ba44b443738a620dca81fd0a3207d42662399098a5631a7c25252af8ae616f239cc049077d17fe18485ff0e7245ea233c467094d4a960c18450a0c311741748c488b570f2434e852b086216ac95290609b17360c6c5834b1b354ab621a84aaa55709fc78d46c18d461292030c6c100c14aa6016832c8ec71d8c1b952a787a623f20ebc02d03ad1bf637e86f0a54b1d243e052a38e5e0aba3c2c7850e99424623f9090a2f30f344db50b3826242cc89d46e9890a1ba48bc52a1875e0ea42358081071d4a4603a9290a53f1a7c93f529d87ce006a94dc46f0ca54a6605e9036a52f052416a52959f064a4e902860ea4430024910529182ba02aa947c129023a109a946c1ab25094a2e3e887dd0e5e1d5415781731f054a2630787638ec61f62943c1a524fd4a1635390f322914a0e23e8652a50303dc1f8527f886630c661884a4812b17ec3074091812a0004048527d8092406293dc1b301c91ea63d4860ea4f302f413a5277935e26f416e89aca4eb276c17089c8a4e701241a0527181d20a1a937c5c901da0a1a936c9db05d62552935c29105a149a6084800501250a160768284a4cf26f44a882e9135d3cb67968365195d09ce13982268be31a0433c85f0a48f131426081f700260a3285fc3d7217d0c861909246842317341084aef804a2bba10ed19704393e2e3408f8aa2070f248815015804a405257ec4e515f9427e22b909ea35f00a48d747198b121c62932d16d1d5d442e1e8910aa2f306948bc4113830a044a85cc6a5217142f60d390bc9ffb06a47fe51f788b247da931c02903ad3f3e1868fcea41706ec9055111804644428eec30b23b943060d490c0a4c30b94840518f8872463a8c1c2e32305497e0d190eaa1cf06948735011863640423c9c1bb0f2545360188ff29ff309448a64fa7817e3fe25b6cfa716d949760c1818f01c9496e92d925d11260b6c41c525d85ba0ba4415525b910a228c171882ca4b304f416a50458a1e14443484f3b88ba411278dc5fb055911a62349118993301dc0398fa4952f16f41d080e2926724cc1ea83cb152924ce4a083c71265176e34386810bb6164a4a3c5310a56212a49bc93706be0d4c78d4937994a0d1c64c4935926e24d41e583d7152d24d649b89350792251a49bc3d507a60f1c49b4f298a2e0d0278ec04d033d32ae1e58a7294970f2c5254ca79d22319c0678cf099473c746518cab06b2329a651cf1d1946325c1a88c9c9e3b3ca46558f1d194d3ca66518c929e3b32ac1b58f18994f329c7944cab86be0d941a68f3a994f0dac1a98f1c9947329c655834b1945329e1ae8347194d495e5ad81f915a1495624980bf033d490651e80b3129142fe2c380b50ea61d4436987730f7a42fc06b459b8b3613628a2c467070644a42568183030e114c34087009ffb02cc1ec91451ff91f9635387e4877302d41e88587077148d603b822aa42b161c90a51f78262475e0d2815a8f431e843aa8fd496ff300c9128b7e850b17241424b55967a0d545aa9235167946a620991a8a357173c1f8503d80523ec40eb4b5f81de46b25aacb5f08062e32579caf302a22d527fac43d23ee475a7d3cb3d06a22d925b8c45b13212d9e07685c91f4e476a5afc34b167b495c92d8b6907ea2d9c191925916e23fd429191ab167a48ec92a9241249e007c08386d701d21ddc1ef829116be0a14088903ca4b749041b6924ea4b3495c92081990316100c0955257a482493c1b28b60967b12442498b3ca3574904927802103fe138c291923b24aa46aa5b0c49109262d8281ec5cd050a0f7c8bd85ff2079495607780ed24aa2d9c2ec8b5ea4ab124424780eb01de0fc45b34ff58922123c2e385c916ce3fd45af521181d207043d182870a7e48425afc49109262d7a929c01303ed49463d7856496bf2eec1a28b5e96cf12442498b67068a2fa2927c49109262b741a28acea49b01dc114524b88262a92562cac5160549260ce818b01cd30766108c1d0c762f3255bcab7134d491e07985cd24052af655e83c7153d1ba63748672a48b0acc53452438566) (q (ReplayFast.packedGroup 6 0x46f6245830b0b2246f41375301a0f20352972c1a726554b3e26892e4836311e40d8843b095146ae20791ab080d4a4e26084cb0b014a0e033804300920f0a918c343009a1c02901c04900cd457e949826c8a9b15342c051538e9e1d2c399873b265a0ab28a8c5f3226311f432d512d815205b2662ccc51cc542d617e865aa1331a0433a85bea0ff0b6410586a50b1241fc10c817502f6454a83fc71b1fd21cf43a582bb02e241fa83ad0f7076e1dcc390410b96aa2eaa082c10b00060412834c5130a6d254e16e89529fff05440aa8d5a9f7f41d467a49db92aa276c17189c8934f0b744d3497992f24c327ddccf5046638d27bfc4e51f752bf60118afc9ea706ac8a8469d8d3e4c4a2a9c69d1ea502762c8809c84e7154c1394f7d8c3e4262308c6010c21393624392309c9707049014e4981de1b726f2d131225937761eb8ffe9b1b00ac7df44a18d3e1282193c327250513f601884fc864f15dc1934ce79d22338e1a38e7e99ab3df46da8f7f046633da668c1fb1c010c9e1939282996f04a499d4aad98ae392469782331bb929b610285ab8e0a1d3a2bec5ab0af919466f28e4d1a8916ae1218239047e33422bec54b19aa08d4671454b8482339a193c57f064d107e1598724864f16ac2d1857d0a960c9c536934d017e457c343937503660474072839b252a392c8099141083d16ae9678687269a3ca49ba913522be432c980855b00ae160c16b86510c9e4ce44f1840f0742363455685ab150a42d455d45ab886214c42d5899120d22a9a556c5830d0e2ab42168433196e29f26c6ca9d06ce0d3c21984311b1a347c7a08151132132de0d5937d196d4ce69a68f2926ea4c0499c515f890202848af4f2980923ca29beca9d0a5a1f0a9bdc11d033d4de635389d8a6ef371475181fb1bf54dd6094934c9c97167c8e8929488a306342284e3f846638fa4dcce4b13714dce67a81fb19b94cce6f18e6a89fb13f40ee51799b823a540fd8df69bc736e40fd8df099b7336c6f14e4998ae3922858c51903e51f0e3e19334a0bb1a8c82e85b0996f4ccc99a4c5798ae08d48584c5799b208ec6d94c51996e315c0fd8c509b6b3df411a8f7e99cf08ec1218dae95df03b45774cdb99ce36d411d8cda9c9745e44d84de39c9634ec1198de2a2bf0bfc0b647c38f86457a9b8c9d512ae0b944db52cf8be64b3a9b7d33320fd4db60d581a512a94cce3e193328f0301c43c0534da69a038a35cc0410d714dae0e381c304b94da62768eb2a6cf14640fa4fc39f8613b42778e7a98ef171c2e48c76a6cb16a46365363846a354a9b0ce33046a3a929afd02d18d64d7c626502da6c240b46d1536183fe07e46ff535f83fe07ec629535d8f6e4d6e2e385e8a6b331b4626823518b14d0e9a18e7326b2317a9a1d34326b20d1c6305343a68631929acc35306be39c29abcc671bf607e46e25355a6aa0da41ad8c5ea6ab31941b18e72a6a73a5c11a8e2ea69b4a0c2bb930126994d466338ea303fa37ea9a7c4f10a6d4d361d09344a69738d473582311b914d2673b81eb1b914d169a2934798ca3a541b28e72a68b4d141ae836b18bd4d16635835f1ced17c696e911701ce495497b45ed8d0219e432a85f10bda164a99ec2db2679278e4f1843108662782770cee1191a31fc1ae8c849dc33b841b583651dbd3b86770835f1df94cde99b8ea29c9b08cc7264ce7846a339a771ce9118ce0dac7514e479d22319c1af8e749baf375c72382311dc54a0e34086790be64a0a9a1c34d1cf9458e8b18e78a67f37041208ceea6774cec99f8e83069239da99fc35506c239c271bce37267d4d0663583631ced4b7e6e48e35046a3aba7bbce2b046a36ea716cdbd046a38b21a5c34b25be39dc1a38e82869739cc73e834b1d2938de7bb8e370462372a99fce291cda08d46dc50698d4a41a4840533d825e2c22995c6a1265609b297fc20b21ed107e346868b01ee107c92a92ff02954cee7518e7f069639d299ccea31d220d4473f533786ba39d299ac6a504d90aae2fd82aaa16b42d44d053338d4a16c296fc35106ba39c2879d0f31fa916ae5418a7b0b5629ca536c2f314da4b7c0e4859aa5bf0bcc1458a6ca0c71a8c831515f8d4a16b280ec6a50b5a1f0c83f4a6d988e4b7c80e497994da0b74174897894db29b416d89a2953b2a748af8aba92fb4ccc16e82e912f94cce4d482db14e14b16308843725894cc6468892ea65f06340ca80831f1d4cb60bc82b8a657481430653298af64c12993c1c72413070c12d41ef808207ba468c8d111a60b8c48d4731a4121cc2977d2ef22094c962f682a0a6271a8498948d185ba0ba4468532383561292618c69f0bf210bc6185321873e3d6a98fc5fb1e494c760d4869f07aa49fa943c3c7250d4c6e2db9300a6330f1c49d53178a823f1298aca4b122932ae6558928a6271a54543504388ba410a988c2fb04c9169626884d70b494c3e3508f82864f0c94193530d9302295c1718a8689ab17cc32b4327864e135494ac0bf077d3d4e34f86a115053c9635092949c2b00fc01e8e14994b3d4c792836b06a23292792ccb706a63cf249bc93719523c941a68f389ea732a47a983591e712a2e27a92cc94b3145c19e49839516260c1718a58a5bb061496e530b8a123852982c1c70386097a45ad305116a230a982c43326094c2605180e2a60f10b44c948b5885a) (ReplayFast.packedGroup 6 0x305a19dc38107760cec233838107760cec1bd867708ca45041c4c18509510dee1c0833b0776122c244837b08ca129c25486ad036e2a4c1eb893086f70cec8a283ba86f3050c00d433b87760e041bc848b0912121419d8a91114e22a41bd846b07c6180c08dc623023613641c4844c86f70e04242848b06760dec24491351521046e1f7811a86f71214245833b114e1224548838106f61084571811b8c02046a1bdc3bb07020dec3018513182e0f941b48ae9006611ac8a0818d1bc92b8e242848b067622a4453848915220eec1bc862309b21084565c38925e110861f183ba867710841dd83e306752b1e5638bd9068e2faa563c34f06b62f3a19dc3bb07020e0c565833b07ca144c8e88ad886770eec1c18acb07020dec1bc833b182e144c5634acb89121214565433b87760e0c210836906760fe451d433b87760e0c2448485115e10841bd837906762b1e1a1804d158d0cee194859f0a260cec3808ae9018600cc868442187760e0c2104ad995b22f641af8ae295b30da41ad8ad8958f2b1c3804421877611ac50a440b884610840ca868707850eee1c083bb15d6121c24284891542122c54a840908162bc4019839115c22bdc38080bf24052bde243848509122a84343901295e30e041dd840b08120e445758487090a0eec1c084891542122c54a8af1084a1a1c380818702552bc62428aeb090e122408b8aa0895f06d425746ab8d5611dc25343bb87762bae1c08ae788ea4e821f2c38106f6305c1ad8bdc87770ca41c083790916121c244848515422a5445b8ae706720cdc1f28187017e030c1dd894107ae2ac45758af715e213642b783a9005e462257bc485090e22dc2448aa106524a72575c485090e22dc2448aa106524a74243848509122a84019918887cb122c2438485152a2bac380848915422b9c19b88b706520de41c283e509b12bc6243848509120f945504aeb890e12142448aa1116e122c54a832906f20f942cd4ae7890a121c2458a9509122a84194838115ce0f0c343913495cf121424388b709162a542448aa107020de40ca939b084e1a1c30083bd070a1362570c3bd077e1a1c0ca842895970ef494a8597127a0f5c5534a3b877a0efc340911c942b1134227868122410e0621b8489090a10ec1c0848b15220f0451d848715420dec1bc8ac70e020ef405f80c3018e24f41a183d70996144c553846b210a4494530822d0b762dec2bd820b14292b1e2448485115e122c5488487154222c4340859b07d24bc2311c6230c4e1362560c5970e010e062458489086e0e041c1848508762a42547c6a925ad1e365f8834717b90e0621b83808ef302fc1e143818912121c24283808ed70d7c574445f8a22180426c437b8ed60dec1ff877886f71de41bd836b02522b9a1bdcbb309be0dec2d4863508be1e343c787b10f963f223bcc36717411dae1ae8b8a8d630d445e7437b86ba0dec5c543dd86d62b621c0c43b15410dee243848506ce2b1c1d0839d07260dec5898c1517fa2b043b5878d08c2054459a437b9766121c24283f506f61de41ee8b11181e2fec5998ac102a21dac3c6846086f7122c2438489090a1da43c58a8f162e2c2c578846106f60e040a9806915ee2c04127914b247e0f0484286b115292a3e3c58769090e12145608bff151e2cb2563c36718320dac0948aea8703122c24380710a920e021bcc32f06f22eca560c48b090e4ea21eec4870912171c1ee437989820de4560835f06ba0d6c1a38ae9182e2fc48e8841d182212242e3848707ba1df436f8b37005647aa560c37909822f741a8836b06ce2f3c56c8bf317b1117e243848508bd1d6603c801a89b701dc00d4379971613dc26d835f06b60d1c5ab8ac715c62fac5a7927d005a2d14606832d00921d643b08f9f0df60de47e88bfd178a0eec59a8ac10992131c241920b0f262c4c117802f00f205848b94ac789ee121c2428b05159600b45a28ae1158e3ee43ae878d07e6117c5734b45890e12245f24b0589ee304c5828b4497cb171c825879e960b00b45f28b05048207aa5f2c487090a1e7c3ac875d1f3e1e341bc8be507322fbc22fc63508bd304e2608bf3886e47425abc4f709e2136c260848709122fcc5ab8aeb18324744016841d1826171c196904ba0960f721bcc48b090e15041bc53ab8066019a9d4c06d06f52a3e0a884608d6310e454741338d5a129a037cf9d00de06fc09986b086ff15041bf53a78d46128a9d2c031008e019a9d1d2ed23c61c0228fc0530a3d4e860da84a8a73f0bfc32d4c398d5a165c2568187078507d661c81f48a3f147c1a0539d9ff607629cdc603084d44fe161913ea733132c2618538a34f0d2463045d589da469a2e8c5d50ba21a429cbc6010d22175421452f7a032144c97b80530b853e167c282baa72b0684175808d02b54b5631192d4a727069c1738f82a12f069c1e59096a723069c16c8f82a0a702dc829538f8b2207842e550f38d4a06ac1e990f2a71b161c1e885b0a717069c83c80d6a7131ab42e053878d4606a41ec84a4a6834d046338ea306ca39d29a0d34106da0d8462f454f8a9e0e3a9c2c51b0d214e0e8228532a703403c0b34a59a23609ec2d18a58a6ff465c00d80c1008e09ea9bec38f07554dd60e2827ca69b003c00a8066a673405c13e532d834e4dba995c1a71f054c4e17d816ca61b069c35290bf1f05)))) (q (q (ReplayFast.packedGroup 6 0x2341058ce08f431a7c24e460b8bf6182a311c3270b7d133e0b88f84898f14c498e43298f424c8a192c1a90c450c8e1948b4f098e133c29c8323064a04a465148b585e23f6a458c0a926250ca6194842b11622d5a37ec5870df903ce2e680f291632f6445884951169230e1de8934916311d45ec88b10862230a5f7c69b27152fae35285b282b305649954bd988562f625f2c1f918b52f7630a869b0c7d2f66192832916252f3e5d98dc4978b4d846e24bb39c6608cc678470f83261a420ebc4ef03ad03ce07982b3050e1c3c80647678af614da1bec76706f92e869ae87b0971704f41664b4f969e0c946734b7b8376009403690ee96af0c8c2034b4f864639d20eac50d03a907be28681ee968b021459bc55b1b692cd62f9865a95632ac412f4b338146096a596d04d23ed2c5e2b091929627045c2114b1185c6464a585c59707792c1688690c521ed1976064865c960306b40b44af79f1244ba578c1ad22712bae0d692bc888704bc2214ae98b7e1704573c51320512b8e0949376884317ec2104ae185ba464a316c43720250b16162862c95b3165c794426184be0a7c1304ac7a0c2232a537c271220e48fa4d3c5a109b215447d249839306269c4bd82e914dd269e16d89a695630a6413044db838e0124192802f09b52a8e23e840e94cb15445324a958d521702549c26500ee097253cc6770d0e17020dfc2b3241a06fa532d23f044e01ec13d4a3b9d223a543038e98942b02fc56049978aee16fa498c1a508b2128a128c55104a248d2221c61d08851f3e0d492b08f771eec2d647138f9e372c11e8cf68c531c4c37f4221844218a416a48b985b642023b6c2390ad61db4806415b825e0b8c0ad479788b642ca19cc59706720f0a221c1a508b24e9c3cb84429153089406193a28f871d4c3b983d10b0e02d486680b507a21d4c3a886d30f7a03549c680850ab60eaa3acc49121f1133626684c50a711c76356857b0b7d1bf61e8936e8d73171c07791b48287050c1f5844e82eb13b48e340d381a605d406c46b38312065c09546718d3604c422d8b088cdf199c15c466585c2185c105866502f605f415d9177055d19ae112807b25e91996170820b0c2e09ac38e871b0e661cf489e82ae8c931624351938707b2416a311c6a3270e0f6487a45cf8342431a27cc4e909f1155629682048a9f071c0e18262874f0e9c2a783ae8a6b139c27084eb1ee913e60128241221d130626884c90a69120e0e3937488cf0c3c35685990d2107b635981ec8127008c0a78092884310cc34f853103c2025493f87d102e64a8a205cfff198e054c67543ef833a12340c5849301ca24d21f2c1bd0d710f86248849306790f761d085be87771a2c33d85be874b1a2c33d85c08713171c1f0437b828603fa0eac6fd03a90de68ea80c90a3d0cee9c38fd92669046e19d843b02350cf6289833c86770cec1bd84052742046a19bc14706f105de017875882371224242848b02ee2a4408d843706f5046e242817709160cdc45488a709122a442438a950676100c20283e30662046c6f28603031a45021bdc17715b20dec93e8ac6870306b40954337867613cc27f84c102ee0eec93983dc82ef05dc1d2846b225105fe21d8ae682ef0cdc1f783a5090e12141c08177156a1aa453f840b156105de1f784210fba1d543e8872f066e0e94243817702fe121453f8389261d0e061f78421066e0e9419d85dd0cd6121c0bf8665090a0f941c08ab087cb1aa455a83e514fd108619d85dd0cde199430583670c110f963e887d30e5e1f2431e838985ae0ba416e899714ca3de413f8f1b14a10e06243848509122a841f783a50676169c1eb852b0d5e250432480bf183e0f942798532866f0fbc1d28671090e05dc24486ad066e29e4551840b0a561f0a19bc3a50d5a19dc19d8381086a0e24563837b066e14ca1c4c43507fa10141c48424870310e41c0440b8676177433781770cca16a421043ef874a102c33b833b07de10e49d083fb2025102e243848915490fbe2438485156506de23a81b709510e9619d85ef07de11ac1d243ef874a188c974833b090e120c24288b9116e0fec202840108160cdc1bd83810b3613641f7867f0d1224c49c143ef884a06540cb87010aaa1a421d2c33b0c460fbc19b83a525d2121424384f9116e17bc45c83850bea13621f7c33b0bde4ba431184f9090e12141f783a5116e22e419d859b078606541c284d90c0645bc9cd43ef87de0cea1d2d2e9090a121c27c88b71172188c19d83a508ce2b841de85cf0b35119e19d85ef25d213e41d28485090e22dc45c859b08cd0e9619d84ff0749119e24284f925d2121c3118337116e22e419d8701017e25041eb8ab108ce1364498c56f1f5513e6311838307c628521d2c4f907491e361c191228c471e349748485091222bc458848715420cec49892d5070628541fe83a509f2166c89086229263121c242848915420e0c243848509122a8419d8a1514760fdc1fe851306f5188e31184d9071a114a0e8c1d1005203b4803478da5d21224242848708d62a823b5c38307491ac60a4862b05a118063f487551f05129e28991d088cf13e427985ba87bb0f743b58bdc884309b4902860887df13fc1f743dd86ba0f721f7c4f307750f962cf833707850eee3c6835d0d610e0619d84ff09e60dee1bd8bd906ce2f721bdc35d06b6) (q (ReplayFast.packedGroup 6 0x1a940d38e531c5e37dc15a82b7856e0a8c152900a8cf307140e38fb48c9f00040e281c71f6a193a23bcae121ae11da328c2ff1601193e00080d924f2193c32883cd103e0f3c4554651899213440e181c50a6e45e2327c00124f2027c0e181c5117e0f34260917887a302d49c543cd813e000406c83d1079a206a1e8c09f000203641ec83d1114d192e8609071079b0f3440a46478392071c92c463f85ba21522f0c5e1104a0b6c42a45e185b20b9441545af9012216442f8857104a218435281a7217e497a2c3c85711460b8444244838392071c16682cf031e1a04241454f811a0bac3384477903218ac407431585ba4caa06cc0c90b46120a04fc001232e07140e38275030e19e488f4001862a000421586ab10da10cc4384001813e209c18a80d9000221442a7886d2196202c046847710de0f5c6774477862a153c43690cb101611dc06c800110a200540e184d1038e15dc5568cdb079610d443483431871153e04f88270c8e153c4338c49250a11641e983d5078e21ac437880b20da21a204fc31505fe027a237ccef0466370218ac31501b211bc435853388e22baa237c31510e6036400088510386132426b84d1038e11bc22b886d21b621bc2c088710a661584295865088df21cc433869b0a9e191c7c187530eca0c5404f90d70ab611bc178886488df21cc30a831501b242a41ba847f07550c560008867104e153c439809f060618ac435845b0c8e0c542ad90d6862b000442880d90386071c66a40d98c8e027c00080d9062a18fc3158302862b0004007801901b202ac2a78867219621b418a8001001e006406c80ab219621b44138587010a153c43391f710d6187c23785f317f6194a06cc09f05fe000442888670142202c2c380850c8e153c439863f0d364e4c3a986d30c9621b4886886901b217847c340d980022144433869b10164e4c3a887bd0ea61b4c0e481c3038a21bc2b083d91ad6372c7008e5901b216bc0fc91ae8c97191c2a7800110a2219c86d914510de21a42b086fc8c8f219c0d581a310da06c4413463f90e621ac43380850a9e0004428863f0ac221bc3238671104d191e43588670a9e028486d880b10da115c1ea90708c7f219c34d80850a9e1e5c41390d708ae06c44364587810a027c2a7800110ce156c2c388730d3618fc4138303034618ac3cb886a8c7f219c2c388730d36132426b80010b020e6c042854f0142436c405886d26561d4c369910d10d2165c38085e1815a0f5485d4587813e161c17f88268b0f000442888670aee21bc04f864f0c96191c1cd83a10746156c042854f0032003c0a681a324c202ac3a990650dce21b48fb886b2572063c193870110d2103c2c383cd245916b671f8d04813f153c00088510386071c2c2809f1c6d16160e181c722b1027e2a780010992135c04f85810c5e37922a7c00110a2219c16c82e710ca36d4439409f813e209c86d80a110da202c1ea8e62813f000400c800f029a02ac1d18577232221cc436845d1cd100060e181c70002027c5ec45478386071c12e825b0ab602143cb409f813e0bf4439409f800215ec16b809f104e219c1778865025e151c436845d260a021418a91d68a8f0bbc43280010d5a219c2bd8fab260a21a404280a3101602d41e590fc862b1b8c3a69148842f156c9824157815215ec2a7409f85f618f2000c001013e07240e182fd054101ae0e481c705ee311a000c09f0392070c150887310ce0c5441381a321d61d443de874b0e761d4c373874f0faa0ba443786a5045e1fec0dc81c505de21940979183220a20f4260886310e214b414082830bf618242f08547000216140f38b6b2335000637686ef200a1c5410b800100d6041c0ab45478a8e15742d6463d81524c9a18ac09f0392070c17d82a0813f219c7d88873013e0ba416e88271f92219204fc86f1f6221cc2ee88670d4a070c0e3863f104e3f2417d88651c66185c31e87e90eaa0c540d3880b013e096a31fcfb110e61774433863f10d63ffc7ec463f90ce21bc7d888730bba1a9431588650c2e3f6c31f8fff8fd21d5492f4fdb8c56219430b886703461a94182845d10da451443488710916161c43185fb0f4e1d2c8754fd988b62f727e4c1c9038e0bd45c54fb185fa3c627d2c08526093e162bf82629ef3027c9934f198386071c2bf825c9c67070c0e3855b0152098a599c1c51be119be0e181c716650ab633782ac962f1a5c58b462b829218aa5fdd0cb10da1aa44378bfb1079379643985f30392070c1504db58392071c1798c4697f7187c33c887117f61e344344da98d424e2a04bc323036636a40319185012e444a6d4c32301c640dc05d809697f714b45fd4d7b8d4e4e2a322c69b0625190e322865f0c8533ce34f809499cf14548114cb5883a446a63bc2d1059a155c9264bfb83560f342c38bfa98b702fc0734c1f83fa07fc6d44c1989de13846e44c1783f646ba609c79300523ec2608ce8f1d32358c3df8dc096331a6c58c8312926f24dc6098c11234d305663b8c7d0b9a32d21f2c50d07c9304e6088c93069e325a608c35706d20d8c78c440b881633ca607cd051df605446bd4c0d834a068c0d089288c5707240e3862b05a92ffe0d181a110212ff622e864097f71a9490b4bf387b243b23efd0b7031e1f7a5f8c75106210ca6353832897b315ec12e4b57816a0f3c81c92e2969f) (ReplayFast.packedGroup 6 0x223c41b889f220a453c92f431782220914134878700e2000418b882b08ba223223cc82d08ba226a20cc1c71c510446000807102220c5e10581c70b0e38a2152c89b10220f3c44a411180e209a444287870d36091422a8587045e132426b82a50b02436c44683170cf21d3c3a9813f0efe1b4c0b5880f0b0a11540008085073642f4886844f08a6125c44383e30d023e1c1de88890832044443a424580e2070c0e387bb04d2133c44282450b0e1e1c734847908e2223444581ab21ad133e2c380710002071c374424584d2161c0388001038e091487d882a888b185c34d8ae1099e4362122c44504d2161c3c3807100020914442820b025e438c3a187410e761b9c38f87e3272a2c5c408889f20da43dc44a4245888a161c3c380710002070c92f874b0e9a3fa439d871721c609142a4823508d6374a2a4c78724be1d343e485870a921e1a122c44504d2161c038822f0002132426b81c71c8243dc443854b1c8609142c0906d0c9d152e134878700e208bc0e18019038e003c2b0857d111e02ac1cc8a14888b09a42c3878700e200040e181c7088a190403887870b0e09a42228001038e152c44286e9841639043c483a305491116000882d106620ac30a820b22ae04dc83f87430e821cec41b87650e3e1d2c22290f70c860dd450a882e8c83225c445869b04164bbc99e82411b5d152e09885870f0e01c40e181c70d36068c584854b21ad09a63cb81c9038e0b3c33a82cd027a18ac3c3826908aa4194256c6e908ba12b2134c1c9038e01c41348787059e184c2c381c30c821eee2ad8e368c831a6c32087e90eaa0c4a3cbc0710392071c166813d0b0e08bc00c800f07991ba64198457106912b622d88b684d31e2413482a580e2070c0e38e3684d307240e382cd027a021441687870c56225c22d8877030604b416786750c26161c000830b038a0e8c2568ebd1c82382c44d82a504d21a6437447898b0e161403845878f0e01c411781c9038e0b9c1758587171620b23c3c0710392071c451878705b20b944498b8b10711e1e000884f1666078444146fd8c26185430b92968de31d2c7f48753061602cc0d385cb05520602321c69b2656497c402450b8572142c15d45498392070c8ba8642854f07247274071800201c4153884310ae22142a4863f0cdf078443b463f839207140e38de7056637ba2a4d3271086028c2a442a78dfa19bc00082a700e20714430863f0de11bf615380710f0e218431f86fc8f0f4c9c2a480a924b515260e18015038a003c6f88db903f2019c62e42a780e2000418581c9038a071c427883b1082152434d866f100e37c45c38e291c9e02cc0d3831504d20ad43a9874b0302466c153883e8423000444f88970b12084231fc63f10ad1c4629b93328dfb00040e286f19be21aae0f088528cf3224c22b888a8a93213c16e88408a8f02a441542118d2e1aaa038c1c9038e18ac16782cd0c2619d40968183027a084445188bd1072068c0388547088a115422c84ad1189151e3c4875504da1a8446440718422213c441800103c207240e181c5038e01c46f842118392071c166813d030604b416786750002070c0e285470cf21bf40f086f1105a1e5c10880719b46379c6f7854900e21c446a84211800218ac41981e1038a1eec10883990f0d084615881c9038607140e38e1d1b4e37ac702863b0c6e13a42a18e1b1c3e08441fd8e188f770e6c6fa47978392071c166813d0de248244124787895a20d422b87870f0a424a37fc02723651bc600081c9038e0b3409e85470cf21bf40f0862b03860ba442b889708b61bfc12d81c50de20e8c6fe46f18562070c0e281c71b5637b471283991c3a40347ce86f1073e193470946ff85d2215c0e381c323f908462e691bf04211bf643b82e9105119e642182e91045151e00086790dfa07842a3883a8cf307240e382cd027a0b3c309862b038621dc429887d1052068c22d86788a8f07240e382cd027a18ac421884510461a6c0d185468cf319c433c90d88dfb0ac431581c9038e0b3c166813d038a37a40c1812d0cea000437e882d10661a6c189874f0ea61d2c39987651fd245ec82988310dfe1aec84946ff88aa115c95688348dfb07140e18da5038e37a415886fd1c1a1bfc7058397073a3824703900d1ff6193238ac1a321b11bfe0e481c7059a060c16786750c56115422e845b095a22da37ec1c503860ac431581c9038e0b3c30982cd027a37a46d291fd10ae216c412845b034619c458c90d7004a13b49ce86fe8ddb156c5f946ab8f7644ea33cc55b010a098a327c82b011a203a285c2150a15120e0fc8c5c879b02ac2c24217810a085a06cc415102d027e05493048003000404f80d924f20f3437e83cf0cf2207a06cc64f0002036493c880681b30364327884281b3027c0d480cd090a193c00080d9038a071c35384830e2a1e5c32591490dda465c13a8583015a1aac43c4797890607240e38e53056638ba38ac6791095120e000809f090607240e281c7232e3ed413a868125e6223a37ec0d9038a071c7da88aa89071a9c0d480d90392120c83891490dda221c31588a508b2115c41792c911591bb622a87c2890703640e181c705ae120c44386ed10aa4c9c12e80850ab6442a376c1c3038e1bb48858239047e36ca376c1c3038e08dc11e8db2813f027c32788468d570c240e481c5038e))) (q (q (ReplayFast.packedGroup 6 0xbd6000807105ae1a6417a928d229241c485e875308ae021436987730eae21b4299c53311490bd60d4807105ae000444a8673110a0bd43158857112e460484f87950f363fa436890f704764432339c8a10002164437e8699090a0c2c03885fb0ce60bec39192ff10ad027e2bd809e90e3000440f886b117e22ac03882d7113e21be94691490ea61b4c3b9875710db0d5c04e486b836221ac455886d118e20dc43788bb0c56223c30b812f113e207c0008591091601c416b830b0d36190c3a587a70de22202437c81f106e068400080b300e20b5c30a845b113e1a6c2a490d9107e02142ad930510bd21b6435881f036220dc0d088ab00e200047d8885f011a43a43668fe921ee082c179888e90d742740e181c510d64d347f0880690d706c403881c3038a4d3443582ef1fc200040598841109e210c87e8085265121ae9a68019001e02ac0e181c5038e38bc6e08cef1fc208cc41d486980be314a433cfe9047643da432c81f079622aa431c71102552146278858080a3014478e483f811a42ea2acc1af014211fc3dd8166810302042ac8228907b077c28e8515021520ce063801a88e70bfc09f847316011e1609890490f0a497a28fd1d50782147a418c0492755209e1ec81a92081202e26884c90a71200626885150a261fee02a801a8fef29dc5248987250e2a323f8c6a108de17ec945418588ca10d425581852281145e28b938486470c8c4d347e9864644ca0bbc32302ed117e191845e866f0c8c19b47c386464dfa3ddc323221117b619185ec8f2f0c8c997459b8646166a2edc3230bb51e26191918482730c8c09c421d8646087209dc32302751e1e19190ce8b430c8c2d0474186463e2a089c3230225164e19185928e230c8c7c741198646046200dc3230035136619184d8855b1d3c3a587330e760ab2387d25d01051bb631a84b08bab17540e186ed038a35422eac1c3038a4d7c57182a7000207242ea81e10e1e00a40fd8e570fe23ac2387c1c9038637246db8b671b99175600081c9038607140e38da31bfe37bc6f38e030052172407691db0c0e17543e2820b24e11bb66a581fb1ad11ba6038806b060220aa35ec0290bab17242ea467980e2214c17e88828ce319c4219842d116519c64608431115d190603882d70002082c43a867105e218ac414887d0c8221da338c07110ea0bcc441465981da172472546458fee1ffc2a488008c83068c22d85490476435a1e6c3cd075118fe5ad8b6d033d18f634085c08bff02842f0d25d2121161e0c8870e8913069424443158d360c522c2c2e91fb115f617386448a9716245f544c78bf6131a2a4c2e90ce1151e30f929a867706ac19d44e7816a425a26bd257167d0ce6063833882eb00940ba4467891a119a260c11b172d0306191826700020302244c699208511ee35092c688e312242ff446f8d4202521e6c3af08e20e3a18bc01f0e490a9e14d807084d34d4c6e0426388de38ba0b5c57719a9055e2738564822336b46f381f900ce3162038c001038e05ac13190fb04d2098c0b5811100020c2c0ab84c108f6121c09b82a7101202cc0d48317010a01c442c8591079e443435e86cd1fd21cec2e5816f0546214a038c26920e601c218bc07102220ad6240816c854f01c413486a9022215dc32c84810032135c84580a126f909a615381111ef209a40b581c309920714268871110750a9e0e181c7062e05ac153826904c6000418581c5038e202442f8857016616240d386a51c5237c45c382b5056e214a134c26302d600040e390fa84c705ac0e481c700e2311c00083cd101e09a442a8263111e22142c286a5010a0f5c85e42638392071c0388c4704c50f3608881c9038e01c462381c301420f347c28854879b0444050858502d704441e680a1079a0444038848124ba05aa267c0bf0e01130603886a90222055c2bb865910b50f361e6811100e215dc2408b3488f704440ab90db10b9098e0e1826310aa15dc71b441999c208c46694263822205340e481c700e2311c0e185790a8e098a1e6c4c108320f3423d8842879b0f3420c84c108f621321e6c419098207240e38071188e11ec42583cd108111ee0e181c502524d7a1e6c11105b20f34296863d1075106620c8071098207240e38c47000211ec442863f0cde210a23dc11100e211ec26781c9038e01c462380010a922234407884101663f722a4c6a50002070c0e382d90c7e07844238807107606ac993825d010a1bb2267c0010386071443f880d107e02cc1ec902d1af5106603881c9038e311c000888f109618fc0f08880879b07240e38e57056638d2088c111213a01c218bc25d0afe01c2122c885025e20b2088c11100e215fc9b58111838a04441228df110a600040f0883a848b07240e38071188e178442b4111822207240e38071188e0004105888d0392071c0388c470002082c415824505ca2212122c1c7038638dc0e48071188e15dc44783d31cc5044612281c9038e01c462382690222215a134cf1900e109160e481c700e2311c1348245110909a60e3826905be38a2134c41905b220b2122c22f0392071c0388c470223178471440718032003c038822f0b0e04441e68111048a115413485870f0e01c400083172322133c10588851056223c44881a30b121584295901c899f132426b8071045e160408882690b0e1e1c0e38e430ac2) (ReplayFast.packedGroup 6 0x405986a3090a162403882d70616043432486c116ae13743ca8fdf003a00fc7f4873b0f4e18a4285826e821b0ccc351848500021624185842b06aa16cc7d187c10f7217dc20a91dd1fd20434154826e86030ddc0d480b30d4616248008b050e423fa43ce86d30f7224c406b919d0b66007426e91ec85ef01ac04e81a901b21a8c24280010386071c19290f5094610fc22081ef010a315c17ac42b066600042c4830b0e3216c429e87c10bee10548ee810d05530aa4213887a83df000405986a3220644320c0c09d01b201bc44a83b920de01ac00086a30b12060439087c1200246742d984dd03de0d5419241efa40e3e4c8e74181800222540d480b30da6035c3ce82f7270d0276408806f10422054035800101b2162403882d70c9645240d5936f0ea61d2c3a887731fd21ef41db90f70a960dd426e81ef100a060422c880f239e082c7cf8f9480df036403586a3090a00042c4807105ae0c2c03788151022192c946914903564dbc22b863108561d4c3a588190f4e1dcc2fb809d066610548b2881680df01ac0d480d90d46000417a806f016616242d887c10da6035c3b99063112a0bde1ab83b880df01bc2b0855b000211747fe808503521a8c8738fdf260a20ea037c0010b1202cc351889505ee422400080b30b1206a417b872104de40042ae855f0ac21a8c24283010eea1b5406b80d503fa00f43fc806e86030ee41ac83b903521a8c1aa8b5680df1d0c03882d700020c2c0dc801d03fa18a48d986170d861eac037850a85ef15742b081a90f3a1b4c3b9918101ae035400e906f00da3eb217ac00101b201ac03882d7034b4a348a4816b8ea61d4436987bd0eae0db42a5406b800203642c4807105ae05ac05981a500d6226c462932d2332156c2b08085260a2172035c1a5000205ac05980d900d6162403882d7036220b441c932d2332156c2b08085260a20920d2c00102d602cc06c806b0b1201c416b81c3038e0694417889506024cb48cc8b4510b106960b580d900d601c416b81a5261a20b20d2c62f01b201c416b930d05e905ae03588050362206a035c00101b21624035816b102a203c0d282f710421a5c17cc12f000202dc245807105ae2ffc4088f830ea61d2c8ee8fe9233609bc154880c85ef3ec440441a58002082c87b8fe90e9622e4408416b81b201ac0b581a50002215c2e78884834b0004059807105ae1a9441f930d10b105ae03882fd0342000405980d90b1205ac45186971bba210a0b5c07101b20b5c00080b30b124cb410b919880d7036403882d702d606040d2806b11464c3445641a581b205ac0c0807105ae069442c930d10ad069606c816b03020004059807105ae02348cc8db5114506060a6807105ae00040e18019038e003c41082f7015620244088b37217105ae31580d900e20604177816a830318bc00080d90b1202cc8048181029a169c2d7416b8d2e01c416b80011032202430a845b0ac2411c3f640d980e221ac43880d902d6069417c844f05de2232227c44f095a01c41778884895b01c416b80010d4e41c48a490bd08aa117422c8753010a1dcc25688871126222c1db86a90af2187c2a38375075a0ff422644ad8c5601ac45e444f80e20b5c41586e90c5620e441684ad20e10be600081a5016605ac06c886b00e20b5c22781a905f220bc416928d22921d4c369877310da035a17cc1a900e20b5c00082f9082e023487486d10f361d44873914911462214310929685f301c416b845905f241c442b444f800202cc03882d710ba20d444d883f0d42230220bc8550c56216a17cc1a900e20b5c000808d165a43a20d2c16b01b221ac402881b101e18ac40c845900e20b5c838881083030bbc038416b81b221ac03882d700020c2c0b58805102a206c0d2812f091602dc408928d229241c43a9845508ba11643b98181104220641db809d082e187c1ba82f882d7113c0b5822f01b221c432f85fd0af614ca2fec1b9105a1ffc2fe88a28cbf3ec40b54533800201c416b86a71f4a42f2227c16b10d601c422782fd1189113e43588a701b220d444d812f00021644245807105ae190c43f869b0e961bc48cd416b82d60364435807105ae00044028815103620240d2812f041641d487b83750e421c6c3ce877323ba1cf404e90d30cbe184c30e84a3094a206422a841705f311341f1881682d70364435800102d6229c42e88350416068404690f7218a43a20b5c0010166036403882d702d620bc44a88590d4e20fa0b5c07105ae00040b5886f10ad05ae03882d70002082c58290f7011a3fa483b882c81b321c4435807105ae00040b588151036204424585910d4e4a348a490710ea61d2c22a8773076e02741ba81ef1042115c40c813f0c56113c40783e301b2466a0f7c07100020be41808f7d101e20247a9881882d701c400081ef05ea05ac46288a705f20c04446885d041641d487b83750e363df439e9157116d05ae000807105ae070c0e386a7217a021429988ad060205ac42c4533800201c416b886e85eb01c416b8001112a228c17c8301110a215c105907521ee0dd438d8f7d0e7a455444b41ef85ea21fc43b869900e20b5c000914920e242f43a9874b08ae021436987731fd21d5c29980570002070c0e283b7013a43dc82991cf0ede1afc7f081ee85eb01c416b800105ea226c453869b26561d2c7f4938f108d)) (q (ReplayFast.packedGroup 6 0x6404480d881e3023400081c9038a02746f740d9807e023400081c51aa202760f08640803300ec04680710032003c04e82f101560a6c67c409d8002071443a81e1054e380a044c0ed011a00040e180190372071400785c9050e1cac3969005011202ac0a681048113334c66e81cf03c61bba02dc0710ffa200c31582f10c8900fe01d80d5034a00fc1d8807105ae07240e3886110aa105c17888250432215c2a4845b02621a6c321808902b21d4c3a687650f9242542c286bb0e4a389a01dc05b0076053403881a505620c0a02dc03b011a00040e281c700b60274105866f1bcd02760b5882480b7023406a803b013a000405981a700b6021406886d10da61d440f782a4813b00040e181c701b207840fc809c81b300040e481c3038a071c06c405b807600040e481c3038a071c02d80d99bce37bc6d1820b10a6354414082a71826380a04ecdad0416214a02dc08d0002078406a81a70076069403882d706221d2c39d807105620c0c16b80010386071c429888304162cdc8ab844510fa1154575403b811a000406a80b3034a01c416b822f05f6086401d8839105a190c3a787530e0a1b4c02d80d1010a4c142ad857b106e162480e85230ba9016e00081c90386071481685231052078415382031bde380c6a88281182500ee06a807105f608640468001016600fc1d882d7061606e40e2812f013a06043ff80d9010a04340ad90ab0dc21b94371811b0e761e0c36886eb220a460c06880f1042600ec02d86b50ed21e0443b909503c2225c1c18df4821b11e422d9145112d036604e93050ab601c40c086fd011a035401f82d70af6227c79d889b228a225c22d82110a5a228204ec08d0992134404e93050ece175204ec12f01aa01c417d82190002069401f82d7010a096406c809d118e165c2de8fab0e3a148c34988c5161242f44648497263e05ba06cc085011a000406a80b300e20b5c32187530da6017c06840d5834a01c416b882101aa204417782fb0d36190c40788050ea61d340d186e70f9204342ad9305010a03640ad40d581aa0694410807105ae00040e18019038e003c404820b101e18ac1788819100a02ac408861508b62cdc38a40d5838a071c06a41a59f6206940468071000207140e38db505fe2094415820b1bce078441441a580e20b5c0a682fd1b6a2ffc0d2812f048a203c13786d117e106960388001038a071c17e8db5034a2024407820b01ab03546f341a580e20bf46da81a50da600640a6800f0156023400081c3038a071c059826f169e0aa410a86ab1b45085603882fd0c5e0a943a58fe9000202cc0e282b704d6172c10a85891f96217c2bb8e00856f1aac00042a999a642b466e426f800202cc00c814d001e02ac04681c3038a215432791010fc207e466e41a580e20b5c000875304de02cc15281a506222212152c07105ae0c4442b426f8ea61d0c03882d700022024408880f20ce434a0f7c20b01661c843a981ee8433069c0d0882c842f1ab497441ef8432198c9c841a58002082c03882d70e421d0c10c866921a505be1178678813b04bc0d38001016601c416b830b0b121a94840874b1fd21cec2e59001013a22f4243816f056e220a04ec07105ae451446283d9013a4a320c0c07105fa228a0b5c07105f6215a06cc03f08ba0362086c617007e01c416b8bfd1622036640d845b228a2062046c0d91076000403881c90386071c046882305e221041058d531b5a389c076903d09da0a6c71c408d82d6213c06c883b100e0234086416b81b220ec403800100e200640e3800f1b6a0bfc42080ab169e208a086c14d0c5e01c442183030a9218ac42240d9900e00fc06c83d707aa212c42385970d5a202c2e040d980e20bec41182fd109e210c92f87530f3a2ffc01f90e7108e451406c884481ab000440381e11019027e3548996813b05ac000406f83520352035c45b0f0900fe037806b10ca00fa037c09d007e01bc04f909d07aa229a04fc09d079600fa037c09d007e01c404f82f105f6043445688a3112621841e781a700de2314349902a821b000404e810d112a221c42c83150e961cec8ab88a508d2229c01f83d50139043686d803f013a0f3c152885d111a069c34d806e813f027401f809f079620ba04fc09d007e027c1e588ac813f027401f83cb013a00fc08d8071112a027c1778887025e04341ea871d114d043618a874b0d3600042c1919b0de221e206cc45b00e20b5c2a4821721ad027e03883030c56216441788ad112a153c452409d80d6207c06c809f01b2204404e8821102a01ac40f810d0356436c40d410d9012204434d806f101e18ac32388190cea1a04086845508ae446440d410d90221a6c03882d71f061d343e4918b08ed0366408809d1042205403882d7000220145ff80d910120c0c315864310321d2c22d854910ce435a06cc09d102a01c417788051042204434d80010b220be4407409d807e205484e83c7103501be03882d70002082c90c8f8280d700fc1eb83c9102900fe03882d700020364035809d00de069401f406f835202cc35185890eea1dc436a87950f72035c9c3836d0b6500fe06c806f013a225403581a900021a8c242858920de0ee40c082f7007e4174831843f08820bd201fc001016600fc4138359242900fe00083010352116421f8441007e44340f786d10f361b0201fc31f0352) (ReplayFast.packedGroup 6 0x6645d583e10111074e0e981bb1605074e0e981bb17bd074e02d8ba707fe3ef437c90050042016c5d383f323d62f5a0cec19d15be067402d8ba7073e074c5d5836517a9074e02d8ba7073e2f541f081d2833b1a2c33d848d092649240ce85c11269067602d8ba7073e0f840ce808981122f420cec3e100b62e9c1cf835f01122b720ccc36b15b5064e0778af481c30a740c9818b01c2056c14c805b174e0ffc1f981e317c5064e0c580e103322eac02d8ba70d161a0c33d8493073e0a6414e8bdf17822b6c32a8be30c6e0e642dd8bd517a616a44f781ef153d062e0cc923c81c3066491d829904ae016c5d3839d247a062c0c981650926016c5d38397175606745628bc115b62f4c0a780e117aa033c46588d503df07f41d98b6083bb016c1ce8ba6833306640c581dd037604aa0eec3e103b9078e5e08b2916062f7c57e8bd683bb2e3456981d3869a2e420ddc05b07fe2e9a088c05b08022e9a06acaed17c60d345fb40699f3e1ddc7fa405b8922124c02d81df068a03540348b69167a2eac5f38ce706d2493a034c0d500b601a41978c3317560d441aa8c0680d3016c034811082b3074c0f1412f8656103a088c66101ab04a402d81df01aa2eac59e835900b6077c59e835115bd035602d806908aa124424785151866133427a840d24a60fc2034c1df0d1e1a0c33d883d20d6042a02dc05b025203540348b5100d2035402d9229168e0d3c5a5405b8332062c095806901aa2b3402d8403168604bc5a18acd07c20d345a3406982222eac1f0806902b22e341a48b9082b301a45c6811117562e8c09483e102b22d8c1a68ace82b32e8c094813103f22b4a044c1dd17aa0d3456f406980b6100c5d1811117560f8402d83fd01aa1234248848f273214ec034808917d210f4919923881132e742468491091e104c21e808908662a82034c5a707c22e441a78b3100520c740dd848f092630145fc8b6501de48941c98395071e01045bc8c09155a01a400384e90a861ed42b3411180b60444201815906ce0d540ad922917cd056e0c5819902550566603836b06a20562088cac900b62d5406a815b052604420adc4e302b62d520acc15915c904465a18c171771016e02d8455081e04a406a811083bb0d1c1a98ada82232d745a08ad303f23f0c5a091f31719016e0ee8393074207bc06a84550316064c0b3805b163a2d2c5a48af313122d341a783f516a1016e0f7805b02222bb41a98c0a822307741d0818b033a016c07081ef01aa1234247849309da08341fa820312662c8c08887bf173908361068ae5069e2b7a106c35706a6301a101cc0515be2cc45b280ef03f246b202dc1dd00b60e8422a819d0922062c2478129081213341f880e500264eaa0f7cb9107c2016a002c37f000a0e220f1c4ed2455077602d83bb0a75075e2b285a70a75074e3e5900501da47120dfc0ed235906e60a98104834b181c54e4181847e074c37b86f50f6e1ebc06cc5e909763e6a02dc0d516da2ed406c8bab00b62d045c6815b83f647ca06ccbab08aa1a0c33d83a501b20e84329848d09262e645d785a90c6a2af206ccbab00b612442478b4115f607ec91d8151207a03b407780d9170503c646f88d708ae236206ac29d05320354148815b0d06064c168867b08aa195c0c5816924762eac09480f103022f0c1b58ad68303054c0b7898281e31154345867b091e124c2dd85730af6095c07881dd00160e9a0b7c52b0a5e256a0b5c4e100560cb20adc45501aa103c078868303261154204921f05a2103c801867b0cae062c0b4868b033a123424985bb02b616d449a415b891a12442478c07178645ac4bc40f1a0060674246818b09260e84072857b126a2e6206ac2910d06064c14c82d108aa062c0b480f1053a13dc291848d091e056c195900307c214ec29c822f0af6169c28180d506ea48940b581810c6a05bc5348b27164a0acc58f41818d06064c168848d091e2f2c5de924316f905ae341819305a21154246848f177e2f3460e924516fd035622a818b032605a40b580d5179a308460e81530962041436f87b481ab1a0c0c982d1091a1244247849302de2f2c5618bbd17ea2dbc600863912f2054c3fb81ab12ea25744c7899d132a26a435085fb054603541da8e4c82df139431a86ed0f661ec480287b7020a17a40a985c9176d05ae59d8b27164a2cac59c8b2f0c7207042e4831d09ca4c5a0adc4f708aa12442478493081a14ec9cc8539099a169c28183f1001a03ac00b8ff3071e08bc2bd83ad1fe2056c59d8b2716522c9458f8b390c720c6c27585c92035056e0ad91f117822ee45ef801916ed056e5f18c211b1a300a0acd22917d904c651b81d6825f0d945d5411b89d640ec9544111973a2d0457d843d04662dd45c9410d95360f2c4a540f18d0619ec26a40d9a2fe2e7206ac42f0cda198c19a83c70a620276944836e811b004403340898922123c21e924a80b7137c2718b58807f1aa488a403b80fa048c9bd40198b92139431b85430bd21f147ce80e9037d00562758635244e1e7a007c08d000203540d280710392070c0e2803b001e0bbc17d88930ffa2214415925f0e963fa443a81e1054e37bc6d185cb1c063544276858f0b1a1962007c019011a00540e181c5038e003c0884019807e023400081c3038a0064119809d1b45006601f80f10002083401d81a500b6))))) (q (q (q (ReplayFast.packedGroup 6 0xfc2df86750cfa04440eb85dd07fa0a74149844d02960ac41538e871d2e37047298e8f0a8213a4190438b8c7618e47b041d7831604a420484cd082e010402284f50a72004c02183fb24fa0c940448261072a0fc484291c12732479c29d850f007e140c054817f0a46015c0eb810d076a0a9c75086351d49075e7498e871d2e38ec74c8e53063e15040eb426182460eac0088539273214ec287838f0b7e19f4088844904c210220c5c12302fe04a40448041082e004c008841309ea10141ce83f9073e11ac23f83910a7214ec281850f0b4e16fc33e81110296062c14c838b076a0e9e7338cf11d4e3a9457e8e9a871708bc7438e971bee3a6474781bd072d062e12f82c104c9022693e8041008a0c9420b804307f600448a68415071604a40bf8089080a0e741fc839f19aa0fcc2258c1081130e2c091817f0252105c020804307f6004420a914d24fa0114192803301120e84055818b089e2f141f78935074e16fc3468111252238da1d3c123229a19f40889291074d113e094927d089d02261c5817f0252105c020804307f6004420a914d24fa0114192808904c6113a044d27d0082004420b804307f60114192914d071604a40bf846902fe24d42bb85b90082010c20b8123025249f4022832507f6148c02b80890bba0a6c96882a6811313d429c8511099a4c6c1c9927d008201141928013011111a620a8cd5089f0fcc22592c11d21112e97383cb14210fce1f98445a56a23f2044c40901120fc408884418d0a114a21fce2d1d090ed620b804100860fec2918057126a00fc1da442989da498a20bc5150431104e0948d631aca49f42094415a73208a2209c34f1abd0c9627a83250a720fd4288842887f7170c545827a87e723ec47c88fd066a10b479c43ef845e16741128263074209a2130c57b04c20eac8f1918724450f8601191ef01210f761a78eee87770f244c5408983220104022804324fa0c9420483bb01110ed61da8c0d093632ac0d388d88777112c2c343b98c7612c2153c3b5181a0c2c15389a113222364655843125c90ede2a1876c876b043418582a719560edc98a81e107690ede51c83cb12150ed634d8a6d04d90a9e1ea83c71212244c49181e1054d043608683d526310ece036815100461b1a1d2c4e50c6a2e8437641d78b92075a1cbc541063e13942e38fc71f810e2e031804080d303bc0a8802300d21b5c08440059b9a36fc6e58da31b8e370c0de800483af139431a87a50f5e075a002c4e50a820c7c21e85c70f4a12fc3b4877b00090d1609d801b07e2026419b838b0105010610c84d1275600cc0d9804107fa0d1405192db072d0d169d580330082100c29d918d0432145481781b30a2249f489a85f3080a0ff426885590a1e132c291914d074a0e8492680db01320e541a287110036050c33e829b01aa05041d38bc51cce25e47508967140a1fdc4b782db1ccd0e9e71b92c0874b13440d9811d072f0a4c04bc0e524ba03fc09d40418a76086428a850f09a2132c9d5902f008215ec05180970b7e497400b867506ea4c0c1778299214d0dd6147829104c901069d580330252463410c851124fa44d428a902f09a2156428784cb036645341ba809f072e063c05c80db256604ec07583a5073a0e4466a92c100810e96075840907b603f41f582a1071e0b5c18183ab05aa156c30983a5008337ec7538dc51cfe33c474484ed17660c740208b7a874b278c1d283a7086229ec4c88aa11556116c38a43a795522a6451e8abf150a294c2c8869b03c211c21d2d16b086610b44c98aaf154a1e1453e439781ca0e7c04c840901ee006a1bfc14506ef050400d43758cfa066c1a2436f92f210cc810434587ba0392152c4f5068200cc15243418b2e4b32192d39b04310c2e97c83cb07aa2772180c34b1e524d1217cc5f126850bde1cd8a1485eb0f5419442b79922033c78042a9836602f406a42a7840a16ac7ea42a58ef24a0a151c2a307a60f24476877913b90a8e4f388ef078e1de44ef426fa04e15441d4424587c62b2a10cc4f50a71085627890688183030413e404f809e012c06a42138b2e1c041e092b2842301f406a420d88aa44a202dc6870a36133c1a0405180b60142101c05b0a2d00ee02d803a83eb016c53741ef80b62bc20f1c05b15fd077602d866a83a7016c9cb41bb80b64bf20cfc05b03e9067602d905e8333016c822419380b63f3a0c5c05b227103de02d80f682b7016c2e9411180b6407a085c05b0a39038602d869081ab016c0cf408980b61744940405b80b603545cc8089092648ec93e83471655035602d802b17320224248848f09260d1c1ad8b0717da04445fb8fb923f21d845dd86df22fe47ac5f4405b80b62e9c5c6839d0d1619ec2df805b174e2e3406a839f07dd03565c6810b180e03540708c04821706ec5c640d581aa2e3460585c700b62e9c1cf8b0d011248a45f38413166203bc011819307bd038602d83f9174d035602d8ba707f603545eb829d16862ca40778029238a1b6c37b80e101aa02240948bdb16520a745a1805b174e0fec5eb80ef238a1b5c3bb849324fa2f448d48293177103865d5922f0215035602d8405174d0226070808902b6062c0dd8b428113056c56980890656016c5d38365069a2eac20083f307c203545f491f5165502260ad808903762ca2044c19d02b62b4c0e981dd17aa) (q (ReplayFast.packedGroup 6 0x4ddc08e806500c606cc2688603084a0f9c09d801b01aa05142e5813906de4cca17bc1b3017204a49bb92c105ee29e494742f7a0fa0bdc2de45738c5218c42b945f19a9607ec6a845b583d639722d7ce7503d6371221fc3ef26bd02de51189fb144a28444fa8a010bf61a5405b81e10c2e46f21bfc5770a9d0c062de85c1073a0c020adc15b0ace0dfc2fc85310c1e1f443ee872f0eaa10fc2c6c1a304d9162617189fe8b0b05147cc456792da0ba451544ad85b647fa24cc3291445121e05092d0887f25944af92eb12c10fce8518a2486ff25941748a1a82b71a8434d8a2a824b314460f8e2303f23782072cc891e120dac77c40dd81ca056c06e812486ef1a8418942a786ce0d3c776426184c210fc1b483531dd109866428ef906ae3b9a0fac42b054d06be3dd837e82b728244fa89b713f6288c0f087f081bb037424c83c7140e284c98f89f882172d6c085412598924afa072c0dd141227d44db89fb1446078429887f081bb0ca44fb8a0d135e10844f940b9845e0fbc072857704c2039406e83a12686039413080b906ee03740ad8ff9024a123c88b85130be20fcc0d785ba82b716e4278902f0a2a056a092c0b901ba317413080e5074216d472e40dd86ee098405c807101ba036c0fa81250b1e028404c85bb00c60fee01784870035049613080e5074202e472e8e630b1a0394092826086ef098407283a1268a098405c807101ca00bc26a81f507420fec05080990b760d2c169804906ed0fee13080e503ea0e8405c83fb269507d613080dd017203941178ff903ea40ba130c0e30172106411786130ace039405c84190aa21584117826125b6497425685888acf02e420c822f0c2602e4735822f083203942a8925d25b6398c2b083671cce12b62d7811e8883064422042cb859603e41464493854245841464097a5b6025a1cdc6430b81098e1b68c60817302e41318a972689074e0e9939b09b102e613180e5045e02e401780dd01b60264031839b038a468438880d5092609e21cdc06301ca0e6c50a83a1005e13542bb822f205e3fe42c284ac8173098c26a80e5045e158492e92db03660aa405c85668c87165c1804641a6e6334a314ce7d1ce60d24748426384c6039411786290c8218ae1d085b70b7218aa320c1b3005e036c40585cb014202641818711061a035231ecff718bd18ae574934284c7038c30f862b0c7a098c094835b179d18f66768dbb046638aa318c35b069e39c2315c0e3045e184e673902f0c2518a62bb80e581ca16f2030c02100c1188e8508da28c430e7c8c845cb80c604e41bfc37f06050cde03f8337071d10fe640834f191109a6154903e81cb08bc07285330b961884134935906a60d7c21f90510ba518862e5822f01ca14cc134861f0c42174a30fc61f007d18861ad81291789172e9cc822f01ca493405e902f0a2a408c81b45bb8b76172c4bb82e1130d187e82882a487cb0c741f246159faa481467940e5845e038c8a68cd501ca4b6c92e82a90c274e64959927a8c0b2be45d68241167d17f621b91888bef0d9463645d39eee39e22e8cdb91cd607fc62e45cf80fa08ac11481410b321f0a2e5c2d905ce25fa2ddc2e505d60b7c52e45b586be398a2d9cc4d06be36ea2d8cc4d1b7a0d346dd45af85524aca2c8ce6b06a2397a1fdc5911cc507d60fa83fa8b230d7472e458f96e608c459f458d868e397a20cd159083208f411b8dac8b13162411e8dc906ce37122c4ccf506ce33c22b0c22f237215822c3c7131b7233ac1208e6c8b0b4b3c1a5457399c639d22b3d25d0aee17fc16a456196e6456c57c455f8056352a2aec3671ced156627493688a9f1aa4311454b833240a22a3c1950ad209ea16ac2d50605150e03e822a8a7b272c30b89ea8a6713dc7f6451d851e03fa28dcab708ba115c4cc45178a264e6a243c711090d124624881dc8173452c24991b90172035216ac28f05a90466017807902ee046407b84248a17470420644ad8132028400d8303028212b2270c56d00ee0bc41124387870e1c0226ac6750c79133e02781f0833f474c0c392b30996067a242c01109091326028833e895b0a2416a448580121212251c7590c061362225c1630ad90006133800104e2088c225449b8c0a038224bca6504ed124e160807d247d124616080d4889f113c2488c81068e31fa248c35306be3b72247c1890336039a065c07b0195042690d8108891b246c170892e8917063c0c38164890f050406a448580261f0a23cccab078e248a191c18f030e05a20adc071017a0c8c2cc9059222e056c12841f58b32326401787c3061e09440fa814101ea339c16886750b8111de93682e505ce2572234c2b1247d113e7738c85069a3b7a225c71103dd0fce03883f28893048c08e81ba807701ec01d44458246105608e80d488270dac64743fb808e2c5492643f38e820b4a092c2f724f9047e092811f01a90fbe97084f7255d0ed631a863b1cdd010e021873887670c3414481bb00350c96225844486434cfc74b42a7a26a4b02130cdc119de08f473140e58312066c07241d78cee1a1c2df418b80464014364926881130ffc1d540419d263a1c1d98cee807f0104031803e808b03b41f0403f811200fc2bd853a807f062c091817f0252022493e8041008a0c9420b804307f6004c00884f50a46015c1308395015214e429d85030a1e) (ReplayFast.packedGroup 6 0x4b0c07e81150592421410181d307e10386125821b01c10c5e7298e2f1ac63a647318c6505660c5a20fc6e1083e3ac471c8e5b0a5a0acc4bd441f8c0e33d46b48e351cae007420f40418082358a1dfc3c123aa0efa375c6890b361c021e4c2e313060f242958f511b2a3d6469680691e91189e51d862682ab055460746e99aca3a9c3df8e9a8dcf3e5c67a46e5994e19e2371ce6b0c0e39ba370cc6f0c0e31aa36ac53b0d69146e28d84d8866f063c1e183368d8f46840f8827101ee087235ac6b50c8f04a42ae46219b2234a431083e0870f006c34483868abb157432346c386c233b2323ce910c8e39ca264d25509911ad629d93448b9f352c0f58d5c87930f5c1e485ce899f133c35a835d06be330219fca59018a032419f46c19b9a380c0fc8c6e88bf117c89a46bfa3022aba13dd0a504f505560a98155199919be3378abe81e714b407943bf877e0ef406393668d7b370474a81ff18c91aee6e38ea903fe31a235acca106d63cd22e5c3d70b951aae1ea83d311dd1a8e23f912c8d13030c41944cf9e5a3d7a212c0b7084907ce0a78d3e83db27c44f7410ba3c207cc26781ed021502de33f86870d1202da17bc2f70d462a1c17589808d470b9c17289a280a3014406a807b003510fe354843f0b7d1a5e6758e63019e317234ad0c313a51a4621b8342842301ec108468fa4a21bd2346c5411f951a2e052809b0e211a0e2f98fcc868f0d1c6214681936e0ca44d743ad81020eb233dce6f1cda18d4734467991ca23b456388f28ce726dc1ea88e0891b1234173892f05b22482337c45b156519ae2cc82ca8cd348c419e408381061e5c3fd42e392fa0b8a32ec39d0265037e04c80de8b47168c32e80c92671198e2d180c904f90d8e9ac83630ba517ae73c8e5d048633b22f2cc6d189a090461340f581ea0a32259c5eb09661792330c46b0f19195e22d894087b3268446e83d91349192e08c89830cae14b4171c64b14b60b8c546465f86ce0d6c6898dd504823cca262c4d30989196651981e113a9195e08c89830a5a25f22facf0b0cae3c222f7c5ef0bea168232bc5a91df1193e28483968c8b0bf4322464b92fa26122f3ce9506aa39f21d7c3af0bce07ac2af46458afe4542311c6231c0103e67318e991ca638bc00c8e9681eb03d407c40f39cae3a2c71a80f31d39142e28586448bff335415f85868abb157499b454f845e17fa013c54f0056009c663464983f6380a2aec6490aba39ca324c35b0c8f0d8474a45e79f86179a0e9d08303a5009601680248a1714c42858a888c8b142c4eb46439df634ac0a78d928c632bdc8ae462b9a72053c6cc4629964247e45c04521a0ae405c32e44c3805a1482137c4cb098609ba2abc4cb098614da180c557227e0c041154025804a00a466545e7875e07ac1968dcd0bce36da2ebc3670bad189e6b18dc11d321af472945918b22398a312ccd11b9518866c88d29029e3be2309c14f0315182e23a840e8bff020466a43bb931a0eec4cf45ed86ce45e22ebc34f1d05087e0e380fd2382087c00d45cf91a224ea2c0cdfd1d5207ec6e344c5898a1602268c4d11ced046e2e4811a827304e44a8416f82de26942988958827326dc4de81391359172e4ac89ef13ce04e44e645698b360f0a2a7cced00463572290c02719a5146e33f86810a41142e297852b13b113466f981fb1b7509e68d08047233e02f413c44a38536099224ac4950a35112e126844a833f09c40cf44898d42182a165d1970fd102e631280b8806b092401a42458c4e0912152c2a5007d0aa618782a883db175c165410b83be042a0dec1bd03d9121e0d6938089074d54723443f80e217b220dc5671419101e6dd8e79048233b21f9cd4b1ad6090466343ef8da61c22137c4d304dd0ebe73d8e511b761af46ae438f87520e3c1bfc46b075d0236005808c86df1a7434c8a8c85d3006c09d870e81f303e406a408f811e43fc7e0428b9fd63e0a08cc28b02310b3e0d1931f1e4a17e44e2428b93b60ba416d89ce823325744a9895481730a2c167409f813e046405c43278a160a82180c2c905410be651a81e1148d0b4e6348dfd03f2371a134c40701ee46aa070d1c10541027e984809e81731fd404f40b789460382027c1df16b6011c88b804e813f0dfc05b8523013e02e44d589bd135e26ec34a85fb04d226dc8c686ad087210ac84d89b3012a106c4d84269835610cc830931f12a20b5c24340b7813e02e44de89bb016e4644356909b060102de05c809f135e26dc2199061016d056e51582dd140504e61718488816f17fc4a8409f8272027c05b85150ad2077c5ad81b3222e09a206ecdb9090637c205bc139013e02dc29980e2816f04e404f84d725ba06cc07180a118b640bc9cc924d064e426488b80b90a9e0b5409582d3016e1ab431082f8816f10ac2918fe101ba02dc1e3843702b6281a17cc19905f10c9e04f81390c56038a17bc3f3141104e604f92990272077c5ad81b3013e445c2674139887e027e09c8327013e04e20fbc1bb24b904e609c811d2342019403181f703e2132c82c85cf055104e609c8119825206cc03181192032051630f85728233202c05f8a151f4e41f4253909b0cee19f408c4139817204e434385950b2e2b64094928f028a4634960414582524ddc8018cb6827304e433e85c082730fbc094938901724ddc96082f70252))) (q (q (ReplayFast.packedGroup 6 0x16c09480e280c70194031855326f10196031936d251a142c25289d880c727a44ab89d513ce14ac167405b8366016c85280e680b706cc032806b07f2016c038806320060a4403e406380b601ac06f8071013e0fe408e839d08ea11f4197839f0d5e109415083750b0e4b041e4405b80d60fe4031807f0c5a2c4c1c8805a80ff01ac23e806b05ae025c14783f900ca06cc03f830d00fa0c0a04bc09f013217544268823108611d44a38671059d01fe147806b07f2047403f8097060501fe03583f9051e01fa04cc4f50775025e032806303660adc04b407f80ca06cc03ec0a3012d01ae032811d01be06cc04f84090a7601ac038807d07c60f9c0db813b0f1201fc150900301b6191456a8b9f01ee08dc04c843312f22f2203fd1c30b0a470203ec0df081201f415090030c8a037c20481b700e20194031809f00fe2e7c07b859f08820fa41f591e5068903de1868bc70c96306a03fd003014608bc28080df081201f40db807100c606cc04f80cd092a036c07580f700fe02fc2cf837b0c41036e80180a300e201940d9813b24ba035203fc09f07da03dc07d80bd017e13240f8807f01b63d8c7a0834f1eb1036e3258f071e22069477d407f80e20b44110851a80fb470c0a5406b813e14ec06f840907b6047414c828f01b60f8c1f381b700d60bcc03e85d5059a208c4228841108e0f4c221407d80fe019409d807d0f1101fe03f8b5a80fb06cc0fb8f9880d701ac3c48065027606cc3f9806300fa3e6403f863e813308dc29881ec80ff2cfc5c08b21182e2ea203ec09900f901ae2ea882310862114035884e80fb01fc03e82e881b70a3c14c809f0a76037c204811d036e036c31782fd05e606bc0bb8159038a19c40e841778cfa1a145cf865325820e842b04159813e12540ac817703a33a8c6fd8dc51caa305c6b241598b3614bc7588dc91cae05646b441af835e278c6cc8ddf1ec646bc76941af8b0205de8cf902304f20aa4265854281b70a6404f853b01be102403180db061a2e7c18189e30ce216b42cf844107d60e4c8f281771561036e14c809f0a76037c204811d0a32168406d85d5059a211c879884281b7047406f8409013e14ec14c828f0a32168403181b3092a0cbc06d806500c6027c0e881af04960aa48b481f126ee15c20e8c06500c606cc04f822f082a4ddc0f68d9b1bc2074476a41ed83da16440b745a18ce212542cf451988123a84338806500c606cc4f18519082a160228cc9e3035e0aa40f88580882b408c28c86c704f1052e0e4849522fd036e06d8099082a0adc07b814a892b06cc1f587d70f110ade06d81bb056d0eee83482a481bf037c050829b25a10dee20583ba81bf100c0db829b00e2027c14985f3080610141fe84ff0bba06cc35780df023a018c212849506f6167c2d080db0146026496082b70b7639a22d6cb5b16a607ec60d424ba5a64a4c125437b87fa47641bd449580e22e7c1bd84951d411096316842516250dee0d987d706f61e2224ac057013e0cac11b84950b42028c17b8e668b43019403881b3012d037e14d807101bd167e11b916b08622aac5b88aa0892b167c24a452f93c614bc55384311575037e20181b3214a0cc406f4425884a180c9398049070a016a2cdc4330b35167e1e9852b0ec6183206fc0df10c5166e91b8459260d12962528c310f3227143ea8cf2832b065407f86888b23116c22e89e481f33a5c7318e2f047203e2296c9170a5a24322c7c9271252115c497457f85b20b9c4e74571936a26dc22b89bc8a9b08d471e452d83c223c2262cd2f1b2e053c77f449b83820e5a249cc191b76138c73b441f9f7637221e7c58f17090c764c789a3079e237a18dc31b063a3c5a1fdc57b0da90f660d3907901a10f263748dc4819709c406541818c6e06021d9c0b72589006611c8018862f1584302419f831e067a16dc00f013e217a166c00f013e212a15bc30d07f509560e483b2830313940c0424b898a1534357849a846f08dc4d089a908ae266a11bc66f08ba116455c415582aa190a10fd1670925086e10d85ad047a08c4672421b99b236cc11b8dd0816f19dc05b420383524aea0fed33111a2248416d88de8217042c07241d39dca0d5477a41419e260dac648410b86ce0da464640fd856e343a05cc1fd1aa1010636a839d017204a409184a907420e4c1178041126a010c9d540f3808e4eaa070cef91dfa181c78040b98daa038405c82550afe0e741d08393045e156c45882ef02fe010429d842b126a0efc9af85cb0cf103862bf86d5073a0e8405c8255072613ec117828f0a76121c9d090a5001e189c49a83bf0e024d7c0e9859b0c22278a05cc6d5073a44b42bf83a10726003c27d822f01fa14ec20580e104b600e4148843b07ea0c5c49a83d9021603cc05c82cd02821baa085cceb1ab6398473480691cc903ce4c180f30231038636a839d074215fc07e8127049603840bf82a1081614ec215912d0d5e042c9af816f0cf225641eb8e9481c3092c36a839d074213ec2bf80fd0a7644b41c9800f045e18c410180e1182224d421c83c9067e1642101c21b0172096c2d082910fbd03f636a839d225a15c42bf83a10726003c27d86b3214a403c9d086af0662102429d840b01fa096c14882cd062e24d41ec8701077e1a1c2cf92c503a6278c20f86e283a74d4437240fd84960a8410f91c10bb2) (ReplayFast.packedGroup 6 0x312c1b48d96802b00541758129000614ec04b80bf06a6312c04e8c40817f363c04e8d7e812f365c04e8d80802b0bac094801506be025a00ac3471889000e14e8d6d099218dc05f8015000613942f490352021005600a80038006331a00ac01501c635741c8842b017e000c14e8d6d099218dc12984e5053217a43e587cd0f8e1b243c787470f5e092411c840b012108e60678238849318dc6c981550dda0244231833b05d9038e07180310492360c1a68d7f069e3602124c01500060a746b684c90c6e156c14c861f072205b432d8d69081612fc4d440e39876038c6c183691b01038e00a8003053a35b426486370ab60a641c8865b01c6358c0b680cf11be0da40bb40bf80060a746b684c90c6e094c2728291097617242e38cc91aea15ac3d987b10ebe1edc25990111ade0fd46bb86071af2187c8288c3d06ae35c203cc7b10f6e14a42f1401985660eda001c003002b00542a08d60802b0a746b68291002a17246ac401584a60a746b684e5099218dc2b586b70f61000e03c829d1ada132431b825309ca0a441cc8395002a09242e480190bd21f143e387af096202fc2b585a9096e35546c980031b0109266b7835d1ae500561488d59053a35b4264863704a613942e480190bd21f143e387af017e15ac25b84fb1b3e355c6c28003802a0924001921089f73fc46a944c98532356a129c2991ab608bc8018243198e35742998fed1ad213241b28239825230ea05cc23f1a9d023e047823f0a99023e6d882391b9d007600e8c3b0066187c03381291ad201246b283551abd007604780b91ad213ec047801d20061914458829d1ada14041d08fef04a635ac6a98d5b00320a446ac45018532359c6ad840b0c72017c0ffc04f11bd02e6047801d1ace07fc6a5900305220a6414e822f1ab2356c6b685c90c72137c2f487cb0d9202e4663840b00be024205cc08f07423fbc6b580191aa5023e28084f51a9607fc6b4401d873a015c1cf801d01720e4423a8d6301c616f41df8934803b0e7c02b801d0a6e4b34289839108ea358c07188c2803b015c1cf8cc7003a0e746b585a709f6400c1c88405045e358c6b08d6d019e139404744fb98663f9a264cd65065e0d846ae41ff83fe07ec61d8d5105e700cc17944bf8c0e04a46b244bd81da172490e44b581de1fbc7bf43bb8df200a4724431b831e0eea0c2c4350309032e02580ca829715d40a54203863e0c6a0e3c1ab009e080a028c1c700a112ae2898668894b0844114405b80b6329224cc7610e4a1bec6db8e59241633a224acfe904d512462a783a8891f07f41ea897880df0f548d1806e890f013c470447d88762c4c1fc918e888700cc033444181064d3a131c16d04c510961a98c68882b05b40ac41b788ba195a07bc577036d039e33d80f701cd102631d8f6087db00ac8fd43eb820a40cc8d243e9a46a150c0b243e7809e003c34543db867e45721e4c13d035a0bc4580839922c10eee0c681910921036e06d8d86876b15fc93b42a58d42457a111c08504c9020e04185b90b6e2ba42b94083813a197404141438b72152a04ec57b2005020e04f82a515ce0e840418ca7065613c4291814318664d5c1c988e911da23c4585830b0d3e02744734143813e2b9c278800f2732117a041c09f09e2003c2b78ae708be027c152857b15ce15dc2db800f010503061a7836918c1020e8018393073a0e842788c3313c60b4c19890a5201e121c2cf908502862994041400b802e002c11180c086f7053c0ac434d809e480a023c047068b00bc03342f3808e019a175c4f7209d0a9641882a485d31934166cfaf020905860179291011a05840ce42b78b8e172476842a993920ca44e542a3834e034213ccc7b18e218dc63e42638832102c0ac424b83523e3211bc04f0062480a110d12f25ed07de6db8be51bdd05664b6815902fe25a20acc15908660ca44b141ed89be04262e480ed021105660ac83d5013e23320e8c69f0d3228aa0e2c4e50e4e1ca407487af097e1f142b285250bc506de35490990ca906ce7c880d2835f00440058067809e019a0c2c46507c60614255867f2549027621885f9066a0272009c00d0026019a066c0cd26163cf20cac18f0329069634a89c2833717dc73c417782ee333c31541779afa34240a88f0682b30f4c4b5408981120ea2032c065151a0bac4c2414b89f61b5203ec07d1d8104ee24c8a0c80b7016c1aa826281f74b2c50540f78c720ed475940e79d5618dc756407f80fe357206fc589141d036e0a78d14819b141c2868e22803b00740118c3a817f12f425a856a817b18a45d840b99ad202e461d40bb9e6e330c1a68f4681432bd47d940998a6a026479a84e51e65026626e84df1e6d025e1a68d8880ff35a41b28c3a80fb01f463c835d18e501f61b5835f1d8501c61b58c9e809f013c04f86d480d713ac91340658ace0b9c17289a8809f013c05085e1009d018e2ac8dcb09ba372202dcc6b06ae3a0a027c05b02524c2404f805b0a7604a4090843b086e10ac06f900300ca0a84031935f03663f8c02781f080c706cc801809f00c6038c0738fe3091e00dc1d080bb017e09544dc81dd1c6d018e031937126da0ca44e989d90a1630c2032d003013e016c29d83f50252048421d8437085606cc06682d700ca00dc81b818f033602ec05e80bf0a3a13240f8813b26be1694151806280cb)) (q (ReplayFast.packedGroup 6 0xa6426e85a9006a0eac04483f900da053c085406d81da30dc687801f1a6e173408386d70db203a43d7828705be3f0201ac29d0532009c0218003073e0dac0a08153197d00660138043053a133c0138043052201f400180a101c6054c00a80270382172400c803500da3cc479980db1c260e6428f809c80db028407180190006054c013804300da3cbc6898e110732147c651406d81c618dc00181c10b92005414e8027013201b425b84b9038a49bc16f80791f3501b605080e30c6e000c0a981c10b92006401a829901ee0dac03640f78006038c0a98015053a009c04c80f707320dac79340f7800603b407c80f7063e080c28f8e0e81f315041b58f2081ef070407b4035802a0a7401380990086326c64b8c9f193a30ac62a83990b5218dc28f8c951926080c2a08507006900662e481c10006054c00a829d004e026402180191936325c64f8c9d18560e642d486370a12325418f8541006b1e8c3d685648033005401380191e560dac79940198006054c00a829d004e02640a682990c6e03e47978d1307323c8c00c8e45009e00d207cc6370b9203b40e081530a120dac0368f2707323c8418f854101ef392c16f8fc481cf03a43d7926f05be12c2071c027019b010c14c8ee08143009c02180030532053c770409d86b23c7a048c36518f5019e31a84bc80ab01540a981511a1501560f98f0e804f13dc8278026808b03bc05040278a7613dc0138fed01463fbc021801505320a4414e81c3099a164c38e80f726860e541cf8b0b01f2039c0864039991232ec31b8cb8804f009c01c84f7008600540e18045031a063c29d9399099a30cc2c98055201e0ffc19b83aa808b011410b853a808b019c14c8027200608bc021801500060a4414e853b0b4e024404e804519163bac1a98efa808b03340a8818b0f6601143768c8f1dfe0d4c77740459cb603f402240cd9a12343c68683f5074a341a04ec42b04c1024629d85a700ce0a6401392d1053a00548989003045e010c001809d019a02ec048863b0c723aca048c0e301223d0c1ab8cbc812318dc04840e39a8218dc6a140cd82a6308c0a783571a3902ee4d184331351027629d809f0b4e019c14c802725a20a7400a9131200608bc0218003052202ec066848f1a62027469740cd802a0a64148909905a102ee0a786130e8a03344d188df07aa02ea066c0cd01c6027431c8f4306a632f2071c14f1cb603b41f080cf197e18ec66140cd819a10247ae40cd813a18e47ad40bb93460ca4176409d8c6e139425887b30f62184c3db85e91efe172467f83f51a01024630987b307723ab2033c299004e4b4414e8015226211d41ff83f90a76005414e84f70522070c2ed809f0532010c13085bf0cea49ac0718979091e0b8c2198ca8804f0a741488299000600540218067020a1b6c3ae802700560242013c5eb004d02467dc879f0175019e04880668127069c2fd82a4804f07f40138067029e184c08287b30f961b6c3ae82371cf6036473c4091829e07f2021c043025200c2036cd11029e3b7a018c04f0062480c2b9406799da33e48fc8ce88087048c0278129013a076c00a829905220a740368fef072a0e7c254861f0b7a00c40338043126a03e2036c299013a00c41a6861f023a013c094822f002a000c148829d00da02440498f071e1a342475d8f0b0c6a008c27284bc812705bc049860709be0d5475a8d031dd605441f54093854e3bf2048d3a50062019c1a6861f072211d41fc8043084602444f181d3019a024c0b7cf1306aa3bc2066c3dd1dfd024e04982a71ded024e0498eb7069e3ad2049c4e5012603347e087ad0f621ddc3db91a923b63bb2066c5a70a4e24d477e4093838233141cb40919de63c3475d8f0b0bea033424d8f0280db0a7400a804f274a00c4033809d069a187c094822f00060a44048839108ea0fe4021816f00da16f449a8e9080db05dc0a78613020a1ecc3e586d901b21b1415b8093239201b47a6417782ee347c68c8cfb1a36337c6908d170b5207043274177869e0d54696416f82ee053c0b78d3c82ef041436b86d91f3e1b140bb8f4b1a7a3db479f91cb1ead05de117816f012601b4746416f9a460d3c6984091853a005414c9131009e02743518031069a187c094822f00060a440bb81ed047209240488d4706aa348a048c003020a1b643c586c5053a005414c9131013a1a8c30f822f0122094c31d8f750b7a05ba129c95d135225d4263846284933d141aa8f708473054c0a78d4283db07b40a9814f1a7e0d5468e41ed820a1b64802878b0f5e1f2c06c81ed0c723dbc8ed8ed883db237c4ae89a912ea14c426384631edd05de0bb81050db240143d787cb0472036469d8f651ed23b5c011863903d9036631b84e501b108e67b38f6d1ed618ec0b785a7096108de3cf8fb91d6507f67378e4f23f2397204ec031200645340338049196d005600a84fd002a400c04e4015853a013c00a83fa81c7046402f81fc813b4d141759342812f053c5c240419d62172472b40158082400a001c003002a35a46b1836b1875000e14e80972006000c0278041813a0102001c031069a00540018da11b1e04a41aa8d9c812f04a401880150d6a027c901933a802b005404b80bf810614ea04bc003012e363c00a8d9d017e0d246c340bf8006025c6c780151b3a187c1ab8c4a812f000c00a8d9d046e) (ReplayFast.packedGroup 6 0x8c05d8dc900c602841479333019b053c16681748143023c72b824f08d21c92031c0030176372432080970132018c75780cd0141033e8d280ed236d033600180910c82025c091828f06ea17649998587043e0dea05dc003012204a42f6937681432bbc72b407d800637343248eb080c7025c001864100460264048812926ee018c050807d1d623a7493287be80fb07ec701807d1bf102866e48dcd00fa370a04cc097014200a404c40a18006024409493771b920d841aa8dbb1b7a0276019834c813300e404e809900060a6c9998091007604a49bb81fb0176028424980bd80660d342eb9178817708bc11f914b1d5d0286001829b2666025c0ec86f9200a06e42c08405012e000c04884d105d2041c0a7834b01d6136c320409d80720264001829b2666024401d80971b4637fc01484e30142076437c9005013a03b41498dee814308bc11f914b1c01027604b8003238a368a04cc04f001e17bc0488485088601aa04bc0030be235a2048c00326bd023e00182a081134a9c47f407980721292038c59709562c2a036c531054901ae323934480ab13a42718eae80832e3c9af403980062d6c59f803903f601ac5d4403980aa2ec414d8b8500aa2ec401c8b3f16420a4c5c0802900da2ea437986f9200a138c076903d037201045d2839f15f101b601c8197031201b430f812a80db01545d88403007101560368ba900aa2e7c0948ad106d62e52036cb3f164213b40364055967e2c842768055175201b6035842907762e6c8e181bf170101ae01c861f09ad015659f8b2100522d6c0fd86f30dee0eec3db8b9b23b6470c5c0404387f6097a01cc04300720c340c48191061e2e145b9806b21ba46ec5d68af904860152035c00307f6088c0f440438006082401c8189032207a41e7808502ca096c021405582ca010e0ac8041812e2c8201ccb210082021401c8b89061a470c14b8b9b176203bc2758fb90eba1edc1f6935b029a18bc181822f052a07ac59f4039971200e459f831703d500e601c8b8880832e245f081e900730a7c05e40358d4a1632013c08f1bad006667b80cf1d2d005600f84bc8007010c14e800318de0a740018e99053a000c013836b1d61000e00c80030522010426f8055002a007c01a80390c6e3edc084836d06d63b1c1fa8ec880730a640018015003e015402084df00320a4401c863502120dac75b40398532009c01a80150082010c1b5836d1df60ffc0724035804e010c14c8ee10006005400f80550082137c01a8019052218dc01c81091d8100e6020836b002b00d40218c5f00aa010c14c8015007218d431b8c8a80730154020806d07ea00e4303806b096501b626f804305220a7460a85e900d71f1c3d7804300d616a4632406b896208bc80140398086319a00ac29d002a0a6489880550082137c00c80270086000c148839f07fe0e441fc847f08ea305401c85e90f9602ec0729005185e444465840398c6e09e401c8c83190a02848ed831f0a8216a406d40558082010c00a800305320a4414e805500d601b463d8c8f0c7232f41cf83ff07f230d401c8cb323b640cc888406d80d60154020801505320a741b5836d1dfe3d541c583ff1eb501ae0208035008600540388f2a80ab010400c8043002a000c1488c6d09be007c084836b1d99010601380151d5e009c0218c6b0006007c2728019004e0a6414880411dfa3b2c31b81088083000c00f84e5006a0064013829905220104084863700f1010600f84e51d863afc31b8fb71d9e0fd41b48ed4806b0064013804300060a4401a8fb90ec21b7c18c804118f20d7c76540418522000c01a80191f721d8436f8319002a010c0488041000600d400c8fb90ec21b7c18c875b0f5e1d743db8027002a0a7429a82910c6e17a425d81570b52394a020c0270656033201ac29d004e0cac02184ce8033009c021829d006a133c02a829d05220a640018015004e00d400c80991f721d743db91f91d7e3b6c31b80410bd1015614e82910532000c00a8043006a006402a835d190a32bc63a8cad0c6e3ee42e4806a80ab00d41b28018806b009c021801500060a6414e803500da30a402a83f900f2053c6998d45096a351a03cc2991cd501b6013800305320e7c75481531cd500d600a8003053200d403680791dfe13140a9932080f3009c021801500060a6414e84dd00f20e7c73181531d2501e61d5808907f201e40a78d31185a12d469340799dee341478080e100461ae2036c3950722055201ac299008600d41ca839106d6308a01ac015053a01b401a80791e9d00d60368043053200d41b58c82806b16a426e806d00060a4414e8153029e038c04e80351a49038e67e839f1d89027631b85c90bd21f1407387c680db0a64021800300da0e7c1b58c5d02a631a2036c06d00f215042d484df004e010c00a800305320a441d5808907f2027408540db8382171c07784df0f8a1f1c07487770f461ebc142926f07be0e2428485050aca1874319847081433ae464391df1e0502760a786370aca1ec43db8f7f0bd2172467f407989be010c00a8003053201e41d5808907f202840a78c351a76027469a40a189be323c7858f05013b007c03ec6070d7101e600a82990086000c1cf807902a6104a03cc36b197901b600a800305320a740368f1502a6053c7b9839f1a9101b6148829d1cb6009c02180150006)))) (q (q (ReplayFast.packedGroup 6 0xc20e4ccd31b7e36ec1be9010832f0e141e241318046334a012c02519ae008c6a641078d3618045ee40cda3aa42c41e140b991da23ac479406580ca10cc17b40719ab602e46d04031819a3a6414e80cd1d320a4c7298d631b8203b401880cd1d32007c74883fd1d1e01c404e8e7d235247348e240719b8201c474a8d630d7a46ba038c0310c3e31940668e9909fe007c748835700e101168278572806339cc0188dc109de0114027801f019a3a646b182930536394c73180ed202a15cc0cb8cee8063011400f8030819b007c0668483019a007c2ae804f019a39cc0018dc1003e15cc289819703d6110419040cd803e3a440838e53051e398c0668c650c3e02742f340cd9ac6000c6e0801f1d2217741b68e95000a03346774107800637046b1801f1d22177407681070db6401437b87cb08521e4c8ed8e950c3e001427a8fe10642020c61f41079ac6000c8e28dc080e3413c73e40458906007e6b18129008a007c1fa9346803f04c4022812918ca007c0fd86db020e03b472985d9039203ac038804502520fd49a140718a26107483484d907e20cf41c68070826304a40018dc1008a08041fa8e731f123f8409842018252319473e83591d2a13d49a141fb800601140fd83f71d3107ee6e086f70252011421486bd1fc2105c65a9342808b011474c840303f6080474a41fb808a3a640dfc403037e07f2022c5dd03f63a3c2e3812918ca0ffc6b18e93003e03bc0228107087a401474387cb07261f9c74b41fb83f6358a100ce7306ca3194291864683fb04a49a141fb9d1e3a648fa8e7283e7071c6068980836b06d42fe409988ca02620f7c1ad0bf9078e08b843721e102f605e853880cb019420d414188ee499a051c90311ed018e00284f503c614ec0518539200641442c3851100c6449c1ff83f9028212bc96041e38a7600140c5c57b00060992051d31b000a13d42dc9029200630cc1ce80bd04c6023c1648a64800b00141ca84f520a207a2002c003000a078c1d08395073e028c29d85a71d263a1c6e08e971ac615040c540a383de00141d080a283df13d4287853883db0ed493a9276814714ec04f85bf0d5a0c2a01bc04f1269001600180050c3e105c7f040058c3e078c1d084f5072a0e7c00290b5015230cc29d90510a7207a428785110006028c1d0871d05a642640868635224e00dc1fa9357201e114c2cf4037889a07bc6364005a00600dc27a8c33009e14e49cc850f000a01dc180856d249a48d409e82cb05e245c2002c4f5072a41440f4804f1866187c1d0800503da0c949ab836926b1001627a85390a1e140c1ca905103d214ec0278c330c3e0e841cf83f5000a16fc356832526b207e431141ef80be03c20f6c4af0a75078e0f681e31d320e541b48353009e14ec8288b0b1e7e10ec18541ed8006078c74c835309ea30cc8288e1703f237620f4c3410779078e30f8c6e83bb39e46ae8e511b762bbc67641d983b2187c253857283b70ac40a185ff080e0fcc7bd8499065907662cc85470106075c213863124f9074e6e681eb1cf507161848305060e28fa0e1c003262107061798032837f144c83541bb827e02820dcc0b303c245ec39b87350da61c1c38f80d1040208cc13541b7809e003c1d9851308bd06763ca879b0e761b4415d817b01ad06660d987ce80df1a7c0374197805e480a0c8ccf506da309a0c6c6c319e9062e27484290c6a1a3a0c4c09f001e0e1a0c2c69d0c1d05de75982351c7105d637b84bb0d6d03c607881b7128a11644a5416f8b6637020b2c0772285058653d843314f9042e27480ed0215057e6a58d6b047e356a08fc5f3023d055e26087a882ab13048cd414f89821faa0a1c1430abe36ea0a1c02d00523572044c08907aa0f5c5104141874e359208fc11f05fe0ad208fc48105fe000c191939f204a0e840f78326816f091405b40e3809e23f203ac2e7012d01ce039807501c502660c286770cea0262088c4c71411042e0148fa88213069c98040d9805e057c06c40fd8af20bf421f406d834e01b205dc523017500e601c844881f300e422240f5807203d207bc039042103a601c814281cf00e40b0405180720142072c03904d1038e01c811e807700e401d40e18072078a06fc03903b9036e01c81ba81b300e40ce40d580723e6205ec0390331028601c80d4813345041f18450812f11e41ea8caa809301241a24091a3620eb203ec6ab11da0f5c4f340678b76056425680de80c7161c20584148067018c05d80330006372496f806703d61342033c003012204a405e9376806702ec001809102524ddc0338e7700660d34741834f22f1019e0018091009e019c03e8581012e00e412c8160812f000c60c809701763724014832d0ec21b2c0318e350c82107c7df86fe80fb000c05d8dc900c60e8c20f81ea80cf000c05d8dc900c64d2c0f540638072000c048804f00c6019c03e80a11bc501f60338003012204a49bb807d06c2134203ec09900fa000c048812926ee019c3038063012e0e84312863709661f2c80281b9073e1602050c24d02c1019e01c809700063724014809900fa13b40488063005e013c01d811d0246028475780d926660a3c2258e5700ce160206cc09700063724014809900fa08fc7e886f70dea1edc3d780d8814300e4017825101420b1c088825480c700e40018091012e026403e803b0c82) (q (ReplayFast.packedGroup 6 0x13c1158543011a03840924113800e044a07ac28f01ea134c1f44089836200b452289d503c228cc0ef80270a62295c0278929000e06b42e28283011203d4089c113022f170c29d41139daa04a463c408981920222043c1b1005a29144ea81e11466077c0278929004e14c406f8007016a295c3318275010e02260448a7281bf022c0e680d307de081a06bc7370e5e1b4c3e880d3030a021417f848a816b14c40e782070e121c1c3a487d906e613ac3064089816a0a0c30c808901be034c06b808502e6122c78d82d70e61037e36786cd0e0a1cec10382b904620af2044c17902e23c6c8f48fd6810f06c401681df148a27540f08a330cc629cc01385fb0a62227452b81c5000e021c09a8137163629fc30d858b08e61a740ab4087836200b44ea8a4514ae013c0138531000e17ec494803f00ff047c0c2403f8fb61f743ea87490da61c2c1b880d3040e021c11e83e50c36044a016c027000e013c34f803f11ca246c48888130a6217ec2108095253e241c3ed87d10fba05cc0b8879d0e921cbc39d870b1e360abc3d0837306e2043c103828303be079c22a84ef005a0ccc10785a312460cd4492811700fe09d4027818f0646194416b90e1125d01fe1958007035a053407b822b24224e6436b810100fe362a01fc69f042e432401f84c7145a44ac521403f937e44ac4e84027800e06c402780b1004e2a14496805f07aa00fc368879b22fa047c12c403f81622a144968a5b007e06a47eb912b14e900fe51a82f9049602cc1058200804f02c4013805f1292247c1948939225622a4296890d1ea6082c4a182491bcd009e0588027007e0f5449c8fd5123e44ac3a788a90a5a243438282050416148c0718c58807f02c44a48a5314d60f2c0d382d915320c44895874b147a49047f481e1041609aa013c0b10652252453581a705b20c443a986d309ce1d5c54c912b1479001e00181ad009e0224013812b00ae0474009825b011a00fc00384330352037c52d86110fca3f5414684550ea60844073879d14e2460453340df809e06a40d6825b0026015c21580df125a18441468211151a0b8430b847f01ce2a048c0909f0f360674368823b01a5037e0d687f3009e096c00987e508aa037c308828d0422253c22b894301cf04fc0f140df9faa1d4c36987e508aa02c4027808d035a096c02b8d7b01a602140b6829b02c204bc06f4007885606b402b804f04b6023401f87f30362001c0588949150a29ac0d382d906221d4c36984e70eae2a648978a3c800f10ac0d68057009e096c046803f0fe610440e280130362039c4ea8a57148a14c4308828d04221a745438007025a04dc53f846d03c5001e30b82e10bf606c444c889d009e24a40a68007040e1c2438186d30e76055406982bb21a6160c0428209146609f40c79090800f185c17081130e0a001c10241138d9e1cfc84680d2800f07940e681cf0c2e0b842fd87330faa18242ef810f041e0aec3a1873b0e7a1b4c3b287e3029e034c0438241000e2c6c8c9877d0f22151423083df088d043e140810f1e35039e21581ad00ae013c12d808d007e1fcc350804f035a096c009805703621844146821101ce07b44f588ed0a7a272c1bb8bef07a21d2c0bd80b313ba1cec15d89c10412198a073c2110d42096c02b85310226207448a848d123a252c2fd83770c2e1d3c3a591530e0a1f5439d82810506081c1028609039e07342ee808f01ce083c15d90af025a2504236816682271a840d38da907a24804056817b01661d3c3a9874b01421c14369873b027e081c0698233047a044c518912b14bd044e15d90af0c2e2ad201fc1b1035a013c4f1815b007e06e42988431022629ec530874f0ea61d2c6d482d90e0a1b4c39d80ad040e034c0508233027e42bc55041b983622aa45428a5314d6069c0dc82d9147a0c443a787530e661b4c8bd80d703be0586056859c82b710b42198161149e298c0d4893f1faa0b646bd8753015a05ec0be879d01420ab409f827f154a084435f412b885603ce0d6804f001e03ca089c43114f6069c9004027885606b4027800f004e03ce089812a807f2524218893c804f0d6c0018089085606c40d6804f04b602340ad830b006e038c01f9399010608ac1e680e7004d038e01980f300d5037e08e80df01c600ca0adc35b085644ac45480e300d602742eb40e38006187c29d80830ba5022621581b1035a013c960861103de1fcc009825b051a08440718089064a0d6c1b38339068a4eac0ee934909e20112071c1b1258207bc02b8117035a013c0ad80e3144a28245008bef062a0b7430b817b016a02cc3a58a1113ea1cec7c0866282b707442198a0d120228ac0ad90712716115c05681bb143d04ee027825f0a6204ec51183d51201097e34089b707aa121a03fc32b025201fa12dc8b501b245820d4c1ab035224b212cc6a706dd095e29982570b7905de0bb8dcc84a7458c2d8823f089d06de21b81b68313165c0c44025898600920c1c1830635026621a809884a3013c007424f88564292073c04f01cd09261c183be842f0f543e78f91049502c605882170062092404f83d313d9085e10b89e884930f5447840b1809e27b447883d70061016602c80b1271509163738cf084870efc019423986d231aa11bc07725f5088e27684e91ec108462f982ff011d080e1ea8a828403125436641fb926a) (ReplayFast.packedGroup 6 0x4bdc03481d900de170c001824f26ae0c2c7ab8ddb1952388479c8f5509ca008470a81d480df01a40ec92f7186613d449b4069801601947e990e500a601a46199247011d01a609492f7001601947e990e500a6166401c809f0b86031489b800304ca029c10e80eb00c601bc7f0811900d101be247844e80d3356c6e88fe1044646b2032c57b0015014e005857b052613cc2cc8547001630cc2e18003031e0314132834504f60fdc07f80a70cd500e607e800b813e000c000808300be00e400586a91f560c94018400b8072001c00180010106017c0058db91cce075c0fa90510b69002e04f803100ca002a01cc001095d002601c9142800300042bb843e8003049c090800100064e6403c800900be106457383a103f90026003809f02b2000401881290856000c2918fa1086e10ec00580dd001202c2005c15905ee0f54051400981ba0b3c4d740018c62000c0008083001100062cc80032732002c000827720ae0134004c05f0011002e2cc80030a46014c2c3841900ba03a4026849700160c02029c031013e014c828841722ba170c0048325030e0e7486f405382524d0c289822100a61a42000c523246a000402e80e90592023a000c25700be00048978009813e00c40eb909908ce0c92000d235241e027c00480012441017e04f822f0b0e38dc9cc924d246a16642a38069058e017c138920f014206b4910405f9c6e161c1179399246a01a41639099249a075c2338599032600c404f912f0b86061c062809706160d1406e805f05ce0b940b4831c80d338dc2c3822f273248d4926909905a2063c2e1851520d6023a02fc5871c6e08bc926839f0442094a02ec05d00d2017c57381fd010501a602e86d480bf01ac02ec39d00ba017c1c98e8b1ad20e8467a83fd00d23a7202fc403017d01767548ae71d0200c430f842480b305fc5058a21009e23fc02c8a17144e10bc17a405980b206c40378a2080b3282c0ac805d213a288402c805f05b6116450e832f016e4ada02ec05f00ba288423e809d0369017e02788ff00be28840d8843902b2068484e80991452287422d8a0b01f6041c2ee860a80df047c02e405f886e017455185f300bb28a402e845508ba115c0ac80e7143901765058059a06210cc513404d89e230ca01fc46b0ed500b6968802785f6001e0d8804f000e009c12f813b005a00fc47e89010c2a23d201fc2f51446024c4fd402d91ee27dc0888a0c804f001c0d881ad009e009c45a8455005a00fc4728929122224b429885fb19e61f6c3e8879d0e5e12843d08173012e0abc03883c9078100fe01681ad004e22d422a9161010a013c178813d000e06c4007803f00b229142fd805d012e0f5c54183c90d16029458583c11582013412a8c7680bb275402f853101a61b3c3ea807e80b31a7c1ea87cf00de06643cc80ad00be1dfc3ea80d5138602541ac81a4807f02c4542805f03520f540d9849e805b06b401388b508aa4584042813d000e06c40279031005a00fc058805f00b202b41ec869b023e2afa02cc04f0362001c013813d035a22d422a9031005a00fc058805f04b60384633403f834e06b445a84552062458404282f1027a06c490087530da600fc4e3805f00da03442fc80ad01aa293201fc1a724021d4c369874f0faa1ccc350848908de1774047827f1e3605f4151836b021100b64a488ed122a1a84298846f0fa21f7439787550afa09b44a581732556484a013c0070362013c013802d0d4200fc02e874f0faa016419488ed122a14c423740598d4201743a787d500b211bc291853100fa0c2c4768597152a40c42e0820d017101767ea831305b2247202cc6a1122a243c4718fd503560f1c16c85310e96244c792873b2256199c336890521a6082c0bd828a807f00b401380070362013c17a81a724021d2c7f4803f00b229044e38a4b00da44ac3368a2f016641ea02cc1a724021d3c3ea877f05ea17ec237806d0a460d441b5807d0616272c861912b115227844e0833900d6082c9d58c58807f069c900874f0faa1ccc3bf82f50d4206c402c803f0bf611bc036852905522124087805d00ae0d6486181ef13c101762fd81a724021d4c369874f0e6636a43ab80d302fa02bc04581bd055d00fe0d392010e961cec3a986d30e9e1c1417a8a41138e0b64298805f00da36a410380d30cce423a016c027000e06c4027803f005a01744e1805f1221017602781b1007e17ec04388e51252246c409853100ba1a7c94f809502e605c43ed87d10fa61e74397873b0e2e127408782af1e3611540fc8283023e1234497858f0c2e2bac15d8085041e158c12340878bf6015c0d8805f13aa1a7c8be931d0f320d643bf81ef034900fe04b912b023e46542fd803f00e20f5432c407191ca0784483403f807e0f5448d89070cca24ba01fca5714661994543402d804e001c00181b1035a013c01689d51252291429885fb007e081438487030e0e1b4c39787d901a60aac3068185010a09fc2ee82ff264a087a01fc027036200b452285fb13aa14c452b804f1252001c0d681df03c228cc01f8281021e035c13a80f5022500fe0d8802d148a27540f08a3303be226444e8a57009e24a40438089007e01ec1159399006500fe0ef811703ce077c013853101be001c05a85fb000606c40a681250a7e154458d86ef026a1b7c01f8101030a0bfc03841258006))) (q (q (ReplayFast.packedGroup 6 0x37200fc021080610ac000817f017600cc26684f520a2018c16b828f07fe0fd401880a900a60344043401d804a0084001817f0016003c02f9399043241442888b0f045233540fa935704bd006e012817f0042007c0c4801b003a017c828803101ba0304022401d800605fc005800f0242049c07b801d19aa035200fc02d00be0084201842b022a0044000800302fe002c0078523273208640368b0f07fe031c01880a9151e007a016c11500220094010805f04324294036402581ae008601f800302fe002c007803100421aa483980750922037a010c00f001600c4001817f004a1244318802101b9009601f802d00020c0c158800b00060094147805f0026003c1d4803102fe037c318808103a6173c3928e591ca2389c3868ce88043000401f800302fe002c00780df01e2013c29880870cbe0d6c1b48021193e30ac1208c4e807f002c007837f001e002c1d4803f05de00748f18631244500fe005818a8043003c03e800b801604a4024814500bd002e02f8013000a002a00fc04f010d002e02f809d273202a400f80c50042000c02691e70026023c163800b0512029c090812700a24d0a00fc05f013a05fc00382d7085600c4291804b010e024c349801f0b2e017c147805b01520b5c21580310026000c291804b010a003c0b7809f007e4c7c04b403f807e028c1ea8a54813f02c4360863d023607da04bd12f012e275451980af03c221a204bc0b907aa3f94330809e807f025c01f80bf07aa291204bc97307aa02da01fc54920c200fc528408780b6025c07a80f1263e03348308086813b017c009809c81b3187c0e0406f8c6a01ba06bc61f00bd02e605c83d51301035606f803080d709cc03592ec819b292c0664073805e01ca068c00f0d05032e0078374818b003c0eb40a9801e4262048d0dd0121026e12680e480df13a47de81751f9500de01b83bf006601ba013c33f0a4100060138000805b002c02f4001801e032c06281ad0152026c05280d901ae000402f4007805a02a400340cb8386001a062c8b1000d02d61f3838080b703540e3805b01d102ce1eb83d3015d02260018088815b080c06840a3814602d43ee80cb018a05fc056843319e611ec291805f016502d606282d70eaa028c9879149034602b40d881fe80b7069c05a405384a2016a027c04f00a501ae027806a80bb013c02e40f5809e0432004c04f001103c6027914681d7013c11b40e9809e07ca073c04f02c9039602784e081b3013c06c4097809e025a071c2510329037e027832481bb013c18540d784a2218a06ac04f1819034e02791428157013c055401b84a2006a068c04f1255033602789148197013c48c40c5809e253a05fc04f122102e602788d2816f013c46740b5809e2362059c04f129902be0278928815b013c4a540a3809e24ba04fc04f124d02760028482805700ac08186db0eba05ac3cf8eae80e7013c03980aa8133132c1a181968097012c02f4093801e3eaa046ceaf1d6218d47544089801e128a043c973078e25c2041c22f19aa076c115407da732027c046838e8043119c0104075801e3f4a036c61f100101ae89781fa80bf003c2de4053821a01d4192404580064d5a01cd12f161d004e29d81bf008a0a4c14d80030026003c02f8e671d4239547528dc51aca054c085401389e600e49cc81b7186606fc022813300d60a4c14d8003009e003c4f1804d00162a4c029822d0d62167c169861f002646aa022c1bf09e61014022406b88fe06b414d81bf09e62c048128323201e04fc29c861f0a2e039201cc29b0071019e9b18d4a80cb000c007931080bb069c0d188da80b706542b4404d801e0192025c5770d5216fc2ca906b0d524b642df401d9562003e0bf803100b60174026804b009e003c18580e30039003e026805d0ade15dc025804f077e2b041098033031e030c063867300ce061c0c7804f001e1e1c1a2801c80cf1354001804f05aa10648a192fb26890176026804f126a01f4121805b809a0e4c035404d809614ec04181290039012e0a5804f07f615ec1c9893500fa0efc0448032803f18c4025401d8aee01340c7805d1582007c00e839d00b64d1202ec04d031e01747c3801c80bb01341c9805b00d5007e026818f1582007c00ec04d01260524181800b003a01340a38149247e024c0338303201e10ac001855b009e01b409c830b00b901b604980670606000c2e8401f809a007c02dd399099a03a4162800a803f0134807801f009e024c00e804d201e10ac0c78ac10616025c8a3805b01e210dc1e583d500da17e4548405b80061aea00ec6ad20aa0e7400e806a809b007402686ad20aa0e741cd404d809a0074027805b01c2000c35e803300d60de41d083931616451c19280cb0a62107a02dd341072600cc28f805a80bb086c1d08ee0809b0074026804f214a4d041c98031095e2b04185404d803a024c027842b024e05042b7803109aa01ac1d08393073a437c185867904260b5434b401d8006024c0278523010e01342dc8ae700ba002c0188303051e0ac400e934307260e7458590550615007636081f703fa0e8400e8095984a1c92049c57b000d012e0f8804b0199022e02781fa811308540f4408781064e64428407f809e112a03cc6df020901c6018817f00df013c03e4069a6ca31aa032c25d00150086318800b00ca014c133822f013e) (ReplayFast.packedGroup 5 0x100c0024015803e0054010822f005e047409180db015600640b1840f0536007a011c00300cd008600f829b002a00140108003001e0d8c5e24021802a02d411780eb0905007e0058003001e161c71b807702be002411780d3029a00640a181050db61d743cf8dbb047e397200cc61f003d005600780030032101c261803f1ef6002400a803d045e001c181828f05620fcc392801c8033000c66a8015007a08bc01080190c3e13d40798303058602f200cc009000645b401f8f7b22d200f414783f3003a476c07680190f96008c36e4021807e000c7bd8cd522d2002400a803d045e00840d883030582011430f916d0c0e03e4058819f0065011600180090bfe0074158803f1ef602541f94015807e000c317800f001245a47bd84e5008a101c024860724ca187c2f2804b003a00541f9404b851e00f2024c03d001e002401f80031ef6139431783f309660a3c3e5801d200a03b425e91c50261011601e800f0012000c01f8f7b09861394196875d0f6e18bc915828f003900f6001803c807f000c14d803d801e161a00ecdb7048233a200dcdc3046a38c2002c005003d002e0188017268a003c00f801b00d2000c005803d00520224613800f001231bc27c803f0722318a00dc017268a006c018800f06d60ffc201808d0039006e0188017003608e4771403f98d231340378c26807b49941b585e480030004035403780020172016c00100e100a60008058804b0004056402180021aba00cccf5001e002426e8cf9048a000c66980290032033c6744019803200840018cd319f2003c00482f3006606041478cea80430634678401d8006372400f8cf51d62003c004802100de0072010c68d1d15007e0008031072a05fc01b401d87223aa200dc36b06ce319a00cc19119e1005e000853a80270004045400b9b920dac62640098002002429d8eae8013002c004819a8017000c0048dcb00263abc0058c6c80270004009855909ea002463680171d5630fc1cf8e01003200f40fc8060802f00046b580131d6613d40048c6d187e38040fc84290df240140828151000a33da005c36b0061002600481291d49002600081af001639e40018dcb09de005c00980070aae07ac11780090105005e1b08eae801735ac06c861f1d5e04a4752800b1d66181c058400b81b2187c0018dcb00aa0ff45af8e9e80030084000841700bd000600b80010d5201d2000c017225e000c0bf800b001e00042c3826501a9000600b912f02fe0b5c00080dd0061000600b80250b3209ec215912f000205fc05d80870061005e01083310042006c00b801d003e017c8288021080605fc26684f500c60a3c1fa803100a6)) (q (ReplayFast.packedGroup 4 0x3714000c00b005a036400881cb001e003401d80010066001c9cc80390011000600881cb001e001c13282d703be04a4002800101b2015c0448065019616bc00981d30c0e0eba006c0d90022072c0218007800200a40918129000a015c0038159006a1d3c3828733001a00a40ef87f30aaa28648bd89fc802708142d5831121aa00da008c047001b005c019400984de4a82002c17f006202cc0124001800608bc00f8015000a10dc21d800f0026335401580e1002a04a400a843b001e000c0028cd5045e004c06492b3273249942a780c70186002400085ff003a0ac41d883f3184a010439291af1ef6100c0e44001800a000c00a843b001e33540098437045e0004013802f044e004403d8098800b006c00c8015045e10dc00983db249a4e640108015003208bc21b801b00260f6c92684d300ee008c00f802f000a103484383f1001a026a017c027044900ae0c182c1004d008e00a822f003e001400c801b002606fc20083f70046039c9a2402382ba06b41f380a50142038c06482bf0121008600c8005003e01fc01793448037006411781b101ce002a00cc003045e003c00a8021037e4b7c00285d30012008c1fb801b01de00640154021845e003c0048023000600142e981771f721d8400a801725be01e400cc14d00e60d949ac4005802a) (ReplayFast.packedGroup 1 0x16000c094801700020014016836101b2001a000c0011b91001e0008dba800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25153 : (runProg 6 (evenMask 217) (s25153,get4 s25153 0) p25153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25153 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3955,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z991 u24 24) u28 28),Z5359,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u106 Z2174 106),Z6624,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3056 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4458 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1247,(R (R Z5745 u96 96) u124 124),Z1247,Z1247⟩,⟨(R u102 Z2394 102),Z6830,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3254 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4797 u124 124),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1546,Z6059,Z1546,Z1546⟩,⟨(R u113 Z2577 113),Z6966,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3506,(R Z7717 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z741 15),(R Z5144 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R (R Z6350 u24 24) u88 88),Z1897,Z1897⟩,⟨Z2801,(R (R Z7130 u74 74) u104 104),Z2801,Z2801⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,Z5412,Z1058,Z1058⟩,⟨Z2236,Z6712,Z2236,Z2236⟩,⟨(R u127 Z3154 127),(R Z7378 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4546 u96 96) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 (R Z1339 u74 74) 90),Z5853,(R u90 (R Z1339 u74 74) 90),(R u90 (R Z1339 u74 74) 90)⟩,⟨Z2477,Z6847,Z2477,Z2477⟩,⟨(R u63 Z3271 63),(R (R Z7557 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4848,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z7007,Z2645,Z2645⟩,⟨Z3542,(R Z7741 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),(R Z5188 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1969 102),(R (R Z6383 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2850 127),(R Z7170 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4206 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R Z5594 u91 91),Z1095,Z1095⟩,⟨Z2304,(R Z6738 u74 74),Z2304,Z2304⟩,⟨Z3201,Z7440,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z340 79),(R Z4714 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1481,Z5935,Z1481,Z1481⟩,⟨(R u113 Z2525 113),Z6882,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7590 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),Z4894,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),(R (R Z6180 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),Z7032,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3594,Z7791,Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5218 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),Z6496,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7208 u24 24) u88 88) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3831⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4310,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1126 u88 88),Z5694,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6797 u24 24) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z7514 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4768 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1509,Z6007,Z1509,Z1509⟩,⟨(R u49 Z2544 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,Z7694,Z3451,Z3451⟩⟩,⟨⟨Z711,(R Z5075 u91 91),Z711,Z711⟩,⟨(R u36 Z1832 36),Z6256,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2768,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2768,Z2768⟩,⟨Z3641,(R Z7832 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z922,(R Z5299 u84 84),Z922,Z922⟩,⟨(R Z2108 u42 42),Z6566,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2976,Z7284,Z2976,Z2976⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5369 u96 96),Z1023,Z1023⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z6648 u104 104),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R Z3093 u28 28),Z7345,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z258,Z4490,Z258,Z258⟩,⟨(R u90 Z1267 90),(R (R Z5750 u96 96) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6834,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4805,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6070,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6987,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3514,Z7724,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z745 79),Z5167,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1905 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),(R (R Z7138 u74 74) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1072,Z5416,Z1072,Z1072⟩,⟨Z2241,Z6720,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4636,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1361,(R Z5858 u124 124),Z1361,Z1361⟩,⟨(R Z2502 u104 104),(R Z6864 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3292 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4855 u96 96),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6132 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2655 36),(R Z7017 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3559,(R Z7751 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z767 15),(R Z5192 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6390 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2871,Z7183,Z2871,Z2871⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4239 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R (R Z5607 u91 91) u96 96),Z1108,Z1108⟩,⟨Z2339,(R Z6745 u74 74),Z2339,Z2339⟩,⟨Z3214,(R Z7472 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z346 79),(R Z4730 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1491,(R Z5960 u74 74),Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z6888 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z7613 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z660 79),(R Z4899 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1820 36),Z6204,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2719 49),Z7036,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7800 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5247 u84 84) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2036 36),Z6522,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),(R (R Z7212 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3847⟩⟩,⟨⟨⟨Z194,Z4338,Z194,Z194⟩,⟨Z1142,Z5701,Z1142,Z1142⟩,⟨Z2378,(R (R Z6802 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4778 u84 84),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1516,Z6019,Z1516,Z1516⟩,⟨(R u49 Z2548 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,Z7700,Z3458,Z3458⟩⟩,⟨⟨(R Z720 u74 74),Z5084,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u36 Z1836 36),Z6276,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2777 u38 38),(R (R (R Z7092 u24 24) u74 74) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3665,Z7846,Z3665,Z3665⟩⟩,⟨⟨Z934,(R (R Z5308 u84 84) u124 124),Z934,Z934⟩,⟨(R u106 Z2115 106),Z6580,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7296,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4006 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z5393,Z1032,Z1032⟩,⟨Z2189,Z6663,Z2189,Z2189⟩,⟨(R Z3097 u28 28),Z7359,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4506 u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5824,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6838,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4827 u91 91) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1627 u24 24) u28 28),Z6079,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2622 113),(R Z6994 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3522,Z7729,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z749 79),Z5179,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1955 102),(R (R Z6368 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),(R (R Z7153 u74 74) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4166,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1081,Z5450,Z1081,Z1081⟩,⟨(R u36 Z2250 36),Z6727,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3185,(R (R Z7405 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z305 15),Z4680,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1447,Z5863,Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z6869,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R (R Z7565 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),Z4877,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z6144 u74 74) u104 104),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u36 Z2667 36),(R Z7021 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3574,Z7764,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z788 79),(R Z5200 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R (R Z6398 u24 24) u88 88),Z1977,Z1977⟩,⟨(R Z2883 u24 24),Z7192,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4254,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,(R Z5643 u91 91),Z1112,Z1112⟩,⟨Z2344,Z6759,Z2344,Z2344⟩,⟨Z3223,(R (R Z7491 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R Z374 u24 24),Z4756,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1496,(R (R Z5974 u24 24) u88 88),Z1496,Z1496⟩,⟨(R u113 Z2533 113),Z6902,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7621,Z3395,Z3395⟩⟩,⟨⟨Z689,(R Z5057 u84 84),Z689,Z689⟩,⟨(R u36 Z1824 36),Z6216,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2733 113),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R Z7820 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5260 u84 84) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2040,Z6536,Z2040,Z2040⟩,⟨(R u113 Z2952 113),(R Z7241 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4362 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R Z5707 u124 124),Z1167,Z1167⟩,⟨(R u102 Z2383 102),Z6807,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3244 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4782 u84 84) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1532 90),(R Z6031 u74 74),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2568 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3488,Z7704,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z726 15),(R Z5119 u91 91),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1843 36),Z6292,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u102 Z2789 102),(R Z7098 u74 74),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3680,Z7850,Z3680,Z3680⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5312 u84 84) u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2135,Z6591,Z2135,Z2135⟩,⟨(R u90 Z3009 90),(R (R Z7309 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1048,(R Z5406 u124 124),Z1048,Z1048⟩,⟨Z2211,Z6683,Z2211,Z2211⟩,⟨(R u63 Z3137 63),Z7371,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4537 u96 96),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5833 u124 124),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2469,Z6843,Z2469,Z2469⟩,⟨(R u63 Z3267 63),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4837 u91 91),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6092,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2633 113),(R Z7002 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7734 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),Z5184,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1959 102),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2841 127),(R Z7163 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4186,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1085,Z5484,Z1085,Z1085⟩,⟨(R u76 Z2275 76),(R Z6731 u74 74),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3196,(R (R Z7410 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z328 79),Z4696,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1470,(R Z5868 u124 124),Z1470,Z1470⟩,⟨(R u49 Z2516 49),Z6876,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,Z7582,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z4881 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R Z6164 u74 74),Z1809,Z1809⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z7027,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3579,(R Z7777 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z811,(R Z5205 u84 84),Z811,Z811⟩,⟨Z2002,Z6412,Z2002,Z2002⟩,⟨Z2896,(R (R Z7204 u24 24) u88 88),Z2896,Z2896⟩,Z3826⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4282,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1122,(R Z5660 u96 96),Z1122,Z1122⟩,⟨Z2352,(R (R Z6779 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3227,(R (R Z7499 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R Z379 u24 24),Z4764,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1502,Z5991,Z1502,Z1502⟩,⟨(R u113 Z2540 113),(R Z6910 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3415,Z7628,Z3415,Z3415⟩⟩,⟨⟨Z694,(R Z5070 u84 84),Z694,Z694⟩,⟨(R u36 Z1828 36),Z6232,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,(R Z7827 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5266 u84 84) u96 96) u124 124),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2050,Z6551,Z2050,Z2050⟩,⟨(R u113 Z2958 113),Z7264,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4438 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R Z5738 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2389 102),Z6815,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3250 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4791,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1536,(R (R Z6046 u24 24) u88 88),Z1536,Z1536⟩,⟨(R u113 Z2572 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3495,(R Z7713 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),Z5134,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1892 u38 38),(R Z6324 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2794,(R Z7104 u74 74),Z2794,Z2794⟩,Z3701⟩,⟨⟨Z973,(R Z5344 u91 91),Z973,Z973⟩,⟨(R u106 Z2167 106),(R Z6604 u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3024 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3907 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3971,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5361 u124 124),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u106 Z2176 106),Z6628,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3061 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,(R Z4466 u91 91),Z244,Z244⟩,⟨Z1248,(R Z5747 u96 96),Z1248,Z1248⟩,⟨Z2401,Z6831,Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4798,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1550 u96 96),Z6064,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2594,Z6983,Z2594,Z2594⟩,⟨Z3508,Z7718,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z742 79),(R Z5145 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),(R (R Z6352 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,(R Z7132 u74 74),Z2806,Z2806⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4122 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R Z5413 u124 124),Z1063,Z1063⟩,⟨Z2237,(R Z6713 u74 74),Z2237,Z2237⟩,⟨(R u127 Z3162 127),Z7389,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4550 u96 96),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1355,Z5854,Z1355,Z1355⟩,⟨Z2478,(R Z6849 u104 104),Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R (R Z7558 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4851 u96 96),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z7008,Z2647,Z2647⟩,⟨Z3543,Z7745,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z761 15),Z5189,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1970 102),(R (R Z6384 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2852 127),(R (R Z7174 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4210 u84 84) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,(R (R Z5600 u91 91) u96 96),Z1096,Z1096⟩,⟨Z2318,(R Z6739 u74 74),Z2318,Z2318⟩,⟨Z3202,Z7442,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z341 79),(R Z4716 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1482,Z5946,Z1482,Z1482⟩,⟨(R u113 Z2526 113),Z6883,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z7594,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z657 79),(R Z4896 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),Z6196,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),Z7033,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,Z7792,Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5236 u84 84) u91 91) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6508 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7209 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3832⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4318 u91 91),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1127,(R Z5696 u124 124),Z1127,Z1127⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6798 u24 24) u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3234 63),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4771 u84 84) u91 91),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1510,Z6011,Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z6935,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,Z7695,Z3452,Z3452⟩⟩,⟨⟨Z717,(R Z5077 u96 96),Z717,Z717⟩,⟨(R u36 Z1833 36),Z6260,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2771,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),Z2771,Z2771⟩,⟨Z3656,Z7843,Z3656,Z3656⟩⟩,⟨⟨Z924,(R (R Z5301 u84 84) u124 124),Z924,Z924⟩,⟨(R u106 Z2110 106),Z6568,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2987 u26 26),Z7285,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5370 u96 96),Z1025,Z1025⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z6652 u104 104),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z3094 u28 28),Z7349,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z259,Z4494,Z259,Z259⟩,⟨(R u90 Z1268 90),(R Z5751 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6835,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4809,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6071,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),Z6989,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3515,Z7725,Z3515,Z3515⟩⟩,⟨⟨(R u79 Z746 79),Z5168,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1906 102),(R (R Z6363 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2820 63),(R Z7140 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1074,(R Z5417 u124 124),Z1074,Z1074⟩,⟨Z2242,Z6721,Z2242,Z2242⟩,⟨(R u127 Z3166 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z294,Z4638,Z294,Z294⟩,⟨(R Z1363 u28 28),Z5859,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2503,(R Z6866 u104 104),Z2503,Z2503⟩,⟨(R u127 Z3293 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4856 u96 96),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1712,(R Z6136 u74 74),Z1712,Z1712⟩,⟨(R u36 Z2664 36),(R Z7018 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3560,(R Z7752 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5195 u84 84) u91 91),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6392 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2880,Z7186,Z2880,Z2880⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4242 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,(R Z5628 u91 91),Z1109,Z1109⟩,⟨Z2340,(R Z6746 u74 74),Z2340,Z2340⟩,⟨Z3218,Z7481,Z3218,Z3218⟩⟩,⟨⟨Z349,(R Z4751 u84 84),Z349,Z349⟩,⟨Z1492,Z5963,Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z6891 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z7615 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z669,Z4900,Z669,Z669⟩,⟨(R u36 Z1821 36),(R Z6208 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2727 113),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7811,Z3614,Z3614⟩⟩,⟨⟨Z864,(R Z5254 u84 84),Z864,Z864⟩,⟨(R u36 Z2037 36),Z6528,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2927 49),(R (R Z7213 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4350,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),(R Z5703 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6803 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3239 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z406,(R Z4779 u84 84),Z406,Z406⟩,⟨Z1520,Z6023,Z1520,Z1520⟩,⟨(R u49 Z2549 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z7701,Z3462,Z3462⟩⟩,⟨⟨Z721,Z5085,Z721,Z721⟩,⟨(R u36 Z1837 36),Z6283,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2778 u38 38),(R (R (R Z7093 u24 24) u74 74) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3666,Z7847,Z3666,Z3666⟩⟩,⟨⟨Z935,(R Z5309 u84 84),Z935,Z935⟩,⟨(R u106 Z2116 106),Z6583,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7299,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4007 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,(R Z5395 u124 124),Z1037,Z1037⟩,⟨Z2191,Z6667,Z2191,Z2191⟩,⟨Z3124,Z7360,Z3124,Z3124⟩⟩,⟨⟨(R Z272 u38 38),Z4510,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5825,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6839,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4830 u91 91),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1628 u24 24) u28 28),Z6083,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2623 113),Z6998,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3524,Z7731,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),(R Z5181 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1956 102),(R (R Z6372 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),(R (R Z7154 u74 74) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4170,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5460 u96 96),Z1082,Z1082⟩,⟨(R u36 Z2259 36),Z6728,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3188,(R (R Z7406 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z308 15),(R Z4686 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1452,(R Z5864 u124 124),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z6872,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R (R Z7566 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z630 15),Z4878,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,(R Z6147 u74 74),Z1765,Z1765⟩,⟨(R (R Z2694 u100 100) u124 124),Z7024,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3575,Z7766,Z3575,Z3575⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5202 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1978,(R (R Z6399 u24 24) u88 88),Z1978,Z1978⟩,⟨(R Z2884 u24 24),(R Z7195 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4262 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1119,(R (R Z5648 u91 91) u124 124),Z1119,Z1119⟩,⟨Z2345,(R (R Z6765 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3224,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R Z376 u24 24),(R Z4757 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1497,(R (R Z5976 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u113 Z2534 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z7623,Z3397,Z3397⟩⟩,⟨⟨Z690,(R Z5061 u84 84),Z690,Z690⟩,⟨(R u36 Z1825 36),Z6218,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2739 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,(R Z7824 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z5262 u84 84) u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z2047 36),Z6540,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2953 113),Z7244,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4366,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R Z5728 u96 96),Z1168,Z1168⟩,⟨Z2384,Z6808,Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4783 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1533 90),Z6036,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2569 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,Z7707,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z727 15),(R Z5123 u91 91),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1844 36),(R (R Z6294 u24 24) u88 88),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u102 Z2791 102),(R (R Z7100 u74 74) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3686,Z7851,Z3686,Z3686⟩⟩,⟨⟨(R (R Z965 u84 84) u91 91),(R Z5316 u96 96),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨(R u106 Z2163 106),Z6595,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z7310 u24 24) u88 88),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4034,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,Z5407,Z1051,Z1051⟩,⟨Z2214,Z6690,Z2214,Z2214⟩,⟨(R u63 Z3139 63),Z7373,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4538 u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5834,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2472,Z6844,Z2472,Z2472⟩,⟨(R u63 Z3268 63),(R (R Z7552 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4838 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6094,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z7003,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,Z7736,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z754 79),(R Z5185 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1960 102),(R (R Z6378 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2846 127),(R Z7164 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4190 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1086,Z5495,Z1086,Z1086⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3197,(R Z7416 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z331 79),Z4698,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1471,(R Z5869 u124 124),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6877,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z7583,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),Z4882,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1810,(R Z6168 u74 74),Z1810,Z1810⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z7029,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3589,(R Z7779 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5206 u84 84) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,Z6416,Z2016,Z2016⟩,⟨(R Z2906 u104 104),(R (R Z7205 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3827⟩⟩,⟨⟨⟨Z153,Z4294,Z153,Z153⟩,⟨(R Z1123 u88 88),(R (R Z5661 u96 96) u124 124),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2358,(R (R Z6793 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3228,(R (R Z7500 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z380,Z4765,Z380,Z380⟩,⟨Z1503,Z5992,Z1503,Z1503⟩,⟨Z2541,Z6912,Z2541,Z2541⟩,⟨Z3417,Z7630,Z3417,Z3417⟩⟩,⟨⟨Z695,(R (R Z5071 u84 84) u124 124),Z695,Z695⟩,⟨(R u36 Z1829 36),(R (R Z6238 u24 24) u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2753,(R (R (R Z7084 u24 24) u74 74) u88 88),Z2753,Z2753⟩,⟨Z3635,(R Z7828 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5267 u84 84) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2083,Z6552,Z2083,Z2083⟩,⟨Z2961,(R Z7273 u104 104),Z2961,Z2961⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4446 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z5739 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2390,Z6816,Z2390,Z2390⟩,⟨(R u127 Z3251 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4793,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1543 90),(R (R Z6048 u24 24) u88 88),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2573 113),Z6962,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3496,(R Z7714 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),Z5135,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),Z6339,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2795 102),(R (R Z7121 u74 74) u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3703⟩,⟨⟨Z974,(R Z5348 u91 91),Z974,Z974⟩,⟨(R u106 Z2168 106),Z6607,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3025 63),(R (R Z7315 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3978,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z995 u24 24) u28 28),Z5362,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u106 Z2179 106),(R Z6632 u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3068 u91 91) u124 124),Z7324,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨Z247,(R Z4470 u96 96),Z247,Z247⟩,⟨(R Z1259 u26 26),(R (R Z5748 u96 96) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6832 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z4800 u91 91),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6067,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6985 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3510,Z7721,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5146 u96 96) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1900 102),(R (R Z6358 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2811 63),(R Z7134 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4126,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,Z5414,Z1070,Z1070⟩,⟨Z2238,Z6714,Z2238,Z2238⟩,⟨(R u127 Z3163 127),Z7393,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4630,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1356,(R Z5855 u124 124),Z1356,Z1356⟩,⟨Z2479,Z6851,Z2479,Z2479⟩,⟨(R u63 Z3273 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4853 u96 96),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6120 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z7015,Z2652,Z2652⟩,⟨Z3553,(R Z7749 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),(R Z5190 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6386 u24 24) u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2855,Z7177,Z2855,Z2855⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4234 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1100 u24 24),(R (R Z5604 u91 91) u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2319,(R (R Z6741 u74 74) u104 104),Z2319,Z2319⟩,⟨Z3203,Z7450,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z343 79),Z4718,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1483,Z5956,Z1483,Z1483⟩,⟨(R u113 Z2527 113),(R Z6884 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z7608,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z658 79),Z4897,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z6199,Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z7034,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3603,Z7793,Z3603,Z3603⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5241 u84 84) u91 91),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z6515,Z2029,Z2029⟩,⟨Z2912,(R (R Z7210 u24 24) u88 88),Z2912,Z2912⟩,Z3842⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4322,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1128 u88 88),Z5698,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u106 Z2375 106),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3235 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4773 u84 84) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1514,Z6012,Z1514,Z1514⟩,⟨(R u49 Z2546 49),(R Z6939 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,Z7697,Z3455,Z3455⟩⟩,⟨⟨(R Z718 u74 74),Z5082,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u36 Z1834 36),(R Z6268 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2774 u38 38),(R (R (R Z7090 u24 24) u74 74) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3658,Z7844,Z3658,Z3658⟩⟩,⟨⟨Z925,(R Z5303 u84 84),Z925,Z925⟩,⟨(R u106 Z2112 106),Z6571,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7290,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3998 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,(R (R Z5371 u96 96) u124 124),Z1027,Z1027⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6655,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R Z3095 u28 28),Z7351,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z261,Z4498,Z261,Z261⟩,⟨(R Z1287 u91 91),(R (R Z5752 u96 96) u124 124),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6836,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z512,(R Z4811 u124 124),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6076 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6990,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,Z7726,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),Z5169,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,(R (R Z6364 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u63 Z2821 63),(R Z7142 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4146 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1075,(R (R Z5432 u91 91) u96 96),Z1075,Z1075⟩,⟨(R u36 Z2247 36),(R Z6724 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3175,(R (R Z7402 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z300,Z4646,Z300,Z300⟩,⟨(R Z1364 u28 28),(R Z5860 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2504 u104 104),(R Z6867 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z618,(R (R Z4857 u96 96) u124 124),Z618,Z618⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6139 u74 74),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2665,(R Z7019 u104 104),Z2665,Z2665⟩,⟨Z3561,(R Z7753 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5196 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1975 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2881 u24 24),(R (R Z7188 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4246 u84 84) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,(R Z5639 u91 91),Z1110,Z1110⟩,⟨Z2342,(R (R Z6750 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3220,Z7486,Z3220,Z3220⟩⟩,⟨⟨Z353,Z4752,Z353,Z353⟩,⟨Z1494,Z5964,Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R (R Z6894 u74 74) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z7616 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z671,Z4902,Z671,Z671⟩,⟨(R u36 Z1822 36),Z6212,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),(R Z7043 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,Z7815,Z3615,Z3615⟩⟩,⟨⟨Z876,(R Z5255 u84 84),Z876,Z876⟩,⟨Z2038,Z6532,Z2038,Z2038⟩,⟨(R u49 Z2932 49),(R (R Z7214 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4354,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z5704,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2381 106),(R (R Z6804 u24 24) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3241 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4780 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1526 u26 26),Z6028,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2550 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,Z7702,Z3464,Z3464⟩⟩,⟨⟨(R Z722 u74 74),(R Z5086 u124 124),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u36 Z1838 36),Z6284,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2779 u38 38),(R (R (R Z7094 u24 24) u74 74) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3668,Z7848,Z3668,Z3668⟩⟩,⟨⟨Z940,(R (R Z5310 u84 84) u124 124),Z940,Z940⟩,⟨(R u106 Z2119 106),Z6584,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u90 Z2998 90),Z7305,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z5404,Z1038,Z1038⟩,⟨Z2197,Z6675,Z2197,Z2197⟩,⟨(R u63 Z3127 63),Z7365,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4522 u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u90 Z1319 90),Z5828,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2454,Z6840,Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4834 u91 91),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1629 u28 28),Z6086,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2624 113),Z6999,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3525,Z7732,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z751 79),Z5182,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1957 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),(R (R Z7155 u74 74) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4174,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1083,(R (R Z5462 u96 96) u124 124),Z1083,Z1083⟩,⟨(R u106 Z2269 106),Z6729,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3194,(R (R Z7408 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z309 15),(R Z4688 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1464,Z5865,Z1464,Z1464⟩,⟨(R u49 Z2512 49),Z6873,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3321,Z7579,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z632 15),Z4879,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u36 Z1770 36),(R Z6151 u74 74),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2695 u84 84) u124 124),Z7025,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3577,Z7767,Z3577,Z3577⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5203 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1990,(R (R Z6400 u24 24) u88 88),Z1990,Z1990⟩,⟨(R Z2885 u24 24),Z7197,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3817⟩⟩,⟨⟨⟨Z139,Z4266,Z139,Z139⟩,⟨Z1120,(R Z5649 u91 91),Z1120,Z1120⟩,⟨Z2348,Z6769,Z2348,Z2348⟩,⟨Z3225,(R (R Z7496 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R Z377 u24 24),Z4760,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1499,Z5978,Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6906,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,Z7624,Z3399,Z3399⟩⟩,⟨⟨Z691,(R (R Z5062 u84 84) u96 96),Z691,Z691⟩,⟨(R u36 Z1826 36),Z6220,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2743 113),(R (R Z7075 u74 74) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,(R Z7825 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z887,(R (R Z5264 u84 84) u96 96),Z887,Z887⟩,⟨(R u36 Z2048 36),(R Z6544 u104 104),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2955 113),Z7254,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4422 u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R (R Z5730 u96 96) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6811 u104 104),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3248 127),(R (R Z7526 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4786 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1534,Z6042,Z1534,Z1534⟩,⟨(R u113 Z2570 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,Z7709,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z728 15),(R Z5126 u91 91),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R (R Z6296 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2792,(R Z7101 u74 74),Z2792,Z2792⟩,⟨Z3688,Z7852,Z3688,Z3688⟩⟩,⟨⟨(R Z966 u84 84),Z5323,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2164 106),Z6596,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7312 u24 24) u88 88),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4035,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1052,Z5409,Z1052,Z1052⟩,⟨Z2217,Z6700,Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z7375,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z285,(R Z4539 u96 96),Z285,Z285⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5835 u124 124),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2475,Z6845,Z2475,Z2475⟩,⟨(R u63 Z3269 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4845,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6104 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z7005,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3539,Z7738,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z755 79),Z5186,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1967 102),(R (R Z6380 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2847 127),(R Z7165 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4194 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1093,(R Z5504 u124 124),Z1093,Z1093⟩,⟨Z2300,(R Z6735 u74 74),Z2300,Z2300⟩,⟨Z3199,Z7434,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z334 79),Z4706,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1473,Z5870,Z1473,Z1473⟩,⟨(R u49 Z2519 49),Z6879,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3327,Z7584,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),Z4890,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),Z6172,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z7030,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3591,Z7788,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5207 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),Z6444,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7206 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3829⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4298,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R Z1124 u88 88),(R Z5662 u96 96),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2364,(R (R Z6795 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3229,(R (R Z7512 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨Z390,(R Z4766 u124 124),Z390,Z390⟩,⟨Z1504,Z5996,Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,Z7688,Z3418,Z3418⟩⟩,⟨⟨Z705,(R Z5072 u84 84),Z705,Z705⟩,⟨(R u36 Z1830 36),(R (R Z6240 u24 24) u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2755,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2755,Z2755⟩,⟨Z3637,(R Z7829 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R Z913 u84 84),(R Z5288 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2104 u42 42),Z6559,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2965,(R Z7276 u104 104),Z2965,Z2965⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4450 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R (R Z5741 u96 96) u124 124),Z1181,Z1181⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6817,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3252 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4795,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1544 90),Z6050,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2574 113),Z6963,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3498,(R Z7715 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R Z5136 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),Z6344,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),(R Z7123 u74 74),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3706⟩,⟨⟨Z980,(R (R Z5350 u91 91) u124 124),Z980,Z980⟩,⟨(R u106 Z2170 106),Z6611,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3036 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3982 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5365 u96 96),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6636 u104 104),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨Z3085,Z7343,Z3085,Z3085⟩⟩,⟨⟨Z250,Z4482,Z250,Z250⟩,⟨(R Z1260 u26 26),(R Z5749 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6833,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R Z4802 u96 96),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6068,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6986,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3512,Z7723,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z744 79),(R Z5147 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1901 102),(R (R Z6359 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),(R Z7135 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1071,(R Z5415 u124 124),Z1071,Z1071⟩,⟨Z2240,(R (R Z6717 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u127 Z3164 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4634,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1357,Z5857,Z1357,Z1357⟩,⟨(R Z2501 u104 104),Z6853,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3274 63),(R (R Z7560 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4854 u96 96),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6128 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2654,(R Z7016 u104 104),Z2654,Z2654⟩,⟨Z3557,(R Z7750 u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z766 15),Z5191,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6388 u24 24) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2859,Z7180,Z2859,Z2859⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4238 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1102 u24 24),(R (R (R Z5606 u91 91) u96 96) u124 124),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2321,(R Z6744 u74 74),Z2321,Z2321⟩,⟨Z3212,Z7451,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z344 79),Z4726,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1490,(R Z5959 u74 74),Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3376,(R Z7612 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z659 79),Z4898,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1819 36),Z6200,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2713 49),Z7035,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3604,Z7796,Z3604,Z3604⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5243 u84 84) u91 91),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z2035 36),Z6518,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2920 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3845⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4326 u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1129,(R Z5700 u124 124),Z1129,Z1129⟩,⟨(R u102 Z2376 102),(R (R Z6801 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3237 63),(R (R Z7517 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4776 u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1515,Z6015,Z1515,Z1515⟩,⟨(R u49 Z2547 49),Z6941,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z7698 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z719 u74 74),Z5083,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u36 Z1835 36),Z6272,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2776 u38 38),(R (R (R Z7091 u24 24) u74 74) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3661,Z7845,Z3661,Z3661⟩⟩,⟨⟨Z926,(R Z5307 u84 84),Z926,Z926⟩,⟨(R u106 Z2113 106),(R Z6576 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7293 u24 24) u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R Z5372 u96 96),Z1031,Z1031⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6659,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R Z3096 u28 28),Z7354,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z270 u38 38),Z4502,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5823,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6837,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4826 u91 91),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6078,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6991,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z748 79),Z5171,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R (R Z6366 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u63 Z2824 63),(R Z7143 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4158,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5439 u91 91),Z1076,Z1076⟩,⟨Z2248,Z6726,Z2248,Z2248⟩,⟨Z3177,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z302 15),Z4678,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1366 u28 28),(R Z5862 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2505 u104 104),(R Z6868 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7564 u24 24) u88 88),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4858 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6140 u74 74),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u36 Z2666 36),(R Z7020 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3572,Z7763,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5197 u84 84) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6396 u24 24) u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2882 u24 24),Z7191,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4250 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,(R (R Z5641 u91 91) u124 124),Z1111,Z1111⟩,⟨Z2343,Z6754,Z2343,Z2343⟩,⟨Z3221,(R (R Z7490 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z366,(R Z4755 u91 91),Z366,Z366⟩,⟨Z1495,Z5968,Z1495,Z1495⟩,⟨(R u113 Z2532 113),(R Z6896 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,Z7620,Z3394,Z3394⟩⟩,⟨⟨Z688,(R Z4903 u124 124),Z688,Z688⟩,⟨(R u36 Z1823 36),Z6215,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2732 113),(R Z7050 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,Z7817,Z3616,Z3616⟩⟩,⟨⟨Z877,(R Z5257 u84 84),Z877,Z877⟩,⟨Z2039,Z6535,Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z7238,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4358,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),Z5706,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 Z2382 102),(R (R Z6805 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3242 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4781 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1531 90),(R Z6030 u74 74),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2551 49),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7703,Z3465,Z3465⟩⟩,⟨⟨(R Z723 u74 74),Z5087,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u36 Z1839 36),Z6288,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u102 Z2782 102),(R Z7097 u74 74),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3670,Z7849,Z3670,Z3670⟩⟩,⟨⟨Z941,(R Z5311 u84 84),Z941,Z941⟩,⟨Z2121,Z6587,Z2121,Z2121⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7307 u24 24) u88 88),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4026,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5405,Z1046,Z1046⟩,⟨Z2198,Z6679,Z2198,Z2198⟩,⟨(R u63 Z3128 63),Z7369,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z276,(R Z4534 u96 96),Z276,Z276⟩,⟨(R u90 Z1321 90),Z5832,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2465,(R Z6841 u104 104),Z2465,Z2465⟩,⟨(R u63 Z3266 63),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4836 u91 91) u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1630 u24 24),Z6087,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),Z7001,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3528,Z7733,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z752 79),Z5183,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1958 102),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2840 127),(R (R Z7156 u74 74) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4178,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1084,(R Z5463 u96 96),Z1084,Z1084⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6730,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3195,(R (R Z7409 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z320 15),Z4694,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1465,Z5867,Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z6875,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z7581 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),Z4880,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,(R Z6159 u74 74),Z1808,Z1808⟩,⟨(R (R Z2696 u84 84) u100 100),Z7026,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3578,Z7768,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z793 79),(R Z5204 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,Z6408,Z2001,Z2001⟩,⟨Z2886,(R (R Z7202 u24 24) u88 88),Z2886,Z2886⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R Z4270 u96 96),Z141,Z141⟩,⟨Z1121,(R Z5659 u96 96),Z1121,Z1121⟩,⟨Z2351,Z6774,Z2351,Z2351⟩,⟨Z3226,(R (R Z7498 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R Z378 u24 24),Z4763,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1500,Z5988,Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6907,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,Z7625,Z3412,Z3412⟩⟩,⟨⟨Z692,(R Z5069 u84 84),Z692,Z692⟩,⟨(R u36 Z1827 36),Z6227,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2744 113),(R Z7079 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,(R Z7826 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5265 u84 84) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2049 36),Z6548,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2956 113),Z7255,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4426 u91 91) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R Z5731 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2388 102),Z6812,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3249 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4788 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1535,Z6043,Z1535,Z1535⟩,⟨(R u113 Z2571 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3493,(R Z7712 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z730 15),(R Z5127 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1886,Z6312,Z1886,Z1886⟩,⟨(R u102 Z2793 102),(R Z7102 u74 74),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3697⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5341 u91 91) u96 96),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u106 Z2165 106),Z6600,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3018,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3018,Z3018⟩,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1057,(R Z5410 u124 124),Z1057,Z1057⟩,⟨Z2230,Z6703,Z2230,Z2230⟩,⟨(R u127 Z3153 127),Z7376,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z287,(R Z4542 u96 96),Z287,Z287⟩,⟨(R u90 Z1332 90),Z5836,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2476,Z6846,Z2476,Z2476⟩,⟨(R u63 Z3270 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4847 u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6112 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z7006,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,Z7739,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z757 79),Z5187,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1968 102),(R (R Z6382 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2849 127),(R Z7167 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4202 u84 84) u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1094,(R (R Z5587 u91 91) u96 96),Z1094,Z1094⟩,⟨Z2303,(R Z6737 u74 74),Z2303,Z2303⟩,⟨Z3200,(R Z7437 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z335 79),Z4710,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1478,(R Z5871 u124 124),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z6880,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z7585,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),(R Z4892 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),(R (R Z6178 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,Z7031,Z2700,Z2700⟩,⟨Z3593,Z7790,Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5211 u84 84) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),Z6448,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7207 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3830⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4302,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1125 u88 88),Z5683,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6796 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z7513 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4767,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1508,(R Z6004 u104 104),Z1508,Z1508⟩,⟨(R u49 Z2543 49),Z6923,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R Z7690 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z706,Z5073,Z706,Z706⟩,⟨(R u36 Z1831 36),Z6244,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2764,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2764,Z2764⟩,⟨Z3639,(R Z7831 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z917,(R Z5289 u84 84),Z917,Z917⟩,⟨(R Z2107 u42 42),Z6564,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2966,Z7283,Z2966,Z2966⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4454 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z5743 u96 96),Z1235,Z1235⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6829,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3253 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4796,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u90 Z1545 90),Z6058,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2575 113),Z6965,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R Z7716 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z737 15),Z5137,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1896 u38 38),Z6348,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2799 102),(R Z7128 u74 74),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3719⟩,⟨⟨Z986,(R Z5352 u96 96),Z986,Z986⟩,⟨(R u106 Z2173 106),Z6615,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u63 Z3037 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3931 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25153 ok25153)

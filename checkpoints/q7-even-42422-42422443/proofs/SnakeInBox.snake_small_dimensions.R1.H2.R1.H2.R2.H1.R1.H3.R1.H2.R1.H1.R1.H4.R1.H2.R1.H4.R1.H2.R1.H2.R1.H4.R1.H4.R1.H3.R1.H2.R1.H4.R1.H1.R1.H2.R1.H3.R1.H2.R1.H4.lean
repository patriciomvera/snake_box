import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 319523) (lf 7527082313574408159256) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 918836583665762362) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 7453331357280361742344) (lf 1957999) (lf 1957999))) (node (node (lf 84122371432583) (lf 963859940656201752) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 7527082315773431414812) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 1004406080123928584) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443547829) (lf 990882084149657636) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570207763) (lf 109964250431534) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 109963645501480) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 860280998456541222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595)) (node (node (lf 3959644171) (lf 1135043458626453624) (lf 3959644171) (lf 3959644171)) (node (lf 35738221912093) (lf 927853678659469356) (lf 35738221912093) (lf 35738221912093)) (node (lf 1908965) (lf 1099000917242314812) (lf 1908965) (lf 1908965)) (lf 3309861))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 981868287690801176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478226456770) (lf 981896874993221696) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 70926084153425) (lf 9002749779680795328532) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9814001136677396004875) (lf 107212853215260) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 92484965266054652776169490) (lf 981870486714056732) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1810629) (lf 860277698713649172) (lf 1810629) (lf 1810629)) (node (lf 2039929) (lf 7453367404769078444074) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331474) (lf 1135014320561684532) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8120705079) (lf 138551887888424) (lf 8120705079) (lf 8120705079)) (node (lf 14832853149) (lf 1004423674323501094) (lf 14832853149) (lf 14832853149)) (lf 8658067577)) (node (node (lf 85837127663781805736280084) (lf 981894679593959440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 6863008549512073887796) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1004413780866187334) (lf 16577798375) (lf 16577798375)) (lf 3211577))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 9150566928849641881624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679563) (lf 1080977173689270350) (lf 1679563) (lf 1679563)) (node (lf 7718199347) (lf 9002857866071852417044) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758603397) (lf 13423108136) (lf 13758603397) (lf 13758603397)) (node (lf 33538661834789) (lf 8855419025868775440412) (lf 33538661834789) (lf 33538661834789)) (node (lf 1540295949585793046) (lf 122605479264276) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16980599019) (lf 882808886426894396) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 112161125400640) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 95661806960684) (lf 1531963) (lf 1531963)) (node (lf 1585337443753263136) (lf 990896932791222314) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3285391)) (node (node (lf 221199) (lf 7526974227183351070744) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 1135006070465888308) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 127558314950736) (lf 136905372803301) (lf 136905372803301)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 1134996725959720976) (lf 10134560903) (lf 10134560903)) (node (lf 32438747488267) (lf 1134992876326158364) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998018190) (lf 9298239996915272777818) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316468) (lf 6936777502612443775012) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706443) (lf 13423108140) (lf 13892706443) (lf 13892706443)) (node (lf 103915996995733) (lf 819754091852234792) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711753881) (lf 882810541331480612) (lf 16711753881) (lf 16711753881)) (node (lf 139105067245757) (lf 990899676335702084) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 18143619751945) (lf 113263121031246) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150619963546) (lf 918836583665713196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 1044957721042681906) (lf 1990887) (lf 1990887)) (lf 3195157)) (node (node (lf 1564815) (lf 1134990677302902808) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 9150666023434607001652) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 7231862342004387381256) (lf 16846250187) (lf 16846250187)) (lf 3293523)))) (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 9150395792063801491480) (lf 1368227) (lf 1368227)) (node (lf 15638012041) (lf 1135009369000771642) (lf 15638012041) (lf 15638012041)) (node (lf 7449731119) (lf 8560136001704948105224) (lf 7449731119) (lf 7449731119))) (node (node (lf 684626317392527492) (lf 1116999920173121560) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452267) (lf 819740898383806492) (lf 16040452267) (lf 16040452267)) (node (lf 16309248211) (lf 1004411577682149384) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 6936741474914936373286) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 981880387217866798) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 13422297128) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369947) (lf 860290894061338662) (lf 8389369947) (lf 8389369947)) (lf 2105535)) (node (node (lf 12550643867) (lf 810727101253877776) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810925) (lf 1135019264605519916) (lf 68723570810925) (lf 68723570810925)) (node (lf 2007269) (lf 1004413780731969604) (lf 2007269) (lf 2007269)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3195253) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 918844285347528728) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 1080977167783411776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200673872) (lf 9002776801278559600660) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1663115) (lf 963877533110681628) (lf 1663115) (lf 1663115)) (node (lf 100617462112403) (lf 918844285615964188) (lf 100617462112403) (lf 100617462112403)) (node (lf 1613973) (lf 860280997248581652) (lf 1613973) (lf 1613973)) (node (lf 8121131113) (lf 8117414167024857743410) (lf 8121131113) (lf 8121131113))) (node (node (lf 86321931657363) (lf 981884785264377910) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362510377) (lf 1117004865827602472) (lf 4362510377) (lf 4362510377)) (node (lf 16980353229) (lf 1099000915765919782) (lf 16980353229) (lf 16980353229)) (lf 1056889)) (node (node (lf 10537361557) (lf 7600977371862391160848) (lf 10537361557) (lf 10537361557)) (node (lf 1564859) (lf 9297978767246163886132) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1044943978019749958) (lf 16040911015) (lf 16040911015)) (lf 3473723))) (node (node (node (lf 11074183301) (lf 878285499884830736) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 85764860084252) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1117012567778066522) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 909808493958610964) (lf 16443662515) (lf 16443662515))) (node (node (lf 112160656195722) (lf 117658683621416) (lf 112160656195722) (lf 112160656195722)) (node (lf 64324987412517) (lf 102258474057768) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650887) (lf 1044940126843371540) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 8560181066288524214332) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 117660831105088) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 109963242799148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827459) (lf 860290894866645042) (lf 827459) (lf 827459)) (lf 3482023)) (node (node (lf 1319067) (lf 9150287705672744402968) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 1080973873812209716) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1080992019110461640) (lf 1044957723190165586) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 89620398571544) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 109961632120860) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523155985) (lf 127558314950719) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641320629) (lf 7305757420083579682852) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 119857706909740) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 918833285130780712) (lf 103915996881045) (lf 103915996881045)) (node (lf 67626206978123) (lf 909832139095752740) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050845) (lf 1098989367538090058) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330320810210796666888) (lf 136352865214584) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026797) (lf 1135009369000722476) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925315) (lf 1004410481660166204) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 2214830097) (lf 83567179038744) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 109963377115190) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175161549) (lf 8560027915313891016712) (lf 16175161549) (lf 16175161549)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 7600878297068635340824) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918146) (lf 8043699252721969889338) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 8560199052099731406856) (lf 16175194287) (lf 16175194287))) (node (node (lf 900803498022609030) (lf 107212853051420) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16174669969) (lf 7527109337371195686940) (lf 16174669969) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 122604673957896) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 8560136018197622521894) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1135002774548742190) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 131948912050216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605853) (lf 1004411579695415334) (lf 68725718605853) (lf 68725718605853)) (lf 2056383)) (node (node (lf 12550627467) (lf 1080943082922639376) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 900818893197967406) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369543845) (lf 945863686705791044) (lf 15369543845) (lf 15369543845)) (lf 3506477))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1135017067461705752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688581) (lf 927853686846767180) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974505) (lf 9002812830075578630164) (lf 1974505) (lf 1974505))) (node (node (lf 13624369291) (lf 1116999920441557020) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 1135017067730141212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482261) (lf 846758098034458644) (lf 16443482261) (lf 16443482261)) (node (lf 16712114409) (lf 891810588123512882) (lf 16712114409) (lf 16712114409))) (node (node (lf 86321931657349) (lf 109964250529850) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120606761) (lf 1117005965339246632) (lf 8120606761) (lf 8120606761)) (node (lf 1135028616763637916) (lf 882810541734133802) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 1056833)) (node (node (lf 12684894365) (lf 8855364976076177129488) (lf 12684894365) (lf 12684894365)) (node (lf 565315) (lf 7600896326860307644468) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1004418179181199434) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193))) (node (node (node (lf 1543577607) (lf 783715955024183312) (lf 1543577607) (lf 1543577607)) (node (lf 2751766537) (lf 85766202261532) (lf 2751766537) (lf 2751766537)) (node (lf 61028197556295) (lf 8043708269816829296716) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 9002956945263654748180) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 138549404860456) (lf 3154255887) (lf 3154255887)) (node (lf 7852236853) (lf 113254932512808) (lf 7852236853) (lf 7852236853)) (node (lf 135804116066455) (lf 860278799299035172) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 990895278289190972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 131954482479168) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 100059853537324) (lf 103916399583387) (lf 103916399583387)) (node (lf 876579) (lf 1004411580500721714) (lf 876579) (lf 876579)) (lf 3293449)) (node (node (lf 1826977) (lf 819738698689347608) (lf 1826977) (lf 1826977)) (node (lf 13490495621) (lf 8043699249423435006004) (lf 13490495621) (lf 13490495621)) (node (lf 1925227) (lf 1099000919389798492) (lf 1925227) (lf 1925227)) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 878300893584719896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 1080949679992438812) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583965261) (lf 860277697908342792) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028069) (lf 8117414159328276348964) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956873) (lf 136352529055788) (lf 9731956873) (lf 9731956873)) (node (lf 846776247694688404) (lf 1135006070465789992) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 138003542139083) (lf 945860936114782244) (lf 138003542139083) (lf 138003542139083)) (lf 139104664395965)) (node (node (lf 88520954912905) (lf 981897979403911246) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064504349) (lf 131948912050220) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 122608163618876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 270361) (lf 1080947480969183256) (lf 270361) (lf 270361)) (node (lf 8486430125394151096454) (lf 1116992771199598646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980517069) (lf 747672310303211528) (lf 16980517069) (lf 16980517069)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 9297978751853001097240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416455883) (lf 131954818023488) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 6567779561946705330196) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033287691) (lf 819744752848519196) (lf 5033287691) (lf 5033287691)) (node (lf 16107552912) (lf 9297996768450533867548) (lf 16107552912) (lf 16107552912)) (node (lf 1728661) (lf 1044940126038065160) (lf 1728661) (lf 1728661)) (node (lf 16577781975) (lf 9002812842170206535722) (lf 16577781975) (lf 16577781975))) (node (node (lf 29138736029715) (lf 107214463828020) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421721) (lf 113263120072744) (lf 3691421721) (lf 3691421721)) (node (lf 68725718491165) (lf 122606687223846) (lf 68725718491165) (lf 68725718491165)) (lf 1958111)) (node (node (lf 1286173) (lf 9150395787665754980368) (lf 1286173) (lf 1286173)) (node (lf 138551150198964) (lf 1135002771931004974) (lf 138551150198964) (lf 138551150198964)) (node (lf 7047274567) (lf 1044942878508122180) (lf 7047274567) (lf 7047274567)) (lf 3506479))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298439) (lf 9150503878454858579992) (lf 127005875298439) (lf 127005875298439)) (node (lf 13758980293) (lf 1117004871196672076) (lf 13758980293) (lf 13758980293)) (node (lf 7852679251) (lf 846758099175309332) (lf 7852679251) (lf 7852679251))) (node (node (lf 13758603403) (lf 95668450738216) (lf 13758603403) (lf 13758603403)) (node (lf 4094074931) (lf 8855355975473992138780) (lf 4094074931) (lf 4094074931)) (node (lf 65426781003847) (lf 1004410478975811604) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 1098976173398556722) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147957909) (lf 1080966176089964602) (lf 12147957909) (lf 12147957909)) (node (lf 8120705049) (lf 1135026961187029032) (lf 8120705049) (lf 8120705049)) (node (lf 8657805393) (lf 1004413778987139114) (lf 8657805393) (lf 8657805393)) (lf 141304157634800)) (node (node (lf 14832607389) (lf 6641530511643681980440) (lf 14832607389) (lf 14832607389)) (node (lf 1614019) (lf 109963242897460) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044840) (lf 1099000918181838922) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 109962102702096) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 963856087935942684) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 9150566957436944203852) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 747687703466000420) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956871) (lf 107214463729708) (lf 9731956871) (lf 9731956871)) (node (lf 33538661720085) (lf 138546786959400) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761433) (lf 860285396368900132) (lf 1761433) (lf 1761433)) (node (lf 114852675792889672658288700) (lf 9003002003250161090620) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 112163609141324) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1116992771199516716) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1004418177570586674) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 1826971) (lf 927825091356852248) (lf 1826971) (lf 1826971)) (node (lf 12027736546106338197510) (lf 9150512901047276126260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925323) (lf 6936642379230459625480) (lf 1925323) (lf 1925323)) (lf 3211601))) (node (node (node (lf 9739988966106397196292) (lf 918823944382414872) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 164929764409380) (lf 6715425576528734748700) (lf 164929764409380) (lf 164929764409380)) (node (lf 12396716465226540220432) (lf 860280996443275272) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712114357) (lf 882795692287361060) (lf 16712114357) (lf 16712114357))) (node (node (lf 1319057) (lf 837765199141748782) (lf 1319057) (lf 1319057)) (node (lf 9002857884217955877012) (lf 1080963973643681832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 138003407790235) (lf 1044940127917113380) (lf 138003407790235) (lf 138003407790235)) (lf 1056879)) (node (node (lf 720660063086346376) (lf 1080983768276009050) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570860061) (lf 113263120072748) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 1004423675799896124) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 10805813401) (lf 6715425574329711493144) (lf 10805813401) (lf 10805813401)) (node (lf 128106595147973) (lf 1117002670965456950) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957100675276) (lf 6936777487219280986120) (lf 131957100675276) (lf 131957100675276)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 352291) (lf 7600869289869380583448) (lf 352291) (lf 352291)) (node (lf 15638012101) (lf 927843783054721082) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 846751502105542664) (lf 7584211047) (lf 7584211047))) (node (node (lf 110510650499207) (lf 963877532842246168) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 8043591149838238384156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668770955282) (lf 882810539452432392) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513076) (lf 1044925280483409956) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570453523) (lf 918829992434565166) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 918836583665713192) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1004396186532397094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591)) (node (node (lf 6107389979) (lf 9297843639466133225488) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311917) (lf 981896874993221676) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 891820491177246788) (lf 16443580645) (lf 16443580645)) (lf 3326245))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 1080947480969347096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8043708269824413548682) (lf 1080976068271767616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792662138960) (lf 6936723450620822208532) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1171595) (lf 109964250284060) (lf 1171595) (lf 1171595)) (node (lf 92487031301390908245950482) (lf 1080949679992602652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007261) (lf 1004392886789505044) (lf 2007261) (lf 2007261)) (node (lf 8121147509) (lf 882798990822244394) (lf 8121147509) (lf 8121147509))) (node (node (lf 10182836929063844724740) (lf 100066497396790) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691323417) (lf 927853678659469352) (lf 3691323417) (lf 3691323417)) (node (lf 139103053766861) (lf 1044940128051331110) (lf 139103053766861) (lf 139103053766861)) (lf 8658067569)) (node (node (lf 10478164998020239958042) (lf 1080973871396290576) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 532543) (lf 819754092523339828) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 122608834707526) (lf 15638257863) (lf 15638257863)) (lf 3277113))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 9298140881439586730008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738501) (lf 1117005970708299854) (lf 14832738501) (lf 14832738501)) (node (lf 16577896691) (lf 882786896194338836) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771571773572) (lf 13423370280) (lf 85771571773572) (lf 85771571773572)) (node (lf 33538661834773) (lf 9298239962830412316700) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419007622332438) (lf 1004418175557320724) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599003) (lf 8117450201319434911804) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 112163272884288) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 819754091852234796) (lf 33539064487979) (lf 33539064487979)) (node (lf 193522637078560) (lf 1004423674591936554) (lf 193522637078560) (lf 193522637078560)) (lf 3293443)) (node (node (lf 188431) (lf 7600761203478323494936) (lf 188431) (lf 188431)) (node (lf 1459221259950268482) (lf 918844287226576948) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 136905372803273) (lf 134155384815696) (lf 136905372803273) (lf 136905372803273)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 11208302727) (lf 11208302727)) (node (lf 58827831894059) (lf 810733698323677212) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 122606552866852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 7231925407792333471780) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222791) (lf 13423370284) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460787) (lf 837768490630152232) (lf 134702859460787) (lf 134702859460787)) (node (lf 136353804779672) (lf 1004410480049553444) (lf 136353804779672) (lf 136353804779672)) (node (lf 16980599005) (lf 1044942872669454404) (lf 16980599005) (lf 16980599005))) (node (node (lf 2214797333) (lf 119860190797914) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 927843783054671916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1098983324385181746) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 1826959) (lf 810731499300421656) (lf 1826959) (lf 1826959)) (node (lf 118210990497927) (lf 9298276004821570879540) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 7453223270889304653832) (lf 16846250155) (lf 16846250155)) (lf 3342675)))) (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 9297969744653746339864) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 918844287629230138) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194347) (lf 9002857859474782650376) (lf 16175194347) (lf 16175194347))) (node (node (lf 7379382255801213173892) (lf 1135014318682636312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 9150404801462079504412) (lf 11745419407) (lf 11745419407)) (node (lf 14698569875) (lf 909832137216704520) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 9002812839971183280166) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1080959579020197934) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 112155286831144) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241869853) (lf 1004406082137194534) (lf 6241869853) (lf 6241869853)) (lf 2056439)) (node (node (lf 14698127515) (lf 109960826781712) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 1135026961187029036) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876165) (lf 107757508788287) (lf 1876165) (lf 1876165)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 981894680130830360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 1117012562409111616) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 6936777493816350752788) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476787339) (lf 981874339434151964) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 927851484870721564) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007189) (lf 1004396185324437524) (lf 2007189) (lf 2007189)) (node (lf 16712130805) (lf 9002857882564526833714) (lf 16712130805) (lf 16712130805))) (node (node (lf 99516071190675) (lf 1116999922186387510) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362510361) (lf 1135019264605519912) (lf 4362510361) (lf 4362510361)) (node (lf 14832738461) (lf 860285396771553322) (lf 14832738461) (lf 14832738461)) (lf 8658034753)) (node (node (lf 12684861595) (lf 8043699229632225706000) (lf 12684861595) (lf 12684861595)) (node (lf 1564855) (lf 837768491032854580) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1044957722384859206) (lf 16577781959) (lf 16577781959)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 734172510832263184) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 783712100156768284) (lf 2751782921) (lf 2751782921)) (node (lf 44535523139655) (lf 1135026966287581274) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 9002920916466635718676) (lf 16577880275) (lf 16577880275))) (node (node (lf 112160656146564) (lf 119857706909736) (lf 112160656146564) (lf 112160656146564)) (node (lf 64324987412501) (lf 4295327784) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430036119) (lf 1044957719029415956) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 909830484191166524) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 119857706909760) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 1116991671687872556) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 1004406082942500914) (lf 876647) (lf 876647)) (lf 3178761)) (node (node (lf 1319063) (lf 9297861658262689251352) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 1117002670831239220) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117020816129425608) (lf 1098993770618060882) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162443))) (node (node (node (lf 11208417415) (lf 107212584615960) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 918820090991181852) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965263) (lf 134155384815679) (lf 7583965263) (lf 7583965263)) (node (lf 16980549875) (lf 7453331372673524531236) (lf 16980549875) (lf 16980549875))) (node (node (lf 1225023081257508878) (lf 119859854393388) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 134702859460773) (lf 927840484519739432) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133398212635) (lf 1004413778584485924) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050813) (lf 990907372917112912) (lf 17249050813) (lf 17249050813))) (node (node (lf 84122774184073) (lf 138551888207996) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026781) (lf 13422297132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 891817742196850748) (lf 1925283) (lf 1925283)) (lf 3375389)) (node (node (lf 4362346525) (lf 109961363685400) (lf 4362346525) (lf 4362346525)) (node (lf 127007486173319) (lf 927841584031465526) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980467917) (lf 6936723444023752441864) (lf 16980467917) (lf 16980467917)) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 8043600154838469885976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 9298077849736501100602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 990866690986868744) (lf 16040943823) (lf 16040943823))) (node (node (lf 900803498022609028) (lf 783715955829489692) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1425552) (lf 7600896313666168111132) (lf 1425552) (lf 1425552)) (node (lf 1810643) (lf 945860934235734024) (lf 1810643) (lf 1810643)) (node (lf 16712130743) (lf 882796791798988838) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 819754099167117364) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 136347495432232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 909832139229970470) (lf 8389369933) (lf 8389369933)) (lf 2023663)) (node (node (lf 14698111115) (lf 1116971880478474256) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 9150395804158429397038) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 1004418178778546244) (lf 1892455) (lf 1892455)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 7600977376260437671960) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140421) (lf 963882483865796684) (lf 51132727140421) (lf 51132727140421)) (node (lf 2105585) (lf 7231970434992514236436) (lf 2105585) (lf 2105585))) (node (node (lf 13624500363) (lf 1134996726765027356) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 7600977378459460927516) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443285653) (lf 860290892853379092) (lf 16443285653) (lf 16443285653)) (node (lf 17249018089) (lf 9002902918560800620594) (lf 17249018089) (lf 17249018089))) (node (node (lf 99516339658901) (lf 918836589504331834) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120606745) (lf 1135024762163740712) (lf 8120606745) (lf 8120606745)) (node (lf 1827035) (lf 1004410480452206634) (lf 1827035) (lf 1827035)) (lf 17249050873)) (node (node (lf 14832378013) (lf 9298140877041540218896) (lf 14832378013) (lf 14832378013)) (node (lf 581699) (lf 8043618184630142189620) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1004423676739420234) (lf 1908841) (lf 1908841)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 109961632088092) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 8855365009061525962828) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 9003001981259928535060) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 138551552344104) (lf 5301739535) (lf 5301739535)) (node (lf 3557072917) (lf 119852807585832) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 1004393987374891044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 1044938474622943292) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 136352529055808) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 927841584031383596) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 1004413779524010034) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 1269911) (lf 83567179005976) (lf 1269911) (lf 1269911)) (node (lf 8412634141899923931268) (lf 8855355988668131672116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181262891) (lf 1099005865245966440) (lf 7181262891) (lf 7181262891)) (lf 3359055))) (node (node (node (lf 1122313) (lf 878301993096364056) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 1116978477548273692) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436448785) (lf 1004392885984198664) (lf 5436448785) (lf 5436448785)) (node (lf 16980582645) (lf 8560136017098110894116) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187983) (lf 138549404860460) (lf 1187983) (lf 1187983)) (node (lf 1098981675319574692) (lf 100059853537320) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 121510733373595) (lf 1004418176631062564) (lf 121510733373595) (lf 121510733373595)) (lf 16980353213)) (node (node (lf 10805780629) (lf 1117005970372755534) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 136347495432236) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 945860937725395004) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 4362346513) (lf 1116976278525018136) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 1135007169977516086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980418765) (lf 8117315064743311228936) (lf 16980418765) (lf 16980418765)) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 109961363849240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 120410282221707) (lf 136352864600128) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 6936714443421567451156) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885902347) (lf 837759151358033948) (lf 2885902347) (lf 2885902347)) (node (lf 16107552912) (lf 109961632284700) (lf 16107552912) (lf 16107552912)) (node (lf 16443482323) (lf 1044957718224109576) (lf 16443482323) (lf 16443482323)) (node (lf 16577781943) (lf 846770193803214890) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 109964250480692) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120623157) (lf 119860189937704) (lf 8120623157) (lf 8120623157)) (node (lf 12839492372788972978204) (lf 945860936248999974) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 1958079)) (node (node (lf 51129505521685) (lf 109960826978320) (lf 51129505521685) (lf 51129505521685)) (node (lf 1135011022429913244) (lf 918844286823923758) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274535) (lf 1044957722250641476) (lf 7047274535) (lf 7047274535)) (lf 3162419))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 9298077831044803428376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980293) (lf 1135019269706186828) (lf 13758980293) (lf 13758980293)) (node (lf 7852679219) (lf 7748479269057321205780) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537279621) (lf 102265520603176) (lf 10537279621) (lf 10537279621)) (node (lf 3557187621) (lf 9150503880653881835548) (lf 3557187621) (lf 3557187621)) (node (lf 47834326425623) (lf 1004411578487455764) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 9003001997752602951730) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 1116999922454822970) (lf 10537312389) (lf 10537312389)) (node (lf 8120508441) (lf 1117024657037197352) (lf 8120508441) (lf 8120508441)) (node (lf 193522637176912) (lf 122606955659306) (lf 193522637176912) (lf 193522637176912)) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 6715317487938654404632) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 918833285130879028) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028456) (lf 122609640030288) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 109964250185744) (lf 4764917767) (lf 4764917767)) (node (lf 32438747504683) (lf 981870486713860124) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 9150666036628746534988) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681444) (lf 8117315080136474017828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745239183) (lf 102265520603180) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299813) (lf 810743593928343592) (lf 64325524299813) (lf 64325524299813)) (node (lf 2040009) (lf 1004400584444756004) (lf 2040009) (lf 2040009)) (node (lf 14020102025499227422780) (lf 891820483728162884) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7896026202252887867526) (lf 112163609403468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 1135007169977434156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 990896933328093234) (lf 1876163) (lf 1876163)) (lf 3490065)) (node (node (lf 1237135) (lf 981868287690604568) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 9150548929844295155764) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925291) (lf 9002677715489687502856) (lf 1925291) (lf 1925291)) (lf 3162451))) (node (node (node (lf 9740061023700435124228) (lf 918841536568459288) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 164930771066922) (lf 6862999529118679597084) (lf 164930771066922) (lf 164930771066922)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 9002893903664964468772) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715081) (lf 95668450885678) (lf 10805715081) (lf 10805715081)) (node (lf 1098981675319459988) (lf 1116992771199516712) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956933029675210) (lf 1044957720103157796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 974959)) (node (node (lf 1269787) (lf 1117012567442522202) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 131954818023468) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564549) (lf 1044940129527726140) (lf 7852564549) (lf 7852564549)) (lf 3178789)) (node (node (lf 10805813393) (lf 6862999526919656341528) (lf 10805813393) (lf 10805813393)) (node (lf 110514274869385) (lf 9150566945342316298294) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554573144268) (lf 9002812823478508863496) (lf 138554573144268) (lf 138554573144268)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 417827) (lf 8043591147639215128600) (lf 417827) (lf 417827)) (node (lf 13490495625) (lf 1080966172667019322) (lf 13490495625) (lf 13490495625)) (node (lf 7584211023) (lf 7748479262460251439112) (lf 7584211023) (lf 7584211023))) (node (node (lf 84122371432581) (lf 981891931351760920) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452199) (lf 9150395794262824747036) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 1004410478170505224) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 1098968476817162276) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 927837191689322542) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 981886979388424232) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 860285396503117862) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 10537361555) (lf 702640709391581200) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 1080976068271767596) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 1004411581708681284) (lf 15638241477) (lf 15638241477)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1116976278525181976) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1117004865827602496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723024) (lf 9002758786880050085908) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1269899) (lf 927831143905607708) (lf 1269899) (lf 1269899)) (node (lf 92487031319405306755432466) (lf 1116978477548437532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810581) (lf 860278798225293332) (lf 1810581) (lf 1810581)) (node (lf 70926621122665) (lf 990885382684540970) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836931262867980292) (lf 107214598045750) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120623145) (lf 981896874993221672) (lf 8120623145) (lf 8120623145)) (node (lf 121510733389981) (lf 1044957720237375526) (lf 121510733389981) (lf 121510733389981)) (lf 1056893)) (node (node (lf 10478164998020038606868) (lf 1117002668415320080) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516155) (lf 900819993112264756) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1004418178912763974) (lf 15638257831) (lf 15638257831)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 9150666008041444212760) (lf 2751782949) (lf 2751782949)) (node (lf 1679557) (lf 1135020369217814606) (lf 1679557) (lf 1679557)) (node (lf 16846332147) (lf 9002893894868871446548) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555354756) (lf 112161125400616) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 64325524299827) (lf 98959536521256) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430134471) (lf 990896931314827284) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 8560172059089269456956) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 113260637044800) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232299) (lf 837768490630152236) (lf 67624059232299) (lf 67624059232299)) (node (lf 843877) (lf 1044940128319766570) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 516111) (lf 8043483061248158040088) (lf 516111) (lf 516111)) (node (lf 1459208065340948484) (lf 927851486481334324) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 9150666052579048063176) (lf 990907379560972370) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 89620398538776) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 837755296490553372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465229) (lf 122606687084582) (lf 5436465229) (lf 5436465229)) (node (lf 13724936103172250566708) (lf 801730898994544676) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892706439) (lf 112161125400620) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573477) (lf 98960341893160) (lf 134702322573477) (lf 134702322573477)) (node (lf 1794139) (lf 891817740586237988) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 1098986069003206724) (lf 16980598973) (lf 16980598973))) (node (node (lf 1677893641) (lf 131954818441328) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 1080966172666970156) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1099000916571226162) (lf 1892515) (lf 1892515)) (lf 3293461)) (node (node (lf 8191210140627507527822) (lf 819738698689380376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007083520135) (lf 837769590544482358) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772246187) (lf 738665111048454152) (lf 15772246187) (lf 15772246187)) (lf 3408215)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 819738699360550936) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 927851486883987514) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 882780299124572168) (lf 16175194343) (lf 16175194343))) (node (node (lf 900799099506311300) (lf 89620666974236) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 837755296893321244) (lf 16040452263) (lf 16040452263)) (node (lf 16309182611) (lf 1004413776705437704) (lf 16309182611) (lf 16309182611)) (node (lf 16712130803) (lf 846767994779959334) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 1116988376039227438) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 113254932676648) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718605901) (lf 882810541465698342) (lf 68725718605901) (lf 68725718605901)) (lf 2056431)) (node (node (lf 12550627475) (lf 918813493921382416) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 1135043453861691436) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876133) (lf 107764957970500) (lf 1876133) (lf 1876133)) (lf 3391789))) (node (node (node (lf 1089541) (lf 3309941) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 1080973871933161496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535388921925) (lf 1135026961187029056) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974511) (lf 7231925398996240449556) (lf 1974511) (lf 1974511))) (node (node (lf 13624270987) (lf 981891931620196380) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 981894680399265820) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443482309) (lf 860285395295158292) (lf 16443482309) (lf 16443482309)) (node (lf 16712130793) (lf 882803388868755506) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268876947) (lf 102265520652346) (lf 10268876947) (lf 10268876947)) (node (lf 8120705077) (lf 981897974504865832) (lf 8120705077) (lf 8120705077)) (node (lf 16980353181) (lf 1004400584847409194) (lf 16980353181) (lf 16980353181)) (lf 1056881)) (node (node (lf 14832345243) (lf 8855355968876922372112) (lf 14832345243) (lf 14832345243)) (node (lf 1564847) (lf 900822192135553076) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1099000917913403462) (lf 16577781927) (lf 16577781927)) (lf 3350935))) (node (node (node (lf 1105927) (lf 89619861667856) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 810733698323644444) (lf 7046766631) (lf 7046766631)) (node (lf 61028331806795) (lf 1117024662405972080) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880243) (lf 990873288056635412) (lf 16577880243) (lf 16577880243))) (node (node (lf 112160656195716) (lf 131952334995496) (lf 112160656195716) (lf 112160656195716)) (node (lf 4094074917) (lf 13422133288) (lf 4094074917) (lf 4094074917)) (node (lf 16577650839) (lf 1098983322371915796) (lf 16577650839) (lf 16577650839)) (node (lf 16846250171) (lf 8117477222917199183932) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 119859854393408) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 1135006070465789996) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 882810542271004722) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 1319055) (lf 83565836828696) (lf 1319055) (lf 1319055)) (node (lf 13758963909) (lf 1135017069340753972) (lf 13758963909) (lf 13758963909)) (node (lf 1117024664621465800) (lf 1099000918718709842) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195211))) (node (node (node (lf 13355901063) (lf 783715955561054232) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 927827290380140572) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465169) (lf 860268901815189512) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576181) (lf 846766895268331556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035389081661512728584) (lf 131952334995500) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134702859460757) (lf 981883680853491752) (lf 134702859460757) (lf 134702859460757)) (node (lf 12765696388745191309338) (lf 105014366961700) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980549853) (lf 1044956066809086032) (lf 16980549853) (lf 16980549853))) (node (node (lf 10268893333) (lf 138551888470140) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311931) (lf 112155286831148) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 1004411581171810364) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 270365) (lf 918817891967926296) (lf 270365) (lf 270365)) (node (lf 8486466157489772093634) (lf 981884780365217846) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980517093) (lf 7231871349203642138632) (lf 16980517093) (lf 16980517093)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 8855256894083166552088) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99740291179273090748661770) (lf 112163608428608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 1044909887320621064) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 878297595318222876) (lf 1138699) (lf 1138699)) (node (lf 1966254) (lf 8855274910680699322396) (lf 1966254) (lf 1966254)) (node (lf 1728709) (lf 1004418174752014344) (lf 1728709) (lf 1728709)) (node (lf 16577880279) (lf 1044926379995037734) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 837768497676632116) (lf 14161436819) (lf 14161436819)) (node (lf 4362526773) (lf 138546787123240) (lf 4362526773) (lf 4362526773)) (node (lf 6241755165) (lf 1004413778718703654) (lf 6241755165) (lf 6241755165)) (lf 2023647)) (node (node (lf 14698373275) (lf 1134986279256391696) (lf 14698373275) (lf 14698373275)) (node (lf 139100905971869) (lf 819750793988456494) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449944167) (lf 990899682979577924) (lf 7449944167) (lf 7449944167)) (lf 3408175))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 8043699234030272217112) (lf 100617059360903) (lf 100617059360903)) (node (lf 1495245659191222346) (lf 981896882375311436) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1990771) (lf 7305757411287486660628) (lf 1990771) (lf 1990771))) (node (node (lf 10537279627) (lf 1135014318951071772) (lf 10537279627) (lf 10537279627)) (node (lf 8929061901273685835922) (lf 7896125283639350624284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269451923604) (lf 1004406080929234964) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1153058410315284712) (lf 9002920932959310135346) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537345173) (lf 927843788759089210) (lf 10537345173) (lf 10537345173)) (node (lf 4362412057) (lf 1080983764853276712) (lf 4362412057) (lf 4362412057)) (node (lf 1827031) (lf 891817740988891178) (lf 1827031) (lf 1827031)) (lf 17249050865)) (node (node (lf 12684861589) (lf 702645107438092312) (lf 12684861589) (lf 12684861589)) (node (lf 614467) (lf 9150422829054728552500) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 1044946177043005514) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473729))) (node (node (node (lf 4764803079) (lf 89619861864464) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 918820090991149084) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920481182758551566) (lf 9150512914241415659596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224480056519836713138) (lf 9003056024455457079316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 95668450738220) (lf 5301985295) (lf 5301985295)) (node (lf 7852171301) (lf 131948911886376) (lf 7852171301) (lf 7852171301)) (node (lf 1761481) (lf 860280998322323492) (lf 1761481) (lf 1761481)) (node (lf 68727329235005) (lf 1098981670956695612) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 138549404860480) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393243) (lf 963870381587218476) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 122607492530226) (lf 1892581) (lf 1892581)) (lf 3457291)) (node (node (lf 1269903) (lf 109961363652632) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 9150503893848021368884) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 1099005867393450088) (lf 1958123) (lf 1958123)) (lf 3408207))) (node (node (node (lf 22541666230281) (lf 107212584779800) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 1134992876326191132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418129) (lf 860278797419986952) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104933028021) (lf 9002857874867945439268) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956873) (lf 810743601377476654) (lf 9731956873) (lf 9731956873)) (node (lf 1098981675319574676) (lf 109963377033256) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003407855819) (lf 990896932388569124) (lf 138003407855819) (lf 138003407855819)) (lf 9445872513900345000124)) (node (node (lf 10268876937) (lf 1135020366734786638) (lf 10268876937) (lf 10268876937)) (node (lf 33539064438813) (lf 138546787123244) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 1004418178241675324) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 270353) (lf 1134990677302935576) (lf 270353) (lf 270353)) (node (lf 8486466157489704943750) (lf 918844287360794678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063198040268) (lf 8560036922513145774088) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3293533)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 98967120789636) (lf 918817891968090136) (lf 98967120789636) (lf 98967120789636)) (node (lf 129207314800843) (lf 138551887888448) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 7231862348601457147924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033385995) (lf 878304192388087836) (lf 5033385995) (lf 5033385995)) (node (lf 1966224) (lf 918820090991345692) (lf 1966224) (lf 1966224)) (node (lf 14161584277) (lf 1098983321566609416) (lf 14161584277) (lf 14161584277)) (node (lf 16577650871) (lf 8117414162626811232298) (lf 16577650871) (lf 16577650871))) (node (node (lf 83417800140907063963435012) (lf 1116991674574110772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362526761) (lf 131954818023464) (lf 4362526761) (lf 4362526761)) (node (lf 14832853197) (lf 1004418176765280294) (lf 14832853197) (lf 14832853197)) (lf 1827007)) (node (node (lf 51131384569877) (lf 918844284810657808) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150198940) (lf 927851486078681134) (lf 138551150198940) (lf 138551150198940)) (node (lf 6912794663) (lf 1098986074036666436) (lf 6912794663) (lf 6912794663)) (lf 3195187))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 8855364980474223640600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832738507) (lf 963883583377424462) (lf 14832738507) (lf 14832738507)) (node (lf 7986896979) (lf 8117414150532183326740) (lf 7986896979) (lf 7986896979))) (node (node (lf 13758505093) (lf 10939269160) (lf 13758505093) (lf 13758505093)) (node (lf 3557187605) (lf 9298086840443081441308) (lf 3557187605) (lf 3557187605)) (node (lf 1540278906820018198) (lf 909832138022010900) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8255135803) (lf 9003056040948131495986) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147990677) (lf 1135009371618508858) (lf 12147990677) (lf 12147990677)) (node (lf 11511308763640348606488) (lf 1135039055815114792) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 193520221159456) (lf 945860936517435434) (lf 193520221159456) (lf 193520221159456)) (lf 3187075)) (node (node (lf 270363) (lf 6862891440528599253016) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1080962874132135988) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 122610311200848) (lf 136905372803303) (lf 136905372803303)) (lf 3178821))) (node (node (node (lf 4765048839) (lf 1116982327450206224) (lf 4765048839) (lf 4765048839)) (node (lf 25841543503883) (lf 1080949679992406044) (lf 25841543503883) (lf 25841543503883)) (node (lf 999912930287337614) (lf 9298140911126400680014) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187077582389300) (lf 8560036937906308562980) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892722831) (lf 10939269164) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299797) (lf 109962840096808) (lf 64325524299797) (lf 64325524299797)) (node (lf 1646745) (lf 860290893927120932) (lf 1646745) (lf 1646745)) (node (lf 14020102025498824769596) (lf 909834882237677636) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1253401) (lf 113263120072739) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 102258876825644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 1004423675128807474) (lf 1876131) (lf 1876131)) (lf 3522833)) (node (node (lf 1564823) (lf 1080947480969150488) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 9150566944242804670516) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819)) (lf 3227987))) (node (node (node (lf 9740061028098481635332) (lf 927831143637172248) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 810733699129049116) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 1004400582565707784) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664461493) (lf 891802891542118436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1204243) (lf 107214061174830) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1135007169977434152) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 1098983323445657636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 974911)) (node (node (lf 3959660571) (lf 1135026965952036954) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 136352864600108) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 1044957721713770556) (lf 7852564517) (lf 7852564517)) (lf 3195173)) (node (node (lf 10805780625) (lf 810731500105793560) (lf 10805780625) (lf 10805780625)) (node (lf 15638012103) (lf 9150666024534118629430) (lf 15638012103) (lf 15638012103)) (node (lf 138554170441932) (lf 7231970428395444469768) (lf 138554170441932) (lf 138554170441932)) (lf 3440993))))) (node (node (node (node (node (lf 548869) (lf 3162467) (lf 548869) (lf 548869)) (node (lf 1351843) (lf 8855247886883911794712) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 1116994970222854202) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 8117414143935113560072) (lf 7584210991) (lf 7584210991))) (node (node (lf 110511187435657) (lf 1080971123154092056) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452175) (lf 9297969746852769595420) (lf 11745452175) (lf 11745452175)) (node (lf 16309215443) (lf 891817738707189768) (lf 16309215443) (lf 16309215443)) (node (lf 8121147479) (lf 8560280132286187012132) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 963865988708352046) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418967) (lf 1116994970222805032) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869901) (lf 1004400584578973734) (lf 6241869901) (lf 6241869901)) (lf 2105567)) (node (node (lf 10537361547) (lf 79167790317584) (lf 10537361547) (lf 10537361547)) (node (lf 33538661785629) (lf 1117004865827602476) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241445) (lf 909834889686761540) (lf 15638241445) (lf 15638241445)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 1134990677303099416) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058123378647646346) (lf 1135019264605519936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323209296) (lf 6936741465019331723284) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1400971) (lf 927848736091652124) (lf 1400971) (lf 1400971)) (node (lf 102816619602099) (lf 1134992876326354972) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007237) (lf 1004393986301149204) (lf 2007237) (lf 2007237)) (node (lf 8658034805) (lf 846774591849726002) (lf 8658034805) (lf 8658034805))) (node (node (lf 10182836931263069331460) (lf 109964250497078) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8120623129) (lf 1080976068271767592) (lf 8120623129) (lf 8120623129)) (node (lf 139103053766813) (lf 1098983323579875366) (lf 139103053766813) (lf 139103053766813)) (lf 8658067521)) (node (node (lf 10478164998020239958036) (lf 1135017066924834832) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516143) (lf 9150404814656219037748) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 1004423676470984774) (lf 16040911047) (lf 16040911047)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 22542605918217) (lf 9298275989428408090648) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810637) (lf 1080983770759037018) (lf 1810637) (lf 1810637)) (node (lf 16443662547) (lf 9002902902068126203924) (lf 16443662547) (lf 16443662547))) (node (node (lf 112159850840196) (lf 113260637044776) (lf 112159850840196) (lf 112159850840196)) (node (lf 29140480991253) (lf 100059182366760) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 1004423673115541524) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 891816085681651772) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 113262784528448) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 98960341893164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 1044957720505810986) (lf 942181) (lf 942181)) (lf 3326211)) (node (node (lf 10551816850932691550222) (lf 8855139800492854706200) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11953940561512599404548) (lf 981894682009878580) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465828) (lf 1004423677276291154) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 107212584583192) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 85766202294300) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434573) (lf 122609103093823) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028083) (lf 9002812838871671652388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 113260637044780) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573461) (lf 109963242799144) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278219) (lf 1004411579561197604) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050869) (lf 990902974870585418) (lf 17249050869) (lf 17249050869))) (node (node (lf 2214797321) (lf 131954818703472) (lf 2214797321) (lf 2214797321)) (node (lf 35738222026805) (lf 1116994970222805036) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 882810542942093372) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 2214830105) (lf 837753097467297816) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 9150422830154240180278) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517099) (lf 8117306057544056471560) (lf 16980517099) (lf 16980517099)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 900819991233216536) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1135017069743407162) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 8560172030501967134728) (lf 16175194319) (lf 16175194319))) (node (node (lf 900803497552822404) (lf 89620667007004) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 900822190524940316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 105012487913480) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 8117414160427787976742) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1116999921649516590) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 119852807749672) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398229021) (lf 1004410480183771174) (lf 51133398229021) (lf 51133398229021)) (lf 2056415)) (node (node (lf 14698111123) (lf 927820693310341136) (lf 14698111123) (lf 14698111123)) (node (lf 103916399665309) (lf 6715425586424339398702) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547813) (lf 122608700489796) (lf 16443547813) (lf 16443547813)) (lf 3457325))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1117002668952191000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 1117024657037197376) (lf 51132727140427) (lf 51132727140427)) (node (lf 17248952553) (lf 801722102901522452) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476885643) (lf 1080953531236483100) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 1080973872201596956) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14832672917) (lf 1004400583371014164) (lf 14832672917) (lf 14832672917)) (node (lf 17249018101) (lf 9002893911361545863218) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537312403) (lf 107214866481210) (lf 10537312403) (lf 10537312403)) (node (lf 3557105689) (lf 1080977167783411752) (lf 3557105689) (lf 3557105689)) (node (lf 139103053652125) (lf 1004406082405629994) (lf 139103053652125) (lf 139103053652125)) (lf 8657969217)) (node (node (lf 10805813397) (lf 9298077826646756917264) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705601568) (lf 7527109350565335220276) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 122609103142986) (lf 15503777959) (lf 15503777959)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 89619861700624) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 819740897712603164) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523106831) (lf 1135039060915486832) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846315731) (lf 1098959680724140052) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 136350381572136) (lf 1171471) (lf 1171471)) (node (lf 4094074901) (lf 112155286667304) (lf 4094074901) (lf 4094074901)) (node (lf 118211661586583) (lf 1099000914557960212) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 8560199080687033729084) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 131952334995520) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393267) (lf 837769590141796396) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 1004410480989077554) (lf 942187) (lf 942187)) (lf 3260681)) (node (node (lf 1564833) (lf 810731499300388888) (lf 1564833) (lf 1564833)) (node (lf 15369576645) (lf 7600977391653600460852) (lf 15369576645) (lf 15369576645)) (node (lf 1117024664621449416) (lf 1044957723861254236) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244363))) (node (node (node (lf 13356032135) (lf 878297595049787416) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 981870486713892892) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 1004384089891045384) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662517) (lf 7748479277853414228004) (lf 16443662517) (lf 16443662517))) (node (node (lf 1225023081257508872) (lf 136350381572140) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 134702322458773) (lf 1116991671687872552) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733439179) (lf 122606553006116) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549821) (lf 1098999263142838352) (lf 16980549821) (lf 16980549821))) (node (node (lf 10268893321) (lf 1117004870861127756) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504365) (lf 113254932676652) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990819) (lf 1004413780195098684) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 4362346521) (lf 927825091356885016) (lf 4362346521) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 1080963973643763766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175112397) (lf 7453232278088559411208) (lf 16175112397) (lf 16175112397)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 9150404799263056248856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233316286277107722) (lf 113263120072768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 8560280116893024223240) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885804043) (lf 878300893853155356) (lf 2885804043) (lf 2885804043)) (node (lf 16107552912) (lf 9150422815860589019164) (lf 16107552912) (lf 16107552912)) (node (lf 2007251) (lf 1004423672310235144) (lf 2007251) (lf 2007251)) (node (lf 16577880247) (lf 8560280133385698639910) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 98966985769012) (lf 1220629) (lf 1220629)) (node (lf 3691421737) (lf 112163608428584) (lf 3691421737) (lf 3691421737)) (node (lf 8389369885) (lf 105014501179430) (lf 8389369885) (lf 8389369885)) (lf 2023615)) (node (node (lf 8043618171440365453450) (lf 900818891184701456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916332548252) (lf 1116988373153087534) (lf 103916332548252) (lf 103916332548252)) (node (lf 7986815079) (lf 1004423676336767044) (lf 7986815079) (lf 7986815079)) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 8855355973274968883224) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495245659191222340) (lf 1080976074177642572) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 8255348851) (lf 7453331363877431509012) (lf 8255348851) (lf 8255348851))) (node (node (lf 13758505099) (lf 10939105320) (lf 13758505099) (lf 13758505099)) (node (lf 1482805) (lf 8043699236229295472668) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 990889780731052082) (lf 2056315) (lf 2056315))) (node (node (lf 10268876933) (lf 981886984287633466) (lf 10268876933) (lf 10268876933)) (node (lf 8120705065) (lf 1117012562409111592) (lf 8120705065) (lf 8120705065)) (node (lf 1827023) (lf 1004411579963850794) (lf 1827023) (lf 1827023)) (lf 17249018097)) (node (node (lf 14832345237) (lf 702645107706527768) (lf 14832345237) (lf 14832345237)) (node (lf 680003) (lf 9297996781644673400884) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 1044957722653294666) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 107212047908880) (lf 2617368583) (lf 2617368583)) (node (lf 7046766601) (lf 927827290380107804) (lf 7046766601) (lf 7046766601)) (node (lf 131405532717255) (lf 8855419052257054507084) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 6936723459416915230756) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 98966985670700) (lf 9731956875) (lf 9731956875)) (node (lf 7852171285) (lf 136347495268392) (lf 7852171285) (lf 7852171285)) (node (lf 2040023) (lf 1004396186398179364) (lf 2040023) (lf 2040023)) (node (lf 14020102025499227619420) (lf 8560280145480326545468) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642887) (lf 138551552344128) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 981884780365135916) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 945860937054306354) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 1564827) (lf 918817891967893528) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511682) (lf 9298077846437966217268) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2056427) (lf 6051198663690790535176) (lf 2056427) (lf 2056427)) (lf 3490127))) (node (node (node (lf 79790579942186610048679940) (lf 109964250251288) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124898341) (lf 7527055294175667142684) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965201) (lf 1004393985495842824) (lf 7583965201) (lf 7583965201)) (node (lf 136905641205941) (lf 7453367401470543560740) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187977) (lf 819750800632234030) (lf 1187977) (lf 1187977)) (node (lf 1098977826827436180) (lf 927841584031383592) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 120410684874907) (lf 1004423674189283364) (lf 120410684874907) (lf 120410684874907)) (lf 1056891)) (node (node (lf 10805780617) (lf 1117010368419266646) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860077) (lf 112163608428588) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 990896933999181884) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 532513) (lf 783709902341521432) (lf 532513) (lf 532513)) (node (lf 13490512069) (lf 1080973873946427446) (lf 13490512069) (lf 13490512069)) (node (lf 138554573144292) (lf 6936741458422261956616) (lf 138554573144292) (lf 138554573144292)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 927825091357048856) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416439435) (lf 927853678659469376) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 738671708118220820) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 89620667170844) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 927827290380304412) (lf 1466419) (lf 1466419)) (node (lf 16443400341) (lf 1099000913752653832) (lf 16443400341) (lf 16443400341)) (node (lf 9150697582724241866934) (lf 8560136020396645777450) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 1116999922052169780) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362526745) (lf 136352864600104) (lf 4362526745) (lf 4362526745)) (node (lf 16980353243) (lf 990896932522786854) (lf 16980353243) (lf 16980353243)) (lf 9445859000902036996286)) (node (node (lf 10478164982626875818004) (lf 927851484065415184) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138551150149788) (lf 8043699246124900122670) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040927463) (lf 1099000917779185732) (lf 16040927463) (lf 16040927463)) (lf 3309875))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 9298086838244058185752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738507) (lf 981897981886939214) (lf 14832738507) (lf 14832738507)) (node (lf 8255332435) (lf 8560136008302017871892) (lf 8255332435) (lf 8255332435))) (node (node (lf 13758603409) (lf 13086752808) (lf 13758603409) (lf 13758603409)) (node (lf 7852171315) (lf 8043744272225569259548) (lf 7852171315) (lf 7852171315)) (node (lf 1540295949585891350) (lf 1004413777510744084) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980599027) (lf 7453367414664683094076) (lf 16980599027) (lf 16980599027))) (node (node (lf 6641530511650192507012) (lf 13423370304) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511308769137906745368) (lf 1135043453861691432) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 193522637176864) (lf 1004418177033715754) (lf 193522637176864) (lf 193522637176864)) (lf 3219847)) (node (node (lf 270351) (lf 702645109048705048) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 1116991671687970868) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 127556167467088) (lf 136904835915977) (lf 136904835915977)) (lf 3195205))) (node (node (node (lf 9597689991) (lf 1116999919636250640) (lf 9597689991) (lf 9597689991)) (node (lf 58827026571307) (lf 1116978477548240924) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998050958) (lf 9150666037728258162766) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681396) (lf 6936741473815424745508) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11745222795) (lf 13086752812) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 918829986595848232) (lf 64324987297813) (lf 64324987297813)) (node (lf 2039961) (lf 1004406082002976804) (lf 2039961) (lf 2039961)) (node (lf 16980599029) (lf 945863679390908484) (lf 16980599029) (lf 16980599029))) (node (node (lf 1677910037) (lf 113263120769102) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 109963645501484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1044940128856637490) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 1826967) (lf 1116976278524985368) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 9298140896832749518900) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 6936714436824497684488) (lf 16040943787) (lf 16040943787)) (lf 3277139))) (node (node (node (lf 9740061028098951421956) (lf 927848735823216664) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 61026049810471) (lf 900818891990007836) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470404365078690807826) (lf 860290892048072712) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549813) (lf 945846087204864036) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422724115) (lf 109962841055278) (lf 3422724115) (lf 3422724115)) (node (lf 3691405351) (lf 102258876825640) (lf 3691405351) (lf 3691405351)) (node (lf 9224371956933029675162) (lf 1099000915631702052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093889000144529899582)) (node (node (lf 6107144219) (lf 1117024662070427760) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 138551887888428) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778560549) (lf 1098983325056270396) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 303139) (lf 900818891721572376) (lf 303139) (lf 303139)) (node (lf 13490512009) (lf 109963645550650) (lf 13490512009) (lf 13490512009)) (node (lf 138554573095116) (lf 7305757404690416893960) (lf 138554573095116) (lf 138554573095116)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p28352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xef47b54f2f87723cba784c5271e110a3e1d6828e88c714dc231426d841609b2138c20b04e109be105826e87a70ee41e944fb8a6613ea214c3bd085110861de84209df7083477d445d8a6e117222dc53708b5118629b8460861b0eac186431187560c42189c3ab06250d8e1d4836286bb0ea41ae435b87520d6a120c209048108f6104823c848708241214273841609ca156c20d05590ac610682b089230efc248423b841208ea1f9c3bb07e5134e29a84d286170eac185430f87560c3a15ac20d05690abe10682ae856708341594275841609d21fac3bb07e90fc61dd83f087db0eec1f643ef87760fba212c3bd0849109e1de84269e0b183c78245038a66140a27fc53309fd13f629984fc8a0314cc2804ef9877a3be27e4c3bb1f913f862c68f5a9f2b082c7ca42ef8b1e0bba025c20700953d4e1068f528f970eac3e54fdf85463e1c09247698ffa20c43b4423f8b5e08fa7eecf8f07913f6e0808a968f371e6c41988270cc11fa640187e89fb33f543304fd78cc20f247eac22110593f4e07f8a969fa30a1c05582709f9f1d944164fcd8b5a169435a4fcb8bce17b42b84f2783263c9a7e4c06f0b5e0fd2071c20d0d8a1afc15a40df81c6037c01543c987620f227e3c563003e3db27e1c7310a7d26a623889a8941f3f0c50789d5063e2bd2507c335141d3f1636185270de93f0e50d8be906462c227e0c555043d3efe2c085ca8ee31eec3b84fb383ee3eca7dec1fd02f13eee362835c9f7316942e54fb78c1a182c2b84fb5875605341854f8d9f1a3ed44e9832113a13ed619c832715e53e3619d8325066e28325b3c5a50b8d2bee142826e8b2316447c64a97876200dc0918f8f0791285e57d8a1694e72d9c5528a9706d229ca7d9c7310a7e3e8e7af8f0096cf3e8c5b9836b16cd3ec6021809286bf0ea41af4bf18392074c0bc4afb97e20cd418f8afa97e32c4c1918bf09f5f07440ef8178942f285c4ef831d14493eb67d281f903a606ea7d5c01b01113ea603182409f4f16b42d4871e854708141514fa583f205e27d1c3750702301a7d0c6c506bd3d5e39a8f56941f283c18e8a1a9f3f163410f4f9d902e1d463fb87509f3700f40ba808e9f3308242d2823c86c30ea41b04f9787521b141b04f958bca02cc1394efd8aee16da30ac6190c2a15c25d3c57707911f0e77e87c31f2a2e8c19c8ba69f2b0c7c1938bbe8f873bf450489f9064227f2133c203013e099a111c207044508863fb87c28097164402582209f273cc409147658fee1d9210ec0450439088e02282229f23162437786829f1f1f143b3c7ad0ecd3e36025821e9e0f16bc7834f8b8b0216940664f898c0e1d221d7c725074607dc1c183ae9efb1cb423b854085df081c1778f7c9f0f3dfc3af4f85819a1ccc38f4f83877614dc29a83f49f030a3c05680e70849099604f82649eff20cc3cd4f7d809208827bdc11509213de63a687be878f00cc1e34f77877601a407383f4847f0824037828d047d108e05484229eeb14d40a9802b030a07924d4c47708d626a27b9c7af0f27210c3c94f718a82067c7b7c7fb0edb20ec3b640cd8d821afc2b840c9819200440664f6d841208fa7b5c0a908493c1e1048f069ed307040754f6782fe13b222fc53701ce117a7b2c0a9084d3d8e2c085d90bf13d862a08f5f8f6e200640188009ebb161c7adc045043d3d66021810500553d5e305871e9eab19cc37a4f538ca604541584f51859603fc0924f4f8af208627a6c07b1e971df43a6c8350e993d26362871e9e8f095410b4f458e7a1ef21e1c3b107853d0e01d80f7018d3d060cc81249e7f07fc16d827704350f2e1d883ca9e7b030c0d481af03c91f2e34e8159061d05c63e588330f7905ae0b8816b03c93cee2bd803707953ce6317862b0e3d3cde08081249e6b15f416f821a9e6707b40e3853f0ee6210c3fc4f318efe1d8e40d87629e5f011c1e94f2d88120242793c6c309fd024e05380c28123024c007809090531ab4359871e8e8b0ef42f280b308491cfe2ba874d0ea21cfc3a28829102e19842a685b6800b00140018f269e3f029c1428270820f04fc010810501f2030a082c107020a079278ec59b1e3e16dc3c2cf1d0f09117e30d845e9e5701b40154f29841a0b9c77d4f278c760a8a792c14d02f13c8e29b845e903b1bfc313884110862072790c8330f951f1e2c78f0e8e7b1cf43e34f1f800a00042cd822e9e3b20cc408478b90661e2a3e4c7c90f991f7e0a781e48e831d043ef4007800e000478dc59907b13c662db88138e7e204a3e4c73f0f911f763e7882f0fb93c5e2c3821e8f0f1e1c41a879c9e2b20d43c34f13840e087210fc207043d3c4641987849e1f081c111475981de17fe3ff815790421d620a9c15302ae00aa2fdc5ff0aae17ea786c15502a200aa785c14b029200aa784c6c3031613fa783c06f04813c16299841908bd07160e281c10d760d2436d8f038f4a210c41b4f0187460eba3a4c7ff0e92207c3124eff9dfe0cb418a832915f53bfe77f8bf1062e2c4a77fc31b06622bca77ecefd1dfe0ccc18d8a0c9dff3bf45f8831914493bf619683150656285a77dc1090c920ac277cc1870316109a77bc5750d52196a10bc1ff042d3bd677b8ef51cea0aec7554ef785a20ae41668e669deb0afc16a8e609de711dc4ce49a388e6268a778c32b065a22221e2c3b10789) (q (ReplayFast.packedGroup 6 0x2f52845cb4b13322a140f4861f177e0a641c0872f201203240698bd90882117a7b4ca851ed22efa844c2511d01421e3f787faa10b1eb4276503b9e02068c3b787b6a06b034c0754f69933207a481587b70ede1d6c1c2906901d63da45c980d30a3214445ec8bd5203e2f72810d03520764082841d04f0791420628a83811ec13bee0c486c503ca0d7c0dd80b501763bec37a4f7581763dd2830c17d20c141fe7868f52a0fb06140c3802aa0c30de4830507b83ca0c0c14750798fde1f5237cc1f51ff20344075875702ae1e4c3ff85410df21c941408be304b2096c5da8f9783123e5a77dcf0d1df541de0159075830a04bc0dd502583163c247e2849f03751d76393838320b1033e06780e7204a1d72839cb4b1ff22e4c81f8369176a06247cb80a70bce09c2806c731201941c634a871e9efb103c3acc60908a91936326871e886f182414042798e5a3df43ac87fb0ffe1e343e8881b04f210dc312862304aa15fc301821920d63bf2837c0491e1d403680683aea0db16dc835c8130ef940ae1c2902aa0d3034407550678a2e1c942a0506587022d2a831c17d20c31aec1a4505f8bb609ba3efc5350fbd4176393905b9e021b6c40787b0a0b307cc8045057826204a401550559e0a106407280e109fa122c015505383ee3d827fec17f02fa2f745da86c31ff941463979034a09f1e0c3e2504d8f261d5a825c1db02f1412635e840f09d9411e7868310a08b1b3c28150438d16051c2605041829a0c3a81fc0d1201140f602180c4a0133c0480480eaa077181c81ad013104a18927fec419032a140241fc771107d3fe67fe90350be23fe281cc1830d7a0d227fccffd206a0d945ea8ff907262efc39881f7200e1edc400854303ee401c3d8878d16962ed4239899905222e4c12d827a9ff32f5454285151ff140d61b28be30e4a2efc0fb900f17c63ff481a8bd5207226642368bd91ff214245ee8f0501ce0a4a81cd03517aa40de05f839ea06b2efc5f183652067144c7d9503188322f72817c14d062140b61ee85709ed33da40d1502b8e4e3c02814c18b0a0140462d783f29ffb40447fe80bf05394086302902117253ff65f08ffd20222efc3978365150a404c0f5900d150a11ac5ec85291ff2142c5ee86c3083214040ca8396a04f106428050258c0a2f62811c4890ae13ff68088be106ca2f8c391839f177e07dc78087b51036408c7b085050a122f740c58be30e460e6436786250a0218147fe502397c211dc05f8998a0432f6480fc41908bd40760fa86051fdf3fbc31241c58d761b6c0e288370f260a0280dc4c317b5406620c9017832a1b3c2804f4f8d723d3a80ac83d100214fa314d0130f6a206c311c6290df2188a809c1eb201540465ea8be106ca1cb42388bbf03ee403e803900d8f6e20042a1500b8e5e3c02804c75b0f6d1e3e3c787b4a00f1cc478050059ede068a7b0c7311ec23c02801c5f117c1400606e8f048c4f3fbc3134fff82fa068a7fec41917b13fee05480ca9ff30d947fa48258f7220927c5c03f1f153fbe7f785428eeb1dd42a04ff79eae02327facfb3177d3fce35d86da9fe315047f7c80110453fb62d28fa89fd7187c14e4fe9888e03227f3c80f0ff53f964008fc29fc71ae436d4f8d80923e2e2c38f0e9f031d1c3fc4f71815602cc7914f5780be01840f24f55825e00aa7a8c7251e9f14fc3bac7fb101e1b6a3a1c7430ee93cfe2c085c68eb311dc3ac8f7c9e7b071c405475d81d618943ae88249e6b183c2304f1f8076030c78dc01901112e9e2bd8fd695f716045b34a178e4a145c29f4847828a3cca422c1150ca60aca083c043020d210e0218f3c908307b47b8483b877a3e0241cc033174d1b063608f56906b082457d48339f1a285a418c2091f150f1e1d883c684cb174c132482f87663c6a415c0351e6920862be8f3e903f07fc7a74803806e3d423fbc7331ea91fc61058f1e85430814150421383fe084a140c3a705010f5e1d983d684630804118422d840208b2117c201045d08ae100822a846708041194283874e0a0a20ac3b5082908660ff8218842b07fc10a421b83fe086a152c20505491eee01b83c489030edc24043d987660f6223fc3b708fd1d563dd87548f731eec3dc475d8f761d720e3c803038d1dbe401876e8faf200c3eb47ad90061fc23adc8030eb500363d6800c8f071eb43c147538f5a1d4a3a1c7f70e851fd63fb87f48fc31fdc3f040a19042028240dc821103d1e5e41087968f1f20843c747e790621f9a407c83b10711fbe41d87ee8fa320ec3e847a790761e9a3c6c83b0f19202642188088e8f210c3a347ed90861fb23e9c8430fa51e9642187a4901b206c41547f390361fca3d1c81b0f451f3e41787ce8fb320d43ec47a1906a1e823bcc8330ef11cee419873a8fb720cc3ed46ff908e1bfa405c8450dfd202642086fe8aa7202c2a948079012154a3bcc8070aa51dde40785528eeb20342a941c78eee071a3b9c775038d1d563bc81c68e8f1dcc0e340a18eaa0282006c74700191d0e3a1800c8e771cec0064347874a0d1a1a4c3a50691104e1da8412882f0ed420b4411876a1042241c3b709053f461058fd09e4f14cc7934fc383ee3f0a7ddc3a91f753ea61048fa89f430ea47d0421d840e08727bec1f51ef9099e2e9826688470ef42114f7b8ca63dea7b2c3bd1ec93cee1d88f3a9ed7) (ReplayFast.packedGroup 6 0x426418e832313f942664e7831f15c9425e177802d06420c9457250959a4e012478785871a46424e84886a90059424638487170d690bbe8468d0505de0aec66842efa11a341417782bf1a4d0bbe8468d0505de0af465247c7807e1f1a846c3a907560abc1568b930ab219240098ca51e1e349c16f8cd0a1130eac1d68063047542061d286bb1011413e01c83c3209e085a326c6510c99084e01a8212a0ff19ac33d86148eb303543ac50778d0e05142605073806209442be82d51e9701f47a58218a0cb014c019807d20c73de41e24f2b83ca043c795503f832a1b3c27f4b4b8e4a2d2a06bc0d701b200aa0c2c187030a40e60428081005540d60be86bb068d40c639285090a813b9e283840f08ca3b9a816c1f508da40d2813c3cd096940961c6825b20c5408628b81a2a03b195c17c49ef88d627ba803c57f07914016087802a9eb33c3401582a9061d3136053820b1eb1310e626846b1885400e2358aae9ffb07b40bf850b200a14fa5aac1ed0a2e1dd2537ca6f1716142c53a4a6f8a12145c53749cb82b2134a0a1c5091395044e0a1814516a9043e089810f03c93fe639386b90a1a416a7fac3a9031207927f3c0e50c1e40fa7cbc18906c1291e5238509148112f60ea83d508b212f423d84fc9f03186c07384609ed30da412d90389df70d2477d8f009ec307dc7aac25b06d21af40c1900706923bee3d387b097c7029c5f040ef81de0f2a5f0c5db04e12f761c98f9697b707dc80349a5934a11b4621499f88ca11cc4cf45cf83123e8220cc5290d8610645ed85f309f6075424485eb205a11722e6c5cd0aaa173a2ffc0d303d211b483385ff01d504de396901c825b04b409b802a97b300ec0614bd5828a3e042a14bcb8b121a0a5dfc05304612ed62f18272972704241564b4b8a7e3f9c36c41c584b607123bac7250ee926661df83bd09f9247e28081d51e4520fe41f81a2923b010c06140ef8b6e033e40987be805b3fe448f891d01de3da45f08bcb019e26640fd802d177e2f6429b80dd16960e0c1b48be3176a1cd41d48efa819f033c5c98be2819f033c5f04b9397262f2e0778f6917c23fe448f891d17aa07ec0168bd901ba183c2308bcb07be02d405d9076805b03bc01684651fe92f565f0899917aa033c5f14bd593322f540e68bdd177d2f5601680ef1ed226642368bd908e62f547fc891f123a030405c8bbf1eaa2f760168be103ea401c3db880108da2f642398bd51e0a2f742848fc29eab07540728f5503752f865f08f61133203bc01684711feb02fc5ea4f6981de3da45c98ff49ed303bc7b48ff58a5a2f8a7b4cbbf01de141439381f720b61ae42908bdc97272efc1c18b4a95df00f47ab802a950b3d5c04440ef977e2a140778bd50a2a3da2077caef17c6400c5df8a8517262d2c1c080b7017a2bbc5f187311fea07ac016846b17962f6406e8ffd2076142c5ee80ef17b5406e28b8fb2a01b0e0481d4ff58a0a2efc5428f69a0ca3fd25c9c02d13322e4c848847317a93d8623b802c97b71b0c8134b9397c62bbe5428bbf029707ac81587b71002145c7e140ef923e24742858bdd0882063c22e83df0055033e0168473211900b601680cf03f63fe405f80f717aa03bc0a58be10e6a2bbc10e8b93204a42247094b93805a2bbc5df80cf01ee02ec05a891f123a06dc19a8a091e163e920a5c0cf01de00b405f8bd501e602ec05a8bbf169607ec7fc891f123a2e4c5ed8369176a0ea40c48fa103760424015814b0a0e2f742998f0920fe07920a5cdbd03ca052c786883297b72e4c01680cf017e2f545df80ef03f63fe46b890530a0e2f740c58f09093206ea5c9c02d019e02fc5ea8bbf01de1cc40fb80f30a0a149c2a08bdd0ff61ffc3e8881b086a1894206840f0c023c8c5ec40ef805a033c05f80f7177e2d2c7fc8be3070603ba37cc1f7201909e605f85fa819f2a140678bd5169607b48408bbe819f2a145a580cf07022efa0e1c58f0445033e54280cf03da2efc7b0850b17ba1cc42f8902117c1033e0678be281df17ec3188e031da62bbc10e82551cd9033e54281ed150a419c40287b920562efa016c99916963da40fa8bbf17262f54016818b03122f745da850706d23d82016cb9320e60eb45df86f91ed240c45a589991ff2247c48e802d17c21cd43088aef043a033c1b48bb50d8a0d841af86f5014e19240638fcb0026010c15881bb0d36074438f40cf83ea401c73687b70c621d6c769825501dd00b65c98bd520e63da48188bbf0e621be44cc81f516963fe406781c306d22ed4362836104b2029c14480c7005a010c0dd81d103f228245e58279203a141c5ec8bdd08c23c241ea83db08f62f6c0a28543097a1ed63f387fc838726647b4903103ea41cc5df873117262f540678ff91ae2401c7b090590f661ed428381c301a61f9c40d8bdd17b21894784861b08c21bec23d848507aa406a848c5f11fd62f82839cf6920622efc398899903ea41cc14c503f87be1182812c50717ba14cc81246f98df22efa5c9c29d0be240c237ccf6920621cc44cc81f516963fe4282852f0a4e3d842a083690ffe2ed40ab86f903121b141b080eb172609ac13480d3084e117c5ec5031969626645f18bbf03e61c9c1c1903f20122e4c0698bd908be3d84289850920622f52845ce151bca09246f84f699ed22f8c8458be1211f17c4064508d8be2))) (q (q (ReplayFast.packedGroup 6 0x12a869c031219d42b61d483ab1fa7042415a4d45974a357c6708fd31a89426630f85b49f3317647b54d45a1ae3e6466c815d027235127e9c6a1211231c486b803319b219e41e48cfd0f8218ec1774d6b8e121c5c695c6790d692e966af8d2b1ad63f4c26f8d5f1a1a42242058ba4a12742645704fd387561f0c6af8ce121a633640ae8fd3095632826b5ccf9212633f26a2cfd3194134ae6af8d0d1a5635ac6d48d83076200e48448d45190d35ae1d583ad21c635ac6e99091215a057411d9089009a41cc64c50ad87561f0a855c03921be08626bdc05500f935ae01c83b30e121c5c35a802d211235143548c9c9a8b095410c8781044220e269ac03502ca09447a54d2b8cae357c8728d2b21ce34d48568d6b216635126b5d0e9215635ea69ac6571a56357c68690b31a6a343487490ab1ad543a61d483ab06862eac5d08bad06420c7c01684e113f5439e87390891931439e872825321b543966868d8321c73664867859907560954018805504321e043be8751102601f42db815d0d421f0a870c5670d05357e1d482b721a6357c6708d4d21c20b046ce909d1acd357e15b90d31abe42dc66c50ab8dde42aa85bc2b707520afc15c8cfd213a33726afc2b705aa0aec695d0d31ac6357c6958255211231ea695cd2b007242da695c3a9216634ac13b909d1a91438667082c91a99437e3be90dd90264282856c03904aa42b41e450d787520eac1d690d70475436e01c90d9a106086286bc01b056a158411e50d580aa059403e50d387520eac1d682af055a158400d8242a15f0ea41d58d9d215e3532867d0891905432668683ab075a08ec11e9089009a00642af8c8719161094224882ea18334341d583ad0b2616641218063190d42de8418216a16b157c12150ad8062166402a83ad0f8a1efc3a98813053701ec14d85b4a15300c4164881e9a2f012c68b83ad0756155411e506ba0d616d2853ccd1009541b62e984149f330eac4194d1b89ce2ada68bc04b1a36345a693c57920da207a691c4db1065071e06a81c69a3f03fc16390a89a370eac1d6800f0475345e1e983ab1a27136c26e88329a1b0eac1d68d098b5e01bc1214cd187560eb47cc4ca584aa00d41698165215131d62af80190485110e2ec8f648097110c652804b095234325cac6d30cc5031604580190189012e63a8d1f009610cc68b404b9fc2334401c857f088632945ca804b056e0f2c3e287c10f06203410c821b216a34241768d27066e433a63acfe119a2012c15b8c751a4634342bf803904361e0411083cb1a46343468d8d17088632942168d13008606dc7fd4d23888612bc6524d1b88863294856842b18ea3f84668804b056e15fc01c821b1a0b1e0411083ca972f13bc7b2482b80ca0fca256c09f0ba6105a221cd1b172e347c221877f101a012c15b8fe119a200d43c08765024612b4682882b1a4d34165ca804b056e3414853482b972e128c68f45738c6a120a256cfe119a22e5c68f857f0afa34342568d26888731d47f08cd1006a07fc02582b7043620ac2b9857f0af2349c6868d2321a6110c8644c75875242d468486f303720e725cbcfe119a200d402582b7075a31d4693857d216e086414982950c6203dc5cb8d22a16f31d46938d051fc233442be8d1b006a012c15b87810efe1d9440690b698eb346c7f08cd1006a012c15b90c318ea430468690d30f021d940b28122a1a731d47f08cd1006a012c15b90d321aa094410950d59fc233442bc8d23216a342437784450c6217ea869cfe119a2012c15b90d0a183430c63a8fe119a200d402582b70afe43043c090d184a20862861c3ad217143067f08cd11a3600d402582b70eca04940ce8d090dde430a7c9cf93043542de09286630da6430a378c1b907521bc41ce4d0186f22d72603c77f101a19725cbc25518e92e565cb8fe119a243046918253159527de1d583ad172a0c9c4fb4b97a182348c02583a90e121c5c1d690b52166342468090b7194a0bb469386b50d52301c12d8b96a16f0eb485c90b6a19f341433050b7a182348c7f08cd118ea095408b81dd039e05e485b50c383320ea40ce839d1a11341631d90c31a09346e08080ff1a363414866c3a90756432e08a86530569432620390c780820f4a862c58508063cba861c3a9075618d431c82b5022a346a860c3ad212d42fe22283d2a16b3f846688277216942f6617832717dd42ee2c7821ea17303dc14950b782ca274a85acd0121670ea41d6905ea163048c7e78660a15f192415750ad895e3432855c3a9073142a60918f31103d429601a90a382463cc410c50a18b323bf2803c039200d426e502850914152e961d58ba513fe0c7c5dc508da12a0862177c80d0cc1012e0258d05211a0bba84ac661171f20343bf404b809633441d482ef058e0b046528d09168706d41cb42ef87560eb41778b8f07522e845a1825b20be3402025c1c3214a34140258d0d21420bbc1d58d27212a329484d803721462e8c31d82a30f3e3dfc3b288270246429e19c8660a14b0ea41d582af055a15640098f0ea14742341658d04a12b349c1d483ab1726425415f8d04a143428c693857d0af64282851d0a30ae6088a851ccd10afe129c68650a199a2012c686509f8c76198284ec6ef0731426e1d483ab01fa03fc1568d04a12f18c414a429b81d2187c14d42ef85de426426f9096a133) (ReplayFast.packedGroup 6 0x32841708cdd17261f0440686630da61b5467a8447191d2e4e2b3855919e218e415b83b1079610ac5c98663181b1b4c6474b93904e010c1378cd50e22075c5a785d319d202a422184ff036e032a5a7c04b04021de42cd8cf90c6217e23b5d0cd07520eac1568b93055e004c01086490ed60ea4606476b99fa33c46708ca1006e18d40e781d719ba0b743b58c8f088e33d40dd86d5033a2a1a3b5c7110e121b4c37a8663088e20b4065876503323cda2a4c165152d0d1e03b83470aea15ec6cc8f5d19c10d1e03b90cd07520eac1a385770ed6192415a82af05ca0b9c07e8cf10a9232823b5ccfd1eba374a2a4c0370aee151c2a4804b04020ea41d58649056a0abc00d82b705c60b9466e8cf9216633543b5875f0fb6120424184b709ca2e94674809f0e76014c02e8c7119ca168c20083f28ed704940ce84a319e90d1e14f8ce1215e0b946ce4077853e012c03b857f0afa42bc6ce82b705c60b9c8598d67196e34c4122803518da09dc10987810eca04940ce84a31b2901de03b8d448537004c01080c684c7006406340c58076031203bc29b04c6012c1228b4f00960914074829b0072098c16982190f021dfc3b28751101a01dc1a3804b007203a412282d304321e043a8807704421d943b583ca98db03f46e5476b88560b4c01c80f7219a0ea41d58c93193a04043248125056a066431bc0130042032a1a3d0cd07520eac07b8c93020218e479b81230cc2198c0b1832706720d1c1bc8be4868f195c866829f07520eac193833917ca05f425a850503461dac3d28347206a18dc3314b4f81d2012c07b8c6d1683014c864429b84c632dc6a280e9053e0a6c01a804b048a08643c0875100ee03dc641407780a6059403b429b856e0b7c85742638536433402583a907563ca48568b930c6a159c15b82e1191636646c88d9d1ace09bc1db82451a6209dc10a877b0f021dfc3a8880d2186320c0188263075a18c414c42638096014c78883a9075603a403b8b4104c60c7c19c8b4f06da1972131c04b04020ea41d58b5116ba08a413187789683012c1d6822b063e2d02686cb9d0431323e2ac85670bf909be1d483ad04dd322e1d583a917260adc63cc03921b22e76122804a8537012c1d483ab04920a6c01c8b9d17260adc63c4c758d5219825cec29b18ea00e41d8804b0b3609245ce8c6d00a620e43de87c50f7e3c443c188130462207c18d8efc973b00e4025859b04920f243df8813173a16d263ac29b18ea321e01c804b049231e6841881e98eb43341d483ab056e0b7c16c82af0c9235fc606c3990de612d214dc29f07520eac14d82b7172642bc16f8cb6853743346c883b70096166c124820107520eac1d6829b055a2e4c15780fd004232dc31a8567006a09d440f8d310ef61f6c3bc84830ba613946c38ba58882110a14dc04b04920a6c40f8215006a32dc85982e121c50a6e14d90c319052e7630f83ad01ee0a6214dc77d10261e043a8804b0b3609241d6805300620a6a410c59900aa16d403d846f07b1012e41084450095078603d8f9d0b69012e0259089173a2e940258c751f8207842bc8821085634341e587bd1e4230346438c790882322c647809f0ba632662258414981b1f143c1804b173a3f040f08579041e429c12a8d5f103d2e960258c751f8207842bc820f214e20842158d0d1b0634c48448c830882357c12a8d871b1a207c04f85d3089643bc3bd4b9d9f82012c01c8031219e111441041e180964224853804b1a1a36a47e0820f10421c441d4871b03c2075c1d68c9900622e9422284470882357c6cc850108c636d46df840b21be112c5ce8c3f182e30343e281f70f063d5410d4ba59f82083c8538821088a2e9286fcfc10062208421583ca9f833f0486f90eb1042439487650f18b3216d2877cf21082943ae87588211f8243b62228ce08f931f2420a4fc19f82012a875d0a7009643ac7e08cf8a1d7012c7e083ad00960eac11e823b0b2601342bb8821085642241e58c710f7e204c3e287530756095c85a807d1dfa0ce457950e98202048a668cd05043120860258cd11041439601c803318e1372e08083a90756433415a86491b95435e07f810119b2433467850d385aa0862864c03307923de403d482180963f0441050c18926140285ac25700661f143df8753102601f41938efc9f830eac1d6823b001e0eac1d68fc10479345e2af85fc98eb0ea41d583ad04de31d413648219a2e20845d2cba50af215dc6704ba59b3215fc67c48219a2e012c4109089174935161d68292974b34346d48d9903c20eac1d6823b047a00642af82951e6a10946df840b1b6a112c2168c309043012c68b8d451abe42d48698d5f1a8a2e9441090da98ff187c2fc4c7b84420f22410c039076207fc1d483ab075a095411d823d2112435c860800f003215542af8c7b04ea18ec63c88210ef61cf43bc85d3219120861d483ad04ea31e44108c7f0bfa0e5406550d39a2e012c872804b1a2e43a48698218a1d31df4409804b1a1a345c6c185990d5216da873c5550abe17e285ac04b1a2e35145d28d5f07560eb485a803907921f143c1821904aa08f484485550abe327433f85fca16b345c0258d9d0b1219fc85a90e584aa433a85ac04b1a1a345c6c18599216a1df440985b50c3e17ea85ac3ab075a08640188c830bfa018c85a50e39a6209dc6b350dfa112)) (q (ReplayFast.packedGroup 6 0x2e4c66549b98a6614dc5028a030a16141c4dc8a01072617c44fd8a070d7a260e302846b10391966383871518f21ad46ea8dcf0a66260c5238a0b0a1219645024a0b94160cc44f049839b9e1c1c38a8c790d6a320c299814303a2076429b85090a0e291c51f8a3b0e5204f40dd80bf06ca260c513846d03ea034c8044c839b9e14cc0a187070e2a31e435a81df0a6a22145218a410a2628d409e84e3204e28847bd8321061e284a63ccdcf0a6631e46418c87191719fc0a1c1430a16145c5214c8798f2320c6e781d103b2321c09e81ba990f077c38a8533072a0b8c1878c871426288419086791481321e2998509144e28641908679148d320e6e781d103b214cc50285090a16282c4dc84ab0dde06ea63ccc7919f60b4c2558cca98f30adc0e14c71843a33ea636cb571b6d10de06a8436981b2e8425a4b9385aa2e4c67d4b4f87fe2d3a5f3cf8f023d2f962168dc08217042c2484ba1877e3dea5ccc03f1f3d2e5e16f82189727163483742e98b1a0ba48374b578a6614dc2114b4f80ca0fba36ec7250db92d0e367819506c12aae39386b920b529e60379010938b400c5554143828627124fbc7351e91272e07f863b0596048c7c382a48fc3033c2da4787868209ca3bbc05d045d1dce1428f6c8ed7168c1f846f18d8613ea287c5db0bf913be2ed85f889630a145f0444f8bb210921d0c55f1ed90d1e2f2842684eb0e4c159426f8b3201541ec42278b3216da050c767024501de34e89ca800b001403b844f04ea09bc1a380a105820b1c65940a1868e15fc01c80a11966343407f877b0f021f6c3b28221024a0f2c24b84a31ae60e846bb40a1868e012c11382ff0141089e01c857f1a1a1e043b2877b0f161e0c1a38227216632a413b834304ce32f438881d7092e128c27f8ba4844f19fc7bf83b1075a03fc092819d0946125c6e28641054a0a8c1a1837906d635041138b98868f15fc01c8cad1a920b6468687810eca13bc0ce84a31ab502861d481cf03ae0eac050426f84de0d1a050c0a117422e8c0dd852d06da2ea21a3c57f18f10a861bc866284eb113c002807705420bdc13784b10efe20343c087650afe00e41d483ab04ea0e5c1cc81990da6049409380ff02ba358c3e186a10cc90a861d482a1056e4272150c57f007212c43c0822107960a843788cc50862098465e42a1807212c43c0876521660ea415084ef03320d1c1cb44ef824a040424b8d56896315fc01c8d0c854303fc2bf803900961dec3c08f7f0eca088409283cb05fe091415082a28743143c11442a18c8203fc02583a105421c440eb83ab092e128c27f8dc51a7a143c12d8b5684eb09bc1d68275212e3322137c26f195a0b7c6b1444f800a01dc0258d4d196e0bfc02583ad089e091c85c8c82889f00d416380ff0886367424b84a31b22365432082a30f3e1d943f08125045206742738d6704c2361a221c57d0c7608641518f7f0ef50e861d0877b0432151c2a282a30f0e08b21d0cf111efe1daa15cc1eb207509d62bf8c8684df0b241638ccc84c31bbc11942298206190424141c7838e202a113c04b04020ea41d68229044e1ddc39d85d1012a09d2119c589088206062ec85fc82c70db45a3400580ee0014670415f887e2e5a04bc38516d1015e100809700ae0032050c3a907562e845d1836b14f1001666c804b05fe1c440eb80050a8e15ec67e90b319aa42dc050815f02c6328424f8cf10962040c6458cf509fe0a8c221879f19d21f84273848282c703fc01b81231f0e0a8a0afd0b319aa012c17f83a90756057419c89f717ca096c5a840a1a16633541d480a1068633743778399073a0bb40cc8ca101fe00dc7ef40a187520eac5d0867917cd001666c80a1194200141d482b705722d0c66e400599420014081849919e100166508ced000a057c2558cfc82bf012c17f863b05461e7c7bf87e10442209c1e5815f086610b42418cf519d233c42778ba4800b43942558cfd181a012c17f863b000a3dfc41386610d5233e420481750121057e331850d094a33d2050ccd900960bfc07f8037057a09bc6788c0d0142048c3af8f7f054618ec24b8cfc81430af401b80ff00960bfc0b1815f02ca31c401d8181169e33b41ff8ce500ba02820c0c04d00ca339467680a1809616741d8820107420f243de873d1e223dfc39d83d904660a840c0844b089e098405087728ed708b42a682a2868f19fc1ce426f857a00dc07f804b05fe1904151879f0fc2088424183cb09ca10ac676842d088633a203bc3a9075601dc1a38fe119c21dac15b826f19fa0b9c32482e319420ad4636801300422e4c0618c0d809603a407b8c7100a6092c8644b938b12328401b81cf03ae06640dd81250dda111c3b187c1079617f467685d9085a33a25a7c15d02ca022c638426f80ee3f8413790b319a909be03b8fe119c20d1c3b5826f07520eac15a80fd219a33c431c8c8b00ee43347f08cf10c720d1c3b582b719c209bc8568ca107520eac15a801301fa008401b8b93174a139424187e30ece2d3a5c9cce917261f0479d842d19d92e4e01b8763169f04940cc80ca84df43346788639056e0ec42b3855904de33545c98c8b181a198c41387db090613947b28ce90ba62d3a606d0cd19e218e42b3826f19aa3034645c42b088e110467a8ce9013e174c27384830fba105a5c9d0cd19e218e415b800321ae) (ReplayFast.packedGroup 6 0xa440634ced99d214cc5d28cbf076a15e40ff8c79007210b41e587bd0f8a1de43c185d10ba632ac053827319ea086416482db19da32ba67ac2490fe2329a214c5330a6e02a42144cf18a6614dc21d842299db0d2c65a4ce98a6a14cc31c863b19862e846574c618c72370a561cc611585339602290ba8ee3331c2178cbe8dff1dc437f40cf819e3bf2670c6390cc13376010813e98c3142c6304cd989ba023266ac109027d332e2258a3e85430dc41504cc98b36014c127822e998b15e47a34cbd8aee0f2a65bc5db04e532ce17f8d0e995b166c2cc8ca199a63f246734c9b8492093c6518b9918dd31e629a85370b3616646538fc9197531b62998537089630fa5a7c5350a6e2d3a634c44b19dd2f9629a85370b361664275cd0f1f923612274c4eb09d23cf2540c063011d27ee29a85371a523f246d6410b8a6a14cc085475582120aca3a0c5350a6e166c2cc8d211f92369a31ec6ef1af115462ed85f688a71cb47f7444d998632bc173c4e7045105861a18266823f192408482e70565026e0098faa80af1764214400d9b822a046cd85510956332c01b84a31b9e2f941e287bd0fb63c8424b8dc9020200345c98db709ce112c241854f082100363a08dab0f7a1f6c79087c5023e114c0a285510956332c2518dcf17ca125c6e4810118d2120c2a7863f0c7a13043f587e9001a36dc208844d0a72202a006c5370a6a3f246928201023e114c0a28a811b3615442558ccb006e125c6e48101076231a452389fb1a8e0ffc02b8c9b02c2014c3aa809b00191d062a884a31b9e125c6508dc888a714cc6368a811b3615442558ccb006e128c6e78be5092e372408084e708fe1d042294c718a66111c376853098db2e946db4be59502366c215843118d92a062538550947f01742ce83d88aa328fc6cd855108562d5c5f28db6947f37042a8842b0a6614dc2118db7085e12846e745518aa2366c2508dcf092a37242228dc10a6614dc2118db709ce14cc29b8c51089636ac1fb8c348aa337542a88037199612646e48639000615ec2998537094a373c1e187bd0fb6120c2738db70882108a2a8cdd50af60f2c3e0880d18f218e4540855118e219822a8cdd518f22a0408b847b147e0f0425a82d70aa128de21e8b568aa3141429a811f02ba1a8431c857b07961ef43ed81010902138c0a287c1101a1f143b38f21076231a42998f370cc606640bf86d30e4214c40b28c9b07fe37046d58a3708963ccc04c8059082a15440064ca980b21cea540cc79147e2a04650c4e7172636da63ccdd50af60f2c3e0880d0f7a3dfc08f85350a6637241df8f7b1ac231e431d857b0596327607f8661064e0a8a51fcdd50af60f2c3e0880d0f8a1d9c29a8533147e37241df8f7b1ac218ec2498dcf0932332c1658c879006145c3314a3f9baa15ec1e587bd0fb618e42418101199628fc2528dce9503373c2528cca947f37542bd83cb0f7a1f6c31c84830202332c3e0880d0f8a1e0c08f8a3f0cc6198436a8d7d05d233ec19d8218947f15ec1e587bd0fb618e42418101147e332a519c6a109c51f8e0328f828cb314d429b8c86823f28cc08f84a71b35047e5198b931b6e125c25584a31b92332c6e78101006e10c4273811f0796151c2bf848319f61f8c10e8767056e048a08fca33092e37245c98db70946373c27384ab199600dc080865909be1ef43e287db0ece120c091811f0c6a0adc0ce8f911af928ce5408dcf094a2a046e7849319962a046e784a11b362e4c6db8dc902022f945194c938aaa345a519ca811b9e12846cd8037088e37542998a331e7606643e285310ece1bcc09182dd1af92a0632c8c9d1502366c2c584dd1e5d2a0664e8505172636dc32c8533078210c46498139026a3284540850b17a1328651f8dd4993b14146ea8659085611146cd857b192604e410e8cfb00720f2c3e0880d147e196409c8135172636dc2998c9d1ac2280c6e4863909ce198c28b8a82993b18ec33186d30daa0e7c6be4c939b36375429a8533199612d401b8f3b077e3dec3e28d610ece03fc1658122990f01941fd83ee947f0b541688a3e98e30adc16f8c70990703a41494c798932332a5f3c0a10f892e4e2998ba4948f14cc29b80b30bca10a2521c649056528fe6be82e919f51af63b184538f820f12228c4bb0972114c2288f3c8cb319642528ccb094637542498dc9020212846cd80370d7a10ac79d87c50ece0b5c0914a3d8032030a116c31b045928de21e8db69467129425084930946332c6cd8dc91baa00dc79d810117cd1af629986590d7a1b4c2988199094a128424984a31996366c6e48dd5006e15ec0808fdd023d282e232846b146d2826519847114791af635e84a50cb11af6299853714122d5c6db86bd148628fc2078a3a8d7b332c32c86ed0de637546be82dd1baa196425084931b36372401b857b020218e435e4a09888e1962502c5332135280e29a8533174127ee29a85330a6e0fb41f7855f003210a24edc50b146926e612390648d7b048c7e786628cb3373c38787070e2a14cc63c86b50cb21bd44dc83950d7a271e520850b13911af66e7870718f2196438789b90dea0e541c88dd518d214cc39486a30d7a288419b89da8d7b14dc2858507138626f44e086bd0be2260c4e349b998f21c3c38386590dea1c5435a8dd51b9e31a44fd8a090d461ca44dc49fb85ae)))) (q (q (q (ReplayFast.packedGroup 6 0x42c5198d0f096615dc1e487bd0fb63c843f18d1d0e823194214809d16ae345204ec5330a6e139c218847f0906314461a854f0c7e137426d8417146a316404e81f10e521142214c10b1466343c259857707921ef43ed8f210fc634743a0842b0882345427384830a9e10a42084a338fc6347425384a11a42045c0858d19146633c468a4a338a6614dc22584e7085e30fc8138c508fc71f8c24a8d0e8fc715dc25983c90f8220343e287670a6a14cc1df8f7b1a0e124c24b8d211a520b2c31d8c868f8f057451947418a6a14cc08080ff1a3a2e84683473f8042004c06144b380723f846694429889634621dbc58f0fc50bb601790d48217042c7f085350a6e3282085c5b309661134085849918f1042e0858d17006215e40ff8549076e1d044fd863905da344421487790f8d10a62e884291ac23682176c74113f618e41db84b30b661134021857903fe042c68b85490e1e1c1c29a85330a6e3f245d28d151a6e1de42e885d31a06029c13982ed0f02088441c84eb095e162c22285fd01960e4c37a42ed8216345c01885791a8e33f416d873f06960bb269bc10b1a2e00c42bc87c78ef60b546a3474189662f92275c5350a6e13aa259c4b30216329468b44b3820203fc6ad8c790ca61cfa176c5350a6e1d02085cb4f021615242d98d671a6e35b43e38ce70af212cc15b82ed089a00d46b944b380762d3c688806301ee02240468d371ada042c259856109c23e426b9c25320d608623e3c2eb0f8d34de5a78d1100c6042c25985610abe15542d9803b1eb603dc67380890af2057468885530fe200d46ad82d91a6e09dc7c94d678c3e357e07b829c9ab714d429980fd0202124463c4d3d836a2472085c4b30ac627ec69e8b4f021534f629a85330c7218ec63c8f7b0e7d042e69e8ce703fe34444fd8575096615842af85490b66356c6af844d021610a463c8da1076e1de46b0c5d30fe234da6afcd3d19ce27ec2ba803505be1aa4129908c9ab7209c2ba82d518e934f625985550fc700fc10f44b38fc612cc656cfe119cd12ce2d984b305a60b54656844c8967356c39f82530af207fc5018c79076e1f8c2a487070e2a16cc6af8d371ac236146788da10ba634f422684b313f61ad43548639005a1de4170877b1ada09dc10a4d6184a615e401c82190f02088401c85790fc614cc29b83cb0856108c6b04d5f9ab61cfc12985790fc6344403182090b66357c226803d0212029c01583b91b0a00e410c878104420f2c5238d619b4210b46d14d5f8fc6094c2bc803504321e041108d3d0792361269ecd5b0e7e280c63c87e31a7a129c31c89fa9a7b0ee41298579006a08643bf880d0ef607fc5018c79076e344410485490ef217442c585710c9234f26adc7e31a22018c0ef8715053e0c3c12047879efe08143bc82a50ba21e1a6abc03b1a6303dc0464cad895627ea39fc5350a6e1cfa2a4c5990b3616cc69889fb0aa616642cd8d3113f6152415b82d3038632b2698c54905aa34c26a6c4a90899352629a853707ee0fb26a3c255043135065c782189a633f846564d0d8ce60e7a685c74d0ec133d601a81228e8335b47e48d0a8e7f35447e48d068a93166c2cc8d3114061d0468b873f005e31e4080854898f314d429b8d1d1f92369239fc73f17cb16cc2a9473f8b661cfc686844c8e7f166c2cc89fb0d521d0468b8257005e05942a4800b0e7e01f23a0c59b0b3215142a687070a6a1c542d98d0d18f2350467a874113f61ad435484e3080a3f5c5f247419a62343463c84a717ca280c2cc8b4f1b4a350408085450a9a0f243de87c50fb61d9c24181250946142c3a04cf59a62280c2cc8b4f1b4a343463c8d410202166c2a2815d02461d8c3b287c1105a351c4fd84a719e9351e2a2854d18e935067f08035195934c62cd85990b26077c38a830f1a1a31e46988d111a8200bc7d48c889a83166c2cc8d0d18f234c468881df0e2a0c3c2c98fa91a1a31e42cc859b1a62354407f8d170a9305942cc859b0a8a15342a4812317ca1d94253882d1a7b31d44fd4d318b3615142c985350a6e3f241f68b4f1a0e31dc1fb80ff02ca2a5c5f24d178a6a14dc6448fc918ed34362558fe1195a166c2cc85450a9a27ec35484a917ca00e47eb4cfd84aa42a267ac3c917c933b61178f110e9532b629a8537195933a605382709937176c3f84c9981ee02223b8c0531e95154e255844d9fc2003465185790aa6129c65c803907921f143c18771089a201e12982188ee3003463c8fe1194615e42a984a7197200e41e487bf10261a8412985b6889b14cc5d28cbf094e32e42bc803907921ef43ed8771088e331c226842b0f821fcc3e28783100e094c10b444d8c8e19242264807856e16247c88683196a1b4c1608387195e146c50184e719851dc62bc84a7197200e41e487bf10261f143c187bd1e4216242998ba5197e31e429a85370ee2153c31a8cf51956027c660842d082a112c65d8fc9194e326c77e821704321a8413b82b71f2232d23e7c58b008e42fa3b8c533174a32fc1da857903fe31e43de87bf0ef2204c2e98cf51955154e6678ce90a662e9465f83b5001a3f84651857903fe31e46608ced1972162c023844507a633f4403855310261f3c67a8cab013e32fc25083f70ee2326465d4cf58af231e42ed8cf5213217e267ec533174a32fc2e885d31956029c13885f919f7) (ReplayFast.packedGroup 6 0xce44384c239232254c1998874983f308c2358471183d256e232895aa00b1c6c38c871300e2134c1df90049edf029405181e4931f3dbc4c784651319435e03483f082573c2c095802aa1ab06a40655009a012138a867c00f0032032a809c67f202543364a18465128d430e81290bf9e063fca5e8c5130a122f42799c50b02fe3cca85dc7e90f6d024e02280928cdb19b485cc70d0e0a111c37a50b790ea0c9c49250af888a102a1b3c367159142b600e83f0825704ac0bc50ab83ea11b42a150a98ac2159c30e50a7865600b281ac67f206929965328a6306d62d12532c37d06ce2992851c30f061a05547b6509d832209c284dc043027d321e2ea85f696b706241c782a706bd23c6104820d0619177e2ef8ce88ed317542fc466f80623d3466246178c2e321a0b4c76902d1195618f8b5a87170e2c53344878e1a1c4c243866f0ca921ae10683bf0ca615c2434c86910d615c2477c8ef11e215c284cc1ad019542263929088a11b148c28050898a2614ea29ec1ed0a7a1fec3b68c64a10b02ac13850799b9e41e46e950838a06074c2695015a02a3fca5bccb7908ca2dda835c5272051419e39485429edf11cc6c341e783ce1c8428b90150db9317e7b78c5ea0b7051c25f5049888e17ea81dc7291675345e68b8e851c3e0b2c7324bfd86720c7c5fe4cfd83f633f281ac52d0de93ffe0e9831298bf07b41ba8ffe98b7317c2328c5aa0571cb42a150218e5a14ea809c3950de93e3e02a8f8f21e14046082815a8c4f1cb4313500d81ba02940548cfd1fbe1172804c49909a5400e0ac83108eef16743bb483f82fe20fc7f14e2f88ca2c9a0d3c34b05ed06960d281bd034d1bfe37f8e2e987328a460a833918713eae19d8a2295f32774588831f15f130a60528faa9847308c2328c289ff706541b14f7980de3db203fcf7900fd1e162cd8cc90f0a16d24d8c9b108ca26b27efc06d09960fca676c59d19da01ea7ebc0110032023a7e7c1f10a8528f60078a3c9f83003c7ce4fab8356030a7c3c0431f0d3e7605281ab01953d260088f4886a30d441394f9382120ac27c8c1b901913e3e7ce807a9f0f06d409f802101853df608784909ef704e417d476b80663dea200c40100ca1daa7bdc07b16d33de41e3437386e60dfc1b38b6886e72d741b98b749eab029c0634f4b97122d841b68b6c9e9300640454f4786c23e5c0c880ca8fc31f841e54f3d962a0e345284f2f81fe3162784cad914920e14565450d8e4e14325eac1f117a931d62ba8c7488870b242214d1f806a347a69ac2d31a6904de23781369c5f07b4810483b875a20ea6b0c59f1ac134560888d14910707b44414c658a1631926a3c5791a8d375607b8bd888a300d422849f7875227da6e9c0d51ef9373e0c190489b9715fc6d44dc98702404a662c031198937161bc90349b8307ac8154dbf83da419a41cc3b11071099610182649b6f00fc78b4db581ba3cd26d5c5331e11349604e8d249b5300e41e54d9d9b3a36a449e836b116536a61b6838511353676496895506f2227a6cdc20d041636661cc839f1b2b06241b14d918aee0f1a6c6c04708763fea6c3c46d1645360e03283ff1f35201e2bb8039100d35fe2c186b108123ee26bec59f0b421c7a3b9c5a50ee516162c28f2e9aef14842428d73831613fa6b3c7130e1a19547db4d618baa16042b84d5b8b4e0fc26a5c06903c934de0fd80d903c934662cd822e9a2f345c16382df1d71345e72782c91c5d34560ec81d71a0719341594cfd8a6e03740f24ca184120eec2d780cc9107142c29f48819102220c2b84c878c2615c263cc1ed0e624032636c0a704e5143628686b91fc63fe441e81bd210931960bf8c64834307b40d04c6983ea11b48184c6583da068a62cc63b05452f962998aad0a2e312a55fc2df0596336a55ac5350a662ad42838abe9477142451d4a3387960f1c01c8c728fe7040407f8d588fc714d4299864709210ede2d983b70aa510463248682876f10447f084a719c600d424b8d93020215e41db809d021614cc5d28d890fc63214169857321451f8e6c784971b260f542d980730816128c63684e71b2d18fe0da8fb0876f104431f84a7076e095c642463f8822094c2538ce285d7040432082bd152e0c8c15142238b1e0bac11144118aee125c2088be5006e0f243e2878319ca33cc129845185a60862208c5b30aa600dc085857707921ef43ed8f21020233942288411094633da208c533174a33ac27384310906153c634841088a3339431f825308a115ce0ae842888a300dc2bb83c90f7e204c3e087f30f8a1e0c3b387bd0fb6152429985b70b6a1a8430f8ba50b1215cc3f184510c921a0c36986ed05a633ac67b847f09ce10c428d47e38b123e4437787418ace17da2b9c533174a04040928219033233ac6388cf708fe139c2b98f908c7f16cc2a982b7021615dc1e0809d07aa16cc0808a9702ba18fc214840a8c7f14d433c84e2885300ec21444b38e523ff223fccf7033a337a228c45119b60b646a54451858e0b0c66f442980c6326220bc28504d902762288d290b6602742268fe119a6105c2bc8429021511462d9809d0aa510a612986a9215612a4687441789560b54694409d9466343c259857707921f0440687c50ece1f8c68e809d1a42128c694841705ae18e42998f370cc606643698530882f02742238d20813b)) (q (ReplayFast.packedGroup 6 0x3342f385710e6a183c2f880dd1e4614dc325871f1f8a3d920a0c7350c1e07ec31882911b6a3de42f880dd1e46179c77c83db07aa14dc105802317ba109c6d586c31f8a11ec0f2871f02821a1426183ff2115130e45b88bd11760da4261508b840e19f2261c8bd11922f6c85d84c29f8b36ac39a85ed092a127e6d58f5b000a127c0da8fc4899f133c03683f2a1070fb486c90578b561c7a098cd7d0b8904a60988129075a037c0f2818720ad41ee104828ea0db3e54147406980d20fba77dc1f31e010476798811c979b15a42ad85f68f331e6422d4b458aca42b2471c8e317720e0c5e648e386f60e2460e48e1826a06ea3ebc8e111c600aa3d3c5550abe17da3ccc3f300d23c8a0b1cb4502c62d323cac06501191d660f4838d107d0ede2eb85f6850319cc35a41c18b8216f406641bf86d2096c3978607076e0a040df81c11df50ede3ca87930f4e1ebc1a481bd2015049e21b87590fae1e62090c3b70019000e0938003024111560e0845493931b144e44d478062351a835c6c320d5400e34e90029ef316bc7bc45cf8726173a795c3bb1e5541561d6907aa013266482a4bf98c36183c14a4b6d866a2db25f4d00917f20c9419b8be897f32fe418e8c1a952b18ac54a50518de61bb417d4ddd9bba41b48288c24a0db0cdc19d8a1c82d307c40b44e959d2a09147415051866a28e25c2c0130036023a5c0cb8108d62e1281aca5516060dac5855023963a11c458b502188e21d227d0c57f19a300e46684f279f422b52597cb2f1d2f11c479340d781ee035a6f7c0a90882032a3a4c72d0e9240826f4cdef1bd209541238e968b5316a411e4bef97de0c8c5114ff18e5a18967f88624a0132c2458f832115e93fbe5848b1f067227527f2c2a71f7538be2bc80551e992cbe7178b2e9f4311ac5684f2788d62c8a75fcb1908d62c7272eca5d1cb70e0456a4e1196122b341c08a52904b20948054e0fa06a30da412c825200937d604f906c9be729c45b84df19e4e113a6f7cdf31bce092470b4ded8b161da26f4ce87049e396a6f0cf0b1f792a5e080857b152d37764eb8b2906722c2a5a8c337064a2d4206bc62d01ad19f633e8de11bd209346ee4de184a609146fa467d84ae092c1288e5c81af19f406b80f91bc2167c26d85c69bc31da46f0861b0529378622280d701e6111c22080b7017e175433f840b0b4e0eec85c83911bc21314872801d204637b26f0c39108161c3427d8de11bdb1c6c38c801b00da3afa6f1c247220119f607c80f31fc2035c14a82890c36378c1ca867c9bc717cc2c585810816433c6f0c4d521c9356e31c86629887310c7048ddf049237aa621cc431ce6093c72b4c43848e0954748417182e210525b2c46516312a562cf89c58b02172233ec70d0e0a19f437a855d0ab6156438d871917ba02ec05a81b7035a0be40f2810d1e1a0ad2411c36b152919b67d98aca8c27305419a8a2888cf184c2338de48c27092c1288e58891f184c7b290e2890f38448454467848a37c206bc4670c5a17cc33f90b9052a18642e480d70722123c87f84450c5a0a5422380bd016e3f8407c8487027212d41df8b64890f186c1b284470882111431686010e26437c2718fa10932402484184870cda1cb47f78c4308d627142598c3e8cdb25944b3861481af18b423382950c36186406b83ec88cf123c31685d51fc218042fc858b0b02208c6ad861b1ed6119c3368aa9186e2ddc60a8c31070211ac8284467962e294c28a84668cdb37843368e11188311946204d5b8c5a0a52336cde108e2384206bc6191fbe186c05e80bf0be603e41dd8d5b003a006c30a80d7072219b2411c28d0529119e5848b1d16322c5c23390051fca208a6f0d08b1c1e37b41248de3085a37826f6cdef085a37b2708ce11049e095472c4e119d06091c74a4e0f9c1e10b4708510180a63d360188f4d043101fe1e3803300fd306601b8ba696cb05e417b820d1e15197631c865c951f2a3c54d8b6b06ea2ffa5afcc1908e23052547ca8f07020dac5af4a8f94d20da45474a9582fa0ae24e4c39106c126ee4dd89c890e71cb44394a7196ca29c41b48a9493770ce44dd50ef802a008c065487388e23fba263c87321dd121e27184c7090e0b8425a50b7915e142c4bc503588d630c2439c873067242da802c72f0c49123e1ca870d0e0a40d206bc5d50e361c3438c80d703ca110422380b7032e13ec262848f200a16a42b847e5827a0bea3c6c7e50f1a09ea807c1f70e62403a87fc7050e2619d633a86b4a1fb20948054b6587020dac5b2509d816e02f47864fa18e361c6422280b701e603e425a810f098e121475fc19703c9316e7dd909d1f412a2e5458433085e3afa545cecd085a3b0a4e4ca8b063e272262acc5518b543be8778888982f11b460b4bd582fe2f5285fc05d0461418685f9060a1f70b647274aa18a122a8287cc1f70a8543de40786d6a1eb267c4ce50f382663e92045c03b0115256e4ad8960a1071c343899082937726fc19089ba90e742dc1908872a1df254c18f892aa02b145c80a50ed8a163082875ceb905823a12753ce6d1d4e0b2476a50e58b4e0fd2860d0c10a05046e08d8a88a1c7037422e4c5588e211ac62a40d981b201c285eca150642288a5fecbfd2179437e0fb81ed03e226fa86cc5a707d93bc606c815500e130b6553850b1859308e6118ef1005a) (ReplayFast.packedGroup 6 0xa141d087f09413282c5044d5d83a60d7a15cc72702fe144415c4d218a0e103c6904d438d2e0c42690c541210e13b267bc7a71e7d1c8e3918ff299e315dc8644cc78882444264bc72d098611dc7c4487b92862504015487990f621e40154a39992e429c51c4c97865a280619c8a008c83040c3204c7b8af20852221c1030885304e80881e4971315ac8914b6198262e241b68b6098270e0c1b48c12985f083c3278eaf058e39125c0c3371f55291e5228335185d1436207850c947f157c2ab85c6946715942ae85c68beb15a42ad85f4905f082c83d47878d260c3a154c2a9061518f62cd85b4882f0f0c7ea8c74823304647f08cf68467012478b41198f0e00342bc912b082e08cc6cb81190a6e18f46de844508e22e021fcc5350a6e0fe488347878466365c32cc4030f9d105e20b85790cb1105e30f84170c7a1966318800c8c7b08cc6cb8cf11b6604642a485b51022206439e8783042e33140008c970cb2369c417844b1b79105e318912a846708cc20b8dbc846708cc64b857f0232094482744178a6614dc215842d084636ca119c57f007204642998537046644ac10b878104420f2c21584231b7a10b46d942338a6608cc5d28db2846736f429b8401147e369a08cc11917c609f41198db318f6325c5198d970afe00e41428d211b7a091c029842d0f3e0f1c3de87c51e221d4c115831900f904661198db318f6325c5198d970afe00e41d881ff0a6a14dc6a18277013e174c6bc8dbd085a05c41e3844b0f7a1f146d387531f9234843c380530f3e1dac03e873b056e03a40ae81191f0e331a119c417148e350c31e823298f731ec5a78da698f728cc6cb8039082e31ec006812100ba371c6a1863d046635726e3c41718f6048402e800d1466365c01c8a471abb36cc6de842d089632f47a2882e98f728cc6cb85331b7a2e946d98a3f885a112c6e587bd0e7a3c8451f8d210b4a018c7b68df5050a350a519c4a7082f374420b8d4304ee35e416a8d430a662e946d985d3013e36f46e885350a6e31ec6908fc91b4e112c519803b01ee018c0468171080a365a0b8c42d02e2372a519cdbd0a662e946d9844b0afa083c64b8d5d1b2e10b40b88a329abb01542998ba51b660ed42be87cf088a357412a84030019357601881ff04323d343bd80e90e76032489381b5198d31ee6a18533174a36cc2e983b51b7a3744894857d03fe1e1c3cf8d970f9e101464b803104321dec3bc859318f51e7e2168fa08f0f0924123800d192e12c63188d5e882f374489782df224e12c45238db3076a44a42be80a70f3e371c6ae8f1d1efe1e1c152859318f60d0420b8d209e3b029c16f80350afa1d7c3bd82191e6e3c743f88d209e6f15f416f80350ef608643af8dc7014e077c38a855f1e3a3484142830f04793c7601a9127048e325c7a08dd49b8f029c16f8035148e36cc1da91290afa07fc501834b1b8e09cc13685d10abe0a146908c7b0ef21d7c3bd8f37043206641238f1c98f714d429b85490b3a00346d383f907d91e7e053912f022e365c3cf8d5d140612d23cfd12f1ba2449c89482df006a15f465b8341054a31ec3cf512f9ba215f42588cc70bb644bc00685810c6244cc2fc4d418afa35046ad51338856176c05381b50fe211146ea891d1a42365c64b80e92263014c123876aa25f331c0538043036a032c21580a7196e11141a58d971aba0b247d082551e3b375464b44b19ba215f438787071af21bd416d80a717c6176c258827d1a4244b4006854904921aa478e8d26a25b160431885f68c7b09dc31e5127820203fc893512b84a60032894c63b0c72449e6ae8a031b8d3dc62388f70890718e424151258a2e07b45a54619875a186438f51078b460fb20c7c193031d2fb601d910694431bbc2fe4a1394420ce41908a12944328841938beca23f447c23051238aba17f227fc6c303aa125c27f46478c8a191c6b95117877a162488b418f831e00aa24fc49f0ae144862ec8426a23f076c2695045832a4112363c6c70d9615c288ec60f1e45446e06e8460a2330a147bc51178bb215c288ac62d0e3d1f6616b8c748f9b1f643e6511380ca0fec04750d788b2435a869c25321a540ae021902aa22302a402180c6a21f1104886c0a9018d442e16f8d46a21309f414b477380c61dca883c0a9005544162c58405218d440e05180a91e4544061fb87cea1ff10143e750f584a6114285ac445019140ae0da8dee968315fc1238b408c83190415147b58b36014c3de90b51e222efa260d02b0f6a13027b8c72d0a81398e3078f7117c1267e87a899f08da30c25dac3ab0d261c7a1a3c0b3068d17060378bb48b7b17042de85709c5b1a4435a4e1d802a008c063464f8c9e0b7c1648e2c976b16bc1f8435386a62ed2327ce1d0596398a325c64f0c961c7a781c5a504810d26781834883d31914321871e834707a41c681a2a1771b141b150b983e63c061c18f00a15b07cc1b48f00a11716042e2506d8d1e1a342b84fc587aa3e0277cc5db18d91b0639b8fcb0d1a199c35a46858532039c30d906d08bd130e39681f508ee150a24fc023084d05060a080dd0c1e3c8c6da853703f602fc34285370c1e130c5d287350f9e17b424f46858e2e16ac2ec8ef91eca07942678daa89871cd4360871f0d863d920a0c5e70c1e17c406e8f23028236ac7b241419b6a0eec1ee85ed0282))) (q (q (ReplayFast.packedGroup 6 0xe961d2833910c50e961c28857067222120e3c1c7133222d432b86b7129224bc44841c78e1a1adc385872507760ef41df817b03a607542698463074a145c43188b1112a22a445381f1074e051434381c6874b1adc32b894901da0e1443183391161079e32b81e70e4a0eec1de83bf0a2e1d6443188b1208a266427d81f1113a05ec0e981d50e161adc38683a508c6134c45388a9028a1a1c0e38895067201d20e3c609038d079e39283bd077e079c1c6892510c641144a341e7877a0efc4a486b70d7213ec4bd88ad03ce2212423c6570ab615a4423912911d614244bd8951110923ae47589431f8603b24a1d1290e4a1fec407894301da0e0c19c885712f5250e89488850d72253436c48eba2521c942b6855b0ad2158c434894311d5254619c80ec929b0e0c0764949a24a2d2c0f88862928f22b44a1c1f10d7214fc87b87fa925f0e140764925871a0ddc44e491980ea21ba47ec6051b4d237e1dd83bd08d6438c4b048a18c02116a43dc0dd08c521d6294887890af1ae439386d8908f14ac2fe483d83b21c7a3cdc57b0c761e6c32047ef8d260c323eacf110a051dd60c4835a8133026465447578dda17f23a4c7251e651bde2248df48daf0a9c186830b0e163572312c2d51fb9085e2bf82168beb22fc487454196d201f2291c4e70959140e2ce90be828f141c83c41278a5a3b9a076c14701da255c014801f004a005c1bc8947024e21ec28180bf114207b4312450381da255c00f8017005200940a38379024e21ec281894d0a1602fc45045038a4636fa1bcc3bb077a438a093c0ed12ae049c4a682998a3e36fa093c42b219a251c076895700ea23f4283840f1ba641e43ea87d3125e1fbc3fc829911422f7412c812685333d9c37b8f4c828f01d414c80ed12ae007c00b8029004a051c2f8887a828f051c42b837903ea01d447e83bd077e237c834904d0eae096c3e9892f1ba644ca075c1f501d50de623b846d12a2051e5e6894681db1c9407688a1028e0de42819129129a14242fa86d70a8220f22fac14706f2140c07688a12252253428483b9077e195c25a8135027a21d448c81f105a21dd22a0c8010a75140e281854086f315041bc895101da22845e6894708da02fc42b454186f225442a08bcd219915064a1837912a203b44508541225225341de8bcd1dce251a2a0c9430a260de44a8807511fa15045e689471ba6103c3ea84358fa210d22a0c0ed114214844a6450381da140a1bcc5f50a0a0de42a0807511fa181c3a445f58c3e03b445086d3225225342848379017e17d22a0c3bb077a11ac4be437980ea23f4303885703ea11dc7f84147877a0efc35d913481db051c07689530e420de403a88fd074e0ef41df81ed0a2e14fc3fc88011016420489a414780ea23f41dd83bd0c02182422d894681db150439280ed129a135c4a4807511fa0e9c7998145028e21d449286931f8e40ba2a0c07511fa0eec1de80d101aa25f442b40ed89ae252428b872501da01d447e83a707760ef41df90450a3a24bc27d899902fa1c340ea8463128e035426f884710e903b636985f507760ef489581ed0e4a250c28c807511fa0ef41df8947219a15043fc87fb0fa6203c6e9894d208a03b44974bcd87760ef4895497da1c6251a03acc7f179a0a4403a48b58eb225f445a4c7f80ea44bc818894d1b7e148c63f5031a062228428581ed117e251c03a862518fe44be148895098ff156c2b48c7e8c4b17c43128950a06301d4148855b0ad202fc2fc42d98a4244a2160c2d905813fce1de83bf126241144b146258c0a1cb4235862492fb142c4be4dbf877a0efc378493f8c0a114a3acc5170a1222b203ac0750d13009400b80c686f30eec1df86890d0e249403b894880eb01d43ac8857117e251c23681f507720efc2f888df12ae1c9449f87fb101e0de44509129129a142435c8fe30dae0e2432b891916ab04f425a43798a2e0de249fcdbf206244ba3acc8bf128e215c03a846d0a0a17c446f895706f2140e29588a089870a9c179437983ea1c942a087fb0eda0ef41df838d03461d645aa817b129a1adc28140ed86f23fca03ac85701da01d426e893e81db254445f894708de034c0fa80ed02ae1ffc26148bf8c3622fa89ac92f0d7244ce822894ca25f253489488a0917f0eec1de80e708c501d642b887500ea22fa895c60f08b544a60c58998a09b40b48268436a24f07e409981baa2470a9c3c351119c6e38f42738e3a9f9b1a4c1868fcd2145069e0d382faa1c307e47fa50db9d0a0b3476a4e198b1217e2161c2c305b60b02161c2c31c420b1470c42c385860b7473350c98dd21b8c38f50b188d62c62843c36d1fe50a063998280985f13d425a464f8c9e30ba579c32b06322bca2eac5d50bae1c7a83dc33315c941c62ab90e0a0cf199c3388570a09f204c31e5011836a426a7ccc4411f313f762bf90da9f57037488e4f89881e10d27a6c1ed0a1615027a0c32517453cde0fa90669e3b3f740014e7b819e3642617cc2f1cf53c5e36683628bcb17842788426816702cc2f2827085b30b2416d82df1c550b0616082c705b23aaa160ce41058238c26e8c693205d20fe288883e87d3183c1f484609b8f15842ac85ca9b7b14d48384db38c9a0ad26d3c46f1049365e31c8101216135e61458f6c89a313441fa4a45869a0ad2505c1fb03751fc65fe8a448743) (ReplayFast.packedGroup 6 0xf6c5ed90530f6e11ac3b788a518ca25c2263c365097a131c46e889f06ea24b2263c4c7111e0dac46d44c786d20e0444d44bf91ba25541bb892c897b0834105835b06ba0754386882e893f15742b585f887b7039c30d882e83e70a541ed84c711f6414c0f990ef1c3a240c011856b0a26141c48889090282109483543db802e07cc48188fb0ade15742b5856517121cc4239846510a224147d58141093e0e9425f43998c0a11ac80241f389a6131c47d855b12221c9c0f98893073a07ac1d2883f121107ce47d855b12221c9c2ae856b0bee110422384d3098e02fc42881f31df61ecc3db87b10fce1d6c407902d120a183c791845b11fe0f6c4838399071e23e48438509121212f426e814510d90e6648884d3098e23ec1cc8d9b074a1adc484850920b9156e269820d040e1bbc2f8890b0ab6224c0da83950ad2345c47a455b91aa23ec2f8890b09a61b9422084c7004600540cc81eb1b92030c3db876f18ca24241d2908d072e075406b8f23003e2412269c56d112617d42ad84d28d0717c414a456d852615b43418687817e2e222b6c293098e081c1048e6d1d1a03dc2b68e028d070a4c14a85f10282240c23289048ceb18140fb88248beb131c47d8727057224241d288f90a2e208a2b6c247117115a605f847710a1131e46a88fb06d20e0c1bd88f91222131c47a4563841a081c76c8e7105923aa22adc8fb04120cac196831510da24346e888f68a8313241f9453d841a081c09c82f6874b06541d244d3922223d433f820d040e0bca263c20d04160e447dd44bf9206224c47c8515104512ce00b81c11e710aae155836288fb005c05d907c88c7131453c445586be0d6c2f18ce8886b0a1414a440f8d561abc38f43bf836e02a481e43bd872606ea1ddc59b0af209242db43b9808202321d2c20d04161b3c1b143a38a2e1b6a0e3c57b079103b631886b4802f03b400b81c709be21da1bcc7330ce90d2615f879a85b31e843be42998e1a1bd2076c0ed066a230c0e3c4db002d06f63498310833f1c9429f40d18066150203ac70b0de900a60de8348804b11940a3401781da009400b807501a225cc42f802908ee2f344bf4075802e009442f80d308da00a61d18017005222240e3829912f60eec1df8731098e308c03b83a512ee2f544584025802e15b42ad85690ac623bc03a8017005222240f880ed0e6243e40128fa280eb005c0e383bb077a438c4b9846b08ca25fc2f8896e8053005c2074025802e071c1bd8381005a0e94458401f88d624fa00bc2d9033e071c014801f004a005c1dc843510b61a243eb80751202325c2f8896680eb3cdc40287b90e5201d48568bdb12620e0419086c511460de45ad8926886b13740cf43b989ba216c236847712c22f344b342d9838e067c1dd83bd09ba0b64871895b0be2237c4b342d9833e071c26e82d912360cb40764379865a246a16cc29907720efc33f83a5027203b425a850509ba258c4518029003e009400b87d7070214f20cfc1c7053200a400f8025002e0eec1de82d9086a2544438888510c619fc0bf87290a1611543fd87d1033e035c1bc846310f23e2443d887e88c7071c1dc83bf0a5212d408b884086f300a400f8025002e0eec1de837921c621e443f85f108d6221a0cfc299110a218c22a87fb0eda07b4285817f0cfe00a400f80250772005c1df8849033e118c08b847310ea12d2231c8490532221443184550ffe055c0f6856d0ab615a42b184b310d241a41c0891888ab1ca44414435838e308c1d2c52d07720efc33f8b5486f311cc232884906f221fa16cc333056e10d443341c7838e0b644908981074a0ccc44543a5874a0b660e382d9184510d61cd8889066221c21cdc32f067600b216cc1c705b203b41bf838311b10b6607681c70ada156c34180171e1e00a41de83bf086a411416c82b307363bd480d8896886b15b42ad81c70d060ee41df8fb30a0a22d409a84b483cf1c9485c8f5f2155071e0e381e7074b13744b641e7874a079a207c4dd12d10e961d281f701d90e9616c81c70e4a00a400f8025002e13744b185090a7e1fec40787d7129a3f8a0f3c1c703ce137445141e7925e071c09c84dd03ce103c1d28962881f0ee41df84b50ab615a428e85fc83cf145c0f6865716961aec35c8ff281a3217c4b980d10be9071e0f381c70a2e1c940f6853f100a1ee46e080ec874b145c39281ed1e9d071e0f38725038e00a400f80250772005c1df83a510c604f425a85050a56148443c88850d72115443f8465081e1c9429d84350ff51156444856d0ab615a42b183bb077a22fc43783a710ee13541bc888110921a1c0fa853f08c61fe21d2c1e7038e0ee41df8951116204f425a85050a5614844b7897b074a25dc26a8968874b07c4392853f0ff21f4c35c8145074a1bec37e868b125611f44b984651a42103c22a447d83e222fc1bc890f10be03443a3818312760e3c15382f4874b1c9429f87fd0fce1ae43fc83bb077a12fc23e83a512e622fc48783a708c7228440443a5856e119420783b9077a3ba47248c191db9071e0e381e79302222c19d88d2838f195c42384a303ce071c03a83a511220ef41df83850a2e252419c86b70d7213ec44243a5877a0efc45883850a2e252435b86b909f625ea0e3c8470946079c32b83bd077e071c27d88b501da3f0c3fd880f074a22c44bd838510ad)) (q (ReplayFast.packedGroup 6 0x8242b2867d0c62172427085c687b70fa41ed440d8a1631e21d2c1f304fa0834104856504160e921f4c1f304fa425a1edc01d040e082400a8c990cf90e9618590a303a61c2c1b143a38096093467c43018c5a18cc0eb883c82fb07b40be42c386ca0b0a15cc24b0f690aae2bc90d28553063415542178072085a141c5ab09a109fe07283e884bf044452241f58af243d20f5c151055106fe2238f9083470e447f241a1814e0d4a06fc01704fa07cc06f417d8e4a40520bdc51d2011051e247911a824f0954337402984aa38ba011c1f3024e051c263802304b605ec0df81a103e6051c011825b0416049c74d88c508ca2134263817d0052050446341a183e6051c011825b0416049c74d8473037e2312011c8b70052131c0be80230282213c0df88e508e6049c2ad4023805205f42b581bf00461094835814703e62394473802511d1051e2b484c7028e17c40144147893e083410580291f7624cc093817d004615ac0a0842503d624b483589370a0e414a093c17d041a082c0148fbb0ad2049c0a380bf03420da40d1814103d506862b4817d017e00a409381a112820504232894483d724d42328932837f00a40f9827d0d05051e2b4817d028e02fc472414782fa00a4093856908e21194476814111cd049e0be8569017e049c30f849e824f15a40be80bf093e06fc0be80290ad202fc106820b1f76008c2b58141084a41ac0a389351266049c49b41bf82fa00a42b480bf041a082c7dd81f3004615ac46d88ed11ca050421281bf11cd051e0f98369128225140a3894a837f41ac0a388e8834b037479141a3927211c449941a1929e11c44a0418397b63dcc141417d8052131c2f890ee82f7082c1038e5f04123a2412486311d3d00a60f9827d052605f4014817b0b9e06840f981a3034a096c0c184d2834b145c44d41a38a2e227a0c1c5cf02fa00a413f8b8902f612fc0d081f317b61ebc3c987a5086e400449a9025114905f65c481f304fa02fc1494029971207cc0d081a304ba097c0bd817d125a00a425f85cf040e060c7388445088202fc7688ec31d9a214c2368170834705ec0be892d005212fc2e7820b1d3a2e240c1c525126e07dc555417d897e06840f9820b04b63a742238b88805305ec25f85cf034207cc0be889f1136096c35d8727210e00a482e417d830605ec25f85cf034207cc0d2892d04b605f481287ab0f521e943b78797106e068c3918855129e06fc0fa41a5834207cc2e78dc10f5e1ec43d29025101e1edc3b781eb097e173c36e865702f6158c0d2891483d7060c28e8b88837f03747828b88830706842e784bf02f607ac0f9889f1156226c35c825b1ed2060c0df87ab0f521e9445787ad0f2e1ebc27684370ada10347d588a483d705ec25f85cf034207cc0f5894b126e1c9c86141eb82f612fc2e781a103e61ae40bf81eb125a096c81287ab0f521e943b787ad0f2e20dc0d184ed0e462154206894f1f5607d621b894483d712fc1ed85ce82f712fc2e7820d04160e941ad81f5031205ec0f589290572226213fc51704fd07ae0bd85cf041a082c1ad835d0d6e06241d284bf060241740f5831d11190c063938bdb0f62203c1d1827f8a1222aa0bdc20d04160d6c0c490ef113e173c1d2894b0a2207d4491817b06ba1adc25f81f3074e08242238ea91d3a3a3c180827f0e4a1bfa25fc5cf034208341058383071a12fc3ba889e8b9f0684106820b12aa173c1b48381127a1dd445945cf91a2173c43082070ad6082407b912d1885173e0f9827d190515b63938efb1b82212a0d2c20d040e069436e8117203915a60f9827d0525156e10382091d1a39b412486311da506860d081f304fa223c3438292897b07e447041a1897a06646ce88f3041a081c46e88db0e4e370435d817d0a2e1edc3d787b10ede1e9440781a11b8a1b6408b82cb0cae0be446b44c783e609f414a44bd91e60834105835b0312223c25e838511b912f6106820b06b606241d288dd11d20ae444743db83d62aaa0fac20d0412082c1ae835b0e163ffa0f9c1f3098e07d41ed856908da21321edc3db0522231c23588cc83eb131c0f981f5109a0a4406d882f116e22f446686010e1a07dc25e88bb06d2209225ec3a5097a156c4658365111a142c82941f583ea131c45e41f583ea07cc263856901a61cc445b836920b107d626381f303ea0d9425e88ba83eb07cc26381f50ad20834104820b20a62f6c3db88010ada184445d828f074a075446590bb18d223422b6c20d0aba15ac49c83a5216e173c2fb456987b6231a0fac1f507b608342b4905311fa24d41d289710a16142445285cf12e915a61ed8365097a04dc49a44c7898e15b431885688adb07cc26382910ada216426d829110aa0cdc42e4689872a449a2b6c1f307b615b22fad0bb072d15b6236895f128a0cd426e887c8ad315a410382091d2915a61038209049a094c72c44c7898e127a269c55d0ad617da263c29d0aba15ac2fb84d3074a07cc06d882f07b6081c06b80bf098e0e5c2b48945129e237448b821108d639b22b4c1f301b620bc389820d04120ca418e830d1225134e05f84d28ab708341058d9489a707cc06d882f0c02131c2ad81f301b620bc30083db09a642dc39781f7104a11ac4528ffd12e1156e0f983db128a253c44f894b08d6142c0f68ff089a7134c457897902fe31e447644d383e6) (ReplayFast.packedGroup 6 0x404a1ccc39907691816029810a84c700ec131808c8ba330842848c268a872cac2848b2489070064046439987320574014850503be07440ec85330a6e04d40bc81bb084600ec26e80f71eaa267c6608daf1a76120c15b839500061d7c79084ad0a1230ea241cbc305a60b5c67781c31b85108619b8a54876b0e640148482873300a4285853309ba30d20cdc19b033210840148533076a142c0f6893f18ad066e2fd819b095614140cd83990e1e1c1c0da86f4897328ec51a4399805214cc2108ab9076a0e644e0848389ba2aa21ccc0290e5a10840f885430ffe206c1cc8a9c83c72f445eb419b8a6600a4282870f0e0e14d42fd819b0dea0d942418395043a12e41648ba103c516166e682df19e50b261638ccf19460b2465744b98a6e2f4c5e784b90cea2eea163cabf1aca0b1c67f41e38bf61c3c383850503361bd424183950a6614dc2118029096a1f3c20184db09ba078c51c8c1e89732f4c2358bce8907080c0cd85050a6a14cc31b8491096a43140cd86370a6614d41018491084214dc211802903c60ed62358ab90a16315a101c5670ab217e20f1c44d001a0ed46d7419b8bf614cc29b84230052141438c870f03c614d40e881d90b121bbc2fc81bb0abe159c2ed8637219e0d842488f83033611340908225051e080c6b78d39033a120a101c2030e1e07641b0802909ce142c69f8483952229ac12d8a7684071c3c0ec8361005214cc55b8b8318222e7c0ce825b1a5d066e28281d103b206ec2998537084600a42d98203033632ec6b68da5033a346a0cdc50503a207640dd84210896066a210c0290a6614dc628850b1565066e660850503a207640dd819a87f706746ba419b8b6636ec01485330a6e139c62b8ab718a218140cd862684071c3c0ec83610a0a07440dd80290a6e319c65f8d6f1a7236c46d0819d156a2a445598ab909720d14396898280530fec5ab82030052100c2c2802887f710bc218871d086210bc6c7840300532d5c014842f0862363c2538d4d001a2d5c014842f092a0ed66e18dbb09ce040431c84830fb6209c3ec40298052080e6c484331b5d00a63e780290ba2159c2ed8d3904060ed41fd8da101ee20221dac0290bb634e410185d1001a152464683f7094e12a424a8da11b7211346d883b30aea18e43bc877b2216164467540298052162c2fc40298c6200342a483b50a6e14cc01484210c3e36bc2198d89008e203c07480f71f3e32346758255006215e43cb480f8a6e14cc21080470b161d6c69c85fd0f9e3f8485a8ceb101e1014646480f801a15e42a482550b6a20643c18cc504ee35bc37781b51b72442c22647978b6a205c3a8807b0e87014c02a810a876b0ed4218842f0e3b1f3c6c743b5886210bc1da80290c3e18c46c7858b008e1d6c69d85d30e861c747f08cee8e3b011c2c5875b1a76080c2fe800d0a9214d429985790b6a204440c87790f061c746488cc504ee35c43778dc30c7618e46aa8ba11b751c7631a871d0e321c3c38385350e2a14cc1fd80f70ad20a6c25f84910b6236ec3cb8c608e87011c0068f9f19de09542028c90805300a421784311b1e1f3c2ed8d3b013e080c02383b50abe159c2e885350a6618c40068549101e0a6c0638491003236ec7c18da3094e12a42028dc3089a1d0c648480f801a152430f80e9052203dc7f08c9119de09542bc80310b6a205c3a8807b009a014c7b68d248053176c2ec855f0ace17446d784331b121f3c31880291a923682014c00d1a72080c40480e901ee3f846468ceb094e12a40148db905be1132404c3b3001a152402385350a660a6c0638491012a36c425384a9080a36e42268c8d0e8715d431c802f02021d0a3fec00f04c51fee2ba857919fd1fe65018d4e8fdb13c461743a3973a0e8a3f3c68b20b511966e784650fda1fe484447d78c6644523e9c5e90bde12fa3e8c5eb0be61b6233bc03b150919a633b8669097d1ed601b843107891ece08490108f630b5c0b28d968f5f187c88447ad802a22da3d5c5810bed1ea60368d4a877b06241de47a583120e4c50547a186d2403a3cdc5f105391e5e1128fa70b4a04823a1c0550e850b2e73a82cb1cc11e4e072802a8eeb0e04829476f816a02ec26344bd8a42062c25e476d9ef2117c2e0475b814e2f8c67d84ee8eb3008c20886490a4912760c58521141612746b947478152011c21d80c71b1a162c2ec85fd028217e2000c0010016048a398c01511791cbe2b285a50b4601c401545bb814a43522dcc7130e0a1ad210ac2cd042915162dd85450b711c8e2d390568dff04f47f082fa82f7062c060817a802f005c83346fd802e2fb2363c0170d8d063e00b818e8dbb005c7ba46db802e41f20e0c01703811b0600b86c08db3005c8364129802e04a2343c017208d16f600b85bc8d07005c6f0466f802e4272095c0170255185e00b86168caf005c6b34615802e35822e7c01720fd15c600b9038830b005c0c2456d802e3d62096c0170259158e00b8c4c8abb005c30a4419802e10622adc01715dd149600b8fca8a3b005c7db4511802e20c2276c0171f09033600b80cc89a3005c78644c7802e3c2a0a9c01702a500ae00b802a897f005c2b8443d887a108a1f4c20d04121fba1edc20d04123ed200ac3db03e609f41f482970c62005400e8209040e336433e43e981ee0fa2247c4d90d3d0fa61ed82070aba))))) (q (q (q (ReplayFast.packedGroup 6 0xb346b28d81024a025464f412582ea1eca050c0790956091412880a105aa04940ffc17502af03dc796412589560284014842b0932325463b86390b4a055c350882e8143327c694840900c63e6a04acd7b02ba1eca03cc2e90a0a01e425a8a0303fe02841028095056e3e2c1634095840a00dc0ef871514060c3c7f68409005210ac04a8d651a520bfc09283cb0afe08066db8cfe824b03fc29a85330f7a1f147bf87670546048c31a815d170a124204ac1df0e2a280c1878fed08120ecc014842b0a6a14cc2bd8f3b0f8220341098d0700ba025407e84910ac218d42ac86610d42172a04ac0290856084c68382011e761f143b387bd006e1cec092809503323752109cf3b0f7a3dfc07f8212840b077c38a8a03061e3fb420480290856333c6578ca70af60afc17f82051b5236dc65142058c7614d429987bd0f823dfc4068c590cc203f43508dc7092102860ff81df0a0a01e425a8a0305d200a4215853503a214cc0bc80a1040a333c6378caf0af618ec15f83cb174e1ef43e287c11efe1d4c40686630da608a462c80fd10821242114c327064a35ea102ca03040a0b5c15e8d64840b280c014842b0a6a14cc10280fd01fe124463e8d650c6a05942bd8f3b1e3a1f040cc880d172a050a102c029085608a41188f7f0426327c02a8204846300a4215875f0f7a048c79d8165193d08a6014842b18fa35940b28718840b3dfc1d98029085614cc29b82050e76025402b8229042718ec1098f2e8453327c6dc816517ce1ed2109c57b1e761c643e0832705dd07fe0ef87150a0a01e425a8a03061e0ba41d985330a6e32e46cf8d4f05ae081407f821303fe321402a81651396048c1a0875f0e76025402b8d89013e3be469941ff81fe0b5c1748fed1a1e167402e82ff18b21e7478a8231048a2e64671407980f207fc109ccb9006a3d7467141ff806e00e47ae8ca28143028401b803318dd028665c802f190901e624b82e90a0a07440ec8537014232e46c9810103fe338c3ac8223037635a40ce81250ec21d3410984dd0812363c642805502ca01e423689c2842702840ff8ce30d6214d442941ff814232e424b8d9302021ac417483b30a6a07fc169822909c605747d78cf51afe1d7c3b18d0f1e221dfc02e82450eee084c39d827d04ba02545f08d3284530b4c2048c8504a2059442740a18d62125c014842b045211fc2c280a10afe36a466887bd0f8a3dfc3b3880f08122144426810119ea15fc128839b05d60b8c63e484d84a23252407c6b10b06125c0ef85350e2a138c7dc8dc702ba0c44407881b99ea03f43f982e3056102863588497005210ac29a8cf31946040405084e302ba2132050c029085610241e28c730f8a05940504585845211fc3588583056e206c65182bd0b0a336a40dc2d3056e1ac42c182bb195e1616377841088ff11fc2c282d3059a32d22c2cca3059e337a23fc50503a207640dd84970b0a2154651881b08fe29fa42ac6b1092e00a4215857f1b5233443e2876710aa21441228d7f194d21561cd83fa8b0b14140e881d903761ac424b85350a6619fc178858509c6050c204881b1fba2144419816506760a9c5398c8090a3094463745858a0a07440ec81bb09ba1612407c245194d0fee67a800302020fea2c3ccf321d2328a114c02908561d6411183c50b0e19fc17281df0e2a0c3c28281d103b206ec3e287670f7a1f6c3588497101e330c65782290b0a142428584dd13762a9a407c6b1092e14d43f98123024a05740b2819d09c61024640458783a21ac40ef8f8b0b0e05e43e147598d62077c0e882b71f1605e411187c30b0f1ac42c181df0e2a0c3c18885a50eb22d9a174c80f1b0a214467382e90956125c3588cbb1b4a00dc080858710aa1f143b38123059e088c6b64855901e32ec01b802908560f12429c4e31b6e3eba2c3c80f0a6a05740b284e308123222174c80f10a2339c6c28029085614146d6857b05d212d465d8a031e760b5c6a887bd0f8203fc31d8f7f101a327438c42e98af6161c4078029085612646d2885310aa0f2c3e0880d05d2356c36a8d6c90ab203c0198db71911214e15b906e90a3203c6c28029085615fc01c83cb0f8a1e0c428845119a232ec16a84ab1b592146407850503be14d438a8533048a09446888c89081235fc7f68063061e3e6c606484f99ea342c176484d97ce1eea425c5330b0a04d4515850914612126424832f0652286a424c9d506562c22423cba11b491d062ac87409083159c896483d8be200a241bc5a50b9120c62d2882f8c623cfa411c50914b5206e01483cd085614146518ce319e611fc08086bd806e1af4092458597ca142c2848ab0859314cc29a82c917421614661480f8a6a14dc1fe91068f2f18e431d879719e5202629a85331aa62e846d847ff80520f343e747979406336a3bcc577006e0f2a38ecc7d1b22353a38ccf3b006e2f9a25cc63119ed0ed61288cd28733354c6aa844b1aa10ae6006812103070ae46c841578af63f646d440d581aa18240c140eb8ffe055c07540ed89ba1f3a014c0ed0a6600a41cc84b9076a17468768a9c8973276c4e043b5805214cc19a8b250a162952076c399005214cc07684b90ba20cd42a140ed873200a41da80ed033728e46128a1d06662eea076c19b0e0e1c5433980ec876b14141da46758a1230d2313c9af0a1226aa1dac70f0e0e) (q (ReplayFast.packedGroup 6 0xe6c01686a919fe12546688d9e807f025402b844d02ca00342a48121049a129c0508319064e00fc04e8b4f019e338c01a8d26819f015c0068029085615dc3bc8cd10f7e4374673409d80ae0034014842b190a31cc2bb8cd0807f0254050832700ae048417f8319094e1c540ef822506220034126844d02ca00a421585350a6e00fc6428c7d0ef20b9432482b10f7e00b400d881309b642841f78c88807f02540ae8535007e0274271403f807e163c33c8f0e8143129c02b800d0242093404a844d02ca02840678ce3190a15e42288b4f0ef61f546c240cf8142033c02b800d0242093404a844d02ca00a421585770ef233443de8c731e222d3c2818ce6819f129c02b800d0242093422680950a9200a421582d30666338c067877881431c540ef805702420894188844d012a14140e881d9044606ec050832b0235028628281d103b2088c0dd871503be015c0908225062202540ae85350a66027427186790ce608045d4409d8e2a077c02b8121044a0c4404a815d1a45025602b80950aa61c540ef8057012a04841128311001a0274124857908a20b4c852878101fa1d943f187f307f6192440d409580ae003404e8579005210ac28287ff04a6025408b82d31a3e12d466887f8812b027404a8057089a028415b82d5059a0aec64f8d65024a3602050c057001a027412987ff0e2a1c1c35a8579005210ac2998cd11b3e1aa40168139027a271a04ecfe1013a1ffc671409d812a015c0068029085615dc04e80371fc231cc09180a107863f5410940a180ae3f840068577005210ac050412380ae154a050c0a10785027602b800d0aee00a421583cb0f82203404e8fe10426048425581228427015c00687070e2a14cc35a8cff0d521e5c62485091ded02767f08057001a15dc014842b0796025463980a1022e0274091c09518e6015c0068577005210ac1e587bf10261f143b387bd1e22152412685b70d522d3c67f8ce7092e140c18d858681431efc4098057001a15dc2a4844d013a09342db86a9095633fa04ec057001a027426e8428812b00a47f080a1079a025467180330245025602b802901420f3404a844d0062048c109805320e612ac6cf421389d6048402a90731b3d048e02b800d04ae1524014842b057220e473d90650f8a1aa410940a180ae025422680a10a6a138c09c84a91fc212ac0068549005210ac12b812304521aa416a8e7b19c508a602b8095089a12a47f084ab001a00a42158d9f19fe20e401989b90f8a084e4fd87531af5048e02b800d04ae00b43548d9f1fba33fa050c0570e0e1c5425586b4812b015c3838715022e025410981230142125c35a412380520f3408b80950426280c017807300ae003421582290e9e1d4c3b187c50e3a03fc15e81228453095c017807d05da1812050c1170141084e0e881df00e605e402b8029085601e415c84a71b2502560e881df00e6045c0bc8057001a1524014842b0a0a076438a853308f601e4090824f012a028435082810cf239ec2538143140a06ec169822319c5025602b800d022e07440ef807302f211ec03c810100520f342158ca50572025467140a183a2077c03981790a6a138a04ac58f0a0a07440ec8533008a088c0dd8c8b1e1d01e602b80290a0a1c1c29a87150d6a409c27140578ffe14d403c84ab093202546c98d9f0c7202842048175007a138c35082131f16338c2be82d50cc2209c7bf823119aa015c36a822880af01e40508175007a084c04a84991b2612ac6cf8f8b19c60b5431c85350812138c350857d0cc2209c7bf823119aa066441687f5005210ac29985370a36139c6c48fd700ad084e03c80a102ea14d420484e30d4212ac04a8d9f0932364c31c82e90052141438787070a6614dc15b821319c615f433088271efe08c417086f51ad21b542208d8f1b12139c2258c5c8463077c38a830f1a9e3fb46598640814301e425580951b3e12646c986390a6632140508231056e04f41098ce3006215f4128823304321b4c36a877f028635a440682e10cc2353c1938442846301e425580951b3e08c416a825c8463025464280790956367c24c8d93046208cc12ecf8d19c508ce01882511a8108c604a80790956367c29986d5040208a60da8d688143025464280790956367c24c8d930a6604d409c80a119c600c416a82511a82080628b85091505028603c81391f19025603c809502ba137426f85cd107a212a04ac2010142025403c82290466136c639824b10620ed2114c2010142025403c84ab005210ac29a84e30d42084c67f879718e615ec01983c7174e1f04197880d10961b4c32d4213846601e2100c1ff00f1028603c80a1081205d401e8a81012a01e4050820104261e5c2bd81750a6a102427186a103be1c5418882290cc2196c15b82bf0da6336c0848841056108a62bd8029085620b411083c2842736dc050420189560802050c09500f212ac050823319fd0286050809500f212641748029085615ec1198cf30f2e31cc01983c7174e1ef43e287c11efe1d4c4068d7b0452356c0ae86410daa336c66f820585c21eca050c09500f20adc05082051f1a31ca102c2bf05a215ec15b809500f20ba4014842b00660f1c3e287531af605747c68cdb0f66337a050c2b7012a01e42558f8d19fd025603c84ab05d200a4215857f007236a43e287530142334415b82d50576) (ReplayFast.packedGroup 6 0xa7e000840e850300042ea425d80024382119c001219108c60008c12845300044144223800236ca109c0010c3108060008d02826300040984129800204a20f4c0011edd0796000864a83bf00040f441d98002420a0e8c0011fed05f60008bb482d700040b54123800234da090c0011af9046e00089f682330004326410f80023caa085c0011fe9041e0008562820b000408740ff8002156a07ec00120a9033e0008f5681430004421409d80023e9a04cc00109d901e6000810480b70004083405980021c7a02bc00103c900fe000864b1ef900a61ca867f0dfd003600087a907e100262a58414800300245c98079013a15fc000811b01fa14dc2268cbf080210b465d8da908961ef439e8f21199637d4653877319550026000809d001215ec0068fe1194500360148119036e3f84014811918e233fa004c0010052046400484a50899002629b80fd08022e4c08d809d0012018c7ae80a119ce33ac1e1844b0f7a3c846fa83a119ad002629b80fd080200340048f5d19cd00367ae8cd280132e4c7ae811b013a028467583c31e8a332a000c029023228dc0048101013a003429b80fd0002100401b811b076200fc01481190a6a14cc02b8db918d636b4216844b078a1af43de8409187e30f4618895d097614a404c87491889002600680290232016400680cf013a016c6e68a031aca00243de87ba801303fc08d800d0a6e03f400084011b5a112c01f873d1efe3c8466580091a52042c151405b801a033c29b80fd0002100408d80290232126c6d2844b02461ef439e8f210012016c0908d588013153c2a680088247003406787bb0139048607f853701fa00042008da5023600fc39e8f7f19960a8c68e810b85fa3fb2067c11b013a00a408c842d00b32e4c0e8849b1b61003608d809d00b200342168b93019e202202cc09d0af6000407e803f0a6a18e47ed84090f8e3062006c09d0af600dc1e487bd1e421cf429b80fd0002100408d8029023214cc02d80cf1aa210f44048059199600343b98d06819f02742bd803707921f0440687c50ece1ef47bf803f0c7603fc40182a50cc60a840be405b9e421cf429b80fd0002100408d8029023214d4299829f1742369421e880900b2332c00687731a39016608d85350a6620246fa83990896211a004c41500120f62006c0cf1a7d00060148119146e03f40ec8b990002046c04e8037001a077c65e87bd0e7a03f41008c630236027401b800d03be32f43e0880d0f7a3c8439e85770a9200fc0858121089633fc1ec87970012002c02d80590cc6104c3a486bc8003046c04e8037001a077c65e87c50ece1ef439e8549024603f401f82490216349422583d90ae600020ecc1d919d60034129812283bf00340918fe104a602820e8c029023214cc29b843d1b71048e04e803702460744006857707910746091809d006e0f1407e840903a1028608d809d085a00a4050811883a3046c29b8b648247048c0e881230f7a1cf40ef811b01fa00a408c85330a6e076467f8121087a33ac100cccb169e339a0e8c0fd1b6e077c02b8cfe824703f40e88db703a2080409181df023603f401481190a6614dc21e8ceb0896102458c41d183be1efc4098201024602742bd87bd0e7a046c01481190a6614dc00685491dfa43c435281d918c610f46758e970896124c29583d707b22cb46798a5709760742100cb4f01f9048e0ef8cac8237027408d80fd081200342bb80290232129466080370946124c1e48dc31b761f0431c880d0fb1046e04e83c101fa00a408c85350246138c0ba84a30926057408d41df83be0272091c0570d4200a408c84a50926330404e803f1b86306431c8dba813b027409141d9973203f20e8c0591e65048e091805700520464223807901fa2e6407b8f9105f5048e07e8b4f1b0a00fc01481190a6e07442048123178907460ec8d8f01fa2d3c0e88d8483b3003402b8d9f0d5200fc29b8bc509b600b2091c1231b1d074601481190247112c51b8d8881fb0744006812303b203f41008245106231da100c123013a32140ec81df807e3f720e8c1d10246015c64f81d9007e152435482531a4d074609181d90052046401c81d081fb1a8409180290232128c250849301fa327c31c8c948247015c0ec8251007e00a408c84a509423f7465c8d9f02ca0764128803f1fba00a408c857d20e6048c005874300aa429400684eb07f212bc65d41d99fc200a408c81d9094a328a0eccfe118e600fc014811902ca015c67f84a10926338c54b8cf283a3128464240fd9fc231cc642803901f9049612a8fdc824700c41238770823700fc6608dc31b762a5c6c740fd807e32145d38c9e819f280c69640a1946e33aa04ec0290942046203ec03100a6091c03e4095804209ca01fcfe10052046402b84a5007d01e601484a50231015e01484a3023100fe01f8cff05ae328a01fc2d305aa333a014c03f095600fc02b8fe1001a00a421587fb0952126404a807919c633cc67f8639082d01e604a803f093212a402b8fe1001a1fec2a480290856094c6688d9f1b261aa431c80790b6d025604a803f0952015c7f0800d0ff61524014842b065e0ccc2db881704420f0c67182d51b3d01e602b8fe1001a1fec014842b102e2054110880d078631d46cf403f9fc202540ae803f00f2280c23d80570e2a1c1c35a800d005210ac16482f70ff6))) (q (q (ReplayFast.packedGroup 6 0x3eac30781412056433c87780050a490c961b2863101ee1b9439a82910ff2048c1d28b45064a433c26c83ee874b36d40eecb1716ca209a091c833024617bc2f485f107560e9434b866f03ba0a8c1a78660874b0e94330c0bf0739143e58589d703de417455586bb1609048e419873110660eac3dd858b0b7a03dc3a482a30d360a442878f6d060a0c240078f9d094e12a4091884c8a1f1dcc2878b890b1616f477883d11f3a0eac151869d0d3618cc31680f301f2198441688468f7720cc07b86310e92102c398877399262e241488f792006215c3dd83f501ba3eac3b981fb016a02ec4234773873e0e74153877317491eee1d5800f02aa3e7418581230f75215e7318be100320fd2398c7310e9d1d2641980f70c62215c14880150e9e0d8e64983ab0cfa3db4007801900d63e745f08123073e0e743a4836290af20cc3fa874f10ad21661aa839c90af0d9442acb17161240cc590402595d22b8c5758adb004a2bb2429c7f50e9d21461cd884b06520cc4512484b909600b2427c0412225213617b839e8e631cc400a88650672233a423c3ab0e9e00ac268884700ad212e19d833713f9211e36d818d0739210e2c590c68e9f0eac319862d0bce1d3a41ec83d095d0af677f82bc9083297c527832114a10b860da82e1073d20fe80183110d0e01b40548fab07e91ec61ce839f06c70a9c1b144118072166c12484ba81ab104458c8add161209dc06a44378af210da3b1c4ed03121fc221bc0310f61104658c8add161210dc59041e1849e0782171c2e308210b861708762907b02040c28839876a0e7221bc4371ee60eba3d8c2551f1d00be01787b0906315fc89847cda0c601ea23cc44b08f21f346fa482d816a0e72330c44306c60c1c330482986760cd460d47c98ba6027c22587c919951fd600a88c0871b0e343fa8a8d06ee2a9a413d00f1611206e33c8552902b0a9c33c8fcc901f403c58a44eb800213ac02b4049809204e47894809939e274c19689de857b0af401683371e81200e57e8b1506422cfa3ffc22305ed1fee25482fa8ff319f41d1809d04791fd61b4838315311fce5b08c0106ee309a1c6c381071a0dd460447f18fe230741bb8bfe8fe30e0c1b48c0e8fc70e0c1c08abc85df0e3417747e186f60e1c1c48aa68fbb179c2f680cd0e9916f637285d70bf9152e61a8b9b182a3d8460544178a96105c16a8e4e86a304642de41dd8d2e0c3a0e7c0af06a105e60e781dd02f11ca6467888d11a2232c39481ed107d1f662c087788faf16042fc47bb8f760e7a192c0b5036a02ec0028683098e0c923eac0bd016e1a0a3e3c58121161e9c37586e5026116ee02185ba8f770a9c1ce47b59586145c2848ac08f6715fc3b547a98d523b92292c7350a4a01623cec4af1e911e5e28b8aa08ef30a042fb4777820a124236ec0b50db91dce3678ffa8e0f06c438347718b1241c42fb40cb83d2032a34ac5f30bd61a5a010c0190041149615283f30d2a14923b3c7cb14f11d8e1b1839c8ec30e54847475f80020fca3acc0a104750aa63a482a88eaf179c39a874f8bda1b943a6c69700b11d26385834f061d1d1e33486b48e870e7406b83968d4b02ec2b14093843a024c7ad838f0d491cee34983788e471ccc0be471f863e2bf2120c09d04811c7602c809d0d2e0902364c5d70d9212fa34ccdbd0d3212fa38cc0451ea9143e2c5850e8e2b184413e81f3075a17b429944658a26119234bc69b0d2e12fa280c6c7031e1402387c4c91f911af64d486bc8e0f0a6c063815b03d11bfe2f080588d7b11cc4d8416982d23f3a352c55718d919de34f80588cc7176c25f40218042056a330c05906c6046434f465b8dca1bac02c464d89921a7a325caa306ea301230cc5fd0d7e12fa302c6d90d6917560b6817300ad16de14082330bf909b6053845504d9167605280c28b1f16342a84587844a012c08c8305050212fa2c2c0a5213115ce3a38f9888632a2c2188ec08ac7090436d84d100ad156e0ea81cd0375154e38587010d6913b62a984ed1535154e1c183811561153e0d981ad00ad138626685ad0612056c270869e8a97105c70f45499e7a0e041c18a608a6f056c02b45358b121d5a218ca8b08610b7e16f8ed488633b442188eca8a671b6404c452b8076022c5ec84c704b9148e37381de8a37011c22280c685cf397c7388e6b1cc239bc17287dd05cd13b61c68c1c89d7132c1f744bb8aee1f820f0c0530b360782259d0a90c2912be0b7817700ad0b5e16b8e7488ff07a406340078aee10b4225800707951136084802a888703e40798056887b19e4686441b8d8e13ea20bc2d305ae3a1220acbfd217a1fc2209c7110a01103e2be8035172d102631c909485bf0b7c71c440786ee0da45e043c581ee0f120e8cd4503a110064c5846d16310fee60b899a878b18c420383c501210fe6422901717410f5e20d84fc878b137c2e643c38a2e142455643b58322063401543b396922ee45e38b911ec22eb21d8c0b1084d0e6609190ce864b07e40c280f100ad0bbe1c08bc08597073482542c185820b2c70d42ed963a262c88d90b085d7037c14740a180d6019c02b408380c2020c02f80a085d306a402b42e58862148a164c0e71e690b1e0578056857f160428883b6857b3bfc570802d06422b92000c0010f510ae60008676854b000439142a380021f5a150c0010965) (ReplayFast.packedGroup 6 0x741a682f70e4a045c0b442398e2e0e3c11c8185095d08e638b8b85027a1ffa0c7c6c10d1e0de20c0c60b0c1a19a42dc409d8096027206cc1ab088503560328c9307e501c621c8180801b3f8400640259052286c19b8a2e801b003430f80e9052218c4012842b0be201c42208445017e111c5f180f71f5613b406c82251ef2063c11c82ef04aa0352177ce5f1cda39a423c8e6a84733b2474f8ed308f23b3a0c7cdff1c06380423c8df681b3310c0c780d8835b0f0c558850b1895063e590851714a5023e04783b5095d01c61488025088a18c407b840b1ef203cc07c80bd016e17bc2f4800d0046137426d88330d2e19bc0388d4307ca1f4a0a7c18f09f9038e0eb841281b33a3c7618e711062381a067c2ef0fc229f41c18a86804b18cc31686310522003401180e30756033c2c580f90f9e03642f387dd09b61a5c0a7811b054608cc36f86c3035a08e425484dd07660bec31b82010049036606787cf008e0a445f1858b01c60eac07b86330c5a00340118c930bfa175c2ec8f471f5612841aa8399071a02d426884430b7611f406c858705e2129c77a8407064903661fb80d887330034067858b192617f42eb85d901ee038c1d5863305023eac2508355008e0a445f18f470c5a05f401183990b0e0c241f784a9094e0bec012cef5109600921ccc63101ee038c1d580cf0f9e18cc2c585fd0502128431685d702fa03e4023800d18860e6477884a909ba129c1d980cb060e3bd417c82e68767008c23e81ba873344040674355808e008c24e90cf0a0107161ba8a7c835b0fdc2d840cf81c60eac07b86330c5a18c4148800d0046033c2f385ed0fba1a5c08d82a30466417c3618ba5035a123c2a58431151e02d405d84d1088611f411c8487038a37a20d6c0cf01c60eac2f3800d004617b434b82a30d862e947d580f301f218b411982910236417c31987dd01ee18c42058f7907ca06b41aa8399206a0c048178a730a4a0da41c0833913790e662438de9038a17441b4838115210d5605a80bb00e10716219842f1cee09dc75041ad8862310c56f8b0b16063d8459240cf81c60eac07b86310522003464980cf17c603e41aa81ad0cfa400c5908b0915ba2c5c39383991b6a3e6458c84310c1214342828b1b038a2d0c58043998ebe0fcc1f690cf1f56062c5d241ad85223de47b68db500d60e648678f99035a062c0c484310a950d563b188e30fe20b86153845484230a9c1ad40cf81c60eac07b80f901e6033c1aa8f24819f0034011863101c603dc26d840b05223de433e80f301f20eac0678549016a02ec2688443021611f40c587f307be0b841088b15161a2bfc2328b0e84230ce41c189e0819f003401186310c66038c64980f709b6102c1488f792006215c31680cf076602d405d82110e161a1a1d9cc8f17960a446498f7901c6400c42b863101ee19f41d586330c5a0034867863707ea3eac5d28b4304023bd40168adb15d22b8c5268af10e42096c28c906085cf2b944e78339005908461d58023016a02ec7cb84d10616345422140cf801a008c31880e31926323c07b840b05223de433e83ab0dae033c17d82f30b76010c2218307107d033e0118589222e128c24b841b0862150c06740e39a261f3c1ed85ed0bce344c07b8631001a008c071867d15ea2c245f486d906f20c5457340e3801a0a445f1843d07b6344c3198225047608f4783804b0032006c0358399219e158404e8db5089e16ec0d6818b17ba1b7c07184d9091e0be424883b304220b0c173864e891f2c045848add1ec22c6a1edc43d0c6203dc1488c93047a19f4689800d004603cc1ed8854887b344c50743db83fa13b43f8876f02150e96590838316110d562dd85d4864b2ecc5d78ee717610c4e1b4838114f50c062f685e70c6618c436c86050dbe0a8a170c9df167e2c4c59b81f107063fe20eec6cf218101c61d584d10056015c0888312802b13c4368400d8c6203dc038800d041219f4460400d802a17bc2f4800d0e6e18c430280bf0879076658a832317e5053e1ee8db482831dbc2214015801a0054091c4db0f9d0056318800d0e6e0a445f180f7002a324c1b280f900e2050435a855302461a4c6da87f903b905062c486ab0b7a0a8c18082e082471ad47168717064a0fca067c50f165501c626d800c803b033c29b4015801a136c00685ed0bce1bbc39b863106ca1ad434786910db2007400a83f30749003600685ef0bd217c40918071017e05041ed869682830e7c1ce82a7208101c609184dd001a17bc2f485f1024603dc1b28441017e02dc05e84471f560e741d49017029e123c0ea835506020634148862d0c66050434c802b03b201c42d6823c891f17c405f839d0752110a0a7c4c702830054394400d824600340fe80f70cc2048c006814d0756110a006c12309ba05046478c93024607f43e7800d01ba3eac6da860f20562e943198005029e13e43ef875e829f193402c400d8282324c0a78711052208f400681ab10b100360a08c93024607f400680f70c620d9433e83a4829f05046478c930246053c2478300829f1f3c0a0814f21660b861708004829f05046478c930246110c0a7869f054519862dd8f248283048c26e8853024613740a04525961a3b9c58743ef89523ef20a0c7cf024613740a04325801e3e7400041418c621cd414886e501ee0d943fc83a5064a)) (q (ReplayFast.packedGroup 6 0x17fc58c4661a006076c7bb869b062116762ce83608cbf0164152869e8c9f0a4c14e80db051d0d5e1ab81968a8f19942a3865e87330e647e4464d82220e7a02dc0f300b5192e51f87d6865f0f542604315865e0c52309c5d90c190c5e18b861313fa0c744fc4613866a0c8c5d1460d8c2e06922afc46b1421121e24387aa86531cdc14e42398abe0ca411c460b8c620a72304c61708b514c6298877709690a561d68293852a0a4a2facf9508bd17760c48cb68ba311c42898c4e8b63184400685690bd20fb434b82370b610b6e16d90fa85bf0b7c73642c3801a17ea14ac00d05290b0616182c08b930d1c22f45ad88be3f2223ccaf908d611e2088c1b10356015a086c10d022115c6538864b1be510fe21f85fa8adb1b14090431593a20c544e9432f865e2bca2b0c58905021b7c2fb455f968e278c19a8ac48a3314642134329865e0ca44f44317865e0ca418b8a0c8a6f1ccc35a4525943e11ac51145198bba1bfa287c9a9135a11b4629437988e611c44c842c5858a0b6c732436d86da21241bc8bb88a1b214440484f989f20ce485344f9a0f62c4a0bec17d048111f61d58693050102ce23e80b289e31ccc30244ed890e1f5a270c7330de912ce1d5874c893b0cd418e8a1886430c840ec448f93da2db4567448993e20cd456a44558912277422a8b1089132e0452344878abe155c2e444838c262c5a23ecf810e89106e244841a88f3276457b831f1619119659384771319115619c8b3a804b00947f7443f8b121b9c14085f8887b1a5c1b344318d2a10be06b865a86bb0a9c1ae441380d61382041c019010504a60fc812886270c4c53240498fc20122189c37b0625101e2f3871487e718ac25943d783da285a0c9c19307ad0fbe0a690f287db0f943e943bf887e0efa141c06d05050f96006856887bf17b42f3800d0ad212fa04ec22501390f6e00682928787093c3c243a991e215b21ccc45f1ef10e2e28e85b086ff004478d425f85ee097c17d437d8022120a1bcc33513fd0d4639b820d0c560d421b6c84915cd0d9e47886868223044402b43638e6e1ad21aac517187507660ec8a2686431c7c4f042ef86fe2b62170ce1302ca3932148c69900b1070e5a68363168d058e1b98162809301241c58b7482830bdc1c882b482670cc41d18b72822f02847b640d5816a02ec01540778b0217f200ec4e3093201da006c00d052200741b2811715960354099814115b20b841d581c306aa2b140c483668267003408b813313990b86524836b06fa2b2456285e705dd04ce08b800d159604cc1958ac48267003408b8acb02662b6406a83ab0f5a0ce456b818f0d260a82099c0d5001a045c5658291003a0d941bf838506da2b145248ac903120b8206ac117001a007456580d502822b6456387ad026629241b58ac907520c041908ad68267045c0068acb01aa2b1c0998315158904ce3d6813301ee1dbc7d241418f5a0e141b68a4915920ea40c4814081ab045c00680d486ab053422141c3829a03dc8794117801a045c0e184dd16d50bbe1538c5a822f0d541d182ef003a19fc0e1813903fa0d9408b8f2517320bea08bc00d06aa045a177c01d001a0e641bc82ee87330d541cc83a386520cdc016439986aa070c0fe800d01ee04cc792811686f313740e1409786d6025a1b1c38514c5070e318800d06f2070c5b5433b8d2634aa0e1c00d067600343d683630e6e063c1cc86b503860e8c18043998e2e0c021b1c737003a0a44006833506520c741b189e3102a27921bcc00d09b60cea1b1c9f506da279a1a6c7350fb90bbe5bf838514d101261bf837d14e9007600e800d159a0074006804909ba2732024c00d003a2b2c024833915ad0126006801d09b62b3200ec63105de07f407b8355003a0034158811700923c92177c63101ee007414882ef0699092e1b182510496395a1b1cddf048a37aa1aac4db09be0d360068b6b066a27aa177c24d1ef2102c2c882b1856239cc1288e088563094c12b8dde849b0934704824b1d21093612b824d1bd508f60c6857083930a8c14085890dbe17f200ec1c9001a08f456b801d158a00341968aca847b137c006801d03922b1411ccacb065627320e4c631003a07242f890368393007410e80f7001a00743d6829103921d3c148801d01ee0d8c0e4c67d047608f411c80190036157c2b081c903f609c415881698bea0e7a08bcb5116e60c745ac408f8752023a00ec631001a045c5668117003a00345b5833716f9045e006816905de0f3408b42ef82d20f3407b81690b2219f417785910756129c25483d105ee3e74181844286770cec5b9833513e50cee19b833b13d10bbe00e800d0f5a03dc177883302721f52177c00d022e0bbc07b8591052219f41d1823d0b5a15542de82a285df05a400e8be8847319f41d1823b1f821d620b4c1690be203dc006829108163de407d866d15b2145c05f8a4882d30a4407b840b1ef2003407d8117959e19b4289851515b20e5452441138db620e200ec631001a1eb439b8181003a206c0be401d89ae00343d68737003a17a42f786790c09007633c84df001a1eb40c784db003a0a44649823d01aa03ee7f0867c81ab2b2c4e6831f158d007639b86b50e2e00343d6818f01ea0074042883c803b00343d687370302063c35a80f5173208e41ce80d51b6a2de45bf80fb00e61c5c4f58b850226) (ReplayFast.packedGroup 6 0x5bc25781130195009e1cf83970de61bbc04784b5202e009c2b74149801a13640bc84df0292081c2c687d5047905260e184df1f7a05245f8817909b200340ea820d0faa17ec10181408387137c15e40cf819e070a0eac5890cfe19da0c8c295095d044e09c80850102075c0ea81fd001a0a4c13e81f30322044c3a1867f0862097a1b8cb5d06e2299a2b0ca79051e19a486c453d8e161c042b0436f86de071212fc2f705f6097c11186eb0e810836105820d004614f40b44773852a015a3b7c1f30ec709f41494357852a0442057c0af06ad1b2e81f8f9504e61b2c27d40cd8bf6439c066435f85820d7c0e247298bf6080c27787288ebb162c277423d8eba19da0c8c191047919de64387a70ced1d8658d850b14a51d7e569850915b114c622f829288ff1e5c61643a5874a14c20d9c0c9036611fa3aed0e704061da434f865a8eb3141c5c543598192010c1ac4755852a1de216ec29505020b723a3c29505211c96334829285f33f8417c43318bae0cc414041e583ca197a109c0170db2084a0f1c1e317a2141c5ef46278c4e144c28389b289f3376471f82551c350fa61f48e1504a637921f4c25704a23a0a135c26b1c2e094c6f343e5859e1d5477a434d87560d321cdc3e90e8d0e261cd84f882f70f940bd437387120dca290c5210e491d3e3938f00889b083422646638416198a3a6c569001a25923a4c569001a2332352c1fb0d49158e10485628a5715a429543b383f60eca3a3c6930e8d1c860f888728b0f08342c3418f8046063a33bc741076e1ce433b43878a162cda1b7c38706260dbc5464703802233721c4c37b06de0e2460445e1827604bc01545c98e7e426a156c5db1fa104260848f930bc20ab204ac09500b10b5e2e48668838b0c4c5d581c5168d0b46196874922410b3e39082cf05ae386a167c2d1059e38821d8c70307611d1686d82d105aa39b21a1cea506863ada394c9c905691b2636483608e430b4c16682d51c811c663d48ee28e2f2ef419c8a068e0f3ddc7e4828e8c2f143c07086171e451b5e07084608a4f149c5d246cd835e1ca2098c6df0dce04c235ec4d514b11a5e59f851714bd0b6e16d853b88e2268a075c0eb0a7516b62d6840a8c37186c2594037806600dc6eb468f9c1e11c462044c5898a3f22287c6bd0a1d1a36056844e8adf15bc248466d89aa3f22232c60710150de61bc84648c3b187402c40e181c21e4a332cb8f0a8d1986033846085b73bcc61b42c585b61d54162465588c2038489042998e0a0a62111c10d044501d638180748ca337c421142c5858a3a9a30ec09d0c3917fe783823f0965178e0908f3e819b033437a45e18ca23e5a2bac18b09f90b1616290ea87631c2c389871705210cb62ec83b085bf3e04783866885bb0a9425f42db85be0b6c74282dd1c3d04a611a8128826704cc196435d8d9a0d72094c14d02523e921ebc5e11ed50d660d7847e84d7094412b8e86812b178c1ac80950445024e13584df01250cee14a847e84d709ac0498135012609ac0fc833b1e4a2fa21d2cb430e8a07760ca81dc84d70034847800d019211042f780930c6618b431880fb0ad20e940e6911d07b617fc147854904b209ac13d87911002200c1eb8840874b0a5400680c9088205b400682cb223a137433241e796122c844c58acd03ce2c62196cacb15ae0cb456242c7806e00cc6ec40ab81560b1a0b6c16d03d2247219dc4dd012500be3548575005d0cc6264865e83430e945664093834218c432a86930fde1cdc35a8093037a054452181cb03b6074c1d5862d05460d6407e829286030c04339909085df1c8456282ef1595060635a868d0d1e0fb2049c63103421cdc19d8631034235ac0d086310e6e0cc433686b50d1e1a34006856903020fb40498292871f032406380190e0d024e064829b071e06d411182f701261a5a198c66d001a068439b86310ad2060471685530d6a1a3434783ed0661195636b8a0e867f27d432a8b748663032414d83311f2e0cfc111804505ea031c0d7866086631c641988f548daf136c0d0466d8cf20682330c02103d109ae5f1826b1df10d4e4dd8a89137e0c9c55241a1834207262719003106506860d0821d06a6068636b81a1085618c420582950a1a072414943538b1a18c4205862d1f3e00441a9866c834318c420586d71bba18cc316800d0ad217a42f782931066198425981a1051d1b5e318840b0c5a0a4c41986d70cc23be41474749815a015a0e4c00d019206d414d86330c5a1d841c78c931df20a3c3308f77044613240e482f68e431c8458a837b15e117fe4c38ad1149217fc56c46d790661b5c28647318fe63d2a394c12f035200040154725891635ca390c38907062b9238fc7190d2f0114175426b84d612cc34b835906191c5625284a305f51bfe28b88228283050417d449d8cd619ec25f433f85e63f4c17d433180860bea190c06f06cd0c5e1988b0915ce0cb458f4315862e0c5484942b385660b0216cc33f05b208620ecc1d9093a0c8236dc0d30eb91b46307800d22062472367ce11104d0e8e11a829286630e8c60d8331177104ce1d18133168d1b064f789f08d77048425f469b89de1da41474699885617ea334c61b0cd11a4658b868788e6262a1a9c6330c5a00342b48cb70bb620cc36b8353096519b614988330cc20a3a334c0e7051d1996529898b1642)))) (q (q (q (ReplayFast.packedGroup 6 0x16ec00040cd85f60b9a047c0f71fc2063426d800d19360334783840b038a42bc1e882fb04063d1c157808e819b326c07c82931fc20534079818d09b60a6403a8023000a033428682f305f616ec07e40cd852603dc1e684410cde13542d68310807f2e940d2802301ee003487380cd0b16102c26a83f5007e003c00c90cf0d9a12d20c6c1d7043e03dc37580f30e0a02f405b87330e1216040068afb0b8e193c65b830703a60634397430780460014221866f1065075e10f83070b0217ac18b84db052a0d2438686bf03ae00343274349801a178a18dc005001a10541a9872d1ffa284c5fd8c2b063e290218bc565001a136c79f43078a220894025800d09b6178a178c005001a282460f833918a905360a68529043f003410f41798cda3de430d8f06829b03dc0a6800d05e2001437984db060e008c294851f0a0a13542528fc90386163482882cf005a05e45d281a50c020c4e8108716838700340e143078a5203dc00683070626176c3eb814c8627003417886f300460c4c30a864e86270c1c07b814c860f0c1c25283fd0de603dc26d800505cf087433e82cf05cd0c1e3798529001a035c38a858d09de193a17ac03f204d0bc63a085290405089e2ec82268447015c1b0822300b10b4634d829285871dc416742bf800a0034292429796222c340f8801e851b09443d94247804202aa0ffc58903fe0a7a11ec655084507fe2eb861882e71b542a34003833a000a0b5c57d00620b54868405d848e057411e8e311fc2399c0ff8ebd02e63a2c124859b02d637ec2bc82f11d56017430f85b50786206413e8783198a09dc146405d83fe3af40b58dfb1fc2399c0b98e8b0af20a5c1e1827d00b90a5e0ff8ebd02d637ec7f08e671d7205cc74582490062014c02e827d1a321e243a8847700f5017602e8296848f3f8473381ff1d7a05cc74582490b3605ac6fd805d0af201f43a587531e22206466487af0b6908f60ff8ebd1fc2399c0b98e8b02d637ec02985791a6905ae7f08e6702d600e487f8eae82d700ec7f08e671d7207fc75e81731d16092402e8579221e3ad487f8eaf0f3e10b4682816a844f162c21c85f880bb03dc0ff8ebd047a3acc0b98e8b00ba03a42cd8fe11cce09242bc8dfb006201ec6f1874b0ea63c4440c8bbf0636089a11ec23d057e3aba11ec0e902e63a2c0ff8ebd1fc2399c2bc8eb91ac603dc6fd82471bc620c415b8433047a3aea15fc0050952213c123cfe11cce38c401a80e902e63a2c0ff8ebd0b3609246fd805300f61d2c7888763045d07fe12380e9057e0b0c7f08e6702e63a2c0ff8b411bf5091e0b98e8b03fe37ec0298fe11cce091c15f8d63060e3abc2bf82d11f42034415b815d05ea3bd2183c4a9057d07fe0ff82be85a33ae4219842d1d760efc75a42bf857e3abc1688e311fc2399c17b82d308062b9a168c1731d163f847338247078a37ea15fcfe11cce38c401a81731d1615fc1e487c50f060914228416b80760adc7f08e671ac63bd40fa8c291c623e1c69e80a302d50a365f18e9880c7018c6ab417382e63af42d28293051a358c41782290c620afa0b9c293050a3a647f08e67060e37ec12a831302e638c417b816505a6273c1688bf1033205a20b9cd6305e206d40b6c17302d90c4e7f08e671d560bcc77a827715890c1e7f08e6705260a2c6b1803b060e3bd416983131c610c1e1498fe100760a2c6b1830705e60bdc189c42901ee30a40b5430785260a1474c8fe11cce094c01d828b1ac62b1413b8eab085203dc61484ae80b7016c2e442ff8d2614da168cfe11cce0b446a342f19fc2399c6b181b505ea0adc0928eaf05e242d217ac1b500b63e1a0b6c00502d90bc67f08e67036a358c02d82b7024a0b0e2548eae837f06fc22386f305850b467988002816302c43ce42198afa0b54603821885971c2438886f484470c1c11142bd8e6a160c36f85e70c56148c35d4271800a0a7212fca6904be13744db425f94920cd4533425d8bb23862121c72d207508f60db805a843f136c325420d8086001405f813e840f081c28b850b1666121459c420794b2298424286fe83fb116c23081db05a1037e10584c704e609c406f825c83af12fc2b68c6c811b342433082428037004c00d808c83ab118c25a405b800a016a042c571003e02120adc15b16ed0716254840a8387184c2fc4185800a00342388a2c82f300145008bba82b711c45bd414d8942102a087c197021d01b6036815a829301546784085810a05245498369153d05261ba8381180504e6189836f06e20712096c005001a1b02095cd0116e9044e16a8fa081eb0e1c52f40f185fe0d22076c5f505bd033e104806f0055032e01186c8811f0bcc15e408781621092040c22500960a04040408596de29b41b58b6281031bac372865b051a1872002c081052a03d40028087095e1fd40c2408189ba001405a80bb026a1fd434140498a962dda002c0f7000901165578471155100163b7800503fa01140a683ab03d204b426e8139052608d46e88316808b00140fe8f24800b03dc00240278092033a002c005004603b40fe800d09b213740e181390faa0b2c0bc8bf10c6e433c013804519ca087c09582f50aaa1564053900d056a27241d240278c6e0bc417d86810e51001600281390385001626c80ed02922e6400280851bde03c40438081004e2e64078808503fa) (ReplayFast.packedGroup 6 0x22032c0e91c42376c0208e451c9e001c0328e5507fa391c02a80c5051901966ed8e2104a201047278ccd0b66049c2058f791e0e08fc2d7911900de0a2c07c8111016e02f4032810d019d044600280411c8a388408889d71f420cac5854111800e17ec10480411c8a333421684331c96394c0548ba50de641442f286e90d4a13cc720822306bd019622087cb0b5900260038009038101062c58047000e393c3e784450ed217ec01f80c72206143a003c0071bb601043188e5504aa3f8471040418c6239540038ddb1c9e187c7f08e210062049c2bc8c9b1c52010403285b51022206439e8783198a351c13b8e410222391c205843704de111422484691b0d044615b86311caa001c6ed8fe11c42049c316800d0ad233342d7806f1e0e35e41a6813f0c9901963188e55000e376c7f08e21024e18cc31685930b32391c7bc8f07022211142f7844101fe16b2020cfe11c42393c3e78acd1c8a09dc72081bf1ca610cc25d8b170b3211043b68e46800f001c0328e47031204a2003c00702da391c020812882db001c0b681b7031239120dbc61f173238842588e55082206dc712416d801a05b40948e4700761e520b6c42b001a1ff400683b882532e647108e45096239542bc861f025205b48784129896239545cc82531c4104460e2800d0ffa03240e181291f22394c6ed81110c220954727898f0866440c28d8e448253376c1428e29041e390413b81291caa095417d82cf158904a613e81f31e060bec09482388223003414d86110222075c38f8e2083af044400681c31bb6049c0e2c6311ca9044600681c31bb60a147148fe11c420444720827704a22b3a088cfe11c420a2c142800d0386376c0648611199a04443188e551c9e09544c7910305be146c09f8fa11c89070e003826280131f3c72284411c9610ac7f08e211b9620c43de8e2519361db47148e47013e00220e0ce4f1fc238842768e5505b603dc6ed8255204506de03780071aad01060208d3083131f3c003c007080a3912003c0f7096239545cc8e210af2094c1ff8e47000e3fac878400787fe391c72780f70962395440888170e7a08840038e4b0076443a0b6c8170442401a093ce251c9e049c72281890856011c0b6861f0b161f3c2b985fb040617e401f856b035b0a6c30b416d9c4a393c0c481271c8a00c4127859b0af2014c0f0863d08d2204439e83d902d906267128e4f024e3914023858b088a15cc3ad8e4b1c521f240b6d1011c8d049e0c18053049e166c03d822f04fa15e42198e5317c606fc7148e4104ee085c093877d08ea413a03dc05304aa15e401887891e221d44110881100f60f1c23a863c827f0c0c15d805c818b10ac2168f631c95022e04580c500be01842a7408d813a0232084c6b90a123d4207fc7cb0b0e400a004cf210e7a0154225800907b101a653c866900d2158200ec01d0192129448e829d0da2010c39f829502da04fc15b849903263f8407f8f490be212a42528631035a0204135840081ff0074254829d0da228f426a80ff0c6206da07fc189003b12a414e8295035e06a42b4801d0172178405084a5036a41d407f8092819b17bc1c583ec803b010c06381c3094a15a43fe829506b2076c7aa813d035e06d40d484ab1fc203345ee8299220613ac4cf801d04060b145e48997026e2f1200ec4a5095601d40ed81350e6a1bd4084801d03820d8a084c13d026a08c426b87c2819b070c02180c7015212942b484990ffa053c14a835903b63d5409e81b509563f8464785fb223a267c0e280cd02120b140f1832506863b420e2c1c3052a0d642fd8c931fbe04d4255801d0d261cdc23e807706c5070e3fe81af052a04d40d4835903b6135402180c7015212a414e911d0c620ae40dbc1c5012616bc1fa4189852a05b478f41799f920c320b4c1b71fd1058e14e82930c220a3a098c589057a04c2092c5810f4e023c2e2410f8e361c14389862b0fb103ce1b980f317822d341b48bb681e71b4c0b1837707062eaa071c5070a8503360c4810906b5023e35986ad0fb102067768e131d020494770406da01e012e002800d052e274a01fc06d079a003401f82030b1617e42b581c307a23e7426d84d5001a080c87380f305a21bac00682250102012c34f8309088501b626d806d007e0e44002850c80db063401f80f700da13542058ef9052a03e400682930c9e19a4872874303560002036c4d5031a03dc205822500960824006803f00da080c77c84db0dd61b940a6806f1f92070c2c6839920562e9422b84b50cb6197c27b848b060a035417b816880db00fc37586e5031a03dc2f585f3081601b4104817880db063407b840b07aa135405f8441017a02dc2f985eb09b600fc37586e506ca053400280fb011e10f403680e3063501b6152806c811f07cc3d688bb1192233c432825b0f1a41da036c0f901e602fc05e80b7097e10f420d806d204e1234087403f831a053407b802300ea0a6407980f90596023c37a82810d8a1b0c5d2803f079a17cc05b80bd017e13542058ca1087a01b417a408f8e02023a057ced30d523b52036c0f301f201e407b81c5000a01b422181e9032e1264378408f81f2053416580f3031a136c14c802301ee00140068fe1011e193c05380cd008601e4083849901fa071410686cd1bde1bc400080af05e503f607980f9020e03dc006875d0816)) (q (ReplayFast.packedGroup 6 0x57e14a82a0827f0a541404131852a08ca095c2950401048614a81de82330a5409040d1852a046204cc295013101e614a807880b30a5402c40cb82fe103204bc2950e390216650808480ff0e3412f8097025501ee14a822880a31a3c006899e809f0a540ff8362809b10ec886400780a20134215804f1bb2210c0034051809e3764202804d009e3764003cb991c3638cc01c8006809b0a540278dd91732386c0688e3f0076010407b8e39009a111c09f85851e86076c3ce81db04a60ffc71c8e371c6a11742258b22809b013c6ec80411c6e03dc01d80d11c7e2e6470d857900a21114719803907961ef47888f2100f601347138df508961e5471a404d809e376407b8b991c36034471f8ef9014e326c5f182ad1c4609f42958249009a346203dc0d100a2111471f804f1bb22e6470d85791c6600e41e587bf10261f143c187bd1e423c44020803b04a6201c15b82cf05761624715864900f6326c5f186631c4609f42c9822d077501ee71b80231c4e12b46fa84e52222112c4228ba11c6a0f8c1f083b5019501460278dd901ee3d0c06480a5037607e41bf404f81a238fc0278047088a38e412b8051088a1f3c02385730b16008c1018ded09b606b42228573034a0bc2028c00d0c5a031c881898e800f38e421580d11c7e10cc2168e3d1c6e176429a815f000e38ec3548639174e0adc10e82ce809f38cc0688e3f1fc238e470d804f1c4601ec3b18cc8809f38cc03980d11fc213e470d8e39009e10cc71e84a30c4a001a027c0731936389c0688fe109f2386c71c80331c7e15dc6588023078e3e843de87c50f7e060c16782bb0e7a3c843a988130ed601fc2518e2b10420144027833302ce38f43248e351cf615142d785970b2a188488b8e3709d212b2068ce390c62357c31886591c6604c47ae8e1b1bb209440688fa11c460b3c3588afa826310ac0c940d1852a386c2bf8dd900a6008c6e58fa101a21ef415b8f110c620b3c18c86b10a060b0c71a83fd0261060e6ec81890306388a0c4cdd91c36372c3e287831a8e095407487bf10261ef4790857f058e326c71381b7097643c42c98e3503120a5464d8e27056e008c064829b038211246fa8e370bb22e940d98457168618cc10082c1222e14d432341c180de19b41f841b79c4e03a430f81b31c6e37d42378e3883670adc8878441174a004c101825d16860aca0c9c42d1ec638da0c4c447088238f471b82e51bea38ec22484c482db19e43f24159874e1192077c57701dd054e2c4851d053d03b60768292829b3e041494143931611a458c413f8b0a110c0d94129816a06a42688442824f1bb40a64125852a0d62041c2950105041e14a81068213019c6bc4017801a005a082c1af052a0ba202dc29500b5021610485fe810317bc2d8406d83f61b7202bc1ed0a2a317c7b8404b853a005e02b8293050a00140e4804b002e00fa02bc08100960a4c14483ad00ae005c00280e90bb6082c39981050be61f4486f853309e201642d185bf0d8a446c176808500d90416040805709b6408c367408181023be207cc46b17d50206149804b0d8a03dc1428289075a020407b804b05260a1400b803f0b9a03ea040c22901f5012e07b904900ae001414990df0bf6176c896858f050a005c04080f91bd2012c1b282fb004d012e7d9804b162a042480f8b0e81f3412414985fb1df203e480f8f99202d03e614985510b16412404080570e82036c1d68017024a12d410384b7092203e408241258526176c896858f050a19f2040d0490bf6176c896858f05260a1402b8081024a049c24c81930d95049e33e875f0a921bfc40741258102412402b80050526437c2ed912d0b1e0a1412c8ef904d212643658ba50f6a050c22f81250cfa1d7c14b827b0f1e402a092c47f14de11ac3f140818bf60a4c144808108820692040c2930b1e176c8969049050a37a402585510b160eb402b800500b60adc0408f270a923eca07ec3b10db2138a02bcbe304f214b409280db000a09e485981fb002e176c07e86e5039e015c0ac803f09c60a24391412584f2036c00290b303f6176c09280fd039e0e4c02b8cb7048e1334144865a81fb036c0028279216607ec00b85db041602fc77c80a701761f5c36287a50216054c27080fd09c504962968278802f03dc2ed820b024a44b485986df0dce048400b882e824b04942c485510ce61b9c36f84ef216600142ed820b0a46016414886630b5642bc271412585120a4a088c675187503161018f630c2a069203ec58b044e1832038c2cd1f4101962c5807080bb017474185771cf101762bc857f1dc5010601d80f7221d001e7f080068013023c25c4007800e357c0208e451c9e38846ed82510012019403e8dcb1f421ef415b82cf05763c8402e80411c8a001c0df8e53018a11047258111069638a41728e5109aa0fe2088c0411c8a3be44228e2905ca3942062c5fb04060a6c13a80c880fb01047228007085610b421985fb1c96394c29380c880cb001c29d8e2104a201047228fa1059e01047228dcb0f8a1d4c3de8f211e2209447d08569000e33340328e550b021f1c41b8e2500a601f418c81250d5a08ac16d865b04fa11041f985df1c9611246fa8e2880cb01047228dcb0f7e204c3e287530f7a3c8439e857f0072001c09382db1042326c2208e471c52392c37b85c08013393c6ed806501d2) (ReplayFast.packedGroup 6 0x264c014846d166211cc5948b1303ee2b5c3a787b702f6200459b8509033d00a65898ad70052088210bc61f053a2c4c56b821f042e088637c8b3e843f003459d8471017e2ca210dc00d042f00140524029962600a40168ad706f6403a109c5f1167d081e52f8b13167e1a5c1c28fb283c70e0480741df8d2619e41b141ab80a2446c16d413d8cfe04f41ca82f8814f0b4c166800680c300ec0d5863f00c2029a0e3ce930a063b6a0dfc7670fdd06c6338821280ef11040d886330166324c00680c9008201dc0df90d71fbe0d5a0dfc14d1f3106c62b9844100823d8c0e3840b0882071c10185fb205609847cc81bf08b2115c0dd803f053603240d883bd06ae104c34241c7888217ec8738f99029a3e6422090d71fbe115c1ab81bb219e15020afc5d90bfa057c2fc40098c6200220dcc6ab0d5e1d520dac2db2256267a0cdcf790b521182053c0231f62029c0d481af089a00ac136828700f10616204840e8073168c01c41818d52071a0a3c20f028e092a0a7c5a50c62100c4e24147856216943188afb09b62712093c40b0b5a3422063c529018e049c098c005141d031e0a781310dc61ba40938147000a0034063869d09c5053e37186e9024e051c002800d0de61bb428286010b721da406b858d094a066c16783130059051e00685810ed20132086cbf508e22fda071c005030a28a2063c5fb0d26070c17f40b19f8a1302035c4411ec500e61fe8fde806f00e401b404d80f604642e54047884e179427a86cb107500be0718b250a262ce2010d105094e02c40238f55029e1f3c253804d0b2208840da8021082e06e406c90c5092a137426a802f03be088c00c81e2809b129c110804d095244143e784a11f5a085a026c5910ff500862538591004212a417d821e804316448629101004201ac06380f7029e0132063c047044203640ed8f5502c501ae010829d008e088406c806b0412129c0ed81b1036a164400280d504361f3c08684db05ee1f0a026c67d06f2051c5974021892a129c023822101b2076c0da8591220200347aa804d018e117402884dd09aa0f3c0108223001a15a40ed820702c60c0c32b81810b7a0162111c1db05ee0c0c0b1402f9c9a3bac7098eed005e3bba110c0c9094e02c210fc7cf09ba085e26d850c829f1284880814f092a35cc2ba870d042e0f5a0a7c04721de433c6c68495029d085e88d804c840f076c184816281b303640d8833a831f152478441838a261d62058c00d016217ea026c047009900561a7801482f3005c305415f8c6602ca08dc5af00de060a060c7cb07ea16ac0bc40198032029400685690182046c0af86930629046e00c80a5001a15a418040c1872a18c40c740a58032136c04ec09d072a0db204ec019013a0294276409d8ce614dc2968074803320cc08d850d0a5e0e54060809d003202e41d4411b842e14b4103856910660a4c14e809d0e6a184402c834d046e046a04ec09d00e9086e06c815101a9081e419811d040e085e1ca850c840f14b403a82070033003c00c83a306cd081e0fd907500460352091ca9d08422aa426d8aba809f170c30787371fce0a4c164845f07ba013c203870b0d2601941ff812283ff007c52b41e180320c820ebc4730221073e2bd83ca8357029c5ec41938ce2199c2ae8722831313240e7411d8dbe1b9c04e80590dde008c2e78292813b12ac377811d0dda0ecc0028589013a029427787130ce60a4c32782351065047604e829c814b02fc3cd409d8dce1b7c32183df013a129c2f880a482031b7c37381ff03ad037e080811c815707e405580de826708e426f813282fb1d342388958810f01dc2ec800d02fa1094043868d040d05f603b83ff029903b62a9817c80ef003403285d900ee102c0498c8f031203245d28f9903620a6c66381ab08b21dcc20987ed02cd02ce31680ed029a03b4059800d0ad2176437281e1084a1a3400c819302c507961e9809281db17b400685690bb206ec36c86e50e8e07843798f0703ca194422c80ed068e058a076c6f30dca17b400685690bb206ec36c874703c20794328903f01d906262c48a2083031c0439a8d9882a700342b481050302199c36f81528303041439b86ab027e06040c486790e6e162400686ab027e17f41ed83ed09be136c0488093046e0c520c4c1050d5619140b341818b12111433985fc8247064c04941058246041208dc70b001a0a6c0648555192616f40c4811b1df20bac14780430ab5041631686310e6e003408287fd0aa605f4052c0a50125041639b863103010186030805f0209071e2bd81c7174e1efc2a68f18816300fc3e740ad815a02c2036c0dd00d90836002800d17de00140068335063a2852105c0050535047601a811d0435029607b80a39e86028c052820783220dfa094c2950251054e14a8152811f0a540474201852a33f2004c2950011022e14a808a81630a5405840ab852a02aa0ffc295057907f614a81fc83d30a541984117852a045a0f2c29503c9078614a875683bf0a541c74095852a02520ebc2950bc5073e14a865e83930a5428c410d852a0432036c29500d9071614a853c82fb0a540be41c3852a10fa0e0c29506a106ee14a865a836f0a5421740d9852a03620d9c2950ba906b614a87c683270a5412040a1852a02820c4c2950b6d060e14a856282ff0a542214001852a00020b3c2950545))) (q (q (ReplayFast.packedGroup 6 0x3ab41a0811f1c86033c0458ee1019610ac25684e7092e3b7a065c11d0b120d940118c930ffa14040c1873081173f8473c827701ee0b340568ee304a631ec3bd878b00823b740b08ead04ce0d0408f8e43019e066402e84470116032a067c25f1fd2067477040cd9fc239e4128824504a638347498fed1dc5022e7218fe11cf207d43be88130ef63c4412982d301be057405980f70852022c74983ff07760c9c0e340cb89363b7a064c6a30d4e1aa440e40c58816262a061c00d04f102f62228020816f11f489640b39c1a059472140b18956390a038c25100e102b63588631001228cc08040ab9dc63a4c6648e0c81472b3458b8b0913162c8458c81430db5027609c86c5004d0246348800d2045018e36f80628107110488e40678476019c0cd407b931211cc5744045853a2c440228a5d00f6052c59e407b808a29740028e5d1f6600bc2858b27166a1154361807b0e921fdc339873309b61f4402386b480f7011452e85051cb63eca022c0bf043617ea01fc5570ace1764304402987d220dc233400f814601ec07b8017079a13542058441017e02f405b803f001e0e7401480cf024e05441544029814602fc01f800f073e0e7400684d3005219bc022402989b60014419400f89b600144198029001a00fc26980a3016e02f4223807b01ee0f34205866f01221c4c188830f001e033c22680828123028c006803f01ee1e9c220807b079a102c26a8017034a1c1c1494029814601ec26d800d007e1ce42698741016e02fc220844701ee0f3420584d5002e16240e28497179617dc643860d0eaa13ec0148fc905060d740f5809c807f01ec07b80a3079a102c26d800d007e071437386ef012219ac01187130d2a0622052c07f0422009a051c0a3001a029403d80f7081616242fd90e70406127c0e1825d023a183426490cf07e9029625380a3801a00fc2fd409d832e05fa03dc18d0b0200343d3810f076e01ec79f409b8b463efa048c6e70cf619ac37786df00460b72044cb7104e21222042c7010e0a01ea041c115204d020600d840a805f00f4017821b007a00bc00c803d005e0a4c14e86110e6a10ac282813503f2082c1de8081027a1a2406882b5030e3d0c1f74081807a00bc282821d09ba10ac1058293053a18440fc8135077a1cd4095868715ce047468b402f8a26020401e842b005e26542398feb167a020c4f08b15067218c419581d9003e077c5784083897a0d944074081801a1a6201ec515010200f4006842b019100f64da842b14ba11c40418a530d7a294c52e81f1111a05140ff80f7040600f4062845308161bec197408394ba11c44da81f1130a294c09b8c9714ae292c26a8a59028a1c8437d80b08103145426e8a5280fb0ffc049406d8042102a031c7330361017e37782e280930034052400f801e078201ec00d00f900a62b381e88037006c07b802902ea00f40418088808b0a9c185402980361374022801b1abe00a45cc82930c5a03dc1bf809b009200ec17540498bb609cc26d81a70a19006e1498d5f001a18b4048817700c60df400d803b17b207442ee82ea808f06b454a84870d5a06ea014cd5f005200340514029801a15a431880450b1217a402380910c6618b41ff8121019a1b64014404789ba355c006837d003605bc022800f00be17a400680c30156058a022c42909ba018a014c293010220ca008c5ed0022113c39285d90bda004421386c3089e32dc0228093094200a2008c00d002202b40f24045832a0644073908502be0d82014c00d0091004e0148013001a0014023806d0d86038c022851516be0cac18f8c391786043406b872280db011c009800d008a17441aa404780a2004c023911b0a0a00a40c5870d0a4200340be815b040203540aa8d7308f635dc002810d00da30cc3f387eb0f72027461d83af16bd01b6009800d000a02742e8404780520144009818b040207ec00080470d8636ac29084cf0aca0352023c50500a200a400980dd00da003429c80850ba2011a036cf230e1a40a2023c00d186e07ec0c5800107aa0144100841f083a115c03680d514f230cc29081510d6e043402390430d162e6c3f48158810b25ac289895880af048488b40138052014428282db00260126361860f123e012420e873500b215a424e85ab09fe1182024c73501661bd2009c0290a0a02142398c3b0a2e048c028856905b601240c5860f0042032c649879900ae3e0423081cd01ca004c37e81170125032e307812f0276038436b911d00ae0fac20f85e0810b267428989a68027076c2ad801301b1015e4158a79012501260c5860f04fe12146bb84fd0e16107c88f85e107ce1b1c2c491010fd900a6024802903ae0034313404980ae30d4285812300920b6c028808503f20062042c7350c1e17b42f381fd0526021416b404980a203740fd8ba51e46117c22e85a71fbe042c024405788e611c428389a1001a311a014c5d10221007e014820715ae015c0bd8b3b0052297c0f680cb0a0a145407a8b292032007c59840cb82f6090c59d802914be07b406588050a7d032e3dc8dc91625015e583817b167600a452f8ad70196015c59440cb960e2b5c0bd8b3b119e2c4c58f80cb08322cc423587a0819700a452f80cb166d05ee00689930052297c56b85f1165211cc28a8775162500a610b8b3b001a264c01484731652084c10b8b3b001a) (ReplayFast.packedGroup 6 0x4c407b800300ae007c0078acc803f016c15b80591c060014006842b001e005c2fd81a3003d016e006805b0856003c2fd81b70d26004202dc2b700b33e847f08de480af0014007836c809f0014094805a808b0034022804d9fc2012e00d8029801e003401483e8808301d414c80230e66026435a85a50c9d004e0108013007f003c3e74013807e00342fd80c700263b5a01fc0411ce600fc5cc8e08807f00fc7628e9100a600cc039842b01d209343e64041807e3a442158ec501d203dc4188e08807f3b4c2208ecf001e00fc76280171d3e174c04f81711fc239ca01fc449089617047644021802a0a72009c02100263b4a016c0150095009605083a080430054020401f951e00643f84011804a0014008829c802b006c318801100ce00540364011801a00442f8801f002a11048958153134a0fec19b81e68023005400f80510022324c30784610042042403e4011803e0054028860f001a06d411e8569007e17b439a86c3005a016400880fc805b00547c0800d0ad200fc30785ed0d8612cc046401f803e00540a6402b856e0e7c3a2401f8036007c0158067004100ae00f859107820034030802d0056262a00fc631003e3f841f4401f802a102c00680c5003e17c4015cb1901a62c840d08b090e4e416200fcb1901a600342b48b17005e028c5848301003e1cac07540158036005405e80930cda170200ac01b009e183c006863300ee16bc53c8f071fbe03fc2f7812514f216bc3198f0701fe16342f787cb01a213240b3800d0ad21db402b807900ca17640378f6d009a3f7c015911903aa005417d82cf010201ea03bc093004210e4298404d8b0218bc026809b0bae07040df8f07017a024a027c63307ee024c03c8067191e0f74307800d0ad2013c29881091e0e44642ec807700ae17f42c68083056e0b3c1f28ef500022d0c182832d039206cc381408380ce01e42ec85fd0b1a01dc1fb809322323c1c1fe807b0562020417982a705f6000403f40818bb217f42c682b101e62d0c7b2407b80f217642fe858d001a007c66382fb05de01ec0574079801a15a42f687350bce440403c860f0036024c0378ca1012d01e6880807900fb006c04940798bda1c3c650816680ef021c033c3cd0c62020403e83cd0c620204319862d0bde16bc0378f070212161c04180c080c317c4010405f9f02019a014c581005100ee01983c8806343f4311401d886a19f2000cd83003a0a4c06d8000805708dc30883290f0e03b42c48586800309f40f981af0352010c03c80010ee600ac06a81070072132c05c80a902c601a401085ac805b000c233814f07d1000e00d80031d46176c00b802d106a024c14e402d805a000c751803100761dec788829304fa0a14055403b805a3b8c7f08e7904a6000c751801700ba11446a38e4300c23832018c0031d463f8473c82cd05763b041a58eac805b000c0bc8ea28007000c760802d0c6200ec41780031d8200b4318803b003600c201dc5a10b3e06ec3d340319c1a3f8473c802d015a3b940b5877f101a00c4350803b019a0b542be85810c62023c35986ad0da604fc10c865d0c763b7c4358eac807700b40568ee50b02000c7608fe11cf200ec36986eb0dca046402f86a109be1a4c23e88f1097e055c31a8e0d0062094410c405f80063b0401d86eb005a1b9408c882e807700b43188cf7010a02da016cfe11cf23b8c129802d0d4200ec77282d500be390c0fa877f0f46022c03b8ee31fc239e402f8e4303ea1dfc4068253005a1a8402e803b1dca0b540c28edf1ea6427c75640779fc239e47718253005a1a8402e803b1dca0b5402f8e43030a3b7c17b81150ca602c40a0807681633b8c7f08e7900be390c0fa877f0f4600ec77282d5005a1a84129808b85fa0cf400d80b280ef3f8473c8ee304a600b4350805d00763b9416a805f1c86061476f82f70ca604540018ec12196022c716849100ee0772045c02d0e6e1e9c0458fa91dc63f8473c805f1c86094c01686a100ba00ec77282d5006a000c059900f05b1022e016803b0b720964327405f89323b7c01d805f1fc239e47718ee505aa0aac3bf880d0c7231d202fcfe11cf200c470680f7003900ee2558e431dc63f8473c81f50efa204c0018ec10dde162401686a104a606e430f8544805b3f8473c8ee304a6007c7f08e7900063b04016858900be3ab415d8ee3092e3b7c08184ab1c8607d43bd87811efe1d94320832719e900b67f08e791dc6094c38c801e80073f8473c8277059a000c772802d0da600ec771871904a6199463d403b805a000c7f08e79059a00ec31886d31dca3f8473c8d5f1c1a19940b5403b9fc239e413b80031dca15f42c086310d422d9c7498245042a1dec3c58d8b011200ec0358edc8077099c13283450c0e0322016cfe11cf2000c13b802d0c6217ec3d384471dc200ec79f4041801e0a7201dcfe106ca39e41668ee50daa2d340b68f7b00fe130c19f402d80063b947f08e79059a09dc1b28719007610ac2fd800d020a2e3401686d505f605a4770403b9fc239e41668ee304a609dc63d877f101a000c38c8ee50076111c0b98ee0807717ec0828b86800700ec00184ab0165000e7f08e7904ee0b340568ee304a631ec2518ee10f021d940588fe11cf20b34001403b9fc239e416680ad1dc6094c13b8c7b0ef63c843c580f70076010476e816104ce)) (q (ReplayFast.packedGroup 5 0x1e0018e11000b000c00080bf001e0242001c01b01f6000c00280dd01b63de40034005800607ec00d80bf017602d408d806d0009001e05f8018800b000400680bf00322fe40d540038002003400e80070112000c783805f025a0c8c0044003802200340038089003a0824000801b000a04cc39d800b000601fc89184710cde123a005c011000e0a4c099873b003a08dc7f0839d002a448c15381d30f623c5c380839a800f004400e8007003a006c005800304120034009873b073a448c33785fa8027007400d800b00060824349839f052614dc37081928007004c12b8002801700741048011000e1a4c0058027013a14dc0c9829280170d9439d838d2246074c0e580250149001e783805f000e002a00ec01b01f5005600d800d0039001e19a831d000200142af820c8007000c7f08dde800702f46fe80031c060054003842d00d63802003c003003e051c05e81131bf9000e0168e03017a37f41078023002a0ac40018fa1056e0b5415d80a71c1637e40218f29023e07140278f970b39000e219842d1c0e38040038003077d001e0038147006a0b4c009881f0efe20342bc84a31c161aa467084931c09007e0568e0a8033000400d806d00a1002e0028001001a11e415f820d064603e2004c46b16a5000e00680c720910006007804d0012000c00086ce8007006401f8003001615fc026800901d2007c3b58fa100aa0aec758802900e23b1a014c0050409007e005804d001200fc001802f094a12ac3128eee8033013400f400b8012126400d8019001200047f0800b1d0600fc02e80031bca00cc0268e7f007612ac3e08e85101a060431c8ef70da600aa00ccfe100163a0c01f80030036379402680e9029239f2005c2931fc202b4742804d001200fc001800d04fa006472c802907fa00e42e684990d421acc35681bd1cfe002c0788289012a3992014cfe100363794029803f000600cc0748ced1cf90066142800b807e000c7f0801b015a3a142bd8de50066013400480e9094a12647408e7f005e073c3de87db0ed602b47428639001601542408e7d096e0ff403440099fc2002400d800500320124018800f006e00a4063803d05c100de0028482806300647f08009052609f40f98005001a003c00b85eb018e17cc07e8031071219fc0db82fa80630a4c13e81f30e66018c30280470081006600d803f00063f8401b8009008a003400780290bf610ac05f818f161207bc19c8031104a180c0774011801e0042004cfe1003600241f48019000a015a00cc0050032030a004c005001216cc0258045000a27344da89d3070218a2004c0190011015e4e689b503c6274a00fc03f001e) (ReplayFast.packedGroup 1 0x420004006800f090e031c056800d001e005c02384870b0201042e64001800a00340018001001e408c75f800716120a4c7d9901f0ec1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28352 : (runProg 6 (evenMask 217) (s28352,get4 s28352 0) p28352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h28 h36 h48 h70 h84 h86 h88 h96 h104 h106 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4970,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1854,(R Z5654 u96 96),Z1854,Z1854⟩,⟨Z2806,Z6831,Z2806,Z2806⟩⟩,⟨⟨Z172,Z4098,Z172,Z172⟩,⟨(R Z1153 u24 24),Z5106,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2107 u42 42),Z5988,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3011 106),(R Z7274 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4332 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R (R Z5248 u36 36) u84 84),Z1356,Z1356⟩,⟨Z2345,Z6234,Z2345,Z2345⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z632 15),Z4732,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1514,(R Z5382 u86 86),Z1514,Z1514⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6532,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z914 u84 84),(R Z5007 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1918,(R Z5720 u96 96),Z1918,Z1918⟩,⟨Z2876,Z7052,Z2876,Z2876⟩⟩,⟨⟨(R Z218 u6 6),(R Z4148 u96 96),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1256,(R Z5143 u96 96),Z1256,Z1256⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6102,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3071,Z7445,Z3071,Z3071⟩⟩,⟨⟨(R Z482 u42 42),Z4420,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u28 Z1401 28),(R (R Z5276 u36 36) u84 84),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u106 Z2381 106),Z6280,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3265 63)⟩,⟨⟨Z694,(R Z4863 u36 36),Z694,Z694⟩,⟨Z1553,Z5509,Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6572,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z5049,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u118 (R u70 Z1960 70) 118),(R Z5765 u36 36),(R u118 (R u70 Z1960 70) 118),(R u118 (R u70 Z1960 70) 118)⟩,⟨(R u49 Z2932 49),Z7127,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4214 u36 36) u84 84),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1293,Z5184,Z1293,Z1293⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6144 u104 104),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3152 127),(R Z7690 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4518 u96 96),Z512,Z512⟩,⟨Z1447,(R (R Z5316 u86 86) u96 96),Z1447,Z1447⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6334,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3324⟩,⟨⟨(R u15 Z732 15),Z4912,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R Z5541 u96 96),Z1712,Z1712⟩,⟨Z2684,(R Z6644 u104 104),Z2684,Z2684⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,(R Z5072 u84 84),Z1037,Z1037⟩,⟨(R Z2028 u104 104),Z5867,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u42 42),Z7216,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4274 u36 36) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1320,(R Z5222 u84 84),Z1320,Z1320⟩,⟨(R u108 Z2288 108),Z6194,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3210,(R Z7750 u104 104),Z3210,Z3210⟩⟩,⟨⟨Z576,(R Z4560 u36 36),Z576,Z576⟩,⟨Z1497,(R Z5354 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6440,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3413⟩,⟨⟨(R u79 Z754 79),(R Z4936 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,Z5584,Z1799,Z1799⟩,⟨(R u113 Z2743 113),Z6754,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4977,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1864 108),(R Z5662 u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2826 63),Z6836,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z188 u84 84),Z4116,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1159 88),(R Z5116 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2115 106),Z5996,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),Z7296,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1387,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1387,Z1387⟩,⟨(R u48 Z2351 48),Z6250,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z647 79),(R Z4770 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1518,(R Z5389 u86 86),Z1518,Z1518⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6540,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z5012 u36 36),Z935,Z935⟩,⟨Z1923,(R Z5729 u96 96),Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u54 54),Z7081,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4168,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1264,(R Z5148 u36 36),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6110,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u28 Z3086 28),Z7584,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z486,Z4450,Z486,Z486⟩,⟨(R u28 Z1405 28),(R Z5283 u84 84),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u106 Z2391 106),Z6292,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u70 Z702 70),Z4868,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5520,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6590,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,(R (R Z5057 u84 84) u86 86),Z974,Z974⟩,⟨Z1977,(R Z5781 u36 36),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z7145 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4230 u84 84),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1297,(R (R Z5196 u84 84) u86 86),Z1297,Z1297⟩,⟨(R u108 Z2223 108),Z6158,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),Z7702,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4532 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,(R (R Z5330 u36 36) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2512 49),Z6406,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3335⟩,⟨⟨(R u79 Z742 79),Z4919,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5548 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2696 u84 84),Z6664,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4058 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R (R Z5078 u36 36) u86 86),Z1063,Z1063⟩,⟨Z2034,Z5942,Z2034,Z2034⟩,⟨Z2995,Z7239,Z2995,Z2995⟩⟩,⟨⟨Z353,(R Z4294 u86 86),Z353,Z353⟩,⟨Z1331,(R Z5226 u84 84),Z1331,Z1331⟩,⟨Z2303,Z6202,Z2303,Z2303⟩,⟨(R u118 Z3217 118),(R Z7802 u104 104),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4584 u36 36),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1502,(R Z5362 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2535 113),Z6496,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3434⟩,⟨⟨(R u15 Z760 15),(R (R Z4941 u86 86) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R (R Z5598 u36 36) u96 96),Z1809,Z1809⟩,⟨(R u118 Z2782 118),Z6761,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,Z4983,Z875,Z875⟩,⟨Z1892,Z5675,Z1892,Z1892⟩,⟨(R u127 Z2841 127),Z6860,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4128 u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1218 88),Z5129,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2135,(R Z6004 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z7350,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4366,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1392 u92 92),(R (R Z5265 u84 84) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2358,Z6260,Z2358,Z2358⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z658 79),(R Z4781 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1533,(R Z5421 u36 36),Z1533,Z1533⟩,⟨(R u113 Z2577 113),Z6546,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R Z5020 u36 36),Z941,Z941⟩,⟨Z1929,(R Z5753 u36 36),Z1929,Z1929⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7106,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4184,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,(R Z5156 u36 36),Z1285,Z1285⟩,⟨(R u106 Z2181 106),Z6125,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u108 Z3111 108),(R Z7598 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z496,(R Z4476 u36 36),Z496,Z496⟩,⟨(R u28 Z1409 28),(R Z5290 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2398 u112 112),Z6310,(R Z2398 u112 112),(R Z2398 u112 112)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u70 Z711 70),Z4880,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5524,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z6608,Z2645,Z2645⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u28 Z984 28),(R (R Z5062 u84 84) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1989,Z5791,Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z7162,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4250 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1301 28),(R (R Z5200 u84 84) u86 86),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2235,Z6170,Z2235,Z2235⟩,⟨Z3175,(R Z7714 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),(R Z4544 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,(R (R Z5341 u86 86) u96 96),Z1481,Z1481⟩,⟨(R u49 Z2520 49),Z6416,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3357⟩,⟨⟨(R u79 Z746 79),(R Z4924 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1753 106),Z5554,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2700,Z6700,Z2700,Z2700⟩,Z3672⟩⟩,⟨⟨⟨Z139,Z4068,Z139,Z139⟩,⟨(R Z1072 u86 86),(R Z5085 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 Z2044 48),Z5962,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3002,Z7244,Z3002,Z3002⟩⟩,⟨⟨(R u70 Z380 70),(R Z4308 u86 86),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1335 u92 92),(R Z5234 u84 84),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2329,Z6210,Z2329,Z2329⟩,Z3222⟩,⟨⟨Z602,Z4630,Z602,Z602⟩,⟨Z1506,(R (R Z5370 u86 86) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2540 113),(R Z6508 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3458⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4949 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1814,(R Z5606 u96 96),Z1814,Z1814⟩,⟨(R u118 Z2793 118),(R Z6772 u104 104),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z888,Z4990,Z888,Z888⟩,⟨Z1899,(R (R Z5714 u36 36) u96 96),Z1899,Z1899⟩,⟨(R u127 Z2850 127),Z7040,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4138,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5137,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6018,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3061 127),Z7422,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z462,(R Z4380 u96 96),Z462,Z462⟩,⟨(R u28 Z1397 28),(R (R Z5269 u36 36) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2368,(R Z6268 u104 104),Z2368,Z2368⟩,(R u127 Z3260 127)⟩,⟨⟨Z671,Z4824,Z671,Z671⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5463 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2597 49),Z6558,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z963,Z5027,Z963,Z963⟩,⟨(R u118 Z1956 118),(R Z5759 u36 36),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2920 49),(R Z7121 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 Z282 70),(R Z4194 u84 84),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u28 Z1289 28),Z5162,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2203,Z6132,Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z7617 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4502,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u28 Z1413 28),(R Z5306 u84 84),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u48 Z2468 48),Z6320,(R u48 Z2468 48),(R u48 Z2468 48)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u70 Z717 70),Z4907,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5532 u36 36) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u36 36),Z6628,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4010 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R Z5067 u84 84),Z1023,Z1023⟩,⟨Z2016,Z5809,Z2016,Z2016⟩,⟨Z2978,(R Z7181 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z331 79),(R Z4260 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1305,(R (R Z5207 u84 84) u86 86),Z1305,Z1305⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6182,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3200,Z7729,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),(R Z4554 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5350 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6428,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3395⟩,⟨⟨(R u79 Z750 79),(R Z4929 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),Z5564,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6737,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3690⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4086,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z1099 u6 6) u24 24) u54 54),Z5102,(R (R (R Z1099 u6 6) u24 24) u54 54),(R (R (R Z1099 u6 6) u24 24) u54 54)⟩,⟨(R Z2053 u36 36),Z5970,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u106 Z3007 106),(R Z7250 u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4322,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1339,(R Z5244 u84 84),Z1339,Z1339⟩,⟨Z2341,Z6222,Z2341,Z2341⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z612 u92 92),Z4698,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1510,(R (R Z5374 u36 36) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z6520,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3467⟩,⟨⟨(R u79 Z785 79),Z4966,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1847,(R Z5615 u36 36),Z1847,Z1847⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6807,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4971,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z1858 108),(R Z5655 u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2811 63),(R Z6832 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z174,Z4100,Z174,Z174⟩,⟨(R Z1154 u24 24),Z5110,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2108 u42 42),Z5990,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3013,(R Z7275 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z426 1),Z4334,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R Z5249 u84 84),Z1381,Z1381⟩,⟨Z2347,Z6236,Z2347,Z2347⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z634 15),Z4750,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1515,(R Z5385 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2569 113),Z6534,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u86 86),(R Z5009 u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1919,(R Z5722 u96 96),Z1919,Z1919⟩,⟨(R (R Z2882 u24 24) u54 54),Z7057,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4152 u36 36),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1259,(R Z5145 u96 96),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6104,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u28 Z3075 28),(R Z7446 u104 104),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4426 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u28 Z1402 28),(R Z5277 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2382,Z6282,Z2382,Z2382⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z695 u6 6),(R Z4865 u36 36),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5510 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6576 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z969,Z5050,Z969,Z969⟩,⟨(R u118 Z1967 118),(R Z5766 u36 36),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2940 113),(R Z7130 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4216 u36 36) u84 84),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1294,Z5191,Z1294,Z1294⟩,⟨(R Z2215 u47 47),Z6148,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3153 127),Z7693,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4520 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R Z5327 u86 86),Z1452,Z1452⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z6336,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,Z3325⟩,⟨⟨(R u15 Z735 15),Z4913,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5542 u36 36),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2690,(R Z6652 u104 104),Z2690,Z2690⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,(R Z5074 u86 86),Z1038,Z1038⟩,⟨Z2029,Z5886,Z2029,Z2029⟩,⟨(R Z2990 u42 42),Z7217,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4276 u36 36) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1321,(R Z5223 u84 84),Z1321,Z1321⟩,⟨(R (R u108 Z2293 108) u112 112),Z6196,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u118 Z3211 118),(R Z7751 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u28 Z577 28),(R Z4572 u36 36),(R u28 Z577 28),(R u28 Z577 28)⟩,⟨Z1499,(R Z5355 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6446,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3417⟩,⟨⟨(R u79 Z755 79),(R Z4938 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1800,Z5586,Z1800,Z1800⟩,⟨(R u113 Z2744 113),Z6756,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4978,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1867 u104 104),(R Z5663 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2834 127),Z6838,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z189,Z4120,Z189,Z189⟩,⟨(R u88 Z1161 88),Z5125,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2116 106),Z5998,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),Z7331,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4358,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1388 u92 92),(R (R Z5259 u84 84) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u48 Z2352 48),Z6252,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z4774 u36 36) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z5411 u86 86),Z1519,Z1519⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6541 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R Z5016 u36 36),Z938,Z938⟩,⟨Z1924,(R Z5745 u96 96),Z1924,Z1924⟩,⟨(R u118 Z2886 118),Z7096,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4170,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R Z5149 u36 36),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6112,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3100 108),Z7587,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z488,Z4464,Z488,Z488⟩,⟨(R u28 Z1406 28),(R Z5284 u84 84),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u106 Z2392 106),Z6298,(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u70 Z705 70),Z4871,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5521 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6592,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z978 28),(R Z5058 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1978,(R Z5782 u36 36),Z1978,Z1978⟩,⟨(R u113 Z2952 113),Z7151,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4234 u84 84),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1298,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1298,Z1298⟩,⟨(R u108 Z2224 108),Z6160,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),(R Z7705 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4534 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,(R Z5338 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2514 49),Z6408,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3351⟩,⟨⟨(R u79 Z743 79),Z4920,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u42 42),(R Z5549 u36 36),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2697 u84 84),Z6670,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4060 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,(R Z5079 u86 86),Z1064,Z1064⟩,⟨(R u48 Z2038 48),Z5950,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u106 Z2997 106),Z7240,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4296 u86 86),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1332,(R Z5227 u84 84),Z1332,Z1332⟩,⟨Z2304,Z6204,Z2304,Z2304⟩,⟨(R u118 Z3218 118),(R Z7819 u104 104),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z593,(R Z4586 u36 36),Z593,Z593⟩,⟨Z1503,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6498,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3451⟩,⟨⟨(R u15 Z761 15),(R (R Z4942 u36 36) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1810,(R Z5600 u96 96),Z1810,Z1810⟩,⟨(R u118 Z2787 118),Z6768,(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,Z4986,Z885,Z885⟩,⟨Z1893,Z5679,Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R Z6865 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z193 u84 84),Z4130,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5130,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6006,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3051 127),(R Z7355 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4370,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R (R Z5266 u84 84) u96 96),Z1393,Z1393⟩,⟨(R u48 Z2362 48),Z6262,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z659 79),(R Z4782 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z5429,Z1536,Z1536⟩,⟨Z2594,Z6548,Z2594,Z2594⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z5021,Z943,Z943⟩,⟨Z1935,(R Z5755 u36 36),Z1935,Z1935⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7118,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4186,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,Z5157,Z1286,Z1286⟩,⟨(R u106 Z2182 106),Z6126,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3114 108),Z7604,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z497,Z4478,Z497,Z497⟩,⟨(R u28 Z1410 28),(R Z5302 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6312,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u70 Z712 70),Z4897,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5527,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6616,Z2647,Z2647⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z985 28),(R (R Z5063 u36 36) u84 84),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1990,Z5793,Z1990,Z1990⟩,⟨(R u113 Z2958 113),Z7169,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4252 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1302 28),(R (R Z5203 u84 84) u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2241,Z6172,Z2241,Z2241⟩,⟨Z3177,(R Z7715 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),(R Z4548 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,(R Z5344 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359⟩,⟨⟨(R u79 Z747 79),(R (R Z4926 u84 84) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1761,Z5556,Z1761,Z1761⟩,⟨(R u49 Z2719 49),Z6706,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,⟨(R Z1074 u86 86),(R Z5086 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 Z2045 48),Z5964,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u106 Z3003 106),Z7245,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4310 u86 86),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R Z1336 u92 92),(R (R Z5236 u84 84) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2330,Z6212,Z2330,Z2330⟩,(R u118 Z3223 118)⟩,⟨⟨(R u108 Z604 108),Z4644,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1507,(R (R Z5371 u86 86) u96 96),Z1507,Z1507⟩,⟨Z2541,Z6510,Z2541,Z2541⟩,Z3460⟩,⟨⟨(R u15 Z766 15),(R Z4950 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,(R Z5607 u96 96),Z1815,Z1815⟩,⟨(R u118 Z2796 118),Z6775,(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,(R (R Z5002 u36 36) u96 96),Z889,Z889⟩,⟨Z1906,(R (R Z5715 u36 36) u96 96),Z1906,Z1906⟩,⟨(R u127 Z2852 127),Z7042,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5138 u36 36) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2168 106),Z6020,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3062 127),(R Z7437 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4384 u36 36),Z471,Z471⟩,⟨(R u28 Z1398 28),(R (R Z5272 u36 36) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2373 u42 42),Z6270,(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u127 Z3261 127)⟩,⟨⟨Z684,(R (R Z4849 u36 36) u96 96),Z684,Z684⟩,⟨(R Z1549 u96 96),(R Z5464 u36 36),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2598 49),Z6560,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3875,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z964 u84 84),Z5028,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u70 Z1957 70),(R Z5760 u36 36),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u49 Z2921 49),Z7122,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4206 u84 84),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u28 Z1290 28),Z5163,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z7629,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4508,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u28 Z1414 28),(R Z5310 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R Z6324 u104 104),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,Z3317⟩,⟨⟨Z720,Z4908,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5533 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u36 36),(R Z6632 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1025,(R Z5068 u84 84),Z1025,Z1025⟩,⟨(R Z2024 u104 104),Z5814,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2986 u42 42),Z7184,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4266 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1306,(R Z5208 u84 84),Z1306,Z1306⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6184,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3201 u54 54),(R Z7734 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z562,(R Z4556 u36 36),Z562,Z562⟩,⟨Z1494,(R Z5351 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6434,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3397⟩,⟨⟨(R u79 Z751 79),(R Z4932 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,Z5575,Z1796,Z1796⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6747,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3697⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4088,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u54 54),Z5103,(R (R (R Z1100 u6 6) u24 24) u54 54),(R (R (R Z1100 u6 6) u24 24) u54 54)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u106 Z3008 106),Z7256,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4326 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1340 u92 92),(R Z5245 u84 84),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2342,Z6224,Z2342,Z2342⟩,(R u63 Z3241 63)⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨Z1511,(R (R Z5379 u36 36) u86 86),Z1511,Z1511⟩,⟨(R u49 Z2549 49),Z6522,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3488⟩,⟨⟨(R u79 Z786 79),Z4967,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1848,Z5645,Z1848,Z1848⟩,⟨(R u118 (R Z2803 u86 86) 118),Z6817,(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4974,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1859 108),(R Z5660 u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 Z2814 63),Z6833,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z178,Z4104,Z178,Z178⟩,⟨(R u88 Z1156 88),Z5113,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2110 106),Z5992,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,(R Z7277 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4338,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5253 u84 84),Z1382,Z1382⟩,⟨Z2348,Z6242,Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z645 79),(R Z4751 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R Z5387 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2570 113),Z6536,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5010 u96 96),Z917,Z917⟩,⟨Z1920,(R Z5723 u96 96),Z1920,Z1920⟩,⟨(R (R Z2883 u24 24) u54 54),Z7067,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4158,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1260,(R Z5146 u96 96),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6106,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3082,(R Z7470 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R Z484 u42 42),(R Z4428 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u28 Z1403 28),(R Z5280 u84 84),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2383,Z6284,Z2383,Z2383⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z696 u6 6),(R Z4866 u36 36),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5511 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6580,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3885,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u28 Z972 28),Z5054,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u118 (R u70 Z1969 70) 118),(R Z5767 u36 36),(R u118 (R u70 Z1969 70) 118),(R u118 (R u70 Z1969 70) 118)⟩,⟨(R u113 Z2943 113),Z7136,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4218 u84 84),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1295,(R (R Z5194 u84 84) u86 86),Z1295,Z1295⟩,⟨(R u108 Z2217 108),Z6154,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3154 127),Z7694,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4522 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1456,(R Z5328 u86 86),Z1456,Z1456⟩,⟨(R u49 Z2509 49),Z6338,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3326⟩,⟨⟨(R u15 Z738 15),Z4916,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5543 u36 36),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2694,Z6658,Z2694,Z2694⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4054 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1046,(R Z5076 u86 86),Z1046,Z1046⟩,⟨(R u48 Z2032 48),Z5890,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2991 u42 42),(R Z7220 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4278 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1323,(R (R Z5224 u84 84) u96 96),Z1323,Z1323⟩,⟨Z2295,Z6198,Z2295,Z2295⟩,⟨(R u118 Z3212 118),(R Z7753 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4578 u36 36),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1500,(R Z5360 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6448,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3418⟩,⟨⟨(R u79 Z757 79),(R Z4939 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1801,(R Z5587 u96 96),Z1801,Z1801⟩,⟨(R u113 Z2745 113),(R Z6757 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4980 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R Z5664 u36 36),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z6841 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4122 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1162 88),(R Z5127 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2119 106),Z6000,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3045 127),(R Z7346 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1389 u92 92),(R (R Z5260 u84 84) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2356,Z6254,Z2356,Z2356⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z656 79),(R Z4775 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,(R Z5417 u86 86),Z1520,Z1520⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6542 u104 104),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3528⟩⟩,⟨⟨⟨Z35,Z3848,Z35,Z35⟩,⟨Z939,(R Z5018 u36 36),Z939,Z939⟩,⟨Z1925,(R Z5746 u96 96),Z1925,Z1925⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7097,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4172,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,(R Z5152 u36 36),Z1282,Z1282⟩,⟨(R u106 Z2179 106),Z6118,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u108 Z3105 108),(R Z7590 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4470 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u28 Z1407 28),(R Z5287 u84 84),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u106 Z2393 106),Z6300,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u70 Z706 70),Z4873,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5522 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6600,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R Z3982 u84 84),Z88,Z88⟩,⟨(R u28 Z979 28),(R Z5059 u84 84),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1980,(R Z5786 u36 36),Z1980,Z1980⟩,⟨(R u113 Z2953 113),(R Z7154 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4242 u84 84),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R u28 Z1299 28),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u108 Z2225 108),Z6166,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3165 127),Z7708,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4536 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1479,(R Z5339 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z6410,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨(R u79 Z744 79),(R (R Z4921 u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1749 106),(R Z5550 u36 36),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2698 u84 84),Z6672,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z5080 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 Z2039 48),Z5958,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2998,(R Z7241 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z378 u24 24),(R Z4302 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1333,(R Z5230 u84 84),Z1333,Z1333⟩,⟨(R Z2319 u47 47),(R Z6206 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u118 Z3220 118),(R Z7827 u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4588 u36 36),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1504,(R (R Z5364 u86 86) u96 96),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6500,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3452⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4943 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1812,(R Z5603 u96 96),Z1812,Z1812⟩,⟨(R u118 Z2790 118),Z6769,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z4988,Z886,Z886⟩,⟨Z1894,(R (R Z5708 u36 36) u96 96),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z6866 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z4132,Z194,Z194⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5135,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6008,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3056 127),(R Z7380 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4374,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1395 28),(R (R Z5267 u84 84) u96 96),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u48 Z2363 48),Z6264,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z660 79),(R Z4783 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1545,(R Z5432 u96 96),Z1545,Z1545⟩,⟨(R u49 Z2595 49),Z6554,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,Z5024,Z960,Z960⟩,⟨(R (R Z1948 u6 6) u54 54),(R Z5756 u36 36),(R (R Z1948 u6 6) u54 54),(R (R Z1948 u6 6) u54 54)⟩,⟨Z2912,Z7119,Z2912,Z2912⟩⟩,⟨⟨(R u70 Z275 70),Z4188,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1287,Z5159,Z1287,Z1287⟩,⟨(R u106 Z2187 106),Z6128,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3119 u92 92),Z7611,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u106 Z498 106),Z4482,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u28 Z1411 28),(R Z5304 u84 84),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6314,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u70 Z714 70),(R Z4904 u84 84),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5530,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),Z6618,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4006 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,(R Z5064 u84 84),Z986,Z986⟩,⟨(R Z2001 u47 47),Z5794,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2961,Z7171,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R Z4254 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1303 28),(R (R Z5205 u84 84) u86 86),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6174,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3196,(R Z7717 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),(R Z4550 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1483,(R Z5346 u86 86),Z1483,Z1483⟩,⟨(R u113 Z2525 113),(R Z6424 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3366⟩,⟨⟨(R u79 Z748 79),(R (R Z4927 u36 36) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6708,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3682⟩⟩,⟨⟨⟨Z158,(R Z4080 u96 96),Z158,Z158⟩,⟨Z1075,(R Z5087 u86 86),Z1075,Z1075⟩,⟨Z2046,Z5966,Z2046,Z2046⟩,⟨Z3004,Z7247,Z3004,Z3004⟩⟩,⟨⟨(R u88 Z385 88),Z4314,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1337 u92 92),(R (R Z5237 u36 36) u84 84),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2338,Z6218,Z2338,Z2338⟩,Z3226⟩,⟨⟨(R u108 Z606 108),Z4646,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1508,(R (R Z5372 u86 86) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2543 49),Z6512,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3464⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4951 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1817,(R Z5608 u36 36),Z1817,Z1817⟩,⟨(R u118 Z2800 118),Z6776,(R u118 Z2800 118),(R u118 Z2800 118)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5003 u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1911,(R (R Z5716 u36 36) u96 96),Z1911,Z1911⟩,⟨Z2855,Z7043,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5139 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2171 106),Z6026,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3063 127),Z7440,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z480,Z4414,Z480,Z480⟩,⟨(R u28 Z1399 28),(R (R Z5274 u36 36) u84 84),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u106 Z2379 106),Z6272,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u127 Z3262 127)⟩,⟨⟨Z690,(R Z4859 u36 36),Z690,Z690⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5465 u36 36),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2610 49),Z6566,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z965 u84 84),Z5033,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u118 Z1958 118),(R Z5762 u36 36),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2926 49),Z7124,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4210 u84 84) u96 96),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u28 Z1291 28),Z5171,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6138,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3140 63),Z7631,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4510,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u28 Z1418 28),(R Z5311 u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z6326,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,Z3318⟩,⟨⟨(R u15 Z726 15),Z4909,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5539 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,(R Z6640 u104 104),Z2678,Z2678⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1026,(R Z5070 u84 84),Z1026,Z1026⟩,⟨(R Z2025 u104 104),Z5831,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2987,Z7185,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4270 u86 86) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1307,(R (R Z5212 u36 36) u84 84),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6190,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R Z3203 u54 54),(R Z7741 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z565,(R Z4557 u36 36),Z565,Z565⟩,⟨Z1495,(R (R Z5352 u86 86) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6436,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3399⟩,⟨⟨(R u79 Z752 79),(R Z4934 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,Z5579,Z1797,Z1797⟩,⟨(R u113 Z2738 113),Z6748,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4090,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1129,(R Z5104 u96 96),Z1129,Z1129⟩,⟨Z2095,Z5980,Z2095,Z2095⟩,⟨Z3009,(R Z7258 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z406,(R Z4328 u96 96),Z406,Z406⟩,⟨Z1341,(R Z5246 u84 84),Z1341,Z1341⟩,⟨Z2343,Z6230,Z2343,Z2343⟩,(R u63 Z3243 63)⟩,⟨⟨(R u15 Z621 15),Z4708,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,(R (R Z5380 u36 36) u86 86),Z1512,Z1512⟩,⟨(R u49 Z2550 49),Z6524,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3489⟩,⟨⟨(R u79 Z789 79),(R Z4968 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1852 108),Z5650,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u118 (R Z2804 u86 86) 118),Z6829,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4976,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1860,(R Z5661 u96 96),Z1860,Z1860⟩,⟨(R u63 Z2815 63),Z6835,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z185,Z4112,Z185,Z185⟩,⟨(R u88 Z1158 88),Z5114,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2112 106),Z5994,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3024 63),Z7287,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4346,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,(R Z5256 u84 84),Z1383,Z1383⟩,⟨(R u48 Z2350 48),Z6244,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z4768 u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1517,(R Z5388 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2571 113),Z6538,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R Z5011 u96 96),Z934,Z934⟩,⟨Z1922,(R Z5724 u96 96),Z1922,Z1922⟩,⟨(R Z2884 u24 24),Z7071,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4160,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1262,(R Z5147 u96 96),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6108,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u28 Z3084 28),(R Z7581 u104 104),(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4432 u36 36),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u28 Z1404 28),(R Z5282 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2384,Z6290,Z2384,Z2384⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z697 u6 6),(R Z4867 u36 36),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5519,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3886,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z973,Z5056,Z973,Z973⟩,⟨(R u118 (R u70 Z1970 70) 118),(R Z5780 u36 36),(R u118 (R u70 Z1970 70) 118),(R u118 (R u70 Z1970 70) 118)⟩,⟨(R u113 Z2946 113),Z7144,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4222 u84 84),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1296,(R (R Z5195 u84 84) u86 86),Z1296,Z1296⟩,⟨(R u108 Z2219 108),Z6156,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),(R Z7698 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4524 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R (R Z5329 u86 86) u96 96),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6340,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3327⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4918,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1735 u36 36),(R Z5546 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2695 u84 84),Z6660,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4056 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1048,(R (R Z5077 u86 86) u96 96),Z1048,Z1048⟩,⟨Z2033,Z5922,Z2033,Z2033⟩,⟨Z2992,Z7226,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),(R Z4282 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1324,(R (R Z5225 u36 36) u84 84),Z1324,Z1324⟩,⟨Z2300,Z6200,Z2300,Z2300⟩,⟨(R u118 Z3214 118),(R Z7799 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u28 Z582 28),(R Z4580 u36 36),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1501,(R Z5361 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2534 113),Z6494,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3420⟩,⟨⟨(R u15 Z759 15),(R Z4940 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,Z5596,Z1808,Z1808⟩,⟨(R u118 Z2781 118),Z6760,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z4981 u36 36),Z864,Z864⟩,⟨Z1873,(R Z5671 u36 36),Z1873,Z1873⟩,⟨(R u127 Z2840 127),Z6845,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4126 u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1181,(R Z5128 u36 36),Z1181,Z1181⟩,⟨Z2121,(R Z6002 u104 104),Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z7349,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4364,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),(R (R Z5263 u84 84) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2357,Z6256,Z2357,Z2357⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z657 79),(R Z4776 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1532,Z5418,Z1532,Z1532⟩,⟨(R u113 Z2576 113),(R Z6544 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5019 u36 36),Z940,Z940⟩,⟨Z1926,(R Z5750 u96 96),Z1926,Z1926⟩,⟨(R u118 Z2896 118),(R Z7100 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4178,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,(R Z5154 u36 36),Z1283,Z1283⟩,⟨(R u106 Z2180 106),Z6120,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u108 Z3109 108),Z7596,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4472 u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u28 Z1408 28),(R Z5289 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2394,Z6308,Z2394,Z2394⟩,(R u63 Z3273 63)⟩,⟨⟨(R u70 Z708 70),Z4875,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1630 u24 24),Z5523,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6604 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3986 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,(R Z5060 u84 84),Z980,Z980⟩,⟨Z1984,(R Z5787 u36 36),Z1984,Z1984⟩,⟨(R u113 Z2955 113),(R Z7157 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R Z4246 u84 84),Z300,Z300⟩,⟨(R u28 Z1300 28),(R (R Z5199 u84 84) u86 86),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z7709,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4542 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1480,(R Z5340 u86 86),Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z6412,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3355⟩,⟨⟨(R u79 Z745 79),(R Z4923 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1752 106),Z5551,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2699 u84 84),Z6692,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R Z5083 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,Z5960,Z2040,Z2040⟩,⟨(R u106 Z3001 106),Z7242,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R Z4306 u86 86),(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1334,(R Z5233 u84 84),Z1334,Z1334⟩,⟨Z2326,(R Z6208 u104 104),Z2326,Z2326⟩,⟨(R u118 Z3221 118),(R Z7829 u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u108 Z600 108),Z4616,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1505,(R (R Z5365 u86 86) u96 96),Z1505,Z1505⟩,⟨(R u113 Z2538 113),Z6504,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨(R u15 Z764 15),(R Z4944 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1813,(R Z5605 u96 96),Z1813,Z1813⟩,⟨(R u118 Z2791 118),Z6771,(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z4989,Z887,Z887⟩,⟨Z1896,(R (R Z5709 u36 36) u96 96),Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z6878,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4136,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5136,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6016,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3057 127),Z7392,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R Z4378 u96 96),Z459,Z459⟩,⟨(R u28 Z1396 28),(R (R Z5268 u36 36) u84 84),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u48 Z2364 48),(R Z6266 u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3259 127)⟩,⟨⟨Z669,(R Z4816 u36 36),Z669,Z669⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5462 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2596 49),Z6556,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,Z5026,Z961,Z961⟩,⟨(R (R Z1950 u6 6) u54 54),(R Z5758 u36 36),(R (R Z1950 u6 6) u54 54),(R (R Z1950 u6 6) u54 54)⟩,⟨(R u49 Z2917 49),Z7120,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4190 u84 84) u86 86),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1288,Z5160,Z1288,Z1288⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z3124,(R Z7614 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z500 106),Z4494,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u28 Z1412 28),(R Z5305 u84 84),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6316,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u70 Z715 70),(R Z4905 u86 86),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),Z6620,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4008 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z990 28),(R Z5065 u84 84),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2015,Z5808,Z2015,Z2015⟩,⟨Z2965,Z7177,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R Z4258 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1304 28),(R (R Z5206 u84 84) u86 86),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6176,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3198 u54 54),Z7727,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4552 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5347 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6426,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3392⟩,⟨⟨(R u79 Z749 79),(R Z4928 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),Z5558,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6731,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3686⟩⟩,⟨⟨⟨Z162,(R Z4084 u36 36),Z162,Z162⟩,⟨Z1081,Z5093,Z1081,Z1081⟩,⟨(R u48 Z2050 48),Z5968,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,Z7249,Z3006,Z3006⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4318,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R Z1338 u92 92),(R Z5239 u84 84),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2339,Z6220,Z2339,Z2339⟩,(R u63 Z3232 63)⟩,⟨⟨(R u108 Z609 108),Z4688,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1509,(R (R Z5373 u36 36) u86 86),Z1509,Z1509⟩,⟨(R u49 Z2544 49),Z6518,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4955 u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u108 Z1846 108),(R Z5614 u36 36),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6782,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5004 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1912,(R Z5717 u96 96),Z1912,Z1912⟩,⟨Z2859,(R Z7046 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),(R Z4146 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R Z5140 u96 96),Z1235,Z1235⟩,⟨(R u106 Z2172 106),Z6028,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3068,Z7441,Z3068,Z3068⟩⟩,⟨⟨(R Z481 u42 42),Z4416,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u28 Z1400 28),(R (R Z5275 u36 36) u84 84),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u106 Z2380 106),Z6278,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z693 u6 6),(R Z4860 u36 36),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5476,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),Z6568,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z5035,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u70 Z1959 70),(R Z5763 u36 36),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u49 Z2929 49),Z7125,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u70 Z288 70),(R (R Z4212 u84 84) u96 96),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u28 Z1292 28),Z5178,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6140,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3151 127),Z7689,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z506,(R (R Z4516 u36 36) u96 96),Z506,Z506⟩,⟨(R u28 Z1420 28),(R Z5312 u84 84),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6328,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3320⟩,⟨⟨(R u15 Z728 15),(R Z4910 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5540 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,(R Z6642 u104 104),Z2681,Z2681⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,(R Z5071 u84 84),Z1027,Z1027⟩,⟨(R Z2027 u104 104),Z5835,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2988 u42 42),Z7191,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4272 u86 86) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1308,(R Z5213 u84 84),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6192,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u118 Z3208 118),(R Z7748 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4558 u36 36),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1496,(R (R Z5353 u36 36) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6438,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩,⟨⟨(R u79 Z753 79),(R Z4935 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,Z5580,Z1798,Z1798⟩,⟨(R u113 Z2739 113),Z6753,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4092,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1142,(R Z5105 u36 36),Z1142,Z1142⟩,⟨(R Z2105 u42 42),Z5986,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3010 106),(R Z7272 u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4330 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1343 28),(R (R Z5247 u84 84) u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2344,Z6232,Z2344,Z2344⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u15 Z622 15),Z4724,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,(R (R Z5381 u36 36) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2551 49),Z6530,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4969 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z1853 108),(R (R Z5653 u36 36) u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u118 (R Z2805 u86 86) 118),Z6830,(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28352 ok28352)

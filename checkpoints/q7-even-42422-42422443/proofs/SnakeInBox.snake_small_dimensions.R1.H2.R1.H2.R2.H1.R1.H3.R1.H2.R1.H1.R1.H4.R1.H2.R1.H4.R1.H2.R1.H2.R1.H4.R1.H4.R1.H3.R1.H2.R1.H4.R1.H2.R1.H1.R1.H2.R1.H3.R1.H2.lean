import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s18121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135007169977434152) (lf 57349) (lf 57349)) (node (lf 98530627489893313900199942) (lf 129749620555784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16846315731) (lf 981891931620196380)) (node (node (lf 14161436819) (lf 113254932774956) (lf 14161436819) (lf 14161436819)) (node (lf 14832787605) (lf 93469628776486) (lf 14832787605) (lf 14832787605)) (lf 114852675792889672658419804) (lf 963877535123947578)) (node (node (lf 270351) (lf 8265105225299742343240) (lf 270351) (lf 270351)) (node (lf 1135030266232520860) (lf 7748515314347014651954) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3457327) (lf 963853888912719896)) (node (node (lf 16443154611) (lf 14966882372) (lf 16443154611) (lf 16443154611)) (lf 62129453998121) (lf 3211625) (lf 810733698323644444))) (node (node (node (lf 1597579) (lf 119852807847976) (lf 1597579) (lf 1597579)) (node (lf 48933166948361) (lf 15570108428) (lf 48933166948361) (lf 48933166948361)) (lf 16712114405) (lf 136347495456808)) (node (node (lf 5838921751) (lf 1135030259721961516) (lf 5838921751) (lf 5838921751)) (node (lf 103367511432038939215151126) (lf 134151828045866) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 115457138689183988937637950) (lf 963883583041880142)) (node (node (lf 1400995) (lf 1135024762163740748) (lf 1400995) (lf 1400995)) (node (lf 942181) (lf 1062970465587003448) (lf 942181) (lf 942181)) (lf 3506491) (lf 810731500911099928)) (node (node (lf 66524279136309) (lf 1004423676336767044) (lf 66524279136309) (lf 66524279136309)) (lf 16846266603) (lf 3424633) (lf 819740899189112860))) (node (node (node (lf 13356032135) (lf 136347495825448) (lf 13356032135) (lf 13356032135)) (node (lf 1053955576127045770) (lf 1098986069003108364) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 9150697582724241866934) (lf 13087146028)) (node (node (lf 31338296188937) (lf 9297978767246163886132) (lf 31338296188937) (lf 31338296188937)) (node (lf 66526426767385) (lf 16375513144) (lf 66526426767385) (lf 66526426767385)) (lf 3285391) (lf 1135043458626453624)) (node (node (lf 1333122668064743462) (lf 9298167937122211463254) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1990851) (lf 9003074065242245660740) (lf 1990851) (lf 1990851)) (lf 3359055) (lf 837753101091291160)) (node (node (lf 16845856939) (lf 1062972122370768988) (lf 16845856939) (lf 16845856939)) (lf 110016824868412175078228012) (lf 3506559) (lf 98959536521256))) (node (node (node (lf 42334217805837) (lf 900819985864507436) (lf 42334217805837) (lf 42334217805837)) (node (lf 13893198023) (lf 108861583835156) (lf 13893198023) (lf 13893198023)) (lf 8389615707) (lf 136350381572142)) (node (node (lf 6107389979) (lf 8265123228703135580212) (lf 6107389979) (lf 6107389979)) (node (lf 68725718605901) (lf 15570108504) (lf 68725718605901) (lf 68725718605901)) (lf 3490073) (lf 900803493189976088)) (node (node (lf 32439284441139) (lf 122609103093772) (lf 32439284441139) (lf 32439284441139)) (lf 7449927751) (lf 3490139) (lf 9150512885654113337368)) (node (node (lf 565315) (lf 16375513096) (lf 565315) (lf 565315)) (lf 13577380161132323242088) (lf 963877532842246168) (lf 819754091852234792)))) (node (node (node (node (lf 155655) (lf 102262098051112) (lf 155655) (lf 155655)) (node (lf 8486466157489772093634) (lf 9932275724) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 68727597867061) (lf 2953117731)) (node (node (lf 10182836931263069331474) (lf 7516815404) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16443482309) (lf 108862791794726) (lf 16443482309) (lf 16443482309)) (lf 14020102025498824900700) (lf 109964249628744)) (node (node (lf 86441664369572614215221262) (lf 9150566955237920948296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 778327) (lf 9002920932959310135346) (lf 778327) (lf 778327)) (lf 3375413) (lf 1116976278525018136)) (node (node (lf 31339772796967) (lf 1826904) (lf 31339772796967) (lf 31339772796967)) (lf 136904835915977) (lf 3285391) (lf 85767007567900))) (node (node (node (lf 872488965) (lf 138546787221544) (lf 872488965) (lf 872488965)) (node (lf 128106595147973) (lf 891810587452260364) (lf 128106595147973) (lf 128106595147973)) (lf 9298276040563618513076) (lf 10939121708)) (node (node (lf 14429659287) (lf 1008905279020367918) (lf 14429659287) (lf 14429659287)) (node (lf 1108007568553951382) (lf 111062620389426) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023663) (lf 1008923977362178134)) (node (node (lf 56628003282983) (lf 1135026961187029068) (lf 56628003282983) (lf 56628003282983)) (node (lf 1892581) (lf 891820484265033796) (lf 1892581) (lf 1892581)) (lf 3178821) (lf 8264952076524132401176)) (node (node (lf 31339638497305) (lf 1099000917913403462) (lf 31339638497305) (lf 31339638497305)) (lf 16040943787) (lf 3219847) (lf 927827290380402716))) (node (node (node (lf 40134926082057) (lf 5100650540) (lf 40134926082057) (lf 40134926082057)) (node (lf 42336231399437) (lf 945866977925742604) (lf 42336231399437) (lf 42336231399437)) (lf 66528305946681) (lf 100066497314862)) (node (node (lf 84628054144109948558278664) (lf 7896107282434980642868) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 104575551798932480008470554) (lf 13154058308) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3211529) (lf 6715317487938654404632)) (node (node (lf 90068884532266470469812234) (lf 1135030259722092640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315726437) (lf 8707908146763358076998) (lf 7315726437) (lf 7315726437)) (lf 3539279) (lf 8265042148516679974936)) (node (node (lf 2072763) (lf 9932275720) (lf 2072763) (lf 2072763)) (lf 16913375466) (lf 89620398571544) (lf 5100634152))) (node (node (node (lf 5301723143) (lf 100063074762796) (lf 5301723143) (lf 5301723143)) (node (lf 1695945) (lf 747678905762365460) (lf 1695945) (lf 1695945)) (lf 16980599019) (lf 963877534721294388)) (node (node (lf 8043618171440365453450) (lf 9298167918430513791028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 53332555702301) (lf 134156257230956) (lf 53332555702301) (lf 53332555702301)) (lf 3473693) (lf 981868287690604568)) (node (node (lf 8929043885775664726162) (lf 134155384815628) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16577798375) (lf 3408225) (lf 963853890657894424)) (node (node (lf 1614019) (lf 1062947375842476040) (lf 1614019) (lf 1614019)) (lf 1657395039200723048) (lf 1116999920173121560) (lf 963869282075574312)))) (node (node (node (node (lf 1138821) (lf 963880277192015912) (lf 1138821) (lf 1138821)) (node (lf 8486466157489704943750) (lf 11140382732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13724936103172250566708) (lf 98966985670696)) (node (node (lf 10537345173) (lf 1135020364117164076) (lf 10537345173) (lf 10537345173)) (node (lf 134155184259268) (lf 134151559610406) (lf 134155184259268) (lf 134155184259268)) (lf 16980549869) (lf 1135017070347386952)) (node (node (lf 14899429526) (lf 1135017065582559304) (lf 14899429526) (lf 14899429526)) (node (lf 1827031) (lf 1044942872669356088) (lf 1827031) (lf 1827031)) (lf 3408183) (lf 963853888912736280)) (node (node (lf 135801968320663) (lf 16376389748) (lf 135801968320663) (lf 135801968320663)) (lf 128108541542600) (lf 3457393) (lf 1008892084880736284))) (node (node (node (lf 4630618117) (lf 117655261069352) (lf 4630618117) (lf 4630618117)) (node (lf 1663051) (lf 127550328602636) (lf 1663051) (lf 1663051)) (lf 7986667575) (lf 102265520603180)) (node (node (lf 14429642887) (lf 963880277192015918) (lf 14429642887) (lf 14429642887)) (node (lf 66526963769431) (lf 134152364916786) (lf 66526963769431) (lf 66526963769431)) (lf 8658067569) (lf 1008926176385433690)) (node (node (lf 126456052375714) (lf 136347495825484) (lf 126456052375714) (lf 126456052375714)) (node (lf 1876131) (lf 8117477227315245695044) (lf 1876131) (lf 1876131)) (lf 3293509) (lf 7379517368183718068248)) (node (node (lf 1531963) (lf 1099000918181838922) (lf 1531963) (lf 1531963)) (lf 1941613) (lf 3441021) (lf 85769423781916))) (node (node (node (lf 9740205152083657170950) (lf 136347495284780) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59929625468997) (lf 1098989367538040844) (lf 59929625468997) (lf 59929625468997)) (lf 113643749955258445950812216) (lf 10939367470)) (node (node (lf 10268885140) (lf 981883680853688372) (lf 10268885140) (lf 10268885140)) (node (lf 8191345281055680184474) (lf 13288276038) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178773) (lf 8264843990133075312664)) (node (node (lf 128654337392778) (lf 1826824) (lf 128654337392778) (lf 128654337392778)) (node (lf 7852564549) (lf 9003074068540780544074) (lf 7852564549) (lf 7852564549)) (lf 3342675) (lf 963853888912982040)) (node (node (lf 2072757) (lf 11408850952) (lf 2072757) (lf 2072757)) (lf 7584211051) (lf 810737553325326360) (lf 123151745122344))) (node (node (node (lf 5570453523) (lf 109956263641132) (lf 5570453523) (lf 5570453523)) (node (lf 1728595) (lf 1044916484390191124) (lf 1728595) (lf 1728595)) (lf 16846315707) (lf 1135014320561684532)) (node (node (lf 10478164982626875818004) (lf 1116992771199696950) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 123709890977949) (lf 1098969576328593446) (lf 123709890977949) (lf 123709890977949)) (lf 3522847) (lf 1134990677302902808)) (node (node (lf 31339638579221) (lf 122605479329812) (lf 31339638579221) (lf 31339638579221)) (lf 16040911015) (lf 3514795) (lf 1008889886931681304)) (node (node (lf 11953940561512800755778) (lf 5906038792) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7852679219) (lf 89620667007004) (lf 1135006070465789992)))) (node (node (node (node (lf 1204359) (lf 1117002666804314152) (lf 1204359) (lf 1204359)) (node (lf 40136939708425) (lf 13288128524) (lf 40136939708425) (lf 40136939708425)) (lf 16980549875) (lf 117660831105064)) (node (node (lf 6641530511650192507012) (lf 1135024762163740716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134155184144532) (lf 108863060230186) (lf 134155184144532) (lf 134155184144532)) (lf 1056891) (lf 123158389325900)) (node (node (lf 319523) (lf 981902372551442508) (lf 319523) (lf 319523)) (node (lf 106390194929471084095537184) (lf 1062964968028782648) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3522871) (lf 1134990677302951960)) (node (node (lf 135252212498582) (lf 134155384815672) (lf 135252212498582) (lf 135252212498582)) (lf 7315742795) (lf 3178869) (lf 963856087935975452))) (node (node (node (lf 4764803079) (lf 1117012562409111592) (lf 4764803079) (lf 4764803079)) (node (lf 120410416439435) (lf 945863679390810124) (lf 120410416439435) (lf 120410416439435)) (lf 16712130743) (lf 117660831105068)) (node (node (lf 48929945346057) (lf 7896026217641687826484) (lf 48929945346057) (lf 48929945346057)) (node (lf 66526426882073) (lf 720952) (lf 66526426882073) (lf 66526426882073)) (lf 8657969249) (lf 1117015865977405536)) (node (node (lf 31338833174537) (lf 9150593980134220103758) (lf 31338833174537) (lf 31338833174537)) (node (lf 1892515) (lf 1044942872669519940) (lf 1892515) (lf 1892515)) (lf 3260743) (lf 819738702581776408)) (node (node (lf 12550824107) (lf 127550328864831) (lf 12550824107) (lf 12550824107)) (lf 68727060930637) (lf 3383707) (lf 8043744272225569259548))) (node (node (node (lf 5033271307) (lf 98961147199532) (lf 5033271307) (lf 5033271307)) (node (lf 12249124504285601153036) (lf 1062970465587003404) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16712122612) (lf 117660831105070)) (node (node (lf 1269787) (lf 9150512901047276126260) (lf 1269787) (lf 1269787)) (node (lf 1810525) (lf 129755928952906) (lf 1810525) (lf 1810525)) (lf 3326229) (lf 83565971046424)) (node (node (lf 11142328850567594852390) (lf 122607492284428) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443613413) (lf 9003074078436385194076) (lf 16443613413) (lf 16443613413)) (lf 3277145) (lf 1116976278525280280)) (node (node (lf 516155) (lf 13288128520) (lf 516155) (lf 516155)) (lf 7449731119) (lf 89620398833688) (lf 98959536537640))) (node (node (node (lf 14161191059) (lf 1008916274136809516) (lf 14161191059) (lf 14161191059)) (node (lf 14430134419) (lf 8707773011286746021908) (lf 14430134419) (lf 14430134419)) (lf 9298289549712696230074) (lf 1008913531129298998)) (node (node (lf 14832345237) (lf 1008916274136842312) (lf 14832345237) (lf 14832345237)) (node (lf 16980386013) (lf 1062947375842525234) (lf 16980386013) (lf 16980386013)) (lf 3162411) (lf 837753097467297816)) (node (node (lf 1387139475112869908) (lf 14966636582) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1908841) (lf 3228003) (lf 1134990677303492632)) (node (node (lf 11953940561512599404548) (lf 1062957271447273480) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16846332147) (lf 878301993364799516) (lf 963870381587218472))))) (node (node (node (node (node (lf 155653) (lf 963872580610506792) (lf 155653) (lf 155653)) (node (lf 98531217785703672605851654) (lf 1062977062656868360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16846315699) (lf 1008913529384468508)) (node (node (lf 1220629) (lf 117653516156972) (lf 1220629) (lf 1220629)) (node (lf 16443400389) (lf 97867675353126) (lf 16443400389) (lf 16443400389)) (lf 14020102025499227619436) (lf 1008913531397734458)) (node (node (lf 516129) (lf 963880278936961096) (lf 516129) (lf 516129)) (node (lf 1826911) (lf 9002893911361545863218) (lf 1826911) (lf 1826911)) (lf 3506479) (lf 981868287690637336)) (node (node (lf 134702322573461) (lf 14966898758) (lf 134702322573461) (lf 134702322573461)) (lf 66527500509225) (lf 3244397) (lf 819740897712603164))) (node (node (node (lf 1335443) (lf 123151745384488) (lf 1335443) (lf 1335443)) (node (lf 57729259970569) (lf 15838576652) (lf 57729259970569) (lf 57729259970569)) (lf 136905641205941) (lf 136352529055784)) (node (node (lf 10268893331) (lf 136347495825452) (lf 10268893331) (lf 10268893331)) (node (lf 103367511432038939215052822) (lf 11945836594) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056439) (lf 1008919579315667022)) (node (node (lf 1466531) (lf 1008926169741606988) (lf 1466531) (lf 1466531)) (node (lf 942183) (lf 1062977062656868408) (lf 942183) (lf 942183)) (lf 3522875) (lf 7600869289869380583448)) (node (node (lf 31339772715033) (lf 1062972120760156228) (lf 31339772715033) (lf 31339772715033)) (lf 15906726091) (lf 3449251) (lf 837755297698627612))) (node (node (node (lf 22541666164743) (lf 138546787516456) (lf 22541666164743) (lf 22541666164743)) (node (lf 8634058124478159274122) (lf 909835981346619404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2039929) (lf 136350381572140)) (node (node (lf 48930482233353) (lf 7896044232040197341236) (lf 48930482233353) (lf 48930482233353)) (node (lf 12691900403601495359512) (lf 108864805060676) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326211) (lf 702645107438092312)) (node (node (lf 1400875) (lf 1117010363386036310) (lf 1400875) (lf 1400875)) (node (lf 1990819) (lf 8707773038774536716358) (lf 1990819) (lf 1990819)) (lf 3408207) (lf 900803493458673688)) (node (node (lf 1126002723126591642) (lf 98312) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 138554371817700) (lf 3539327) (lf 100059182366760))) (node (node (node (lf 9887797121270128132100) (lf 100060658843692) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040714439) (lf 115458653700116) (lf 16040714439) (lf 16040714439)) (lf 8389615675) (lf 136352529055790)) (node (node (lf 14698127515) (lf 9150566944242804670516) (lf 14698127515) (lf 14698127515)) (node (lf 51133398229021) (lf 15838576728) (lf 51133398229021) (lf 51133398229021)) (lf 3375389) (lf 83567984312344)) (node (node (lf 92487031301390908245950482) (lf 122609640030220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7986798631) (lf 3539291) (lf 9298086838244058185752)) (node (node (lf 581699) (lf 1062940778772611080) (lf 581699) (lf 581699)) (lf 13577380161132323242088) (lf 981891931351760920) (lf 837768490630152232)))) (node (node (node (node (lf 286739) (lf 1116994970222805032) (lf 286739) (lf 286739)) (node (lf 7896134315035445444742) (lf 882786895388639244) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13724936103172250681444) (lf 10939105320)) (node (node (lf 10182836929063844724740) (lf 136347495530540) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14832672917) (lf 11140792358) (lf 14832672917) (lf 14832672917)) (lf 139105067245805) (lf 927851487487967304)) (node (node (lf 1269911) (lf 1008916275210747976) (lf 1269911) (lf 1269911)) (node (lf 778319) (lf 9002956961756329164850) (lf 778319) (lf 778319)) (lf 3391797) (lf 1134990677302935576)) (node (node (lf 65424633258023) (lf 14967079004) (lf 65424633258023) (lf 65424633258023)) (lf 136904835899593) (lf 3375473) (lf 927827290380107804))) (node (node (node (lf 1409359877) (lf 1008919572671741992) (lf 1409359877) (lf 1409359877)) (node (lf 15638012103) (lf 1098976173398310924) (lf 15638012103) (lf 15638012103)) (lf 2023543) (lf 13086605356)) (node (node (lf 12282159251) (lf 1116991671687872558) (lf 12282159251) (lf 12282159251)) (node (lf 1108007568553853078) (lf 115460666966066) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023647) (lf 117660831318102)) (node (node (lf 56628540153895) (lf 123152819290188) (lf 56628540153895) (lf 56628540153895)) (node (lf 1925349) (lf 8707755023276515573828) (lf 1925349) (lf 1925349)) (lf 3195205) (lf 810731503327019032)) (node (node (lf 66524279119913) (lf 1004418179181199434) (lf 66524279119913) (lf 66524279119913)) (lf 16846250187) (lf 3375485) (lf 963856087936237596))) (node (node (node (lf 9740205143286557491204) (lf 117653515911212) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59929625469003) (lf 111056580591628) (lf 59929625469003) (lf 59929625469003)) (lf 66527500640313) (lf 102265520603182)) (node (node (lf 84628054252200188107210772) (lf 8265042163909842763828) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 104576584825608357357961242) (lf 127556503011396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681) (lf 7379400274593406222360)) (node (node (lf 129205167022219) (lf 9298276029010826690656) (lf 129205167022219) (lf 129205167022219)) (node (lf 7047258181) (lf 8707809069770579001418) (lf 7047258181) (lf 7047258181)) (lf 3162451) (lf 900803495874592792)) (node (node (lf 16980074677) (lf 1044916484389896200) (lf 16980074677) (lf 16980074677)) (lf 138554371817700) (lf 107212584615960) (lf 113254932512808))) (node (node (node (lf 5301985295) (lf 1116992771199516716) (lf 5301985295) (lf 5301985295)) (node (lf 1843407) (lf 801722101290909716) (lf 1843407) (lf 1843407)) (lf 16980599003) (lf 981891933230809140)) (node (node (lf 1286173) (lf 1116991671688364084) (lf 1286173) (lf 1286173)) (node (lf 68725987057693) (lf 801731996895559718) (lf 68725987057693) (lf 68725987057693)) (lf 3490077) (lf 1008889885857480728)) (node (node (lf 8929061900174174208146) (lf 14966489108) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15638257863) (lf 3440993) (lf 9150548914451132366872)) (node (node (lf 1630403) (lf 107756703383560) (lf 1630403) (lf 1630403)) (lf 1657395039200706664) (lf 1135014318682636312) (lf 1008905279020367912)))) (node (node (node (node (lf 1335429) (lf 981894675969933352) (lf 1335429) (lf 1335429)) (node (lf 1646665) (lf 11945787404) (lf 1646665) (lf 1646665)) (lf 139104933028083) (lf 109964249595944)) (node (node (lf 10268876933) (lf 1008923970718318636) (lf 10268876933) (lf 10268876933)) (node (lf 120960373522580) (lf 97867943788586) (lf 120960373522580) (lf 120960373522580)) (lf 16980549853) (lf 113262784528460)) (node (node (lf 2214830105) (lf 981897974504865868) (lf 2214830105) (lf 2214830105)) (node (lf 1827023) (lf 1062957271447273528) (lf 1827023) (lf 1827023)) (lf 3424567) (lf 1008889885857529880)) (node (node (lf 100617260679318) (lf 1099000915765919782) (lf 100617260679318) (lf 100617260679318)) (lf 136355080093896) (lf 3482023) (lf 85769423487004))) (node (node (node (lf 4630683653) (lf 1117010363385823272) (lf 4630683653) (lf 4630683653)) (node (lf 50033081294923) (lf 129749620293644) (lf 50033081294923) (lf 50033081294923)) (lf 16712130803) (lf 13086851116)) (node (node (lf 14429905047) (lf 7516815406) (lf 14429905047) (lf 14429905047)) (node (lf 53332287348761) (lf 13153894456) (lf 53332287348761) (lf 53332287348761)) (lf 8658067553) (lf 1117012567442522202)) (node (node (lf 126455045701766) (lf 138546787516492) (lf 126455045701766) (lf 126455045701766)) (node (lf 1925351) (lf 8707773037675025088580) (lf 1925351) (lf 1925351)) (lf 3342661) (lf 819738700165857304)) (node (node (lf 11584834533905444192282) (lf 122609640079442) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 68727060930667) (lf 3506557) (lf 1116978477548535836))) (node (node (node (lf 9740205152083657170948) (lf 138546786975788) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 51132458639373) (lf 1062964968028782604) (lf 51132458639373) (lf 51132458639373)) (lf 113643749955258445145505848) (lf 13086851118)) (node (node (lf 10268885140) (lf 1008905279020564532) (lf 10268885140) (lf 10268885140)) (node (lf 9224371956933029675162) (lf 127556637229126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195157) (lf 702645112269930520)) (node (node (lf 1053944578863022218) (lf 122609103093768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15906709733) (lf 1044956066809086040) (lf 15906709733) (lf 15906709733)) (lf 3359063) (lf 981868287690899480)) (node (node (lf 2072733) (lf 11945787400) (lf 2072733) (lf 2072733)) (lf 7584211047) (lf 878300893584719896) (lf 7516553256))) (node (node (node (lf 10134659219) (lf 927851479636181036) (lf 10134659219) (lf 10134659219)) (node (lf 12470512451469747699730) (lf 1062930883168108564) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16846250203) (lf 900827140072210486)) (node (node (lf 10478164982626875817996) (lf 1116992771199991862) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980353243) (lf 882803388063350834) (lf 16980353243) (lf 16980353243)) (lf 3326247) (lf 83565971079192)) (node (node (lf 64325255864371) (lf 1004423673115541524) (lf 64325255864371) (lf 64325255864371)) (lf 16577781959) (lf 3539297) (lf 9150593950447406153752)) (node (node (lf 11953832472922519257092) (lf 127550328602632) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7986896947) (lf 89620667023388) (lf 837769590141796392)))) (node (node (node (node (lf 1597575) (lf 1135017065582231592) (lf 1597575) (lf 1597575)) (node (lf 48933166964745) (lf 13556596748) (lf 48933166964745) (lf 48933166964745)) (lf 139104933028069) (lf 123156241842216)) (node (node (lf 1237015) (lf 1117012562409111596) (lf 1237015) (lf 1237015)) (node (lf 1761367) (lf 115460130095146) (lf 1761367) (lf 1761367)) (lf 1056879) (lf 13087146060)) (node (node (lf 352291) (lf 1008923970718318668) (lf 352291) (lf 352291)) (node (lf 12987084341976450695200) (lf 127550328864824) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359035) (lf 6715425574329711493144)) (node (node (lf 1107986125593821334) (lf 1004413780731969604) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7315742763) (lf 3277173) (lf 1008892084880769052))) (node (node (node (lf 4765048839) (lf 123152819290152) (lf 4765048839) (lf 4765048839)) (node (lf 129207314768011) (lf 107758045659148) (lf 129207314768011) (lf 129207314768011)) (lf 16577880279) (lf 123156241842220)) (node (node (lf 31337759285257) (lf 8264961099116549947444) (lf 31337759285257) (lf 31337759285257)) (node (lf 66526963769417) (lf 14764703800) (lf 66526963769417) (lf 66526963769417)) (lf 3187075) (lf 1135030264486920288)) (node (node (lf 57728185999399) (lf 9150566962934502342742) (lf 57728185999399) (lf 57728185999399)) (node (lf 1990891) (lf 1062957271447437380) (lf 1990891) (lf 1990891)) (lf 3293511) (lf 9150404799263056248856)) (node (node (lf 12550824091) (lf 127550328922200) (lf 12550824091) (lf 12550824091)) (lf 68727060930605) (lf 3408255) (lf 8265105201110486532124))) (node (node (node (lf 11476885643) (lf 963869282075574316) (lf 11476885643) (lf 11476885643)) (node (lf 1695823) (lf 1099008059235991564) (lf 1695823) (lf 1695823)) (lf 16712122600) (lf 123156241842222)) (node (node (lf 3959660571) (lf 8265105214304626065460) (lf 3959660571) (lf 3959660571)) (node (lf 53332555817037) (lf 14093582418) (lf 53332555817037) (lf 53332555817037)) (lf 3375385) (lf 810731499300388888)) (node (node (lf 11142328850567594852366) (lf 14965735436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15906676933) (lf 9003074085033454960744) (lf 15906676933) (lf 15906676933)) (lf 3359067) (lf 1134990677303197720)) (node (node (lf 516151) (lf 720904) (lf 516151) (lf 516151)) (lf 16040943823) (lf 107212584878104) (lf 100059182383144))) (node (node (node (lf 14161207443) (lf 109958679560236) (lf 14161207443) (lf 14161207443)) (node (lf 8929206034056095482002) (lf 1044916484390453268) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 1116999922186387510)) (node (node (lf 120956816408724) (lf 109958679593032) (lf 120956816408724) (lf 120956816408724)) (node (lf 15101304989) (lf 1098976173398360114) (lf 15101304989) (lf 15101304989)) (lf 3244331) (lf 900803493190008856)) (node (node (lf 1387172460663054386) (lf 14966669354) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 66528037642341) (lf 3309923) (lf 9298275989428408090648)) (node (node (lf 13490495621) (lf 108857557303304) (lf 13490495621) (lf 13490495621)) (lf 16443662515) (lf 900827138327379996) (lf 1008906378532012072))))) (node (node (node (node (node (lf 286725) (lf 981886979388424232) (lf 286725) (lf 286725)) (node (lf 98531217821732469624815622) (lf 1099005860212703240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16309182643) (lf 1116999920441557020)) (node (node (lf 29139004497941) (lf 119852807847980) (lf 29139004497941) (lf 29139004497941)) (node (lf 14161584277) (lf 11140530214) (lf 14161584277) (lf 14161584277)) (lf 14020102025499227619420) (lf 1116999922454822970)) (node (node (lf 221207) (lf 9150548940839411433544) (lf 221207) (lf 221207)) (node (lf 794719) (lf 7453376416366379712562) (lf 794719) (lf 794719)) (lf 3522863) (lf 1008889885857513496)) (node (node (lf 16443154581) (lf 14966931530) (lf 16443154581) (lf 16443154581)) (lf 108807751488355205487820872) (lf 3260781) (lf 837755296490520604))) (node (node (node (lf 1597587) (lf 7516815400) (lf 1597587) (lf 1597587)) (node (lf 57730333745161) (lf 16375513100) (lf 57730333745161) (lf 57730333745161)) (lf 16712114357) (lf 138549404860456)) (node (node (lf 10268893319) (lf 1135043453861691436) (lf 10268893319) (lf 10268893319)) (node (lf 1108007568553951430) (lf 107764085456946) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056431) (lf 1117005970372755534)) (node (node (lf 1368103) (lf 119854284357708) (lf 1368103) (lf 1368103)) (node (lf 942187) (lf 1099008059235991608) (lf 942187) (lf 942187)) (lf 3350935) (lf 7896017195049270280216)) (node (node (lf 66524279136297) (lf 1004413780866187334) (lf 66524279136297) (lf 66524279136297)) (lf 15906726059) (lf 3506553) (lf 8265042150715703230492))) (node (node (node (lf 40133852209159) (lf 1135043453861691432) (lf 40133852209159) (lf 40133852209159)) (node (lf 51132458688581) (lf 945864778902454284) (lf 51132458688581) (lf 51132458688581)) (lf 66528306077785) (lf 138549404860460)) (node (node (lf 48932092846089) (lf 8264979113515059462196) (lf 48932092846089) (lf 48932092846089)) (node (lf 51133398278219) (lf 111063828348996) (lf 51133398278219) (lf 51133398278219)) (lf 3350935) (lf 702645107706527768)) (node (node (lf 32438747504683) (lf 1117012562409291866) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929278100447367282850) (lf 1044943972181147718) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457359) (lf 7896107267041817853976)) (node (node (lf 1532085) (lf 3758194696) (lf 1532085) (lf 1532085)) (lf 138554371817700) (lf 878287699444989976) (lf 102258474057768))) (node (node (node (lf 81000834017453136196747268) (lf 963870381587218476) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071978770998051014) (lf 9932832788) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8255135803) (lf 138549404860462)) (node (node (lf 12550627467) (lf 1008905280094470196) (lf 12550627467) (lf 12550627467)) (node (lf 68725718605853) (lf 16375513176) (lf 68725718605853) (lf 68725718605853)) (lf 3391773) (lf 927825091356852248)) (node (node (lf 6863008549520194945170) (lf 14965997580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6912794663) (lf 3318163) (lf 8043744270026546003992)) (node (node (lf 614467) (lf 93464394285064) (lf 614467) (lf 614467)) (lf 1657386792662171752) (lf 1008913529116033048) (lf 900818886352863272)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109956263641128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486430125394151096454) (lf 909808493555515404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13724936103172250681396) (lf 4496654376)) (node (node (lf 10182836931263069331460) (lf 138546787221548) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16443482261) (lf 127554489745446) (lf 16443482261) (lf 16443482261)) (lf 139105067245789) (lf 981894683016511560)) (node (node (lf 1826971) (lf 9150593976835685220424) (lf 1826971) (lf 1826971)) (node (lf 1843423) (lf 909834881834975288) (lf 1843423) (lf 1843423)) (lf 3424565) (lf 810731499300438040)) (node (node (lf 93696104730989123407855638) (lf 15571083368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1117020816129425608) (lf 3408241) (lf 963856087935942684))) (node (node (node (lf 4630585349) (lf 1117005965339246632) (lf 4630585349) (lf 4630585349)) (node (lf 15638012101) (lf 107756703383564) (lf 15638012101) (lf 15638012101)) (lf 8121147479) (lf 98966985670700)) (node (node (lf 14429642899) (lf 963870381587218478) (lf 14429642899) (lf 14429642899)) (node (lf 9076798001593970114710) (lf 11946098738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 137455464202462) (lf 1117010368419266646)) (node (node (lf 88859811120682653817520134) (lf 1117015860944044108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1990885) (lf 7748542345840383574084) (lf 1990885) (lf 1990885)) (lf 3227973) (lf 9150395792063801491480)) (node (node (lf 66524279119897) (lf 122609103208522) (lf 66524279119897) (lf 66524279119897)) (lf 16846250155) (lf 3391869) (lf 981870486714155036))) (node (node (node (lf 9740205152082650513412) (lf 123151745138732) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 51132458688525) (lf 990902974870536204) (lf 51132458688525) (lf 51132458688525)) (lf 113643749955258445950943320) (lf 109962102112302)) (node (node (lf 84628054252200188107210760) (lf 900818889037381684) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 104576584825608357357895706) (lf 129755526299716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326217) (lf 702645109854011416)) (node (node (lf 102266058326154) (lf 1135043453861691504) (lf 102266058326154) (lf 102266058326154)) (node (lf 7852630117) (lf 1062960569982320714) (lf 7852630117) (lf 7852630117)) (lf 3195219) (lf 9150485864056349065240)) (node (node (lf 16980074653) (lf 1062930883167813640) (lf 16980074653) (lf 16980074653)) (lf 16913375460) (lf 89620398587928) (lf 117653515894824))) (node (node (node (lf 3422724115) (lf 1135007169977434156) (lf 3422724115) (lf 3422724115)) (node (lf 1843401) (lf 7305712375291212873748) (lf 1843401) (lf 1843401)) (lf 16980598971) (lf 1008913530995081268)) (node (node (lf 51129237020685) (lf 9298276004821570879540) (lf 51129237020685) (lf 51129237020685)) (node (lf 68725718491165) (lf 882796790993584166) (lf 68725718491165) (lf 68725718491165)) (lf 3522845) (lf 83570400231448)) (node (node (lf 8929061901273685835922) (lf 1004411578487455764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15638257831) (lf 3473761) (lf 9298122867041077215256)) (node (node (lf 1663171) (lf 108856349229064) (lf 1663171) (lf 1663171)) (lf 1990771) (lf 89620666974236) (lf 98963563118632)))) (node (node (node (node (lf 1597573) (lf 1008916274136809512) (lf 1597573) (lf 1597573)) (node (lf 48933166964805) (lf 458764) (lf 48933166964805) (lf 48933166964805)) (lf 16712114419) (lf 10939367464)) (node (node (lf 12147957909) (lf 117655261069356) (lf 12147957909) (lf 12147957909)) (node (lf 134155184259220) (lf 11408965674) (lf 134155184259220) (lf 134155184259220)) (lf 16980484317) (lf 117660831105100)) (node (node (lf 6509830173) (lf 1008919572671742028) (lf 6509830173) (lf 6509830173)) (node (lf 1843297) (lf 1062958370958917688) (lf 1843297) (lf 1843297)) (lf 3473719) (lf 83570400280600)) (node (node (lf 135252212596902) (lf 1099000916571226162) (lf 135252212596902) (lf 135252212596902)) (lf 136355080077512) (lf 3506545) (lf 1116978477548240924))) (node (node (node (lf 13221666949) (lf 1135024762163740712) (lf 13221666949) (lf 13221666949)) (node (lf 58829979639883) (lf 891820483057057804) (lf 58829979639883) (lf 58829979639883)) (lf 16712130791) (lf 113260637044780)) (node (node (lf 7896026202252887867526) (lf 136347495530542) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66526426882121) (lf 13288128568) (lf 66526426882121) (lf 66526426882121)) (lf 8658034801) (lf 1135026965952036954)) (node (node (lf 1035927981061849222) (lf 1135043453861691468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1990887) (lf 9002920942854914785348) (lf 1990887) (lf 1990887)) (lf 3162439) (lf 7896026202248525037592)) (node (node (lf 11585104751532957909018) (lf 1062972121699680338) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 62129722712109) (lf 3539325) (lf 1134992876326453276))) (node (node (node (lf 1138699) (lf 819754091852234796) (lf 1138699) (lf 1138699)) (node (lf 59928551661581) (lf 127550328864780) (lf 59928551661581) (lf 59928551661581)) (lf 136905775554793) (lf 113260637044782)) (node (node (lf 1253526) (lf 1116991671688069172) (lf 1253526) (lf 1253526)) (node (lf 9224371956933029609626) (lf 129755660517446) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277077) (lf 9150287705672744402968)) (node (node (lf 59926403964941) (lf 122605478772748) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443580645) (lf 1062977062656868440) (lf 16443580645) (lf 16443580645)) (lf 3424599) (lf 1008889885857775640)) (node (node (lf 16980025501) (lf 458760) (lf 16980025501) (lf 16980025501)) (lf 7584211023) (lf 878301993096364056) (lf 136347495268392))) (node (node (node (lf 10403094675) (lf 963880277192015916) (lf 10403094675) (lf 10403094675)) (node (lf 12470512453668770955282) (lf 7453367392674450538516) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846250171) (lf 107214598144054)) (node (node (lf 10478164980977407000588) (lf 8265042167208377647162) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14832853149) (lf 909824986230226994) (lf 14832853149) (lf 14832853149)) (lf 3375401) (lf 810731499300421656)) (node (node (lf 64324987412501) (lf 1062972117538930708) (lf 64324987412501) (lf 64324987412501)) (lf 16577781927) (lf 3162467) (lf 9298167903037351002136)) (node (node (lf 97926681079912863791333380) (lf 129749620293640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7718199347) (lf 107212853067804) (lf 900819985864507432)))) (node (node (node (node (lf 1204363) (lf 113254932774952) (lf 1204363) (lf 1204363)) (node (lf 57729259986953) (lf 14093533196) (lf 57729259986953) (lf 57729259986953)) (lf 16980582645) (lf 123158389325864)) (node (node (lf 3691192343) (lf 123152819290156) (lf 3691192343) (lf 3691192343)) (node (lf 48934106587207) (lf 11409227818) (lf 48934106587207) (lf 48934106587207)) (lf 1007727) (lf 136352529055820)) (node (node (lf 417827) (lf 117655261069388) (lf 417827) (lf 417827)) (node (lf 12987084341976450662432) (lf 129749620555832) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3391803) (lf 6862999526919656341528)) (node (node (lf 31339772813353) (lf 1004418178778546244) (lf 31339772813353) (lf 31339772813353)) (lf 7181262891) (lf 3309941) (lf 810733699934355484))) (node (node (node (lf 11208417415) (lf 1117015860944044072) (lf 11208417415) (lf 11208417415)) (node (lf 1053962173398212802) (lf 990899676335603724) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16577781975) (lf 123158389325868)) (node (node (lf 48929945329673) (lf 819754095744565300) (lf 48929945329673) (lf 48929945329673)) (node (lf 53332287234073) (lf 15570108472) (lf 53332287234073) (lf 53332287234073)) (lf 3219847) (lf 136352529055856)) (node (node (lf 57727112241161) (lf 1008923971792142422) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925315) (lf 8707854102468317904964) (lf 1925315) (lf 1925315)) (lf 3162443) (lf 9297978751853001097240)) (node (node (lf 16845856947) (lf 129757338239064) (lf 16845856947) (lf 16845856947)) (lf 62129722466349) (lf 3441023) (lf 1116978477548830748))) (node (node (node (lf 13624500363) (lf 1008905279020367916) (lf 13624500363) (lf 13624500363)) (node (lf 12322920488879339945998) (lf 97866467393556) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712106216) (lf 123158389325870)) (node (node (lf 6107144219) (lf 963869283820683316) (lf 6107144219) (lf 6107144219)) (node (lf 68725987057755) (lf 129756465823826) (lf 68725987057755) (lf 68725987057755)) (lf 3408153) (lf 819738698689347608)) (node (node (lf 11142328850567594819598) (lf 122608700391436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7047274567) (lf 3391835) (lf 7896134288639582126104)) (node (node (lf 516143) (lf 15570108424) (lf 516143) (lf 516143)) (lf 16040911055) (lf 927848735823216664) (lf 123151745138728))) (node (node (node (lf 12013756563) (lf 1117002666804314156) (lf 12013756563) (lf 12013756563)) (node (lf 14832787653) (lf 1062930883168370708) (lf 14832787653) (lf 14832787653)) (lf 68727732084845) (lf 1135014320695902262)) (node (node (lf 270363) (lf 1117002666804346952) (lf 270363) (lf 270363)) (node (lf 139103322218653) (lf 7305793456577180106802) (lf 139103322218653) (lf 139103322218653)) (lf 3391789) (lf 83567984345112)) (node (node (lf 11363716797751741530132) (lf 14966734898) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 66528037642313) (lf 3342691) (lf 85764860084252)) (node (node (lf 1026930679425286276) (lf 1062958370958917640) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577880275) (lf 107212853313564) (lf 100063074762792))))) (node (node (node (node (node (lf 90119) (lf 1008908577555300392) (lf 90119) (lf 90119)) (node (lf 118211393167559) (lf 1099008059235991560) (lf 118211393167559) (lf 118211393167559)) (lf 2007157) (lf 1135014318951071772)) (node (node (lf 10182728842672787832836) (lf 123151745384492) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443400341) (lf 107763280150566) (lf 16443400341) (lf 16443400341)) (lf 14020102025499227553884) (lf 1135014320964337722)) (node (node (lf 221199) (lf 9298122893429356281928) (lf 221199) (lf 221199)) (node (lf 778331) (lf 9002902918560800620594) (lf 778331) (lf 778331)) (lf 3162419) (lf 83570400264216)) (node (node (lf 134152566751380) (lf 14966997074) (lf 134152566751380) (lf 134152566751380)) (lf 108807751456828358694338600) (lf 3342701) (lf 900805692213231644))) (node (node (node (lf 7158066364012550996100) (lf 136347495530536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 13490512069) (lf 97860293378060) (lf 13490512069) (lf 13490512069)) (lf 16980549813) (lf 138551552344104)) (node (node (lf 12282175639) (lf 963869282075574318) (lf 12282175639) (lf 12282175639)) (node (lf 999917328870719638) (lf 108863597101106) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056415) (lf 981902379597906006)) (node (node (lf 30239724216359) (lf 1117012562409111628) (lf 30239724216359) (lf 30239724216359)) (node (lf 106994141370981130044981282) (lf 7453376426261984362564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567) (lf 8043591147639215128600)) (node (node (lf 66524279136281) (lf 1062972120894373958) (lf 66524279136281) (lf 66524279136281)) (lf 16040943819) (lf 3187075) (lf 9150485866255372320796))) (node (node (node (lf 22541666164741) (lf 109955994992684) (lf 22541666164741) (lf 22541666164741)) (node (lf 59928551710789) (lf 1062958370958917644) (lf 59928551710789) (lf 59928551710789)) (lf 66528306077753) (lf 98966985670702)) (node (node (lf 84626873552489231146975240) (lf 9150422829054728552500) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67626206978131) (lf 115461874925636) (lf 67626206978131) (lf 67626206978131)) (lf 3178761) (lf 6641530511643681980440)) (node (node (lf 90068884478223274941366282) (lf 1117015860944175200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1876069) (lf 1062958370959065158) (lf 1876069) (lf 1876069)) (lf 3490127) (lf 8043681219631762702360)) (node (node (lf 1532061) (lf 129749619933192) (lf 1532061) (lf 1532061)) (lf 15906717924) (lf 89620398538776) (lf 109955994976296))) (node (node (node (lf 5301723147) (lf 1008906378532012076) (lf 5301723147) (lf 5301723147)) (node (lf 15101190345) (lf 129752305074196) (lf 15101190345) (lf 15101190345)) (lf 16980599027) (lf 107214463926324)) (node (node (lf 14698373275) (lf 9150593965840568942644) (lf 14698373275) (lf 14698373275)) (node (lf 68725987057741) (lf 129757942218856) (lf 68725987057741) (lf 68725987057741)) (lf 3440925) (lf 963853888912687128)) (node (node (lf 8929061901273753084066) (lf 129757338238988) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16040927463) (lf 3375457) (lf 8265105198911463276568)) (node (node (lf 680003) (lf 97860293378056) (lf 680003) (lf 680003)) (lf 1657395039200723052) (lf 107212585173016) (lf 98961147199528)))) (node (node (node (node (lf 1106053) (lf 927851479636181032) (lf 1106053) (lf 1106053)) (node (lf 8486466154191170060422) (lf 1062930883167813644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13724918087124272316468) (lf 10939121704)) (node (node (lf 10268876947) (lf 1117005965339246636) (lf 10268876947) (lf 10268876947)) (node (lf 16443285653) (lf 129753513033766) (lf 16443285653) (lf 16443285653)) (lf 16980599021) (lf 109964249923656)) (node (node (lf 1826967) (lf 9298167929425630068808) (lf 1826967) (lf 1826967)) (node (lf 1827035) (lf 107758045659192) (lf 1827035) (lf 1827035)) (lf 3359031) (lf 819738698689396760)) (node (node (lf 93696104730989123407757334) (lf 15839518828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 136355080093924) (lf 3441009) (lf 981870486713860124))) (node (node (node (lf 1409392645) (lf 1008923970718318632) (lf 1409392645) (lf 1409392645)) (node (lf 127556839325892) (lf 111055640920076) (lf 127556839325892) (lf 127556839325892)) (lf 8121147447) (lf 100066497314860)) (node (node (lf 12282159239) (lf 1008906378532012078) (lf 12282159239) (lf 12282159239)) (node (lf 53332287348809) (lf 129754318340146) (lf 53332287348809) (lf 53332287348809)) (lf 8658067577) (lf 1135024766928781398)) (node (node (lf 100066766635142) (lf 1135030259721961548) (lf 100066766635142) (lf 100066766635142)) (node (lf 1876163) (lf 909834882774548548) (lf 1876163) (lf 1876163)) (lf 3260741) (lf 9297969744653746339864)) (node (node (lf 66524279021593) (lf 1062972121162809418) (lf 66524279021593) (lf 66524279021593)) (lf 15772246187) (lf 3416479) (lf 1008892084881031196))) (node (node (node (lf 79791760605869319544422404) (lf 7516569644) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59928551710733) (lf 1062960569982205964) (lf 59928551710733) (lf 59928551710733)) (lf 113643749955258445950943288) (lf 109964249595950)) (node (node (lf 10268885140) (lf 9150485879449511854132) (lf 10268885140) (lf 10268885140)) (node (lf 9224371956933029675210) (lf 134153572876356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326221) (lf 8043483061248158040088)) (node (node (lf 128655344099490) (lf 14965374984) (lf 128655344099490) (lf 128655344099490)) (node (lf 7315693637) (lf 8707854105766852788298) (lf 7315693637) (lf 7315693637)) (lf 3277139) (lf 9298059816646293913624)) (node (node (lf 1482909) (lf 11140382728) (lf 1482909) (lf 1482909)) (lf 1957999) (lf 107212584632344) (lf 119852807585832))) (node (node (node (lf 5570207763) (lf 1008908577555300396) (lf 5570207763) (lf 5570207763)) (node (lf 15034073288) (lf 7748434233061047418900) (lf 15034073288) (lf 15034073288)) (lf 16846315739) (lf 107214464221236)) (node (node (lf 85837127537679366701088780) (lf 7896107283534492270646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15101305051) (lf 1062940778772758566) (lf 15101305051) (lf 15101305051)) (lf 3359007) (lf 1116976278524985368)) (node (node (lf 1482805) (lf 1004413777510744084) (lf 1482805) (lf 1482805)) (lf 16040911047) (lf 3490145) (lf 981868289167409176)) (node (node (lf 1728707) (lf 111055640920072) (lf 1728707) (lf 1728707)) (lf 7852679251) (lf 107212853018652) (lf 1116991671687872552)))) (node (node (node (node (lf 1138823) (lf 109958679560232) (lf 1138823) (lf 1138823)) (node (lf 57729259987013) (lf 13153894412) (lf 57729259987013) (lf 57729259987013)) (lf 136905641320629) (lf 117658683621416)) (node (node (lf 12147990677) (lf 1117010363385823276) (lf 12147990677) (lf 12147990677)) (node (lf 134154513055892) (lf 107763548586026) (lf 134154513055892) (lf 134154513055892)) (lf 1139548161054703836) (lf 119859854393420)) (node (node (lf 6509830169) (lf 1135020364117164108) (lf 6509830169) (lf 6509830169)) (node (lf 12987084341976450695256) (lf 1062960569982206008) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3506487) (lf 1116976278525034520)) (node (node (lf 135252212596886) (lf 14965997624) (lf 135252212596886) (lf 135252212596886)) (lf 1925227) (lf 3539313) (lf 900805692213264412))) (node (node (node (lf 2617319431) (lf 1008926169741606952) (lf 2617319431) (lf 2617319431)) (node (lf 99740291233316286277107722) (lf 909834881834975244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16712130775) (lf 117658683621420)) (node (node (lf 1253401) (lf 7379517383576880857140) (lf 1253401) (lf 1253401)) (node (lf 48934106505241) (lf 14093533240) (lf 48934106505241) (lf 48934106505241)) (lf 8658034785) (lf 123158389456992)) (node (node (lf 1035927981061849222) (lf 9150548944137946316878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1892547) (lf 8707809066472044118084) (lf 1892547) (lf 1892547)) (lf 3211591) (lf 8264961083723387158552)) (node (node (lf 11585104751532957843482) (lf 1099000918718709842) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 68727060930661) (lf 3359103) (lf 9150512887853136592924))) (node (node (node (lf 2885787659) (lf 900818886352863276) (lf 2885787659) (lf 2885787659)) (node (lf 59929625468941) (lf 129749620555788) (lf 59929625468941) (lf 59929625468941)) (lf 136905708437736) (lf 117658683621422)) (node (node (lf 1253524) (lf 1135006070465986612) (lf 1253524) (lf 1253524)) (node (lf 9224371956382669815962) (lf 115462277578826) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293461) (lf 83565836828696)) (node (node (lf 1351139264859291660) (lf 1826828) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 15638241477) (lf 1099008059235991640) (lf 15638241477) (lf 15638241477)) (lf 3490135) (lf 83570400526360)) (node (node (lf 138550948823196) (lf 13153894408) (lf 138550948823196) (lf 138550948823196)) (lf 7584210991) (lf 878304192119652376) (lf 138546786959400))) (node (node (node (lf 12013707411) (lf 981894675969933356) (lf 12013707411) (lf 12013707411)) (node (lf 14698602707) (lf 8707745989688981749780) (lf 14698602707) (lf 14698602707)) (lf 16846119099) (lf 963877534855512118)) (node (node (lf 10478164982626875768844) (lf 963880277192048712) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 139103053766813) (lf 990889780730855474) (lf 139103053766813) (lf 139103053766813)) (lf 3424553) (lf 819738698689380376)) (node (node (lf 64325255864341) (lf 1099000914557960212) (lf 64325255864341) (lf 64325255864341)) (lf 15503777959) (lf 3195235) (lf 1116976278525575192)) (node (node (lf 11953940559313576148996) (lf 107758045659144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577896691) (lf 878300893853155356) (lf 100060658843688)))) (node (node (node (node (lf 1335435) (lf 117653516156968) (lf 1335435) (lf 1335435)) (node (lf 57730333745221) (lf 720908) (lf 57730333745221) (lf 57730333745221)) (lf 139104933028021) (lf 10939662376)) (node (node (lf 5838675991) (lf 1117015860944044076) (lf 5838675991) (lf 5838675991)) (node (lf 65426915254355) (lf 127554758180906) (lf 65426915254355) (lf 65426915254355)) (lf 974959) (lf 138551552344140)) (node (node (lf 1368227) (lf 1117010363385823308) (lf 1368227) (lf 1368227)) (node (lf 15101313244) (lf 1044956066809086008) (lf 15101313244) (lf 15101313244)) (lf 3440955) (lf 7379508360984463310872)) (node (node (lf 31339772813337) (lf 122608700555332) (lf 31339772813337) (lf 31339772813337)) (lf 16040960235) (lf 3252619) (lf 9150395794262824747036))) (node (node (node (lf 13355901063) (lf 1135030259721961512) (lf 13355901063) (lf 13355901063)) (node (lf 981897982089117834) (lf 1062957271447273484) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577650871) (lf 10939662380)) (node (node (lf 48932092846101) (lf 9150404814656219037748) (lf 48932092846101) (lf 48932092846101)) (node (lf 66526963769369) (lf 15838576696) (lf 66526963769369) (lf 66526963769369)) (lf 3260675) (lf 138551552344176)) (node (node (lf 57728185999369) (lf 9150593984532266614870) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925283) (lf 8707908145663846449220) (lf 1925283) (lf 1925283)) (lf 3490125) (lf 8264979098121896673304)) (node (node (lf 12550758555) (lf 134155384815704) (lf 12550758555) (lf 12550758555)) (lf 68726792233005) (lf 3473791) (lf 3087368232))) (node (node (node (lf 111062084173963) (lf 1116991671687872556) (lf 111062084173963) (lf 111062084173963)) (node (lf 12322920488879339913230) (lf 9932570644) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2056315) (lf 10939662382)) (node (node (lf 6107127827) (lf 9298122882434240004148) (lf 6107127827) (lf 6107127827)) (node (lf 53332555816989) (lf 14764703832) (lf 53332555816989) (lf 53332555816989)) (lf 3424537) (lf 837753097467265048)) (node (node (lf 1466419) (lf 122608834625548) (lf 1466419) (lf 1466419)) (lf 7047274535) (lf 3473755) (lf 8265069170114444247064)) (node (node (lf 1597507) (lf 15838576648) (lf 1597507) (lf 1597507)) (lf 131407344877774) (lf 963859940656201752) (lf 136347495284776))) (node (node (node (lf 14161240211) (lf 1135017065582231596) (lf 14161240211) (lf 14161240211)) (node (lf 16443482323) (lf 8707908119275567382548) (lf 16443482323) (lf 16443482323)) (lf 68727329366109) (lf 107214866579514)) (node (node (lf 270359) (lf 1135017065582264392) (lf 270359) (lf 270359)) (node (lf 16980353181) (lf 7453367409167124955186) (lf 16980353181) (lf 16980353181)) (lf 3359023) (lf 927825091356885016)) (node (node (lf 12148170901) (lf 1826872) (lf 12148170901) (lf 12148170901)) (lf 66528037642281) (lf 3178857) (lf 85764994301980)) (node (node (lf 47834058006599) (lf 127550328864776) (lf 47834058006599) (lf 47834058006599)) (lf 16577880243) (lf 963877533110681628) (lf 1116992771199516712))))))
set_option maxRecDepth 524288 in
private def p18121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41e08381b6971f0c6c5c2c56f0b292e0e1ec815c96ff13042974b7588c20a8a59ec5550541293618c88d9890e170e2cd85688b8314c427245bf86a60e3a2dec351176116ee0938a848b730bac18c45af8b220f9a2d6c4c505de099c46c88d511d60f5412545738a4615ca2d3c081080a05aa27cc1e109f104b608c812c81df045407745a383c22e0a066c2b90199167e2588b8e8b270d342cf431f861a0c7a2b8c24f1679159612a85648ac300b4526414f823e053a0fcc1e103f1149e0f08b7e82b70c1c5ba401f83da007a0a3c1dd02b5046e08d814686370c1418d420583c608120c7c1db031d05760ee815c82b307740ac41f583c207d2139c1e704e508060f182008407078c10142c9860e0b22166c30705990976185825c8213149c08445238a4e148a28cc5270a311416293850489d715c4275453f8ae214fa2a3c5710a8d14962b88560801b149400644cf8a4a133a266c525099916462c985908a8b164c2a245018b261402286c5a30a1915562d185548b3716bc2d6455d8b5e157228ec5af0a39142e2d7850a89fb16bc27e45758b7215d2261c5b90985156e2dc855a8aa716e42a945418b72150228dc5b90a35143e2dc850e8b1316242cd45598b121562277c5a709dd152e2d3854a894316fc25045b78b8612822bdc5bb094115e62e084a08aef16f425045758b6e1282193c579064d13c62bb832689df15d419344e58af60c9a084c4f10211130e2778108801b130c00644bf897e0032165c115060a0c6c2b485af09ca036c07885ad08c612142b385b90a3605d40da41b383b206ca0dac1d9036906de0ec81b685470c1c16542a186120a8212fc309054508de185825e83cb079411b427583ce09d218cc30506310c5e18283168b030c3c2c044ff824213fa5b5c40517092d960ec8b6a8077078c01d4b5f83d22d9217bc2f716bd09961898264829b04840a64151824205425dcc121029d07f60f481fc859f0c3c167424383da090a11fc1ed047d08f60f6823c8263047c0984137823e04da0a9c12102a50596091816482d3048c0b4427b83de09ea097c11f025d083e0f5820e855b0c4415642ab86220aaa154c311055105b6091816c82cf048c0b3416b824605aa108c1eb042108360f5820c841307ac104420b83d6082a120c1ed04810a9618882a4854f0c4415342d7861e0b5a169c30f05a50b4618782d085ab0c3c16a4bad83d62eb252cc12114b12d761888b5c8b53048c2d44bb78ad6137e2d184de8afb01bc2be4bb586aa0e3c5d9c335085113de2d184f68aaf15c42ab45138b46144a5d8c40f03ee14c42ce406d80da15f226bc4d70b392ebe020822e975b01041bb821083ef07840fb4bab866e006c0994ba98872029c0cb431f85f20c7a5d3c0db01e12e9608a857301e213b629384ec863b0c1418e4ba3814e064a5d0c56b0b43168c2d04b9386da0e3a528c24704aa2942594c4a3092d15f60f0803301162e5c0fb453d83de07a414b44ff83da0ebc1a244c5861a0c7a1f9c37506e212b21b1c11f06da04c20c5c53d09fd04b61b183f303160c9c09684c50af929661d7805d02a5293e257840909090e1e1a5838685870a741614a3f845e098c1084a3d947a2ce410e8b28829305540a44a3d844608645a24a3785822402471c2b905660adc486424b91d6238c5c988ec848b28dc1228a3d048e2962122ca370496091451f4a4d84460d2c0fb424b849628de5278a4d04a228da5cfc4a308b524ce492893305ba24aa5cec4b109092cf612682491679159601881f9869e07e20a4c255069e0e6c0f0811b00ae00c40a445318aca14c25cdc10b01a9135e2b284d697330d642488428972f14cc26cc52509b12e56199833508f104d61bb8134972712c423083b905c2121c1f38b918b5a16bc2c64b8f87ae0eec1f34b8d860a12e418d4b8b88ce12b25c4c1eb06260c4410845078b4e141a5c3cb8707760ef44974b87910e0ee44504a87956604e45434acf959a0d345674b85810209ea0c6c1db03192e0e01681f500962e06264852a96ff00b40fa4b7d8b7213fa077c305063603bc5bdc56916f316bc272446981520352233c46908ce0d125bbc3a707bd04ce08f8132826b047c09a401f8756090411e801f08de0d125bac0dd05992dce1eb83e896e30f5c093815c96df0d4c1d183c68adf15c42b74b6d814e03525b5c46501c206d25b4c30d05f60c7a5b3c30f08ee12b25b2c03503f916a6202808102d100ee1b2803b040913262d484c88b3f11fc12b83c08b0712541e441f183c207c2296c1e103f113e60fa83c1097714b42cf85828293052427c84bb0a5207e25b1c43f0166065a5aec43f01660aa226ac58909a9138622a84ac819b027c21680cd08a613842b885a48b0311ac169416383da0ebc02e824080eb0d141ef83f909590016002800302c501ce03a8073022113ce091818316b9058e1f88162819f029c06744c5898a13ca29dc5650a75153e25083e90b6e14f62dc858a8a6f169c29e4535897614d2260c4c10a9d12f625e858089f712f429b43cd8b3e13ea1e4c3cd06560f225b0c0a50146009a5afc46b01c60b4a09ac04102692d7603b83fb02d12c5e3ac892d0566247a586cb5d162e09545864b5d849e092458949fb842e088c10f89fa941300f408841f383c207ca017c02f16ba00a45044b5d939200be015802f1385) (ReplayFast.packedGroup 6 0x2424486890517ae0b7c04887a682130c34188830f044e269414e893b127e0b6c48f40798212097202cc98109560e6422b898b131a01e402c8325888e11144cb4059864a016203cc98d09de0d7c1ae807889df26344df84ab08ae01641f6c44b13310c961af835d046b0c441898979175a260a03cc3110626264c5d689a880b3094c018834b03c20c441878079136226fc60c85290a6e016414881ef16d6265408e84ef124e0c341888313046a24e449b82df05661edc048875e80b30c44187832507da016460589b680f300c41a58c190a5e162403c8290873b01dc0b5407986960c44187807904f60fb419d832d081611ec23f83c5131d0e664b5898b131a0a3c143839912f626144c0839d049a0d2c018852d0a5214dc4e0418387f601dc0c1816a87330a1c147830d062212ac1878c27135e0e644cf899d13362684162857118510e664c581e10aca14a429b89850732270602c8986935f0c3418884ab061e26bc4e089bd136a268c12482c51853246449182b108b6249a613c3a5184b0d64611c49107892fce0f98b7f04e915de0c2809883f32fcc47681f8898316842bb44bf898212fa610c49506011e76469879d05be234260fc2490a59164e0aa8592983b0c441878313047e08f400e833b04f5090e187831300ba0ebc1214c1b87f605aa3afc30d06261d7a3b0c58908151d7e3af82b10ec11676188830f0b393066129852c982f043c06a414780d6051a60ac311061e246416e892098270454608831a810f2e5c0434c11970a0fa2607c8ed1801303615a82bb105d302e03c827a91b70ae446d459d83de2daa298c30f0626141e1d1823c87cb12cc244400586a216642ce85070a6200140fb41e580820f9202cc059049a0792604c1b902a5301e23582ce980b0e941e54c0388160ee41c24c0180b2093c0314bff89b2022a156c43f05590fd6195832904c2083400b824084eb01c41fa8274809f02f402745858b1216125fec4950795164e1cd859283cb0b140f24b818a6a080a29dc06f0115013601681f717020132272c53b09c92fee29a852903ed2fe65dc8bf902992fae1f88bea919f0cec214407f919e246c03f8750919f0a6c58b82b105721d5228bc8cf0a2d1dae14e876a97f30ccc00b813697ef03140274bf584c2058a0b6c081080a05b226bc08b09ae103a5f9c05700c92fc611081f697df0fd4038827297db02fc0454beb8b12103a150c2b90541100e0ec84630ae90ffe20183fe97d3118c2434be7885a0ad422648d580d623525dec0a901a10b362b78525063603f416648c785ba11842598115177a231a26fc1170196137c2b5831c85a7039c23b82d297cb107422c4be381b6118c0da4be189660b7418d4bdf886202840c742a1813e10b41504bdd8de20eec3764bd58b8612225e1c59109d125264a48b8711392d6e5e18318946f069c04e842f031d25265c38949077e24aa471c8e3164611245ad48e3888a112c59247458e8a1dcc3a482b50ecd1d164718a37127d169644f887905821c122abcbd50e8903fe21684510b4a15bc2ab831d01fe0a825eac2bd17a92f6e1dd8488855b02cc1564bd988c2126a3a2cbd7120a0afc3a24bd785620acc3a64bd585760abc3b54451885a11425a7c09d013e2192598c2450ae22cc412a8b4e80ff0afc58b407b80fe01ec0884b4d969a295c1248b3a914b0ef41dc88a497a71c2c1dc870697a309dc1524bcf84ca09ba5b8c0a116e116be070851b036d0e5617683b90962045446385af09350e4e1c983290729023e0478093004d2f36042811301e12f2e08a88c69793118424345218a4203c25e3c16116c92f160b081b482cb01dc0b24bc181660aaa5dec5c309092ec628c85b6893712cc24d42d183de07b41684b71886206322a4c0190131042608485488a4313ac29045af8ada12742d742cb85d60b2a476c4cf0a6523ae24e84868a5712f429548e78b860c622aac5550ad5154e2a985878ace0c722a1c55d0a850f061e084cf0b0d236611988d587b209721ffc3ff0959051e1ec8146919f15bc18e48c785d612cc18d48bf81b6118c0db48ab828a06da42fc09101ad1fbe5d883e68f3f119411982cc846f01ac11b45b588ee0b5a2d6c3b909620bb406e84610466121c17882cc8a7f13b42da44fd814e066224dc8d906350fae1b6813287cb0ddc10742f18a4a16ca125c4630b3e0f5c0a281078b162df428d8107028d055e2d6824b16e2235442f806110be072446387ef11d623541de88cf070209642c684fd02ae0514455425987d6126c1f2424b8fde23ac2d688cf0702235447684b107720fac2ca858d0ade14fc2cd82590f3e092c47382e7090e118c0e388c6849723542d688cf0fde23ac1c088ed077212c41f585950ade14fc2c6859b04b21e7c5de8487093a092c17884c484b323ac47683b909620bb4243845f093a118c12588c701ce217c030825904620b5417788e70e5b045418d45ad91aa23ac3f785ad11ce12e439688ed117e2dc60e9879e917f0454174831b0ad22de45e0472d89720ee41738bc5063604040818117022a1cb43cf81c716da231c45f8463090e16ac5be8b7111552f162b4856d0b3616445e245ad863e16b25e2c487093a0f9a17bc31104ee0bda17ec2fd09892f0e5bd80f29783072442f88c700c22efe06d80f2977b0b642624bbb96f213725d8cb850639)) (q (ReplayFast.packedGroup 6 0x2f666068bd89843206440a82bf0dc1307e60f82bb057a1bba60fc6eb058220f25b0c383070224c21a4c34915c10f0653280bb15710e6e5b080d480af0e6c0aa80570782018a567c34f159d306644582bf0df91fbe25c81170fdd302e51e837d1821157606e82df0f4d0b8e33c86a30c061a6434186b1085e0b8c2ae4bed946e2e165c2825882b305140ac4501831e14040ac4be389721fba599c41f08b12cc638482bd10f926562d282bf132928be0f581e9045d23b604082968af7118c06d850d945e121a0bec50d02f9154e25b82b112e2154a2b8c10b00be2d82291c1d9085e06840b085b70a32148c082c8ed020a06d2122c245166215c412b8253166514760b0857b0a3a2f8a2dcc4af057e16e2065c2b90106032a5efc2ef09891456590828d14e5140628085149287020c0c3493d964628c412a8b108ed3250c49e87690ee124f615f82b912791da6158876894ef092453b4bdb87f605a2154c279055103f607e8a008e8b0dbc10445578aae1d1251fca3f06de08ba5b8c16116e12f6641e82af10652f5e02d8110967b0b5c2b5827116792f560f781e905212f0600b820c8a7f118417280dd0a7d234617382dd11a10b4e0f782d30d6903be174806101dd2efe1d48bb88ae7045406d8a3d0ae606ca5ddc12717bd098e1b78262949f0d9c1c8479f866a0cec1ef455d86161e7c232855c8a7f03c429f8a4e976f065c0ca80af02652e961cf83c49743047c091819496d7100c23185ab090915762ae857a87bb2f8c06d852087b70f741ed40c9976e0322381c5ad0e052b4e0f781eb0549172e2e485cb068918f631d863d06892b2e0ba8aac84332b4c10c8aca91b30df41c187d28a871e7c2a188d896af118406e8485145f14fc07848e780c228ba244c5130319031e5dd80c683370efc17680f50a7e1222059c0b303350f9608984af05d60afc47383e496a312dc20488db85d6236a5a4cba506352d1e1598832968307240e8816a967f076c2188bb117bd24fe08b893e967702744764b39822a2efa28bc4b7022e145a51ec4b9063928de25c83168a2f28dc15f8516936f28f44db4b0d844608745614a2f810a03d2039c073016924fe25c893f0639225e15b8896945b2c345198a2d048e28ba58bc0b303312b662d0844c95a3280c59f8219169126864d0899e936301f44d84a5596aa295412a8b3894b703f450089fd042a27e207ec0fd1656086c59d40fd843208845a340f78372061a07ac0f501fa03da48cc27f16b9170e1758bcb0b862462165c4b30595054e0e281529287251c3bb82b3128527ee01e813693ef2b34511824915b123fe1dd83bd11fd270607381c28083010409949bf87760ef441449b793fe27ec4fb49b381ce038c0eb49b1837605aa4d7c2bf113926ae25b8117057e0c724d4c70505621c024d2c1ad0f81268615f82b91125267e384889f0566225a4ccc999133e275c10a89d8933f086c1108ac284c7098c020820c9333276c564821915a11f2e3e589990f8d26760df8152933307fc3e64997834e06bc3e1499585761bea4c9c21d04462caa4c2c44716ad25e603d827a92ef1f4436b82b30f99114e217845292e70af436b497197420c724b7c5a10b1d24fe2b683e18b220f8249dc93b158a093c50b493b84aa091c50d493996822d441248a5a90871f4c41283bf108524de1f885bc925b005c0a840ff856203fa27cc34f09f1247e16e8bd8923312c45ed4319822a0c62150c2b10541236603588d88f3f03843cf456583c215922b0c1e10ac104261a58108921b0d445f84909887e2f02482c36706d212b2476c42f0319236e5ea8bca841700fc10545e187e604dc052811086330b7c18c45df8bbe17841a245538562154a0bec16102f90f6e1ed83448f730eec25883e68f6f129424b47ab884a11723d3c11501e1154e25b8450854312dc08b855305411d8605e87668a4f0c4418785268ebf0c34188830f0f561ee416d87ba8b270b743ad45858a9609ca29bc05912ad14ae146898a8a4f0ba416f891889df0fec21444bb874a308a1f6c41d08ad0ece0378bec87331324269432583722ee213ac24311b61ca2121c2b1057e1c92113c47b079101960b481c280b30164298896b131e0164121898d12f6089c4c5806513020a144c3898904ea0a3c4c84275869211141f785930b0a0e62032c989064a264401882570736055402b8349043e13e40fa81490a5214cc0d8854b099e060c032897d05ca09d41438986844f090c4bd839b02aa015c1a4828b130200c412a8989043e089a1c2c3b30709089e27c847b044d0e1e2958386873311fc205432583c2164c25d856484bb01dc04c4227861a0c3c18080eb0a5a23b403241e7851a25aa084c2230a4d01660f3898f12d60164145805912d626341a4822705020c341878981130e03e4180828d08f604244c8852f064a0fbc3b04227851600c44c041e792d60164186830f01f23082084cc1f1356266c4a981e70ac10166086839900b225cc4b780fb049a25dc4c6830d095625c422b844507da1ecc16f892c80b30e644c580590212089c12682850956115c12e830d06220fb458b892d01220b7c3d943ed861e249a12ec24d061e26cc1628926844f0e644c6832507da26fa084c98d1362089c08484451359089e2558456821326344d6828513560424113822512a5089e1868311061e) (ReplayFast.packedGroup 6 0x28ac2cc8b02800705ec07c866f125a1a14041833d066e025419783410bbe17fc286817f03d22a940f5800314ba0854514859984921a52001c35115560fbc20785bd0b32000c2c2450d82260b640f481ed057e1aa417782f90d2a1a9c35780dd08c212bc2868b5707621124516468582f6037c07c82d90cde24b404a817f010607a40f581ed03de0ab418c86850c0a17142fc81a715e6289e5138af5049217f2342c319154607140e8868508922ac2342c5e90d821a1408983dc94bb07a40f581ed15fe0854582492d804a005404c85810cd119be1a08025002a174c0bf825d16da05a2335c43908b1174e0f58aab053a2a9a151c1e903d607bc580829d15f905ee29e80df86820094197840709260a3452e842902f605a40b583190cd207ac06f829d156a298405f80d70ba5037e0f781ed01ce19ac0f48ac70ce2118416c81ed03de2aa43378b9d0b662adc50e8ad714c6149405f8031125a0a8c29980df17fd2aa618c8669056e033c2e94a5d830205ee0f48aa515562d940bd8a5d042a07b45518a1315520ecc5cb892c96cb07ac5534aab83de2aaa5a6c49308512cbe07c8098949710e40ca4a3b812a0a5a320c6bb05c21ac2309cb4d0c262cbc1278a3a8c27091c12a8a4a862f0c5c19781e9066e07ac3098391136d184e4ed83171572184c1978337027e0e44570463386a20132315c3d70ca5181e2518458862f07ac0f4822f06f2181c319832f067a0f1c320834103d20cdc0f6862b07ae09b431e824509720b6418b46079872287c010833d02a1150e16d8542853f0a7c15145a78b4e2d943034c39865e0cf41e3437187760ee4319430b83d607bc184830b0bba0dc43504c11897203740428ac497d30eec5f4431798220c5a61bc091052530d661a86b909721af261ac4b5096e1ada2a3c341065e07a40f782930a8e0a425b2cb650d75301e01281e9002a07bc1498291084a02625b2c2df0d6918060f681ef180d169e2d382e505d61ac22d3c60305ba18022a3c09708510aee15d85468b0307ac0f7837181520a9a18cc43715a5065e20e8bd481c7038c168407d9836169c03e8580815f10e40cb8195021e02bc1b884ac81e3036c08a84b705620c642b585670ad2168428d8b7916ca03c40b8817508a130be1dc8b8e93ef24ec4fb4c198fd61b6c15e87e498071bd415e885697ef2fdc16082bb0e512fde46582bf0e3d155606d82e900c21552562c11514370b7c5a443a1943600c4562439f873e0e842564b4788722f9259cc54b0dd926be60c8886919f0cac467408181022d72154c43705512616254845a8837104c20d83448aff2b842238ae48a9b26145aa454b908206b43f64539935e1c1a27dcb47185d13c641186e3057e209a25ec2bf0dd9111655e84451581102e2d38b628637045416f831a870f0ef41748b8e870b2e441f140b3887e02ca084c223070e04221aec03702722fda139c2610415078e02e83af02a1002e14e835d03c611141f782730016002410285390a6a13ec2c4857f09e20e14205427387de0d741a6829d088a09cc2a6854b097a166460141b381b6159c2b4851b16f22ce40aa81b29867107424b44d787de01bc26b492d849207ca2cbc131025e0ccc49645198a32165a5ebcbd7029930c621c845a98270af418e45db86660cec0b58bb68bb317640ab81af0fcd17660d481ad104d009e2ed85d9004d01ce039811087870d4c60583c2981b229445183bf1299302e199832b071d2d6e19c8331071d2c3619f833107852a5e19e832f07852826484804106ed13f621c84fc8a1f2a5c566450986a60f120bdc03314b904160d0816108c61024082850902f50416287851b020905f60be851e8b6b10dc1524559884210541a24555822a2d6a239c36b0411039e07385b488030514200446f88de11cc1a2443b86d210ec1a2425f8ab214e2046ca3d0aaa097a035c06b0119277621c84ac93b30eec55f443d941204da10cc43d161a086221ec9dd13ae085c4ec42ab887a0aaa290c3ff02cd100606d8521117d0ff620083fd09592fc61ad81fc87f30db409b43f787f20fdc2564b8380d62e0a5f3c43508660d12233c3890716119a029c43705550146029800100a107e612a81f88e8b08243a2837386e612b25ecc06b02b92cee1be87ec87cf0df41eb896f17cd05761eb83e703160572046c3d911aa02340ae496f92de0fa258bc3a10789151e25a8c0a8a07051c46a808d8a8e140a044c08d00060222567c4b9182528fe0158bf0945f0ec456749a9834e2cea11bc3d9046d2436016890c86ef10fc58b404186ee010203cc30b00f126865178a3e933f2f646064931933e26844d4492b925624c2064c117019124ae49582bf0ead2a5e50b8155152d30be41e882f05721baa610cc1f1841287e50f8ae2985b1f4436b82bf0fa92a5654a8abe900b037406d8804971f12e45c783e6968f2d1c37782b10dcd2d1e15f8b4698570fc401885bc952b2a540aa8a1489f300c427c4a8f957e277c09c8a8e80af00c412a8056953b30ac4e14a1f953a055450f4c2b82aa2742280c1270a01207e510813d1421185e40f82b30dc5171e2e386170566186a544c03700722a2249bc02d126d04ee54689dd139e04ec4ea4a8d985604fc09c8a8c98572a1409e8abc86e30dc40994c29805a16f2611c3ef0b8125ce4b987d0981b206440a82b11021))) (q (q (ReplayFast.packedGroup 6 0x56c51c407183d607bc06f85d30492294c14e8a4680d30034038800300d20be40af8689056a0c24177869d0d2e1a7c5d484610cea076c218826b0d361a4c31584b103fe12842a282370ca501a600682f905de2a5c13580790d1a1a4434780690d1501e60f481eb023a019c0a4824f00f2056e14e8a34829307a40f581ed03de1432033c255048e019a08ec1eb0ba6037c1248215148d037e0f481eb03de2cdc14e8b2a80f307a40f581ef148a085451c407184da0be41778a9700e201e415b868d0d221a3c1dc85d3046609ac34540798bce17ac2f183b90ba608cc13585dc80e3009400d8021002a1a2415b802680d308cc1dc85d280cf07ac0f681ef14860a74524400d82f60c642c0800d00d20524012801b00420054033802680d307ac56981ed03de0a9c08584a305ae03ac03483010b02009400d8021002a009c18c869d058209b4344406985f21604012801b00420054013831900cf1a6415f869c801b07ac0bd8ad3095207b40f782a704ca042c25182d701be076c04d858106320ab400182d903be07a40338c3505460b340758113060201a435c86b30d4a0c6c11985670742156c0064069822603ac0f681ef05ae077c0f482bf0d621a8c35b80dd04660f541d0800d05c6158c0e584ed179a19b2033c17b0b02019c17d831907960b0413682ca80cf0be40bd800300e207ac0f782a70136037c18c82d900ce01e4136806880cf09b403340798226076c0ef81e903da08cc1d0826d001a157c2a288d500f20b0432740798d8216b435e407183d62b4c25481ed03de0a9c132810b09460b5c2c085e30bba179c2d682f90bd501a60f581ef054e042c0f68ad309460b5c18c86b305821a32033c1eb15a612a40f6826506321a2c16086a4801b037408e815b059212740388bef00f21544033806900190b3608e81df03d207b42f285e90bc6177418584b7022a0374119831b0742159c2ad84c30592019c0348071097e2fba151c1eb15a612a40f681ef054e099408584a305ae037c0ed842b0b020c6416c82a30bca17142f485e30bba0c2c25b82ff046617ac23082cd0af20f642e742a383de0c641a0832f03d20a8c15f860305fe073c21480f9052d0a8e0f58ad3095207b40f782a704ca042c25182d706321ae430286b30d4a0a8c11985670a82235433142fb85f617121e5c2fb0c090b2e17d85fa82f70d04197833d066e0f2c0bd86ad05961aa415f85df080217fc07c853d039e10a2200c6a90d5e0b640f681ef022a100407386810d2a118c24d83b90d55100635482d90a7d0b2e17d82ef0bfe1a9c34a82cb0d5d05ee1e586af02f61aa417d82ef0bfe1a5435382cb84d61a842d686aa82f7000c1e586af05b20d04197833d066e17f42ef8117080205ec334853d080e0b2c2ff82f50d2a1a9c31c83bf123d0b2e08b84b305b207b40f7808516ae1a9c07382cb0d01100632c81e903de07140e784250d0217fc14b8639010610022fec3cb03d207bc2fe85990cd117f60af8ba90cee1abc25981ed03de058434080e7038e1a9c2ff80dd118e05d456243cb83d207b41e5453f8a7e1a9a2eac5fd05fe1a7a2e9c1eb03da07bc5a5829d168516662128a3a8a7f1abc08a84b701d607a40f78599052e020c04a853f125916663578461080e12142d9856f06351436596829d164d0a8e08b82ff17c21b020a4c2fb0bf9037e0f581ef0b020c6415685d50cf60b0415f867304da19e2001c1e903de000c0b780df063216040bd814909260a5a0a4c341065e07a40f78429052d037e001816f06820cbc06f844302922d3429e414980060a3406f8149068205bc01281690546112455142a3868205bc012816915f614340d08676829305bc00a80f9004a0264146834105462d040a486af08122b040d5861885472eac5d141b18bc60acc35840df800605bc1a08025065e0cf419b80df054605a40a486ad0bbe10e4067828d08b105261a0816f004a05ac0dc81b10b320cbc19e81e903d62b0c54c8a1902922ff456a4599865e0cf40f481ef053a2b1c50e8a9b02922ff456e42a38ba60a8a286c1eb03de2c2c14e8b06854707a40f682a3079712544fb86948547000c15186ad067a0cdc06f832f0682177c06b828d02de11642518021067a075c0a88b9b03850a8e06f800302de0b641a0832f067a0cdc07c82fb05ea0bfc29e84070546174c35785df0d521a9c25980cf08c219dc24285ab0a362f1c0e3868085470d0401281c702d5037e001816f06820094197833d066e02dc0bd853d080e124c21480df05660a8c5b486bb0d32071c31e83cb02d60efc55742a3856605bc05b817b0a1a0a8c2cc81eb03de29bc14e8a6c8b3307b405f8085144d14360b780b702f614f41a0832f092610a4012816902d606f42cc80850a1a180a2ccc1ef03da0d040b7802502d6039c05b817b0a7a124c20382d90b32180c35886bb02262d5c337c4b10d6d16660b780b702f614f41a0832f092610a41a0816f004a05a40b581bd0a1b0c344ee833d066e09ac1ef417b804a005459740df800605bc16c8341004a07b40f780df02d205ac5a380e70d5e1a9c0e385ff010a044c5ab84b10d55037e0f48aa50006037c2ff8b6905ea1aa434a86a7022e0bfc3578a1304aa247a06fc0b702de009400a80eb010a026453581a90c31000e0f481ed01be05ec07c866f125a05fc34280031612) (ReplayFast.packedGroup 6 0xae455c40f18c8603c431f40c78046031a08ec013023e04720f6c34f0b45031e08f8a8f0242031c0f6813903df28440aa8a8083db048454a41eb886e116a0f4c4431329077e08b8c1283b3029406a41cb822a2d220cdc061033506d625988da83630c2459f4197857a24fa07fc4b701fd064e08985b8830708cc28141078962041a0adc123023e292a083c3851791039e091811f1745032e09c8a8a818f04840384099903e270a011c331067e0f1a009c60f020e1734009864901ce192c0d180230196191c06384251581008e009815b0c91004e08385cd0246047c05986570046004c52581950cc210ac0c1866503a607442f980990c8e02140d68a5e8307198406380e70c96118c257865f030605ac3144183820e173415c8309018e039c32581d90b6216cc2d585a10ade15d422683d506fa195432689ab04ce196a083c123023e041c5d18648820f041c32381d10cca18a4198833f023e183c32f83c502f70eec547416b89620eec241410781ce041c325415b8cc2069432f80f196b60dfc55e40cb82c203c2063c0cb0c8e031c33284090cc2039c3258123023e292c324810782c2183c078c123033a2a8a063c0c703a617ca065c0c7039e17ca063c0c70cca032c0e88646819703c42e680cb0cc203ac011801302de06b4042809914bd03c60658661018e1994073864b0246047c0e88647174619240d081611545032e20380c70cca0744073864b01d6008c00980cb0b9a026408340cb818e19940e8864701ce192c091811f09fa19240b08aa3033a183a063c0e70c96031c07885cd0226056c041862901962e9c27585b301e6197a0adc40701ce192c083c123023e292c0c386490c8e067c0b0808514d503c623d840701e103ce2588be881e3039c07581d7024603c2063c407024619842048647018e1734078c095030d031e06380cb85da1942063c60f0226198425780e70c96048c08f81af0c5203cc06386490166195c0c3809f0195031e073864b0cc206bc091809d01e2250c06340f388c6036c26d84dd0a362de42cd88bf01e6055424340c78226031c5d340f18662047c19c838f1519039e0e381c90c5219942f98651161a0efc0308a2281c705141eb810707c500161f88005081d037e09e8a8a810f1cac1dd872e806700cc04381f681b30bac243407986a207da038ca9d13bd019e21c8198804b24e45288b35049e2902010c2df01e1006e25a83e6802b06a40d78156801b0f5c15d4003862e00940f4801503de000c006858105220a4c2bb8003001a0c640e98546801b000c03384c50d6e019c001807101c6131406c86bb001a19b401080790c06037c1848341004a07b40f7801b0962056c07382cf0d0605ac22f8ba90cf210c428e415b80ce000c07184c501b21aec258801b00f2180c0f781e90522101c01080df0612169c35880dd08c22e742d985ab0a4a0a7c2ba40e380e2038c00181e903de025414940e380ce056c071866c82b7037c0ad842d00ce000c0f481ef0522038c203861d03561adc61a801b06fe25bc227415b80ce038c35c406781be01e4038800306820cbc0f481ef0562019c30282910526020c04a815708521804359855d09ce144c3318341004a188c5d581490cf6029c5a08192829306745dd406780f201c4033800d0bde17dc2fa8bab09fa17e408ec19d0b75019e033800303de07a414884070526020c08e82df01ba1e9c5bc856901b204545c686be823b0b7c08a84b316ad0366001819680cf01e4001811d01b2019c259841d05a6075a08ec00317a9019e06c841d00cd0366006807080cf101c06f8071000607a40f681ef0526019c07382d1059e04740c180d908be0bac5d486710d0e19f40b080a10862189c0da819d0912147a033c0df0d6a236c1d880670d2d0476041840703da07bc07382d1059e060c06c845f17521e9c27184eb0a3616cc24286710d0e2f1433e40df80f201c400181e903da07bc2ff82910526101c04180950cd2038c354811501be107435782eb09662d5c35380e70d02060c1ee8ba902c219da06fc0790bfe01c407186a9022a07bc00181e905260254041829106820cbc3568429096e180435380dd143501e6038800303d207bc61b4071800601c403c84c50d5101e600180df180e01e4071c0030989037e00180df00f20bf42a340df8006038c1a0832f067a07a419b81ef098a1ac41488407083a1aec32e8461038e18f4341814501c206dc28d85ab0cde1ac435d8461090a190434c4071800607a40f78315052204741598071180e107407185eb03620b742598461080e0d04197833d066e173c0e384850b96037c2eb411d800607bc0f48291080e0d04197833d066e177c15f86ad180e107407186af0d4e0b7425984610cb2071c24286390d02037e2d581450b5d01e62f282b90d7101c615882b30bd101a6146845c804f0dfc2a7400d83d207bc2cc40038006003461c80668043077432e401b87ae1972001c069001a0c24001815f05b2009400d802103d200540f7869905620acc34e8027175219d4218807108f6107417985d5052e1a5c08a808301ba1a6c25c8b4880e31a6c34c869f0966057c5d4867503b60b6431580710d2e0c0423080910aea14f42d5840706e21202038c2d903d207b40f780e70cfe05845b58667080e28ea034c26d00d1019e0f481eb03de01c40338149049e)) (q (ReplayFast.packedGroup 6 0x33c005898b13020d2c111857d130e09fc2ce899100da25f212fc0dd1589095e4be896b130202f40364251865a0e3a11ac2b102ad07e61868313042609ba0b2c00b04fa262a036c35100d903ee067835d098e132c29a84d502060ecc07d896c821f233c61240d3846a00e402540cf819e25fa007c00f0a91033e4c4800b1316059413f80d3019e079c09c895081a70594067819d0352043c18884ab03f204940cc82c701a61cd20fcc165080e033c0d4800b1316043c1868311061e0c4c0fc80d309261d9c3b2875d0eda118425984850b562df45c1871083f30b1c0b241e7930e0a7411a4165819e254409c82350016262c0b28281130e06ac0d4810f062212ac4c4845901aa1daa067c1e702ca002c4c58991019e08d41408987062212ac4c48459053a112441941e7819e002c4c5827f021e0c440f3808301a626244c38235017e07e20f3c00b03ce262a0fcc29d0dcd033e255810f024a0664067800b13160594249827f02de26244c3896b017e05c44be83fb02d20064144898103f20d5412b84ef1306110c12f41f9819e12ac087898901a60c34188845b09f506e60aa81f882cb26440bb896a819f12ac163898908b212ac087812503320b1c179899108921f54163825112fa05bc0b281b912f601dc0b4833b0392255c28480ce84bf0854081825f05850bce0418536858f002c295406d82ea01b2162c9870a7625aa002c1890009095e1888313042109460b9899084230dac108410d86da0e42081c29d007503fe14e890081f70c44189836b01f503b61f783f101da261a07dc22b041103b62ce897c81d70df41c0879481a30acc15e8906804f10b425a8026819f05544c7405990520b74410400b982e002c18680590eaa034407582fb03a2095c4bf830d0352208a02cc0d101d60bec02c80cf0106002c16c84a7061e0bcc16f8115124a1d4c1ea84b9056603ec0e88257035a2f8c49383b118650346068830d01da074c1e48949131d03b6005830f062603fc076891305ba074c48b40ff80160c3418781d3126503b607f80cf0106002c18783d50972074c60a825101da025c159811705f203ec5f181a9137d03fe04880ce81f7027c26f40ed8b261d4a068c0cf0106002c3d880d1182e1b32068c00b061a1ebc25c875f0566027c26f800b061a1ebc25c81170ebe0acc18e856d0b2201641ea82fb0956074412b81ad05961ecc1bc83ec819f002c16c84a7021a03ec02c82fb01a20bcc07687b107aa12e407f84970762033c36682b30fdd033e02c83d509720c3c00587ad05f60c0c25581d10392095c3d18465019e2f943d940cf8a46033c3d040ff861e002c3d682f305f60c0c2038427083a095c3d982b1085a0b1407f855308a20b1c08184c0858b06ac3c440ed85b2043407d80d105e60c3c00582fb12d60b7c07682c5083a249c1588964858b0b6408680fb12d603b417d896903a2095c0bb895a81a30b6408680fb05f625ac005830d061e0c4c49187af01da0344283849112c225a416289630b3a25640ba81d111a503464b582d9021a03ec005830d0f5e0bec253810f092e109c12b808501a21d5217dc00b061a0c3c17d892f12460b943d742fb85f61ed416e87ac85f70b7c175892885f3002c186830f05a6235a12bc00b061a0c3c3ce4251910a0b74446424d86760cb41e3405980160c3418783131226245416f87a880170934005825100b208b4186831304dd01660058059049b09344ab400b861e0c4c298800b047909464cd825312c1016616c810f061a04341878953135a258402c80ed010602f406880fb0da20b6c367423f907e102441e400b86560ccc1878313183a08fc1288011002e07f45c4821305f20bec12b895f12d2258c1a6822d131a002c4b242fb84a20b644b3822d00b2020c14a42f984a20b64086828f01f60be44de8975136a259c4d3829d01da1d7a17cc2d9021a03ec087830d0622095c4af896512aa258c14e80d1129e0bcc3b0425184a2268c12b895c84a30944129896685e7149c3af42e385b62e3206cc4b107760362170c423082e0472169c8d111a60b8447042d1886e1162167ca9302aa2aba166c15515d10b2e25c83e8859302cc30a42ad8166182a01fc03f02210a8e1c5838902390a7e25c872c82fb0b9c5c6408b82fa2f1a000c0010012022a101c4e504050a4e08a838684eb0b9c617404f8056013a133c36f06e5000e001841a8493000c2ac4237800611ba119c003087507de001846683bb000c5f3418b80060e6a0bcc0030ae1048e00183da811f000c047411f80062e2a03ac00300e90476001834481e31444285817881cf09d40ab40cd800613841d68558818f062c5b940b381e2033405980c7002607741a18331067e0ce40e2863101ce068c0d285cb0c86073c0e885f10c8a18fc23183d70962047431b8309086215d42db85670a0a2e0c31a826b179618ea08ec437177a061422c40e7818e02cc07881c50c62033400981d10c8a18fc073846307ae12c40d88637022710dc212845881e30334063811d0c590336063862f019a056c32181af01cf031c07840cd86860cc419f83390c5e039c2e540b383ee004c09380c70246047c317863f0166039c0ad81cf0c6e17243218b5b0be2044c0d784b506fe2a3406641ff86620ce41c841f78026049c0638123023e18bc05986371746292c2e48643002a) (ReplayFast.packedGroup 6 0x1bb41dd833e88ff10c41dd8ae2874b0e9455c845d065a0c6c23f44fd8dd60abc16886e689df1ca415782d10e4911fe1d28607092e117456089d515762afc23f84ed0e9e243c16880d089db088410d8ab3156a0d5c273c36b07211396370819f0fe913860d4819d0e621cd41578736874b181c19684d508ba0e9418d849709b5135616284d509bb13740d4819d0ded137636b819f0f85136e196845d06360de430384db058a134426e8ae3010e137e02489da89bb1fac3f887ed0db61f641dd83d7127d136e22e832d0c0e2b8c16283630996032e06589da8997132c0cf8bdc89971ff41dd8800874b0e9416883f6874b181c196845d0636125c1d28459058a10dc26883630946132c54783bb010e0adc46f431b86560d4c1e2839106d20c6a1d2c45d0c0e095c1c88357065a0b141b18459086e125c1d284db0352067454783bf0e79136e1d2839f0992091456681e3044201c226ac6f50f82134e0d1885489a322dc38f81a30fc9132e3f582bd0db513264df8842874b0cd41d244898aae308418c8a09002a06ac244429585e216a403b8294866b084c19a44c385ba1dba20dc41b128113061eb8500809f0d4c1c4804e897f117414185b486530ca45d9446582ae11940ab87e1034e1b6a25dc997034621aa256c0df095911960d78464895f1f940d686e0895b1f1c3e587d511b22d12228cc0f0a590cf6228833d112e1c2219ec2b505821c02127c7c710fa0dfc43d4247848e0cf4127825514e9122e1ac82fd09160f12255c2b31129129e15981b50d85128e472872b05662372250c8cb0e3e0acc464449b82ae126c3f2837f1199126e1c18b3a887b10f45b0882506fa209a244c19d0e75121e00a819f0ffd0e9e3ea89a50dad0be63cf82f8866f0e9c19b448388da0592240c2b30fd111de162834288eb1b9c36f8b710db90e961d288f888e301dc476446f8c2e208a233c8590f9206a437e4465834a1c6a22bc37108ad114643a86fb057221f2227c1dd16650dce1958372881f203441382c10dc50cae199832b07210cd61d2840f0ea909e613c893084a30cd412840eb81d61ef41c18792887b203447e837f11f50a6614c829705de09ea21dc5391145090e12181568553217442d82b30de900261108008837300c40dc40ad815a0aa2218c0150a950fb61748ace85af0fb43ea42d58f4a0bb448740e585ae0a0416a4065857a01244f8401d803a0394032442993d609544fa44238ff620fc3f5883d020a201a20dc2ed0f75103e15b891a874b0e9415782bd0ea10e961d2874288171b5c3ea87d10a2e1f0a1ffc03d02650ff6601885c87ef0fdc1fe83ff0e091006235816487ff0ff415b889281bf276c06f8ae087fb0fdc15782bd0e010fde37d8879056621d21f9ca8713d50fb615f87d087cf21445c1888e83d307a459885a487bb07e4098423590ba08d442d43db84ce002a1ecc6fd11060acc44343cb95da04f44f543c1896629321d9c8350de20acc41f43af88d2267a13cc0ad04f10eae0e181d6874b0acc47b41ef952a01c409c81ef151d0e861b285c082ab04fc5738a2102aa2a7a1cfc8150dc20acc408439b8fe21bc40d68844829b2b8409f89da819f0704133814d037e033a1c6c369088105365dc814d06662f0202dc05b13390b1e5b68b9b058d0e1e12b839084f309e41534317862e0f0a1c2c47508e20a8a1b9c353078d0c5e18b85be858f0db416340ed874a12ec07640dd87760372196c4a908b102060408b6285f70cb417d437189220d641b7c2fd078907061d681c086bb11dc4e040b5802e02d20e0c1c117710d2e5d6840b16b9002e005820e868b00f4097434383f204da1a0ca6515962b92197c333065d00ce01989cd017e280219fc8e30a990cf653b8a78848f282c507824714190cde1d58164819303240ef4331875e296417080f6865f0cec22040b5803a02d2196c1bf02210c6e2478164842f2b444c989f9042e27f208fc44105f9013e08f83c48067031405d8a7c801302f451f80330a660024266804e823f077408f41999836059c055819886332fdc0ab4317891e095a0bbc17715c90666033819906d20e3218ac24901d90c4e15782b30dc10bc6106816885ab08dc16a42e594322b540aa8a98814f029c088415987ae056206ec0dd09620b945e482f116e900f601e811086230c3c43d8871077221fa187c8ff11f60efc488430d86b212442848b17174a079c605430b8392231201fc03f06070c0c06280bd14bd0c0e4ea80bf139100fe1e089da8017002c01f42678016099a066c00b01990c06005852085fb002c1cf4073801601ca17dc00b17ad0be600583f685e7002c3a242c7801610f2162c00b13b90b0e00585e084af002c482420d80160ffa03dc00b00f507e600583f2823f002c08f41e78016138203ac00b00e9059600584ac8223002c08840fb80160ff44bc40ed83ba1162069caad03122a2a067c00b007e0832037c00b07520332035c12700d501b619a832d0721002e005898b00da25ac146806d12d625444c481f912fe033c005898b132203b4224828b18522602036c951131207e4005898b0106034c036827f0b3a095c4c8406d92a225fc4c480c501a601b44c689810056020c0fc80cf130e0b14037857d01f6134419081e70b09034e4a8802b131207e44bf80c5019e05944c383b309a613241ae80d280db)))) (q (q (q (ReplayFast.packedGroup 6 0x6c00686f510ba215c03283fd0346181c19682c510a90036006801b15720ff433584dc801b006c1fb8437001a1164210827f054e16d4273813a8037030407f8375003630841c9810d06fa1bba086c0ff018210c400d8c21032e2b8c1de85d881ff03041c1801b8036030407f83191572055c18c83930afd03fe06080ff07022ae207fc0c101fe12241d340ff8182006c07f874d06ea0e4c22240ff8182155c006839301a30c0c09d8281054d006e06080d1184203fc55c8c210726006a07fcc2106ea2ae2068c0c1001a034407f8319021903fe00a81ab033a1cec1c089190aad0346060800d1572155c13f82a7072604ea060c00d01fe11741bc812d018230643f587ed05b22fb41de87e6818304b407f845d06f20cb430380d10182003416c815903321bac16281b283cb1b7c0efc1c70d8506ce36e86ed146e2fb426581c903a61b7c36181610365066607f80c1001a0b64068812d02b211741bc832d0c0e067c16284db0ffa074c3ed878307ae2b3c3fd4159865a181c27e82bd033e0b143fd412d81fe117406880c1001a04b40ac84df0e520de416c872b17da05ae1de872082b30cb430384ef057a068c16288ba825b03fc196860701a20304006815902ee276c532813905020a2c545812d133105660b282c50a0d03fe060800d07fa03fc60c87eb05b21fb451b856d0b22140424987f081ff030406880ff07fa00340ac816b0dd6101c28184930de105ae0cf83a509260cfa0acc3fd095d03fe00682d906f20d5407f815918321fac52787ed03ce2fb424683bb0fe1056607f80c105560ec2096c2a703c90346060812d186210e40688458825b1344272819d03521cc2068c0c101a21f94370819f03321fd2068c0d1021a0302068c0c101a2181c1968459058a10dc26884e1073d0346060800d01a203fc1cf86e1033e24643fa40ff87fa0302068c4d112321282060c0c11571032621b816481830e9c060839f086e1164060839f086e034422d40c181820324059845d06561d2c22c81dd06a62afc1de87428193030422e832d0192242c18d8abf077a23e2064c45d065a181c1598459058a10dc47783630b7622c2060c0d108d9003607f800d008b07a40138ab8801b03fc00682af06b20894244810d0037101c00d81570fd61b6c24d87ed096e045c0ef82bb0ad6127c56c401b880e006c02286ef0342282436e4045880e06b42188487107a10fc1bb890901022d8c08b8263183628f42b4856d0b3616440b584830735006e02286ef0dda1b9c00d86d8808b06b4218883d0c4220cc08b84b9013e28f42b385690ada2df42cd859102d60e6c0e98795010a032402281c90fbe030440583d706920ed40a2815907d215cc096821d011908961ac82af04490d6607f835906eb11ac00a874d03561c7a1acc00d01fe0abc55c855718420c6409d82a7050e09dc01f874d0e921d1c0d58abb05b61d0a153cb5d026a0a94153837513f50abe1c980ff855e03fc286800d06aa13b407f86fb055e0e4455c83f70a2e00fa07fc2af157203fc276835903d60e7a1acc46d01ff13b4157800d01a32ae41aa839106b2122c068874b077610743a740d186d62ad41818517050e034407f8ab68a2f0dac288c2870b690346159890307761074068435986b2205c20e89d91035143655c81eb07ed08561f98221042a27b2285c6d7057a2ae2276c2af09da08961128ab889db2ae427689d48a0f10dc27042af801a0abc1fec10d08da0d5422a8a4f0a0e05940de83fc8a0f0d5422a8a4f07220c340b2836d038207ba086c9db027e04e45708a8b06aa0432245c35508aa293c1c8816506da122c547446d82762e7c1eecc3107b906661aa8379080e293c0368391102e079c1b6845f14960f140cc846d103505ae0b587b888af0eec12c42af855e003422b87c10fd61b6c3f68505822e28f42b685910a0210743f845018fda167c3ec4457855e003420383b1130a2e7c26a85010dd6115c281c6ed0b861b0c125c1c70dbe092c36c4501833e0e9420e833f833e045c61884cb0ffa0cfc3ed416b893a05aa1d8c35508aa293c0b283b10379115e20e86f0878b0eec0b58b9104b106f61aa839106da01b40de84dc876311541aa8a4f02ca122c0e08a1e837b292c0de8198855f0034155cc190a020aac1ac83b10dd60abc373843708ad0d661ac832b083a0f12280cc19073e1b840cf8a090fe90aae4b98c19055612be1d886eb055e07ac37343b1857a067c1d2cc310ff50aae1aa8455149e0e441b581650382086e038821b05c900361d2800d07062ae42ab8393026304ec058ca09025e010409880b105550e9e4ea84ed044b27541128abc8707308455c400d874a12240068197002a0e040ab871f07060e4c570437d8dda0df4570419788d60ec42448393074e1fac36d849b0fda1f641eb8196874f276c57083b101821bbc1be86ec818306b40608431107a1f7c19fc3d717c500361d2800d004f0e9c00a870903561bd2006c3a50726122400680150702055c232849b0e560cfc4dc89bb010e282438684970e4a0f5c22f8026870300541c981ab0e9a1ddc1c08ae0801b0e94006846b895e2062006c3a50726122423581570fd61b6c3f68117001a1f62235c50107361edc59481d302ca11ac28186ef0dd61bb436186e906fa0b7c5a94503835a10c441e8795182220e2280c47f0dde) (ReplayFast.packedGroup 6 0x10dc04386db0dd61bb405086f103a602e636186e305d20a7c1de8b848143115c2c785950a2615bc23a8bcb03bd021e22c84370006021c24087ea810f116400184370c0e0cb4162801906f2021c0e9846f01420acc418878d077a0ba412c8bc311cd02861bc883b0ff620bc1de82590b1e144c5b881c9100d021e1968607058a275405e80b908b2000c21b842b00320de41d98087056620c43fc84570b1e1654289856f031a2f2c0b0878d038e200a043c00308b210dc1d9800d0716171c219842b0c0e0cb4162801907120de441d87fb105e12c41dd81db0612115c2c78513031a2dc40af880704d220ac1ea854f08c220dc4d9835d180a13fc0728a728033000c3e087d10dae045c00c84dd0872116420e80870fad006600c8ab881170ee43e4401980061f4436b8117001a1f4c3e08977086e2f9405687d701fe1f0c22c840717b6022c0f383cf0031022e305838907160e1411b87c50f9e058404580bd13cd021e3e987bf07ae006613a87c8800711b40018ab9019600641b1406791ca0eec4744019801a0e2400184391572116406584390219000e0068003003211744c28b9f09aa04ec0438135045e12fc1ec841d0792010c55f8bd30566019c1dc8898810f30c400cc003010e006426e84d30de9021e043841d0006003400c8087023202841c48053018e21a42dd884e818f11541c5836f151e0de41348123097221b44298891024e031c5c1412389720de41dc884916e616542c5822d0ade2df41f98a1511022f2c0dc814681430de4154841d01421c1c37b87010de60f5c0a485190595046600c8087001a11541c58363083a0dbc0154103810a29a200cc08708aa00341c4838b0006056c5048415083a09241b7801901421c2c3838389176e26c40958a8f07720f62050c1170566019c44c884b07ae09d4441401987160dbc1c4889d00322edc0dd812b005500661c5836f00322e1c547408786f2000c303832d08b21354162842b086e0aa404381d307b2028408187070dee1c04362811505d22e342b5851316e2072437c41038566019c3cc884b01570f5c1f640a18552219c1b181c9109a21bc1808127013b05845754087813a02ac383870b0e021bdc05083790de60d8c04340ab860a0de41598b4f00ce226443284b903b6212c1b183d7024e040c578818f08fa2ec204ec3790e0a227443388a111260d8c5a7884d010f12c41eb8127020606c423e8af080cf12ac44e402b92922a3a001c00308d9006e0aa8070800700ac20e8003003600341c583890056115404e80ab06de021c03340ab8346046445e8053083a0dbc0bd88c0813b000c0158455001a0e241c5815b1412128c04e87290972105420e831506de021c54781250156079c091872317b21c32055c15b070a006204ec02b083a006c062800d005611541c5836f02b60e241c5831500de01c2001c02b08aa00341c5801b033a06a4001841d0e720dbc39e83bb00cf0d8c5474003803606a40158455001a0e240ad809d082607dc00180af03922d0400c80ab00cd02760ad8455001a0e2c1b7809d094a02bc1fd82a302460ea40948779136204ac54783bf0ead04ae01e83ea82530de407087750e321d8c25c8b730b162df45c1812503dd03861dd8a8f07d626c401e409d88aa00341c5815b080e0e241bc81e708be0e1411b809d02521de43a0876f0966038416e84850b56146c4558714825300341c5836f02b60e2418a8129077a0eec3ad4129951e00661f580190bb502763b883c50ee900ae1bc801b0c0e0cb422c82c5086e027425181190e5200ac0e986c7022a1c841de82e9170a2e32015c2c5010e00aa08cc1a311760acc45c409d858a06740d487370e7202740e986c90e1e0f5c1498732813b067416281a90e721cf41dd802b86c600aa032c28716b900ae1e48a8e8037027420e846d0056006c04e800d07160e2422a836f0ba2019418a401b80360272086c3eb176e00f41fd89b0813b00ac303832d08ba0de422c82c5085610dc251809d0e521c6c39280a1021a072438681190e39043625c808702061c3204ec45d08b210dc251842b0c0e0cb41628379021a0acc45c809d0252237c0e488a70232230a094c09d09720acc1dd8103114d043621b84a3085622ec04e810d061622a408cc1450981043604e84a311d212c41dd88a902070f5c09383e30a32063a029c13513f6014a07fc22b121100ae236802b0166003422a837107120306124806580de2a52015c45d016600341c5832d0c0e0304162816506c60774542839701fe275401b8ac10426019452f802b02ea012c55184c705e216a429a8471156e040c1148ab481ff04ac094870e8183006c22e80b3060600341c5832d0c0e0b140b28363086e0774542839701820acc032812b025222b2060c0c100cb046456089d500ca0a2c1408ab3156e07841a88c23121903060958129115d019656089d5052a2a8c1f88119045a08ac5598ab503c20d441d0890c808725241e48abe80370034181801b130a2e7c09d8477051e2eba00dc9d50086011c181800d00360e2c22a841d06de01164a48abe80370acc00d828d1575006e1158ab5045a2acc1bc8213142a094c0f985290a6a0804102803b06c2050427a84f716fa163c5c182cb1165003600d8045003600343e087d10dae1f1c15e806509ba30c421c83b108b1019628587c6801b)) (q (ReplayFast.packedGroup 6 0x4ec22282a704fe09dc1418abb0ede08bc16f8207026a1b4c0e6834a8103000c00c802115721da40218771014201de3bb877908122b045da813b054e09fc13b84c31575010e010800300322ae43b4803f00ee010c09d8445050e0a9a021c003157201dc15f80a1008501de010800315721da44a380771256020417f82f715760b6c4a240818f7a018450a40778042000c00c894715721da44a6807701a22aec173892a80ef000c010894d15720c5c55f83bf1255008600c80210356000c00a807713b6032c09f8ae104a22e4c1a9835515c62b940bb83bb02e629943bd8aad03920e7203bc003003200840d580150ee602040018019004200540d587730972067439d877b077601dc09d81250e2e28241eb807f02ba040413a4077877609441e18bb515d205cc0708aae80430064001807706fe2af401080a1810a021e60581c917722a52042c003062d008600c807706fe2af455c802100060f0c55f89d9077a1d6a03bcab90042000c3b980770103074c36a871707ae0a4c3ac40778ef60f244ec40218006006403b837f157a302c01f802103a60c5c00783eb039201f65dc81ee80ef0c0c01081d30042003c00c800300ee2afc1de807f141222d4478812f0b7501de18b813b0266123c0fc402180420afc021402180060f2455f89d9114a24d200cc0030032021c59c80210fd601dc0e987810db61fac0ab84b7039202e43f140778db62ce41cd815700ee1e041dd8117038e1f8c23183c105ce176203bc3bb022e12dc175819307ca0f042b68447093a0f82010c003010e034c0668019001a028437780c103a61b0c0408a090dce01dc0b88aad0392124c01086de80ef01dc5324021804201f437440778d86084c1438419051a0a3c03b89db15b62b7c5648aad05be0ba40168bf280ef01dc5a0408183a603340408177010a2b92060c39b07761024572810f15c5028604380030032034c05081d309720302040cb6316ba101404040c1835a1e540e4880b017315542ec408582e6299455681c9010902861cd83c908fd021e00c8ab8810b0e74007825d04a208340fd89a08033000c27d80c1003228240664019800613ec50480190006003404380ad0142074c20c80850d8613c414983d504d21b92042c003015a030415f8795010a13c41de82e917321452050c003010e02b400c80a1018213ec08780b90dde1bc436e83bb020a1b7c0e38b510d8502e615f884507762c8c4fa80bd14e60a34143828f16420a9c58982e715de0d7c08440878032000c41d808703a610643c884f1077a01845cc8a32810f20ec41e84b50dd6101c41f8423021e0eec4fa81c7017a1e440cd88228033028400180c1010e02b400c81d301e20afc36e86c303921b7c0b080f30172238a079c003092a0934278816705d22bda078c6ef0f2a045c27882e9171a2dec473401987920062043c83d0dd61fec04381d30f2202140e4880702c203c44d440878792021a050c003018213ec00680a101fe0332069c83d035a1baa066c0cd0dde068436e40cd835a121a060c1570fd60afc36d40a18006028205cc3bd09e1028618b80a109e202b4057c3bd157d02b625e88408143028441d408196c602045a040a1957e0ef4411401981420afc37686f108120062050c84113b22112043c83b047e20fc00cc3bb1649000e00c8985173e021c00184d51571000e0438019000602843f587ed0db6141422e40a18032117420e80a1010e00640018c3101810286043801908ba000c20e83c909922c72043c0190006021c3f586db056607ac3f440878006006404381eb12ed021e001801908ba1074043845d083a101c61881eb099602841d986e70dd61bb412584a6810f006422e8407130a000c61881eb07660f2404386eb0dda1b7437383bb094e071c18086df02c22be2043c01908ba07ac00183c9076630c405682b310620eec04389f5017a29cc2798287051e2be458c8b1317de2dfc2b040ad803207ac00183c90766276441d408787922c8a00cc0030032021c05687eb0fda12e405781d30f0207243f185550fcd02be3f687f1077602e2056c0ad010e006400180d3083a00340018019010e02b4069845507160dbc1c480f3174202bc0668a1e815f11545d0838b06de129405783fb05460ea450f40f389962b8a069c607065a0b1406081d303920c041a0800f07f2034c3fd87fd0f061fcc25c85550fed030626580b987922b8a056cab9010f021c00c800d07120e2c00180b90fd6184436d87ed056603143f48437062a02b45f2833b05fa28243f880530fc205a41dd89e90312278a05cc08700320de400180c103a61074303832d08b20b1421b80a10dd602e437640c1810e0064006838b06f2000c060840708aa0dbc07986eb0dda1bc41dd83c5036a118c0f240f3818a03cc15981191412043441841198996277a086c0c5018e0eca079c0c5107620fc063c3bb13bd0306303832d08b20b1421b83b301421bac37684570b2a16342b7859b17961b0c0e386df0dc60b9c07940a1833e1fec15987f8810f021c20e800d00060284376808708aa00641c586f106de2762050c087083a021c22a8019001a0e241c5800306de028430f80c08143021c22a800d07160dbc00c83890006028406386250181031e1dd89f5017a29cc1158510814311541b785c70181021e00c83790006181c1968459058a) (ReplayFast.packedGroup 6 0xa60238033000606140bf8443002a00240b78a9500322a3c50a89d515822a8c01483f10056084c11685bd07e500ae1d3874b07761d3a00ac015008e2afc001800d0f560afc0198c0d008900660e281c117f22efc0b2819105f500561818003030a002400680190006011c01982bd057e02146058015181a05fc015404592560eec49a40198006109400c402b82de2a5401581c5029d00ae5178044803300640198047001a00240158002808b0fcc0f8852f15822fac551402b857e00541598a95038a116452c8437145a24741dd89208033181c1168357070d0036004800300320034023804500561dc43b9837f03a2021c573402b835e03144a381d1005501160198047008901de0e883c8801b00240408019001a0d545c98a8f00ee2522043c77107761dd203bc00d084e000a006c00d00660de400187710eea071403b873e801b00cc0408019001200340d780c5128e00ae063894a801b00cc015808100320de40048003007e021c4a4800d151d021e04b80830ed2021c1dd801505721eec028807e810f252c15c89408057020400c800906ae2e4c0154085845a0e4a040c3170033000c00c87aa80ef12c41dd846301c61c4a00cc047006600643b880090eea0eec0018425151e019622c843906c5014625883bb00c20bb407a84e909d616442d988eb07c5011e01983c880870f5408340198012000c00c81d1008500564fa8049008e0052021c32b0a12252402189f50092030c05e890b11f2243c53984b1012e1e9416a857b038a23d2019c1d10005006600181d100310086208832108190066001842500120b441e48949084a110c02183c91292084c4fa8047017a29cc04b801504520a141458b1516322c8414e841b12350056592816f162616f41f8817f15f100260018015004202b4019800909e2006414983d70db1002600a80330dde019401080ad183e000c0b786f1077613c41e482e711c6101c2e186c3012e00242258a0314fe01441cc80888013238c59189f5164229cc1bd828900122c4a019c021002a02b400182bf010e211404083bb09e20f2404280770065021e278808503aa1e52042c29307ae1f7a040c021022e0afc00a80ad000621141dd84f1079205f413a89f50ad2127405e859b14e6036403bc0970f29019600a8021000601dc03281d10dde112460580ad09f630841e186f10776020427882e70b862d6411686c305ea09a411e802481031bc45ad8c0b06aa0e3c119836b054a2f4413886e9039e0374361407786f2005401080ad00060afc08b8065018a02fc18b84f1077a273412c80970b2a1e542b782e917190196010801500ee02b2010c01509f620f437580210102112422581a7018a02fc4e587fb00ca2812040c00303a2008441d8015107a12d43758003107e0eec27883c911c627d420380bd033629cc04b879080431bac00a84fb000607440104077862e02bc2784021907620f41e1883f07762afc22481a7018a00cc3fd8065140d005600187ab0006008400a86ed084a0acc303832d019220c200ac00303a2005200cc1d50d8500561bc80210032000c4df83c904b216542b780430de22f2c00a4043818a277a010c0190dd6031400181d11076208c1de83c9138e073c03087908033000c3d5800300320084189804302261b9a021c2bd02260e7a010c0190006205437582b7022620ba00cc379045608b41098003004209a400c86ed0dc61b941ea82930029006600182b3008620c421284371666210c1e4801880870acc08b800300860ef412c85950ade2e340be82e900ee10dc59983c9084a006203bc3b303aa1e32021c11308dd008641d8823077a073c0e8879107920184519401993ea2c545898b25007218ca00ac1cf0d85003650483628007000c00a80271572005400c87070dae000c384837f004e2af400180151262006436b8027001a302c042802117260a9c1ab8277008626ba010c067135d00660018015004e00840018015004e2ae400c8003002a009c006893105ae04ec1538077022e0afc15382771136049444582e30ace2df413483e680ef227c1bf89f3017a29c41428281135e2c4458f8253146100660018015004e0064010c43b157100660018015004e2ae400a80030032055c15f885c8033000c00a8931001a009c00c8c0b00420afc18b888b00ee019e547822d07e6095450a402180060054498800d004e00646058085004226bc033807797260a9c1ab8076808709a4021406786ee219c03381d3109a1e6c093810280cf0ddc4338251109a0724093839d013a21ba010c89f176a22842048b87164900663ea80670fa10056001802102ae006400a872b06fe1ca4006808108ca021c504824315c1021e395808701962e4c1a9816b15c5021e23280ff01cd0206001802102ae006400a872b06fe1ca40408b1b0276039c15382770e4e1c841de82db1646160c58f40819572000c6058021002a1cac00c800d01ce0c5c39083bd151e0a9c116807784d209dc021c23d14590056001802102ae006400a804311ca019e15f8ab88087000c010815700320dfc00a8abd0032000c00a8ab90006006400a802101ce010c0018317010d010e0ab82bf002a23a41e18067151e27d415380bd04ee29cc14082d31641008600c80030042010c00a81ab0eed010e010800300322ae43b4800d00861ddc3b880770102))) (q (q (ReplayFast.packedGroup 6 0x77451780950122023c178803d008e00740eb847b13ae270c02b89d0808f0e5c0f1814b03ae11ec49d89d709f2270a01dc455008a01d419b8037812605e2015c00101aa02945b683f9151e001410983f3069e285412a803103ea14cc26782691802218c440806b1091001601b822d000e0e2c00080d50712035c05980a308d22e6c01d8007000200ac06a80a516da0fe4002404588aa021c03a4005951e0e2c1c480b3088603540518b6d0426035c04a8315067605a40f7806f145e00f44eb89e1139e00144e9403d8272012c5488173150500ae003838b000203541c480b3014611a406b8b9b005600ee1868607065a116402784330746039413d8583052100ae06a80a516da0fe41f98213016e2a3c1a7822b00ce275454485a2800f00045b68b9b005608b400080d708d2001c04a8b6d046a00ec06a80a507f20ab40478317151e01541f98a1504aa15940188533099e018a01dc1ab033a21aa003c007006f00045b68b9b00570d1409d400780020354052846916da09441c683f9062e302c003400582e60012003c26903de07040b2825707bd000e00e81d68003000c00387ab000200dc3ea80010fa21b5c08b87d309720c1401580030076265c0e287c503a21f5c3df8a0907ae1f3421684030b0d00ee0158ab8806f00ac003801a805f27c458d8b0f0446093a016c707035e228a015c00700061eac0008931000e04c461640178df606bc43e4009927a02641e5842904aa04f45774007808e00241bc800100060ab400383930656005c1ab8391089e0db401487d10dae1f4c3eb811709720c742b685910116096200bc0070012000c016802b002e0e4a015c00100061f1c3e987c90c26098401580fc805b001c137401780520db400b802880570ee40e887d6800f000c0178037000d005e1b18439176e060422c4007805a084c00483790002000c017801917260d1c00b87d50c121f4430686d70f9a1f4c4d584b70542045c04f842d0ad615b404685a10b22113416583ef07aa0f4c1e883d7064e080c1e680070072046c4f2401780020024017802b1572302c13483eb002e0904309888b035e1bf2017c00100120de401487d10dae045c3e98a3d0ada164416583d70f7d00b60168389001200bc1158044805f000c21b8b3300020de401487d10dae1f4c3eb8117147a15b42c88259059609a41dc83d5110100b60048001005a049455c822b121200bc205402d80120de4000802906ee1f543e886d70f8612dc08b899712e2114a004c001000600241fb811303d10026116800100060024016811307ed00b60048003005a00dc0008003084a0b444bb8a8f084a0cb430382c500761c1c1ec83b903a21c2a01dc1a310ce0acc432402d80120004001822b007600b408989768077000c01bc42500c900b61098001151e0fcc1a78a1504aa00c40fa89d5150a2ad42948a8906ca14d4102829b07b100260008393126230b4004822b121200ba004c00112620a6c1c98213185a000c1158279121200b41538277001100b654783f3069e27545428ab5005a2fec01d402f89761c240d286f68053032c55c4001800601dc00180290032000450f402980060004014402b86ae2e4a014cab901960744010c4c915c5006e0a68ab880130744004401180362a52006c3cb162100260e281cf001900060008009002204ea00ac16504ce1102006c00d002e03a401e40118006002400a800103a200641e4801a801b04dc5ca83428003005400680090006011c008800106aa0e3c1b58369172609446058181151e065401081d1038a0ef412b847917a201fa010c021057e068c47940218eee069439c4001800600240238011181600040e2807c8003000c00a804700222e4c1ab8393042605bc00c850f00e203140198449121a1ddc01485330a5e05fc26c84cd0b1200841dd8a67000200ba008c0470012000c008832d06ce0d540c08417005604841d4811c80570d9c25481ef176e0d8a008c047002a00240018011006e0cac02981210056107c24582e1061e0dac4cc402b8006002400a8047002200dc029832b00320c940048015151e110c001802b13322fd449d82d10669014e195844302de143c03881ef04420314059836d0e961d0c1c882e113ee0ef401983f504de2b544868c2904b600e42948323170100de0018009002a011c0088213071200dc090805303ce0eb417040538242110c015817f06620064547803f12761d5c1dd81d10eb500ae0b780190056012e09c8a87150624dc548403780e2031421280710a1e084c019890d0a66133411582e5007200ba014c0330a1e30a41f882cf005100ce51282cd154100461ab822d06560e445af842503fa0db40c38011181207ba017c02d009500ae4eb89c313c230ac4e94029944a285c49b8a12802b00cc02980150012000c54a8019151e28544ea8a85006e00a41f9834f04aa08842d14029801202cc014802f002a000c0428081083e105c01582a3010f0ea41d681e68103110c52f816f030e181c19680f715820d3426b8ab7058a05b203cc12101d9014e18b84430052000c0b7802f061a0cb4560831b0426014c55980790a5e1624113802080a70c5c186832d045a0c6a022c90900a500a60148033801204ec0018019008e2a52014c00300520c5c1c98213002a002454a8019151e28544ea8a85006e02141f9825503d9) (ReplayFast.packedGroup 6 0x41c4e289eb13de0edc0188450803f21fc43b887b10e62184183846109620f540ed854e803b1c2c3eb81a310d9004e44587c9034a218a008c0210001003e000802100020044007845d002a004c000801101ae1314007806880270044000800f08b610dc21a845d000e1314146801d002608641358208803b003c2368010801f000400780d7098a0a2c000831f001e035c00084c501f22e6c05380d5014a0fe400384690016020c1bc802b151e296c40688170f0e014440d400f800e0004008800f00330d5c0ff832b03ba116400ac2890989003e003800100da0cac26283790022005422c84370872006418f801d010603e400780710a1e287c06282210d961d0c3a580510e9d003e02d811100e602d40a9800e803b0a5c03d82988033116421c8437152a016c08880b502a100560038011000200a4262845506aa0a341c8836d06d600dc00f81ef002700fc37040118002008400a80d5014a2e6c05380d708d2004c0388a95143e001c1c980110032007c110820f04e6143c19c803502f1006604a801c8027000400a80d7098a0a2c0038013002a2e6c00080a70b2e035c002813b04d6078c06780190432206400e880d089206140124013800a005406b8001098a001c14581e30025005600080150043160c2624015800a00540088071152a287c06286ef08962b9c37183bd0dd9005600280150036000418f8b690992295c5aa826d087a01840758786803326dc309880c802b001400084c5063e2da4010828b05120c0c011813b0382006400a81bf03ad008e26488e30ddd008600084c505de2da418f8005000e09ac0e080cf05f6042c00a813b0992103c10b88170f0e203c40d85ad102500560fc83fe802728b421e8abc800f09b40004005800209b41c940018002035c048800116da001c00980d71736001422e8b9f092213cc0c28c270755001601080070002074424780d701aa02942348b6d002600145cd8093002a0ebc1ed802317e226da011c8190fea1f940d08ab8802b093400a835b078e0ccc08f401593420052010c3c9000f000442f800101ae004c003845d16da13cc0ec8b9f1736061422d84350042070c0114021883a06140eb81210492052c0474007800a000406b8083000e1f443ea87d30efa12dc3e482e9072a072c3eb80db03921f12003c021000211a45b680d7000a020c01981d10392287c54a8007007220f43ca88411016209c25c80db01dd00ce010800108d22db406b8005143e00cc54a40218002035404d846916da001406b8083173600843e887d50efa1f0c3e684b7022a10bc15881e30382097c18e8b3d0f9d0086000846916da00840e48bbf17720cbc01b40218002001401d8269075e008201dc00101ae00145b6846901aa0294021803b107a1e54420882d108a04541ea83bb05d62e3a01dc013007a00ea021c185119e0be419483df088200da01ec1c10242004c000800501ae267c04a808f0992075c471814b05f20ca414783df002b0054117403b8afe2ae2019c095000e00cc01cc04b03421fea019c83d0f2a21044228395104d008e20e81d68027004c1a9803d0002035c5cd81d900f22dbc01180448027010c01e800101ae00145cd801303b2035405482690052002c0ff82650122020c0198239011d00ce0198815102e1e1c01d88128027000406b8091002609ba019c039003f086c50f4013807a0de4002821307120e2c11680130002076406a80a9042200f402180d7000a2e6c0228b77003e079c0b281dd0106023c11d803300731f443e9877d00761f3a019c07105ca143c01c804d06a200ca022c05f011d004e009861f0592186c05585ec808700045cd80470086002c01e802903b2035c090804f008a0992027c04304dd011602e808e8087000406b803d008e00145cd8389071609a4116816303b2050c090837903820114196845903ba039407d8053009e074c07c82450f92209440e882100b220a4264804280a71f74411882b030620da027c1430242020c148808f05b2052c027878b0f0a1dfc3c485430f1d013e40287a70396138c24c84b90a3606dc404404788d20002001c0950122000c047403d8726302c023803c80970ac40d087f8807b00f40008b6d01aa035c234839304d209441c68b5b18160254048809302f208f45b3840103ad00f61c98c0b007a011e1b3826907bd00f6000825116da11a41c680378382059200ec8190fea06843f240078fd2055c15887ea800b001c0008b9b16da00145cf82c302750016003800116da02cc00280d706e600dc1ab803503160254048828f0516181c22c8497086607740eb814b003900de00080d7012200045cd800508d203545b6800706e600dc01480470079002e1b5800a807b029405980d70106024c0478179046209cc4cc884710c200f4035823910e5011e0e081e307b62f3a01ec87b0f2e21e443b803b8972097a01bc00101aa02945b683f9000a07bc19580d5014a2db41fc8a8f08d22e6c0e08bb907b60724015c999061d00a61968355149d001e0008b9b16da0d1409d8393000b00045b680d5014a001400d83f90051001600080d5014a001c0028985173e11dc09d4005845a001c1c5800101aa035c0598005061a03b4196804f074600da002c001000e02cc1c580d5014a2db41fc838901ae001422180a304262a3c01582690076181c19684590866)) (q (ReplayFast.packedGroup 4 0x243e387d50dae0b0446c8b1b13fe02ec53d4009800a0004262828b01ae000c007813b00360cf413e82a6800b00145cd8001014e035423480070006003c004826b068a082c09d84ad0f8e1f5415a87cc8013035c0008069098900160038003001e0004262826b000a11745cf845b07ba124c21b846d00161f5c17987d30f920ee410b4005800e000c00780050f8e1b5c3e487d511b20b0452a4005800213140038003001e00140138017005a073c0e8801901be0cf450482ef002612ec00e86c50e061bfa002c0070006003c0178005067a02c4004800d044221c200cc00f008202c419e89b6802f005c3e3400593e627ac4f889c5043e10a44384003800e000400280190005002e3e38311151d000e0008005000e00a4262802101ae0a3422c842b0c0e035405284691736002c053806d001e0ab41bc8bdf063e023c001805d04ca007a010c021000e00040028029065613140078379063e0bbc135823d00461164303842b086e10e4179801f9332007a011c425051a079c23381bd0c26091c05f86f48043001c000800506561314007837904d600842348b9b01ae029c1638473051a11642158ab917be0c7c11e801f145a08543e44021800209ac003832b098a003c1bc82d9063e0bbc11e8a2d10e21f2444486fd10922234442804907ae) (ReplayFast.packedGroup 0 0x440028003000e117400a8000800f001c0028003001e0004262828b01ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18121 : (runProg 6 (evenMask 217) (s18121,get4 s18121 0) p18121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h72 h82 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u72 Z1216 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1228 72) 88) 96)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s18121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5246 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1787,(R (R Z6876 u68 68) u108 108),Z1787,Z1787⟩,(R u113 Z2955 113),Z4172⟩,⟨⟨(R u65 Z452 65),(R (R Z5382 u86 86) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u106 Z2169 106),(R (R Z7173 u18 18) u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3198,Z4492⟩,⟨⟨(R u15 Z728 15),Z5775,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2398 u102 102),Z7591,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3540,(R Z4946 u86 86)⟩,⟨⟨(R u94 Z1321 94),(R (R Z6196 u18 18) u82 82),(R u94 Z1321 94),(R u94 Z1321 94)⟩,Z2666,Z3794,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5280 u84 84) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1833,(R (R (R Z6914 u18 18) u70 70) u82 82),Z1833,Z1833⟩,(R u106 Z3005 106),(R Z4247 u84 84)⟩,⟨⟨(R u15 Z531 15),(R Z5414 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2212,(R (R Z7201 u18 18) u82 82),Z2212,Z2212⟩,(R u63 Z3247 63),Z4628⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5806 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 Z2511 49),(R Z7683 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3595,(R Z4970 u102 102)⟩,⟨⟨Z1398,Z6556,Z1398,Z1398⟩,(R u113 Z2731 113),Z3860,(R Z5118 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5310 u84 84) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1920 u102 102),(R Z7000 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3068,(R (R Z4304 u86 86) u120 120)⟩,⟨⟨Z582,Z5520,Z582,Z582⟩,⟨Z2262,(R (R (R Z7237 u18 18) u82 82) u92 92),Z2262,Z2262⟩,Z3324,Z4732⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z5859,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u113 Z2537 113),Z7768,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3680,(R Z4999 u120 120)⟩,⟨⟨(R u94 Z1482 94),Z6696,(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2778,Z3885,(R (R Z5194 u84 84) u86 86)⟩⟩,⟨⟨⟨Z267,(R Z5342 u86 86),Z267,Z267⟩,⟨(R u104 Z2004 104),(R (R Z7044 u18 18) u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u63 Z3127 63),(R Z4362 u87 87)⟩,⟨⟨(R u15 Z634 15),Z5577,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2356,(R (R (R Z7284 u18 18) u82 82) u108 108),Z2356,Z2356⟩,Z3437,(R Z4927 u84 84)⟩,⟨⟨Z1236,(R Z6072 u70 70),Z1236,Z1236⟩,(R u49 Z2606 49),Z3739,Z5034⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6763 u18 18) u68 68) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2880 u40 40),Z4100,(R Z5222 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5255 u84 84) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1812,(R (R (R Z6884 u18 18) u70 70) u82 82),Z1812,Z1812⟩,Z2978,(R (R Z4189 u84 84) u86 86)⟩,⟨⟨(R Z482 u42 42),(R (R (R Z5387 u86 86) u102 102) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u106 Z2179 106),(R (R Z7179 u18 18) u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3203 u30 30),(R Z4556 u102 102)⟩,⟨⟨(R u15 Z741 15),Z5781,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7611,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3563,(R Z4950 u86 86)⟩,⟨⟨Z1343,(R (R (R Z6216 u18 18) u82 82) u108 108),Z1343,Z1343⟩,Z2681,Z3823,(R (R Z5064 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5284 u84 84) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1847,(R Z6962 u70 70),Z1847,Z1847⟩,Z3013,(R (R Z4254 u86 86) u87 87)⟩,⟨⟨(R u79 Z545 79),(R Z5427 u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z2238 u108 108),(R (R Z7219 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3257 127),Z4680⟩,⟨⟨Z924,(R Z5810 u102 102),Z924,Z924⟩,⟨(R u113 Z2525 113),(R Z7736 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3632,Z4975⟩,⟨⟨Z1408,Z6600,Z1408,Z1408⟩,(R u113 Z2739 113),Z3868,(R Z5157 u102 102)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5318 u86 86) u87 87) u102 102),Z161,Z161⟩,⟨Z1931,(R Z7010 u70 70),Z1931,Z1931⟩,Z3087,(R Z4318 u87 87)⟩,⟨⟨Z587,Z5545,Z587,Z587⟩,⟨Z2317,(R (R (R Z7252 u18 18) u82 82) u108 108),Z2317,Z2317⟩,Z3352,Z4908⟩,⟨⟨Z1048,(R Z5870 u120 120),Z1048,Z1048⟩,⟨(R u49 Z2542 49),Z7794,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3688,Z5017⟩,⟨⟨(R u96 (R u94 Z1530 94) 96),(R (R (R Z6731 u18 18) u68 68) u82 82),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z4058 u86 86),(R (R (R Z5199 u84 84) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z5349 u86 86) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u104 (R u72 Z2063 72) 104),(R Z7056 u92 92),(R u104 (R u72 Z2063 72) 104),(R u104 (R u72 Z2063 72) 104)⟩,(R u127 Z3152 127),Z4400⟩,⟨⟨Z669,Z5583,Z669,Z669⟩,⟨Z2363,(R (R Z7292 u18 18) u82 82),Z2363,Z2363⟩,Z3455,(R Z4932 u84 84)⟩,⟨⟨Z1285,(R Z6100 u70 70),Z1285,Z1285⟩,(R u113 Z2622 113),Z3759,(R Z5044 u120 120)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R Z6816 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2884 u24 24) u40 40),Z4116,(R Z5229 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5271 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1817,(R (R (R Z6901 u18 18) u70 70) u82 82),Z1817,Z1817⟩,(R Z2991 u42 42),(R Z4198 u84 84)⟩,⟨⟨(R u106 Z498 106),(R Z5396 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z7187 u18 18) u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u94 Z3221 94),Z4588⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R Z5787 u120 120),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7649 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3574,(R Z4960 u87 87)⟩,⟨⟨Z1387,(R (R Z6232 u18 18) u82 82),Z1387,Z1387⟩,(R (R Z2696 u84 84) u120 120),Z3829,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5300 u84 84) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1871,(R (R Z6979 u70 70) u92 92),Z1871,Z1871⟩,(R u63 Z3037 63),(R Z4266 u86 86)⟩,⟨⟨(R u79 Z556 79),(R Z5467 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2248,(R (R Z7226 u18 18) u82 82),Z2248,Z2248⟩,(R u63 Z3266 63),Z4696⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R (R Z5814 u102 102) u120 120),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R u113 Z2529 113),Z7744,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3639,Z4981⟩,⟨⟨Z1447,Z6628,Z1447,Z1447⟩,Z2753,Z3876,(R (R Z5162 u102 102) u120 120)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5325 u86 86) u87 87),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1941,(R Z7015 u70 70),Z1941,Z1941⟩,Z3094,(R (R Z4334 u87 87) u102 102)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z5554 u102 102),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z2343,(R (R (R Z7260 u18 18) u82 82) u108 108),Z2343,Z2343⟩,Z3412,Z4917⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R (R (R Z5964 u18 18) u68 68) u82 82),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u49 Z2549 49),Z7817,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3706,(R Z5023 u102 102)⟩,⟨⟨(R u96 (R u94 Z1539 94) 96),(R (R (R Z6749 u18 18) u68 68) u82 82),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,(R u63 Z2808 63),Z4066,(R (R Z5204 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z5373 u86 86) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2083,(R Z7115 u92 92),Z2083,Z2083⟩,(R u127 Z3163 127),Z4420⟩,⟨⟨(R Z694 u30 30),(R Z5623 u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2378,(R Z7342 u92 92),Z2378,Z2378⟩,Z3467,(R Z4936 u84 84)⟩,⟨⟨Z1291,(R Z6152 u108 108),Z1291,Z1291⟩,(R u113 Z2633 113),Z3763,(R Z5051 u120 120)⟩,⟨⟨(R Z1733 u42 42),(R (R (R Z6824 u68 68) u92 92) u108 108),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u49 Z2921 49),(R Z4126 u86 86),(R Z5234 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5275 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1822,(R (R (R Z6908 u18 18) u70 70) u82 82),Z1822,Z1822⟩,(R u106 Z2997 106),(R Z4232 u84 84)⟩,⟨⟨Z506,(R Z5407 u86 86),Z506,Z506⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z7193 u18 18) u82 82),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u63 Z3232 63),(R Z4608 u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2477,(R Z7676 u92 92),Z2477,Z2477⟩,Z3579,(R Z4965 u87 87)⟩,⟨⟨(R (R Z1392 u92 92) u95 95),(R Z6492 u92 92),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u49 Z2706 49),Z3842,(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5305 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1912,(R Z6995 u70 70),Z1912,Z1912⟩,(R u127 Z3051 127),(R Z4292 u86 86)⟩,⟨⟨Z574,Z5515,Z574,Z574⟩,⟨Z2252,(R (R (R (R Z7233 u18 18) u82 82) u92 92) u108 108),Z2252,Z2252⟩,(R u63 Z3272 63),Z4716⟩,⟨⟨Z978,Z5833,Z978,Z978⟩,⟨(R u113 Z2533 113),(R Z7760 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3647,(R Z4988 u120 120)⟩,⟨⟨(R u94 Z1478 94),(R Z6677 u108 108),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2767,Z3881,Z5178⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5331 u86 86) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1948 u40 40),(R Z7032 u70 70),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R (R Z3120 u92 92) u108 108) u128 128),(R Z4348 u87 87)⟩,⟨⟨Z618,Z5564,Z618,Z618⟩,⟨Z2348,(R (R Z7270 u18 18) u82 82),Z2348,Z2348⟩,Z3420,(R (R Z4922 u84 84) u87 87)⟩,⟨⟨(R Z1151 u24 24),(R Z6052 u70 70),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u113 Z2572 113),Z7851,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3729,(R Z5027 u102 102)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6755 u18 18) u68 68) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2826 63),(R Z4086 u102 102),(R (R Z5208 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5378 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u106 Z2113 106),Z7150,(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3175,Z4456⟩,⟨⟨(R u94 Z716 94),(R Z5757 u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u106 Z2386 106),(R Z7576 u92 92),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3517,(R Z4940 u86 86)⟩,⟨⟨(R (R Z1309 u18 18) u30 30),(R (R Z6172 u18 18) u82 82),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,Z2647,Z3769,(R Z5055 u120 120)⟩,⟨⟨(R Z1737 u42 42),(R Z6846 u68 68),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2943 113),Z4140,(R Z5241 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5252 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1788,(R Z6881 u68 68),Z1788,Z1788⟩,(R u113 Z2956 113),Z4176⟩,⟨⟨Z459,(R (R Z5384 u86 86) u102 102),Z459,Z459⟩,⟨(R u106 Z2170 106),(R (R Z7175 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R Z3199 u30 30),Z4500⟩,⟨⟨(R u15 Z729 15),(R Z5776 u120 120),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2401,Z7596,Z2401,Z2401⟩,Z3542,(R Z4947 u86 86)⟩,⟨⟨Z1324,(R (R Z6200 u18 18) u82 82),Z1324,Z1324⟩,Z2667,Z3813,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5281 u84 84) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1834,(R (R (R Z6915 u18 18) u70 70) u82 82),Z1834,Z1834⟩,Z3006,(R Z4248 u84 84)⟩,⟨⟨(R u79 Z539 79),(R (R Z5415 u86 86) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z2214,(R (R (R Z7215 u18 18) u82 82) u92 92),Z2214,Z2214⟩,(R u127 Z3253 127),Z4636⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 Z2515 49),(R Z7685 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3596,Z4971⟩,⟨⟨Z1402,Z6564,Z1402,Z1402⟩,(R u113 Z2732 113),Z3861,(R Z5129 u102 102)⟩⟩,⟨⟨⟨Z149,(R (R Z5311 u84 84) u120 120),Z149,Z149⟩,⟨Z1923,(R Z7001 u70 70),Z1923,Z1923⟩,Z3071,(R Z4306 u86 86)⟩,⟨⟨Z583,Z5526,Z583,Z583⟩,⟨(R Z2266 u42 42),(R (R Z7248 u18 18) u82 82),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3327,(R Z4904 u84 84)⟩,⟨⟨Z1023,(R Z5860 u120 120),Z1023,Z1023⟩,⟨(R u113 Z2538 113),Z7774,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3682,(R Z5012 u102 102)⟩,⟨⟨(R Z1499 u95 95),(R (R (R (R Z6714 u18 18) u68 68) u70 70) u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R (R Z2800 u102 102) u120 120),Z3886,(R (R Z5195 u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5343 u86 86) u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u104 Z2009 104),(R (R Z7047 u18 18) u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u63 Z3128 63),(R Z4364 u87 87)⟩,⟨⟨(R u79 Z648 79),Z5579,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2357,(R (R (R Z7285 u18 18) u82 82) u108 108),Z2357,Z2357⟩,Z3451,(R (R Z4928 u84 84) u102 102)⟩,⟨⟨Z1259,(R Z6080 u70 70),Z1259,Z1259⟩,(R u49 Z2609 49),Z3741,Z5035⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R Z6777 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2881 u24 24),Z4104,(R Z5223 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5256 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1813,(R Z6891 u70 70),Z1813,Z1813⟩,(R Z2986 u42 42),(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R Z483 u42 42),(R (R Z5388 u86 86) u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u106 Z2180 106),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3208,Z4560⟩,⟨⟨(R u79 Z747 79),(R Z5783 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7622,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3564,(R Z4951 u86 86)⟩,⟨⟨Z1356,(R (R Z6220 u18 18) u82 82),Z1356,Z1356⟩,Z2687,Z3826,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5288 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u104 Z1850 104),(R Z6970 u70 70),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3018,(R (R Z4256 u86 86) u87 87)⟩,⟨⟨(R u79 Z550 79),(R Z5429 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z2240 u108 108),(R (R Z7221 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3258 127),(R Z4684 u120 120)⟩,⟨⟨Z926,(R (R Z5811 u102 102) u120 120),Z926,Z926⟩,⟨(R u113 Z2526 113),Z7739,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3633,(R Z4976 u120 120)⟩,⟨⟨Z1409,Z6608,Z1409,Z1409⟩,(R u113 Z2743 113),Z3873,(R Z5159 u102 102)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5321 u86 86) u87 87),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1932,(R (R Z7011 u70 70) u108 108),Z1932,Z1932⟩,Z3091,(R Z4322 u87 87)⟩,⟨⟨Z588,Z5547,Z588,Z588⟩,⟨Z2318,(R (R Z7254 u18 18) u82 82),Z2318,Z2318⟩,Z3355,Z4911⟩,⟨⟨Z1069,Z5871,Z1069,Z1069⟩,⟨(R u49 Z2544 49),Z7806,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3697,(R Z5018 u120 120)⟩,⟨⟨(R u94 Z1533 94),(R Z6745 u68 68),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R (R Z2804 u86 86) u102 102),(R Z4060 u86 86),(R (R Z5200 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5350 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u104 (R u72 Z2065 72) 104),(R Z7095 u92 92),(R u104 (R u72 Z2065 72) 104),(R u104 (R u72 Z2065 72) 104)⟩,(R u127 Z3153 127),Z4404⟩,⟨⟨Z671,(R Z5584 u120 120),Z671,Z671⟩,⟨Z2364,(R Z7320 u92 92),Z2364,Z2364⟩,Z3456,(R Z4933 u84 84)⟩,⟨⟨Z1286,(R (R Z6104 u18 18) u82 82),Z1286,Z1286⟩,(R u113 Z2623 113),Z3760,Z5045⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6819 u68 68) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2885 u24 24) u40 40),Z4120,(R Z5231 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5272 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1818,(R (R (R Z6904 u18 18) u70 70) u82 82),Z1818,Z1818⟩,Z2992,(R Z4216 u84 84)⟩,⟨⟨(R u106 Z500 106),(R Z5404 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z7189 u18 18) u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u94 Z3222 94),(R Z4592 u102 102)⟩,⟨⟨(R u15 Z759 15),(R Z5791 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7650 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3575,(R Z4962 u87 87)⟩,⟨⟨(R (R Z1388 u92 92) u95 95),Z6292,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R (R Z2698 u84 84) u120 120),Z3830,(R (R Z5070 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5301 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1873,(R (R Z6980 u70 70) u92 92),Z1873,Z1873⟩,(R u127 Z3045 127),(R (R Z4280 u86 86) u102 102)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5478 u87 87) u102 102) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2249,(R (R (R Z7228 u18 18) u82 82) u92 92),Z2249,Z2249⟩,(R u63 Z3267 63),Z4704⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5815 u102 102) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u113 Z2530 113),Z7746,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3641,(R Z4982 u102 102)⟩,⟨⟨(R Z1468 u30 30),(R Z6656 u108 108),(R Z1468 u30 30),(R Z1468 u30 30)⟩,Z2755,Z3878,(R Z5163 u102 102)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5326 u86 86) u87 87),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1942,(R Z7025 u70 70),Z1942,Z1942⟩,Z3096,(R (R Z4336 u87 87) u102 102)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5555 u102 102),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z2344,(R (R Z7262 u18 18) u82 82),Z2344,Z2344⟩,Z3413,(R Z4918 u120 120)⟩,⟨⟨(R Z1074 u86 86),(R Z6000 u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u113 Z2568 113),(R Z7843 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3716,(R Z5024 u102 102)⟩,⟨⟨(R u96 (R u94 Z1542 94) 96),(R (R (R Z6751 u18 18) u68 68) u82 82),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,(R u63 Z2811 63),Z4068,(R (R (R Z5205 u84 84) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5374 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z2107 u42 42),(R Z7116 u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3164 127),Z4432⟩,⟨⟨(R Z695 u30 30),(R Z5650 u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u106 Z2380 106),(R Z7568 u92 92),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3506,(R (R Z4937 u86 86) u87 87)⟩,⟨⟨Z1292,Z6156,Z1292,Z1292⟩,(R u113 Z2634 113),Z3764,Z5052⟩,⟨⟨(R Z1734 u42 42),(R (R Z6826 u68 68) u92 92),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u49 Z2927 49),(R Z4130 u87 87),(R Z5235 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5276 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1827,(R (R (R Z6909 u18 18) u70 70) u82 82),Z1827,Z1827⟩,Z3002,(R Z4238 u84 84)⟩,⟨⟨Z512,(R Z5410 u86 86),Z512,Z512⟩,⟨Z2189,(R (R Z7196 u18 18) u82 82),Z2189,Z2189⟩,(R u63 Z3234 63),(R (R Z4612 u102 102) u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2478 u40 40),(R (R Z7679 u92 92) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3589,Z4966⟩,⟨⟨(R Z1393 u95 95),Z6540,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u49 Z2707 49),Z3847,(R Z5084 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5307 u84 84) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1917,(R (R Z6996 u70 70) u108 108),Z1917,Z1917⟩,(R u127 Z3056 127),(R Z4298 u86 86)⟩,⟨⟨Z579,Z5517,Z579,Z579⟩,⟨Z2259,(R (R (R Z7234 u18 18) u82 82) u92 92),Z2259,Z2259⟩,Z3318,Z4720⟩,⟨⟨Z979,Z5855,Z979,Z979⟩,⟨(R u113 Z2534 113),(R Z7761 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3649,Z4989⟩,⟨⟨(R u94 Z1479 94),(R Z6679 u108 108),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2768,Z3882,Z5179⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5334 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1977,(R Z7036 u70 70),Z1977,Z1977⟩,(R (R (R Z3122 u92 92) u108 108) u128 128),(R Z4354 u87 87)⟩,⟨⟨(R u15 Z621 15),Z5573,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2350,(R (R (R Z7278 u18 18) u82 82) u108 108),Z2350,Z2350⟩,Z3432,(R Z4923 u84 84)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6056 u70 70) u92 92),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2573 113),Z7852,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3733,(R Z5028 u102 102)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z6759 u18 18) u68 68) u82 82) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2846 127),(R Z4088 u102 102),(R (R Z5209 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z5379 u86 86) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2135,(R Z7164 u108 108),Z2135,Z2135⟩,Z3177,Z4464⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z5758 u102 102) u120 120),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u106 Z2387 106),(R Z7577 u92 92),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3521,(R Z4942 u86 86)⟩,⟨⟨(R (R Z1310 u18 18) u30 30),(R (R Z6176 u18 18) u82 82),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,Z2658,Z3773,Z5056⟩,⟨⟨(R u106 Z1753 106),(R (R Z6851 u68 68) u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2947 113),Z4152,(R Z5243 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5253 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1789,(R Z6882 u68 68),Z1789,Z1789⟩,(R u113 Z2958 113),Z4184⟩,⟨⟨Z471,(R (R Z5385 u86 86) u102 102),Z471,Z471⟩,⟨(R u106 Z2171 106),(R (R (R Z7176 u18 18) u82 82) u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3200 u30 30),Z4508⟩,⟨⟨(R u15 Z731 15),Z5777,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7597,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3543,(R Z4948 u86 86)⟩,⟨⟨(R u94 Z1333 94),(R (R Z6204 u18 18) u82 82),(R u94 Z1333 94),(R u94 Z1333 94)⟩,Z2668,Z3814,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5282 u84 84) u102 102) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1838,(R (R (R Z6916 u18 18) u70 70) u82 82),Z1838,Z1838⟩,(R u106 Z3007 106),(R Z4250 u84 84)⟩,⟨⟨(R u79 Z543 79),(R Z5417 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z2236 u108 108),(R (R Z7217 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3254 127),Z4644⟩,⟨⟨Z917,(R (R Z5808 u102 102) u120 120),Z917,Z917⟩,⟨(R u49 Z2518 49),(R Z7687 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613,Z4973⟩,⟨⟨Z1403,Z6572,Z1403,Z1403⟩,(R u113 Z2733 113),Z3863,Z5153⟩⟩,⟨⟨⟨Z150,(R Z5312 u84 84),Z150,Z150⟩,⟨Z1929,(R Z7003 u70 70),Z1929,Z1929⟩,Z3085,(R Z4310 u86 86)⟩,⟨⟨Z585,Z5528,Z585,Z585⟩,⟨Z2300,(R (R Z7249 u18 18) u82 82),Z2300,Z2300⟩,Z3328,(R Z4905 u86 86)⟩,⟨⟨Z1025,(R Z5866 u120 120),Z1025,Z1025⟩,⟨(R u113 Z2540 113),(R Z7788 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3684,Z5015⟩,⟨⟨(R u96 (R u94 Z1527 94) 96),(R (R (R Z6719 u68 68) u70 70) u92 92),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,(R (R Z2801 u86 86) u120 120),Z4052,(R (R Z5196 u84 84) u86 86)⟩⟩,⟨⟨⟨Z272,(R Z5346 u86 86),Z272,Z272⟩,⟨(R Z2029 u71 71),(R (R (R Z7048 u18 18) u82 82) u108 108),(R Z2029 u71 71),(R Z2029 u71 71)⟩,(R u63 Z3140 63),(R Z4366 u87 87)⟩,⟨⟨(R u79 Z658 79),(R Z5581 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2358,(R (R (R Z7286 u18 18) u82 82) u108 108),Z2358,Z2358⟩,Z3452,(R Z4929 u84 84)⟩,⟨⟨Z1282,(R (R Z6084 u70 70) u108 108),Z1282,Z1282⟩,(R u49 Z2610 49),Z3756,Z5042⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6788 u68 68) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2882 u24 24) u40 40),Z4108,(R Z5225 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5268 u84 84) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1814,(R Z6893 u70 70),Z1814,Z1814⟩,(R Z2988 u42 42),(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R Z485 u42 42),(R (R Z5389 u86 86) u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u106 Z2181 106),(R (R Z7185 u18 18) u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3209,Z4572⟩,⟨⟨(R u79 Z750 79),Z5784,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7644 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3566,(R Z4952 u87 87)⟩,⟨⟨Z1364,(R (R Z6224 u18 18) u82 82),Z1364,Z1364⟩,(R Z2694 u120 120),Z3827,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5290 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u104 Z1856 104),(R (R Z6972 u70 70) u92 92),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u63 Z3024 63),(R Z4258 u86 86)⟩,⟨⟨(R u79 Z551 79),(R Z5437 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2241,(R (R (R Z7222 u18 18) u82 82) u108 108),Z2241,Z2241⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),Z4688⟩,⟨⟨Z941,(R Z5812 u102 102),Z941,Z941⟩,⟨(R u113 Z2527 113),Z7742,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3635,Z4977⟩,⟨⟨Z1410,(R Z6612 u108 108),Z1410,Z1410⟩,(R u113 Z2744 113),Z3874,(R Z5160 u102 102)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5323 u86 86) u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1933,(R Z7012 u70 70),Z1933,Z1933⟩,Z3092,(R Z4330 u87 87)⟩,⟨⟨Z590,(R Z5548 u120 120),Z590,Z590⟩,⟨Z2319,(R (R Z7255 u18 18) u82 82),Z2319,Z2319⟩,Z3359,(R Z4912 u102 102)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R Z5872 u120 120),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u49 Z2546 49),(R Z7810 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3699,Z5019⟩,⟨⟨(R u94 Z1536 94),(R Z6746 u68 68),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z4062 u87 87),(R (R Z5202 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5351 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u104 (R u72 Z2074 72) 104),Z7098,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,(R u127 Z3154 127),Z4408⟩,⟨⟨Z689,Z5586,Z689,Z689⟩,⟨Z2368,(R Z7333 u92 92),Z2368,Z2368⟩,Z3458,(R (R Z4934 u84 84) u120 120)⟩,⟨⟨Z1287,Z6136,Z1287,Z1287⟩,(R u113 Z2624 113),Z3761,Z5046⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6820 u68 68) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2912,(R Z4122 u84 84),(R (R Z5232 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5273 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1820,(R (R (R (R Z6905 u18 18) u70 70) u82 82) u92 92),Z1820,Z1820⟩,(R u106 Z2994 106),(R (R Z4218 u84 84) u102 102)⟩,⟨⟨(R u106 Z501 106),(R (R Z5405 u86 86) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R (R Z7190 u18 18) u82 82) u92 92),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u94 Z3223 94),(R Z4600 u102 102)⟩,⟨⟨(R u15 Z762 15),(R Z5792 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2454,(R Z7658 u92 92),Z2454,Z2454⟩,Z3577,(R (R Z4963 u87 87) u120 120)⟩,⟨⟨(R (R Z1389 u92 92) u95 95),Z6448,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R (R Z2699 u84 84) u120 120),Z3831,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5302 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1885,(R Z6992 u70 70),Z1885,Z1885⟩,(R u127 Z3049 127),(R Z4282 u86 86)⟩,⟨⟨Z562,(R (R Z5479 u87 87) u102 102),Z562,Z562⟩,⟨Z2250,(R (R (R Z7229 u18 18) u82 82) u92 92),Z2250,Z2250⟩,(R u63 Z3269 63),Z4708⟩,⟨⟨(R Z967 u84 84),(R Z5816 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u113 Z2531 113),Z7747,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3642,Z4985⟩,⟨⟨(R Z1470 u30 30),Z6668,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2757,Z3879,(R Z5164 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5327 u86 86),Z194,Z194⟩,⟨Z1943,(R (R Z7028 u70 70) u108 108),Z1943,Z1943⟩,Z3099,(R Z4338 u87 87)⟩,⟨⟨(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R Z5557 u102 102),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108)⟩,⟨Z2345,(R (R Z7263 u18 18) u82 82),Z2345,Z2345⟩,Z3417,Z4919⟩,⟨⟨Z1086,(R Z6032 u70 70),Z1086,Z1086⟩,⟨(R u113 Z2569 113),(R Z7846 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3719,(R Z5025 u102 102)⟩,⟨⟨(R u94 Z1545 94),(R (R (R (R Z6752 u18 18) u68 68) u82 82) u92 92),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u63 Z2814 63),Z4072,(R (R Z5206 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z5376 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z2108 u42 42),Z7129,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3165 127),(R Z4436 u102 102)⟩,⟨⟨(R Z696 u30 30),Z5668,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u106 Z2381 106),(R Z7570 u92 92),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3508,(R Z4938 u86 86)⟩,⟨⟨Z1298,Z6164,Z1298,Z1298⟩,(R u113 Z2635 113),Z3765,Z5053⟩,⟨⟨Z1735,(R (R Z6827 u68 68) u92 92),Z1735,Z1735⟩,(R u49 Z2932 49),(R Z4132 u87 87),(R Z5237 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5277 u84 84) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1828,(R (R (R Z6911 u18 18) u70 70) u82 82),Z1828,Z1828⟩,(R u106 Z3003 106),(R Z4240 u84 84)⟩,⟨⟨(R u15 Z518 15),(R (R Z5412 u86 86) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2191,(R (R (R Z7197 u18 18) u82 82) u108 108),Z2191,Z2191⟩,(R u63 Z3238 63),(R Z4616 u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5804 u102 102) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2479 u40 40),(R (R Z7680 u92 92) u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3591,Z4967⟩,⟨⟨Z1396,Z6548,Z1396,Z1396⟩,(R u49 Z2719 49),Z3848,(R Z5106 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5308 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1918 u102 102),(R Z6997 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3061 127),(R Z4300 u86 86)⟩,⟨⟨Z580,(R Z5518 u120 120),Z580,Z580⟩,⟨Z2260,(R (R (R Z7235 u18 18) u82 82) u92 92),Z2260,Z2260⟩,Z3320,(R Z4724 u120 120)⟩,⟨⟨Z980,(R Z5857 u120 120),Z980,Z980⟩,⟨(R u113 Z2535 113),Z7764,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3661,Z4990⟩,⟨⟨(R u94 Z1480 94),(R Z6684 u108 108),(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z2769,Z3883,(R Z5190 u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5336 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z2001 u40 40),(R (R Z7040 u18 18) u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R (R Z3123 u92 92) u108 108) u128 128),(R Z4356 u87 87)⟩,⟨⟨(R u15 Z622 15),(R Z5574 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2351,(R (R Z7281 u18 18) u82 82),Z2351,Z2351⟩,Z3433,(R Z4924 u84 84)⟩,⟨⟨(R Z1154 u24 24),(R Z6064 u70 70),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2597 49),Z3735,Z5030⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6761 u18 18) u68 68) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2849 127),Z4092,(R (R Z5218 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z5380 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u106 Z2167 106),(R Z7165 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3182,Z4468⟩,⟨⟨(R u15 Z726 15),(R Z5759 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2390,Z7588,Z2390,Z2390⟩,Z3528,(R (R Z4943 u86 86) u102 102)⟩,⟨⟨(R Z1311 u30 30),(R (R Z6184 u18 18) u82 82),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2664,Z3774,(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R Z1761 u102 102),(R Z6854 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2952 113),(R Z4156 u102 102),(R (R Z5244 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5254 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1796,(R Z6883 u68 68),Z1796,Z1796⟩,Z2965,Z4188⟩,⟨⟨(R Z481 u42 42),(R (R Z5386 u86 86) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u106 Z2172 106),(R (R Z7178 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R Z3201 u30 30),Z4512⟩,⟨⟨(R u15 Z732 15),Z5778,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7604,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3553,(R (R Z4949 u86 86) u120 120)⟩,⟨⟨(R (R Z1338 u82 82) u92 92),(R (R Z6212 u18 18) u82 82),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,Z2671,Z3817,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5283 u84 84) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u104 Z1845 104),(R (R Z6959 u70 70) u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u106 Z3010 106),(R Z4252 u84 84)⟩,⟨⟨(R u79 Z544 79),(R Z5425 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z2237 u108 108),(R (R Z7218 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3255 127),Z4676⟩,⟨⟨Z922,(R Z5809 u102 102),Z922,Z922⟩,⟨(R u49 Z2524 49),Z7733,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620,Z4974⟩,⟨⟨Z1404,Z6596,Z1404,Z1404⟩,(R u113 Z2738 113),Z3866,Z5155⟩⟩,⟨⟨⟨Z155,(R (R Z5317 u86 86) u87 87),Z155,Z155⟩,⟨Z1930,(R Z7007 u70 70),Z1930,Z1930⟩,Z3086,(R Z4314 u87 87)⟩,⟨⟨Z586,Z5530,Z586,Z586⟩,⟨Z2301,(R (R Z7251 u18 18) u82 82),Z2301,Z2301⟩,Z3351,Z4907⟩,⟨⟨Z1046,(R Z5869 u120 120),Z1046,Z1046⟩,⟨Z2541,(R Z7789 u108 108),Z2541,Z2541⟩,Z3686,Z5016⟩,⟨⟨(R u96 (R u94 Z1529 94) 96),(R (R Z6729 u68 68) u70 70),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z4054 u84 84),(R (R Z5198 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z5348 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u104 Z2061 104),(R (R Z7051 u18 18) u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u127 Z3151 127),(R Z4388 u102 102)⟩,⟨⟨(R u79 Z660 79),Z5582,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2362,(R (R Z7290 u18 18) u82 82),Z2362,Z2362⟩,Z3454,(R Z4931 u84 84)⟩,⟨⟨Z1283,(R Z6096 u70 70),Z1283,Z1283⟩,(R u113 Z2621 113),Z3758,Z5043⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6806 u68 68) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2883 u24 24) u40 40),(R Z4112 u120 120),(R (R Z5226 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5269 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1815,(R Z6899 u70 70),Z1815,Z1815⟩,(R Z2989 u42 42),(R (R Z4194 u84 84) u87 87)⟩,⟨⟨(R u106 Z489 106),(R Z5395 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u106 Z2182 106),(R (R Z7186 u18 18) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u94 Z3212 94),(R Z4580 u120 120)⟩,⟨⟨(R u79 Z753 79),Z5785,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7647 u92 92) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3572,(R Z4953 u87 87)⟩,⟨⟨Z1366,(R (R Z6228 u18 18) u82 82),Z1366,Z1366⟩,(R (R Z2695 u84 84) u120 120),Z3828,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5299 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6974 u70 70) u92 92),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u63 Z3025 63),(R Z4262 u86 86)⟩,⟨⟨(R u79 Z555 79),(R Z5439 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2247,(R (R Z7225 u18 18) u82 82),Z2247,Z2247⟩,(R u63 Z3265 63),Z4692⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5813 u102 102),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u113 Z2528 113),(R Z7743 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3637,Z4978⟩,⟨⟨Z1414,Z6624,Z1414,Z1414⟩,(R u113 Z2745 113),Z3875,(R Z5161 u102 102)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5324 u86 86) u87 87) u120 120),Z165,Z165⟩,⟨Z1934,(R Z7014 u70 70),Z1934,Z1934⟩,Z3093,(R Z4332 u87 87)⟩,⟨⟨(R (R (R Z612 u68 68) u80 80) u92 92),Z5549,(R (R (R Z612 u68 68) u80 80) u92 92),(R (R (R Z612 u68 68) u80 80) u92 92)⟩,⟨Z2342,(R (R Z7256 u18 18) u82 82),Z2342,Z2342⟩,Z3380,Z4916⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R (R Z5956 u68 68) u70 70),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u49 Z2547 49),Z7813,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3703,Z5020⟩,⟨⟨(R u96 (R u94 Z1538 94) 96),(R (R (R Z6748 u18 18) u68 68) u82 82),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,Z2806,(R Z4064 u87 87),(R (R Z5203 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5359 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z7101,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,(R u127 Z3162 127),(R Z4412 u120 120)⟩,⟨⟨Z693,Z5611,Z693,Z693⟩,⟨(R u106 Z2375 106),(R Z7341 u92 92),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3460,(R Z4935 u84 84)⟩,⟨⟨Z1288,Z6140,Z1288,Z1288⟩,(R u113 Z2632 113),Z3762,(R Z5048 u120 120)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6821 u68 68) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2920 49),(R Z4124 u84 84),(R Z5233 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5274 u84 84) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1821,(R (R (R Z6907 u18 18) u70 70) u82 82),Z1821,Z1821⟩,Z2995,(R Z4230 u84 84)⟩,⟨⟨(R u106 Z504 106),(R Z5406 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z7192 u18 18) u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R Z3224 u128 128),(R Z4604 u102 102)⟩,⟨⟨(R u15 Z765 15),(R Z5795 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2475 u40 40),(R Z7665 u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3578,(R Z4964 u87 87)⟩,⟨⟨(R (R Z1390 u92 92) u95 95),(R (R Z6476 u92 92) u108 108),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,Z2700,Z3832,(R Z5078 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5303 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1896,(R Z6993 u70 70),Z1896,Z1896⟩,(R u127 Z3050 127),(R Z4290 u86 86)⟩,⟨⟨Z565,Z5511,Z565,Z565⟩,⟨Z2251,(R (R (R Z7232 u18 18) u82 82) u92 92),Z2251,Z2251⟩,(R u63 Z3270 63),(R Z4712 u120 120)⟩,⟨⟨(R Z969 u87 87),Z5826,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u113 Z2532 113),Z7757,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3644,Z4987⟩,⟨⟨(R Z1471 u30 30),Z6672,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2764,Z3880,Z5170⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5330 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1944,(R (R Z7029 u70 70) u108 108),Z1944,Z1944⟩,(R (R Z3118 u108 108) u128 128),(R Z4346 u87 87)⟩,⟨⟨(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R Z5558 u102 102),(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108)⟩,⟨Z2347,(R (R Z7266 u18 18) u82 82),Z2347,Z2347⟩,Z3418,(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z6036 u18 18) u70 70) u82 82),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u113 Z2570 113),(R Z7848 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3722,(R (R Z5026 u102 102) u120 120)⟩,⟨⟨(R u94 (R Z1551 u86 86) 94),(R (R (R Z6754 u18 18) u68 68) u82 82),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,(R u63 Z2815 63),Z4076,(R (R Z5207 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5377 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u106 Z2110 106),Z7135,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3166 127),Z4448⟩,⟨⟨(R Z697 u30 30),(R Z5755 u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2384,(R Z7574 u92 92),Z2384,Z2384⟩,Z3510,(R Z4939 u86 86)⟩,⟨⟨Z1304,Z6168,Z1304,Z1304⟩,(R u113 Z2636 113),Z3767,(R Z5054 u120 120)⟩,⟨⟨(R Z1736 u42 42),(R (R Z6843 u68 68) u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2940 113),Z4136,(R (R Z5238 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5279 u84 84) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1832,(R (R (R (R Z6912 u18 18) u70 70) u82 82) u108 108),Z1832,Z1832⟩,Z3004,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨(R u15 Z519 15),(R Z5413 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2192,(R (R Z7199 u18 18) u82 82),Z2192,Z2192⟩,(R u63 Z3241 63),(R Z4620 u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5805 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z7682 u92 92),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3593,Z4969⟩,⟨⟨Z1397,(R Z6552 u108 108),Z1397,Z1397⟩,(R u113 Z2727 113),Z3854,Z5113⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5309 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1919 u102 102),(R Z6999 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3063 127),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨Z581,Z5519,Z581,Z581⟩,⟨Z2261,(R (R (R Z7236 u18 18) u82 82) u92 92),Z2261,Z2261⟩,Z3323,(R Z4728 u120 120)⟩,⟨⟨Z990,Z5858,Z990,Z990⟩,⟨(R u113 Z2536 113),Z7766,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3677,Z4998⟩,⟨⟨(R u94 Z1481 94),(R Z6688 u108 108),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2773,Z3884,(R (R (R Z5193 u84 84) u86 86) u87 87)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z5338 u86 86),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z2002 u40 40),(R (R (R Z7041 u18 18) u82 82) u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3124,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R u15 Z631 15),Z5576,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2352,(R (R (R Z7283 u18 18) u82 82) u108 108),Z2352,Z2352⟩,Z3434,(R Z4925 u84 84)⟩,⟨⟨Z1235,(R Z6068 u70 70),Z1235,Z1235⟩,(R u49 Z2598 49),Z3738,Z5032⟩,⟨⟨Z1659,(R (R (R Z6762 u18 18) u68 68) u82 82),Z1659,Z1659⟩,(R (R Z2855 u87 87) u120 120),Z4098,(R (R Z5220 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z5381 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u106 Z2168 106),Z7170,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3194,(R Z4480 u102 102)⟩,⟨⟨(R u15 Z727 15),(R Z5760 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 Z2393 106),Z7589,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3536,(R Z4944 u86 86)⟩,⟨⟨(R u94 Z1320 94),(R (R (R Z6188 u18 18) u82 82) u92 92),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2665,Z3793,(R (R Z5058 u84 84) u87 87)⟩,⟨⟨Z1770,(R (R Z6875 u68 68) u108 108),Z1770,Z1770⟩,(R u113 Z2953 113),Z4168,(R Z5245 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18121 ok18121)

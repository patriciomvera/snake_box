import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s39435 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527069) (lf 972854491232043020) (lf 57349)) (node (lf 1319067) (lf 131948912074796) (lf 7453376426261984362564) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 963875879145439276) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 105014501015590) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907717) (lf 3318163) (lf 7969822183543728963604) (lf 9731907717)) (node (lf 102816082649227) (lf 8265042144118633463824) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832722061) (lf 9150485879449511854132) (lf 14832722061) (lf 14832722061)) (node (lf 16040943819) (lf 1044957722250641476) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940489) (lf 3178809) (lf 7969876236634862157862) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 8855301932278463594524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241689621) (lf 8265123235300205346880) (lf 6241689621) (lf 6241689621)) (node (lf 7986896947) (lf 630578718649188360) (lf 7986896947) (lf 7986896947))) (node (node (lf 14564139145) (lf 3539297) (lf 882806686598266936) (lf 14564139145)) (node (lf 138001260109995) (lf 1116994970222805032) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 990866691188293640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943288) (lf 7969876220142187741192) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 873778601320824964) (lf 909407) (lf 8707809035685718540300) (lf 873778601320824964)) (node (lf 6509830173) (lf 7084252365015470014480) (lf 9002956971651933814852) (lf 6509830173)) (node (lf 57729259987013) (lf 981902372551442476) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 882798991828877354) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3178773) (lf 7748515297854340235284) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 9298275985030361579536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714439) (lf 9150593965840568942644) (lf 16040714439) (lf 16040714439)) (node (lf 13429788193594314358828) (lf 1062972120894373958) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161207443) (lf 3195205) (lf 9002812842170206535722) (lf 14161207443)) (node (lf 65424633258023) (lf 8855401011470265925660) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 9150548940839411433544) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867061) (lf 7305577260705321746440) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550643867) (lf 3342701) (lf 8117459206319666413624) (lf 12550643867)) (node (lf 68723570860077) (lf 1135017065582231592) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853149) (lf 1004410478438940684) (lf 14832853149) (lf 14832853149)) (node (lf 136905641107641) (lf 9002983960264349253640) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1613957) (lf 1827007) (lf 7748380189865518874644) (lf 1613957)) (node (lf 15369412741) (lf 819734300642869264) (lf 9003056051943247773766) (lf 15369412741)) (node (lf 14564270279) (lf 9150395804158429397038) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227497) (lf 1004410481391730744) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10537279629) (lf 3162407) (lf 8117513229723985657876) (lf 10537279629)) (node (lf 131954281660560) (lf 864776894657429532) (lf 131954281660560) (lf 131954281660560)) (node (lf 16175079625) (lf 9150593966940080570422) (lf 16175079625) (lf 16175079625)) (node (lf 16175194319) (lf 990907373118521426) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626117) (lf 3195211) (lf 9002893906963499352106) (lf 99516339626117)) (node (lf 35737953558581) (lf 109955994976296) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 9298122896727891165262) (lf 6510288969) (lf 6510288969)) (node (lf 1117027414004498612) (lf 7231889363602151653384) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 51131384569877) (lf 3424633) (lf 9003056044246666379320) (lf 51131384569877)) (node (lf 516155) (lf 1135039055815114792) (lf 516155) (lf 516155)) (node (lf 12987084341976450695256) (lf 747678908379611156) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8255332443) (lf 8117234002149041668108) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 7305658333200028598407) (lf 17249050817) (lf 6789203541226405904404) (lf 7305658333200028598407)) (node (lf 126456052433063) (lf 8855247882485865283600) (lf 8707908158857985982556) (lf 126456052433063)) (node (lf 8560262138234951729288) (lf 8855274923874838855732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 127558314950716) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745222791) (lf 3408175) (lf 8707628905994274553894) (lf 11745222791)) (node (lf 837769598330101906) (lf 9150395794262824747036) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5973368901) (lf 8265123232001670463546) (lf 5973368901) (lf 5973368901)) (node (lf 132507192107241) (lf 1044957723861254236) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429905047) (lf 3424599) (lf 1062947375842558002) (lf 14429905047)) (node (lf 136902151184567) (lf 981883680853491752) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626206978123) (lf 9298276025712291807322) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880279) (lf 7969822176946659196936) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117288054694580748428) (lf 3408255) (lf 972888576092618812) (lf 8117288054694580748428)) (node (lf 1153027620231119008) (lf 1135006070465789996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892581) (lf 945837291984273428) (lf 1892581) (lf 1892581)) (node (lf 70926889558125) (lf 9002776796880513089548) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 548869) (lf 1153060609606910172) (lf 7305793435686459179020) (lf 548869)) (node (lf 1826977) (lf 864790088797028387) (lf 8707755023276515573828) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 1135012667535654956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941733) (lf 1004411579695415334) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 3211529) (lf 9002839851673342902292) (lf 1138699)) (node (lf 128654538793098) (lf 7896134284241535614992) (lf 128654538793098) (lf 128654538793098)) (node (lf 1613965) (lf 8265069185507607035956) (lf 1613965) (lf 1613965)) (node (lf 9224444023324234301610) (lf 1098986069003329604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3391803) (lf 7969885243834116915238) (lf 1204243)) (node (lf 134702591025331) (lf 7896107269240841109532) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262308438036) (lf 9298167925027583557696) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 16846332147) (lf 7748263089678137262088) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684649324680) (lf 3309923) (lf 1044936275599523896) (lf 972878684649324680)) (node (lf 1126004372998078634) (lf 963875879145439272) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555816989) (lf 1062972116733624328) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955257345633878072) (lf 9002893888271801679880) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 4630585349) (lf 2105583) (lf 8707836057283482812428) (lf 4630585349)) (node (lf 1319069) (lf 9150287701274697891856) (lf 9002983993249698086980) (lf 1319069)) (node (lf 57729259986953) (lf 1008926169741606956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1004403883919212594) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559947) (lf 3375389) (lf 8707745989688981749780) (lf 15944059559947)) (node (lf 11745419407) (lf 837755296490520604) (lf 11745419407) (lf 11745419407)) (node (lf 1843407) (lf 9298276004821570879540) (lf 1843407) (lf 1843407)) (node (lf 16980517101) (lf 1004418179181199434) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 3342661) (lf 8117396148228301717546) (lf 1220629)) (node (lf 101717107957927) (lf 9298140883638609985564) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 9150566955237920948296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 8559955857719852957704) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 3441009) (lf 7969939296925250109496) (lf 12550627467)) (node (lf 68723839311925) (lf 1008923970718318632) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353181) (lf 945832893937762316) (lf 16980353181) (lf 16980353181)) (node (lf 136904835801273) (lf 8707908112678497615880) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4764803079) (lf 8658067569) (lf 8707610881700160389140) (lf 4764803079)) (node (lf 15302295684) (lf 963849490866208784) (lf 9003056054142271029322) (lf 15302295684)) (node (lf 119310502125705) (lf 9298059828740921819182) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 1004423675531460664) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140973579) (lf 3309863) (lf 8560262109091584475156) (lf 1140973579)) (node (lf 30240126951443) (lf 981870486713892892) (lf 30240126951443) (lf 30240126951443)) (node (lf 6107619411) (lf 8265006138411358617658) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 1062964968028889170) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838659603) (lf 3342667) (lf 8560262121186212380714) (lf 5838659603)) (node (lf 66524816023607) (lf 123151745122344) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900407449987498056) (lf 9150593980134220103758) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147495) (lf 8707628889501600137224) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280084) (lf 3539321) (lf 945863679390810172) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 900815587817930796) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450662432) (lf 1004400583371014164) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980599003) (lf 6272640659568023879692) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 22541129293829) (lf 17248952513) (lf 7453286327881157722132) (lf 22541129293829)) (node (lf 57728185999399) (lf 8264961079325340647440) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328513094792527882) (lf 7600923348458071916596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117020816129425608) (lf 134155384815676) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187857) (lf 3227955) (lf 7231952430489609371686) (lf 1187857)) (node (lf 1089973376620322962) (lf 8264961085922410414108) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852499027) (lf 9298239979323086733370) (lf 7852499027) (lf 7852499027)) (node (lf 1974511) (lf 1099000919389798492) (lf 1974511) (lf 1974511))) (node (node (lf 12416376969) (lf 3359067) (lf 8560172053591711318066) (lf 12416376969)) (node (lf 16711622837) (lf 1135006070465789992) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439179) (lf 9298276037806919712880) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 9002839845076273135624) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489035404) (lf 85764860043292) (lf 1044950569250865212) (lf 990879889489035404)) (node (lf 680003) (lf 1008906378532012076) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 990873288258060308) (lf 1925351) (lf 1925351)) (node (lf 68727329235005) (lf 8707664920497642422284) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1056887) (lf 8117450174931155845132) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 1008916274136809507) (lf 8117477227315245695044) (lf 1826971)) (node (lf 118211393151111) (lf 1080973869248479276) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 1004423674323501094) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3244301) (lf 945837291111677972) (lf 5033517067)) (node (lf 59927477723179) (lf 9298122862643030704144) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832672909) (lf 8265105214304626065460) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930661) (lf 1004418178912763974) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3422740499) (lf 3375425) (lf 8560262118987189125158) (lf 3422740499)) (node (lf 12416622741) (lf 9150485866255372320796) (lf 12416622741) (lf 12416622741)) (node (lf 65426915254343) (lf 8043708267617806041160) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 8707493781512778776584) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946378259) (lf 3228009) (lf 7453367412465659838520) (lf 1946378259)) (node (lf 35738222026805) (lf 1116998268757737512) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389402717) (lf 1004384090159480844) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 8707754990291166740488) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 9463472261) (lf 2056431) (lf 8707908114877520871436) (lf 9463472261)) (node (lf 1319057) (lf 819734300642836496) (lf 8707908145663846449220) (lf 1319057)) (node (lf 57730333745161) (lf 1080987063388209196) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 909824987639660594) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888517) (lf 3490077) (lf 8560181044298291658772) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 1008892084880736284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174932169) (lf 8265042165009354391606) (lf 16174932169) (lf 16174932169)) (node (lf 7584211051) (lf 1044946171204460618) (lf 7584211051) (lf 7584211051))) (node (node (lf 3557007381) (lf 3260743) (lf 1044928579018129450) (lf 3557007381)) (node (lf 135802102669479) (lf 9150666010240467468316) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 9298167929425630068808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576181) (lf 6789149491433807593480) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286173) (lf 3539313) (lf 8117540271112959230008) (lf 1286173)) (node (lf 33538661785629) (lf 1008926169741606952) (lf 33538661785629) (lf 33538661785629)) (node (lf 778331) (lf 990868890211549196) (lf 778331) (lf 778331)) (node (lf 9187586568371679461560) (lf 6272559594774731063308) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10134560903) (lf 8658034785) (lf 765693304540315668) (lf 10134560903)) (node (lf 56628540153895) (lf 1134986279256424464) (lf 8707908153360427843666) (lf 56628540153895)) (node (lf 13490495625) (lf 7600878312461798129716) (lf 13490495625) (lf 13490495625)) (node (lf 108807751488355205487591464) (lf 107758515421244) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5301723147) (lf 3162411) (lf 8707854076080038838292) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 1134992876326191132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020456222074355730) (lf 8265042167208377647162) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974385) (lf 1004423677678944344) (lf 1974385) (lf 1974385))) (node (node (lf 1237139) (lf 3490127) (lf 9003074050948594499626) (lf 1237139)) (node (lf 66524279119913) (lf 810743593928343592) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564384969) (lf 9298140915524447191126) (lf 14564384969) (lf 14564384969)) (node (lf 7986896951) (lf 7748434226463977652232) (lf 7986896951) (lf 7986896951))) (node (node (lf 86322065875085) (lf 3391869) (lf 1062957271447273532) (lf 86322065875085)) (node (lf 11806208975238779568160) (lf 864790088797028396) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9445746397716005191840) (lf 81370236289044) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 16846250203) (lf 7969741114352389636108) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 8560090972305744085012) (lf 9740061023700435124228)) (node (lf 1333122668064743432) (lf 8855274904083629555728) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 15772377291) (lf 8855301945472603127860) (lf 15772377291) (lf 15772377291)) (node (lf 7315742795) (lf 1004413780731969604) (lf 7315742795) (lf 7315742795))) (node (node (lf 1224988445433233416) (lf 3375413) (lf 882796790993616934) (lf 1224988445433233416)) (node (lf 33538661834773) (lf 8264979100320919928860) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852417045) (lf 8043681241621995257920) (lf 7852417045) (lf 7852417045)) (node (lf 1974509) (lf 1099005867393450088) (lf 1974509) (lf 1974509))) (node (node (lf 12416458901) (lf 3277149) (lf 9002920932959310135346) (lf 12416458901)) (node (lf 33539064487979) (lf 1008906378532012072) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 1004384089891045384) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440295513) (lf 945830694041911304) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 516129) (lf 4496654376) (lf 1062968266563715132) (lf 516129)) (node (lf 1728707) (lf 864793387331960876) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1062930883168165908) (lf 1876069) (lf 1876069)) (node (lf 114852675792889672658288700) (lf 7305739392490930634764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1597573) (lf 1007727) (lf 7969885229540465754124) (lf 1597573)) (node (lf 8191210140627507527822) (lf 702640709391581200) (lf 7969939303522319876164) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 1008919572671741996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1098983323579875366) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3408145) (lf 1062930883168141332) (lf 13624254603)) (node (lf 1351139265865949226) (lf 9150593946049359642640) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 43435743043599) (lf 8855419039062914973748) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016824881924623630630956) (lf 1004423676470984774) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403094675) (lf 3506497) (lf 9003001991155533185062) (lf 10403094675)) (node (lf 1098979476296319124) (lf 8265069172313467502620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151126) (lf 9298086864632337252424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 6567707497755597504520) (lf 2007157) (lf 2007157))) (node (node (lf 3959644179) (lf 3195245) (lf 8560172056890246201400) (lf 3959644179)) (node (lf 33539064504365) (lf 981894675969933352) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861148) (lf 765688908842614796) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283609) (lf 8707809033486695284744) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 10000375941) (lf 2023647) (lf 6789149498030877360148) (lf 10000375941)) (node (lf 15101075617) (lf 1080943082922639376) (lf 8117540278809540624454) (lf 15101075617)) (node (lf 13490512069) (lf 1135039055815114796) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 1098983324385181746) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887652997285959254020) (lf 3440927) (lf 8560199058696801173524) (lf 9887652997285959254020)) (node (lf 12886327440) (lf 783712100156801052) (lf 12886327440) (lf 12886327440)) (node (lf 1646737) (lf 8265069186607118663734) (lf 1646737) (lf 1646737)) (node (lf 7449927727) (lf 1098989367538212938) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516339626131) (lf 3457353) (lf 7748515309948968140842) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 98959536521256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 8043744299713359953998) (lf 8120901719) (lf 8120901719)) (node (lf 139104664461493) (lf 8560036922513145774088) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 33537319477269) (lf 3252619) (lf 8560280143281303289912) (lf 33537319477269)) (node (lf 95507501207548606221221916) (lf 1080987063388209192) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1827035) (lf 1062926485121916940) (lf 1827035) (lf 1827035)) (node (lf 8389615731) (lf 7231790286609372577804) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13355835527) (lf 8657838145) (lf 8117333085738890510356) (lf 13355835527)) (node (lf 100617059360903) (lf 7379508356586416799760) (lf 9003002018643323879512) (lf 100617059360903)) (node (lf 15638143177) (lf 7084387492795500675124) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915977) (lf 118753631862844) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956871) (lf 3326251) (lf 9003074038853966594068) (lf 9731956871)) (node (lf 133602945179827) (lf 7379508363183486566428) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089988771729391762) (lf 7896134307331279798330) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657386792662171752) (lf 1062972122102333528) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12282159251) (lf 3391829) (lf 9002839868166017318962) (lf 12282159251)) (node (lf 106115288719541) (lf 837768490630152232) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885001) (lf 9150666042126304673878) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 7231952413996934955016) (lf 16712130803) (lf 16712130803))) (node (node (lf 121506840682645) (lf 3506557) (lf 990900775847247932) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 981883680853491756) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 891794096455729172) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 6789167508031340363788) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152083120300038) (lf 3252619) (lf 7231952420594004721684) (lf 9740205152083120300038)) (node (lf 90068884532267570048622626) (lf 8265006115321614434320) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1810635) (lf 7896107282434980642868) (lf 1810635) (lf 1810635)) (node (lf 7181262891) (lf 1004421477313478724) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956877) (lf 3506485) (lf 1062940778772791334) (lf 9731956877)) (node (lf 64325524332597) (lf 7379562406379015110684) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852466245) (lf 9298059838636526469184) (lf 7852466245) (lf 7852466245)) (node (lf 2105585) (lf 6124949611188743929864) (lf 2105585) (lf 2105585))) (node (node (lf 14564139157) (lf 3440993) (lf 9003001997752602951730) (lf 14564139157)) (node (lf 67623924949035) (lf 864793387331960872) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675210) (lf 1004410478170505224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077753) (lf 1062924286098374664) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778267) (lf 98959536521251) (lf 1098999263142838332) (lf 778267)) (node (lf 1026930679425286276) (lf 1116994970222805036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 1099000914557960212) (lf 7852630117) (lf 7852630117)) (node (lf 139105067245805) (lf 8707691942095406694412) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 90117) (lf 9445872513900345131228) (lf 1044912086343712780) (lf 90117)) (node (lf 1319063) (lf 136347495268387) (lf 7969885260326791331908) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 1008911876090232876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 882810541465698342) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3326211) (lf 8117396136133673811988) (lf 13490004101)) (node (lf 129205167055019) (lf 8855337954478412857360) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906463885) (lf 9298059832039456702516) (lf 15906463885) (lf 15906463885)) (node (lf 16846250187) (lf 1062957271447494724) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715085) (lf 3277113) (lf 8560172046994641551398) (lf 10805715085)) (node (lf 11363716799950966136852) (lf 9150449837458353291292) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7852498965) (lf 9298140903429819285568) (lf 7852498965) (lf 7852498965)) (node (lf 8255332403) (lf 7231754255613330292744) (lf 8255332403) (lf 8255332403))) (node (node (lf 828750302433935496) (lf 3162467) (lf 891813885987225656) (lf 828750302433935496)) (node (lf 138001260109979) (lf 1135009369000722472) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 1004423672310235144) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950812216) (lf 8117450172732132589576) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1089541) (lf 115457138689183988937637950) (lf 9002956940865608237068) (lf 1089541)) (node (lf 4362346513) (lf 7379400270195359711248) (lf 8117540277710028996676) (lf 4362346513)) (node (lf 40136939708425) (lf 1008923970718318636) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1004410480452206634) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3227925) (lf 7969876226739257507860) (lf 13624500363)) (node (lf 11745452199) (lf 85764860084252) (lf 11745452199) (lf 11745452199)) (node (lf 13893165199) (lf 9298167918430513791028) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091627) (lf 1098987168514957382) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013756563) (lf 3227973) (lf 828755793951522858) (lf 12013756563)) (node (lf 65424633258007) (lf 9150548916650155622428) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 9298122893429356281928) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 7453151213295266594824) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698127515) (lf 3285391) (lf 8560181064089500958776) (lf 14698127515)) (node (lf 68723570860061) (lf 1008919572671741992) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 891789698409218060) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956185305) (lf 8560280116893024223240) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1105927) (lf 9445859000902036996286) (lf 7969741118750436147220) (lf 1105927)) (node (lf 1474692) (lf 837748699420786704) (lf 8117540281008563880010) (lf 1474692)) (node (lf 15638012103) (lf 9297969756748374245422) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 1004418177973239864) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10537246853) (lf 3211559) (lf 8560235087493820203028) (lf 10537246853)) (node (lf 16107700368) (lf 900805692213264412) (lf 16107700368) (lf 16107700368)) (node (lf 15101141137) (lf 9150666024534118629430) (lf 15101141137) (lf 15101141137)) (node (lf 16175194287) (lf 1004423677276291154) (lf 16175194287) (lf 16175194287))) (node (node (lf 810733704834072708) (lf 3244363) (lf 8560181056392919564330) (lf 810733704834072708)) (node (lf 31339772813353) (lf 113254932512808) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967257) (lf 8265123242996786741326) (lf 8120967257) (lf 8120967257)) (node (lf 1135041812513980596) (lf 7305676339897124077576) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 51131384569869) (lf 3449251) (lf 9003074058645175894072) (lf 51131384569869)) (node (lf 516151) (lf 1135043453861691432) (lf 516151) (lf 516151)) (node (lf 12986944728738600517664) (lf 1004393986301149204) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8255135803) (lf 8559955859918876213260) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1122313) (lf 17249018097) (lf 801722101559345172) (lf 1122313)) (node (lf 126455515504774) (lf 9150395787665754980368) (lf 9003056064037875679324) (lf 126455515504774)) (node (lf 1663051) (lf 9150422829054728552500) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 129757338239036) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13892706439) (lf 3506479) (lf 801731997163995174) (lf 13892706439)) (node (lf 1089973376620331187) (lf 9297969746852769595420) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7852466259) (lf 8855446063959214129210) (lf 7852466259) (lf 7852466259)) (node (lf 16175194349) (lf 1062970465587028060) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659209) (lf 3473751) (lf 1098976173398392882) (lf 10134659209)) (node (lf 16711622839) (lf 1008905279020367912) (lf 16711622839) (lf 16711622839)) (node (lf 104575551798932480008470554) (lf 9150666047623862812768) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880247) (lf 8117396129536604045320) (lf 16577880247) (lf 16577880247))) (node (node (lf 990879889489084564) (lf 3506559) (lf 1044946171204288572) (lf 990879889489084564)) (node (lf 565315) (lf 864791188308672556) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1004418175557320724) (lf 1925349) (lf 1925349)) (node (lf 70926889558077) (lf 801717703512834060) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 90119) (lf 1139548161054703836) (lf 7453367388276404027404) (lf 90119)) (node (lf 1269911) (lf 864790088998453300) (lf 9002902928456405270596) (lf 1269911)) (node (lf 118211393167559) (lf 963880277192015916) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 1004418176765280294) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3293449) (lf 882786895388966932) (lf 2885787659)) (node (lf 128655344099466) (lf 8265069165716397735952) (lf 128655344099466) (lf 128655344099466)) (node (lf 1941725) (lf 8855364995867386429492) (lf 1941725) (lf 1941725)) (node (lf 1941613) (lf 1099000917779185732) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3506491) (lf 8560181054193896308774) (lf 1543675923)) (node (lf 12148170901) (lf 8043681221830785957916) (lf 12148170901) (lf 12148170901)) (node (lf 12544308438262711091220) (lf 9150666030031676768320) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16443662547) (lf 7969624018563054534664) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878685320429704) (lf 3342691) (lf 1062950674377441336) (lf 972878685320429704)) (node (lf 1126004372998078618) (lf 981890277923356712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369947) (lf 1098953083654496264) (lf 8389369947) (lf 8389369947)) (node (lf 136905775554793) (lf 7969885227341442498568) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1409392645) (lf 2105567) (lf 8560280119092047478796) (lf 1409392645)) (node (lf 10805813393) (lf 9297861653864642740240) (lf 8560280149878373056580) (lf 10805813393)) (node (lf 57730333745221) (lf 1080983764853276716) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 105015306321970) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 3391773) (lf 9002893894868871446548) (lf 24740957888523)) (node (lf 16040452263) (lf 864776894657396764) (lf 16040452263) (lf 16040452263)) (node (lf 1974479) (lf 7379562420672666271798) (lf 1974479) (lf 1974479)) (node (lf 16980484325) (lf 972888576562495562) (lf 16980484325) (lf 16980484325))) (node (node (lf 29139004465171) (lf 3162439) (lf 8707691958588081111082) (lf 29139004465171)) (node (lf 101717107957911) (lf 8855446047466539712540) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 9298140907827865796680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676557187077582389300) (lf 8707529810309797806088) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14698111115) (lf 3457393) (lf 8117513249515194957880) (lf 14698111115)) (node (lf 35738221912093) (lf 1080981565829988392) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520860) (lf 1004418175020449804) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445854497302812360920) (lf 9003056017858387312648) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 2617434119) (lf 8658067553) (lf 9002758786880050085908) (lf 2617434119)) (node (lf 15302295684) (lf 1008885487811002384) (lf 9002984000946279481426) (lf 15302295684)) (node (lf 128106595147913) (lf 8265105211006091182126) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 1062972119954849848) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1140973575) (lf 3326247) (lf 8707836061681529323540) (lf 1140973575)) (node (lf 92484965266054652776169490) (lf 1008892084880769052) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7718232147) (lf 8855301948771138011194) (lf 7718232147) (lf 7718232147)) (node (lf 16040911023) (lf 1062972121699680338) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691175943) (lf 3359055) (lf 8707836073776157229098) (lf 3691175943)) (node (lf 66524279136297) (lf 131948911886376) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930391) (lf 9298167932724164952142) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 6789203534629336137736) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 3187075) (lf 972885277557686332) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 963865983540641836) (lf 1564855) (lf 1564855)) (node (lf 15101305049) (lf 1004403881905946644) (lf 15101305049) (lf 15101305049)) (node (lf 16980598971) (lf 6789149493632830849036) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40133315338245) (lf 17248821441) (lf 7748434233061047418900) (lf 40133315338245)) (node (lf 57727112241161) (lf 9150404794865009737744) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519691862294538) (lf 7896071253637961613364) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465800) (lf 891820484734795844) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9346855575561) (lf 3277107) (lf 7453313359374526644262) (lf 9346855575561)) (node (lf 1482805) (lf 9150404801462079504412) (lf 1482805) (lf 1482805)) (node (lf 6241804309) (lf 9298276008120105762874) (lf 6241804309) (lf 6241804309)) (node (lf 16175177961) (lf 1062977062656868447) (lf 16175177961) (lf 16175177961))) (node (node (lf 14563860617) (lf 3391835) (lf 8707746006181656166450) (lf 14563860617)) (node (lf 16711688377) (lf 864791188308672552) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139091) (lf 127558314950719) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 882780298319200264) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270363) (lf 85766403620892) (lf 1098993765584617532) (lf 270363)) (node (lf 1614019) (lf 1080963973643681836) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1004423673115541524) (lf 1990887) (lf 1990887)) (node (lf 68726792364093) (lf 9002812825677532119052) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1106053) (lf 1056879) (lf 8560172032700990390284) (lf 1106053)) (node (lf 1237135) (lf 1008916274136809539) (lf 8560199085085080240196) (lf 1237135)) (node (lf 8486466157489772093634) (lf 1117002666804314156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449944167) (lf 1044940128051331110) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3293453) (lf 972858889278554132) (lf 9597722763)) (node (lf 59926403964941) (lf 8265123208911926280208) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970471896088716) (lf 8855401024664405458996) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129722662957) (lf 972886377539240006) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3422773267) (lf 3408193) (lf 8707836071577133973542) (lf 3422773267)) (node (lf 16443187381) (lf 9298059818845317169180) (lf 16443187381) (lf 16443187381)) (node (lf 65426781003799) (lf 8265069196502723313736) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846315731) (lf 9002641686692668473352) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946378251) (lf 3309929) (lf 7748515317645549535288) (lf 1946378251)) (node (lf 35738222026797) (lf 1135012667535654952) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321693) (lf 860278797688422412) (lf 6510321693) (lf 6510321693)) (node (lf 136905775456441) (lf 9002902895471056437256) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10000343173) (lf 2056415) (lf 9003056020057410568204) (lf 10000343173)) (node (lf 1581217) (lf 864770297587630096) (lf 9003056050843736145988) (lf 1581217)) (node (lf 12101532535098123534404) (lf 1117015860944044076) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9076870068535266164902) (lf 972875382422962226) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 3522845) (lf 9002902902068126203924) (lf 80999653353768227677749252)) (node (lf 12953444497) (lf 1080949679992406044) (lf 12953444497) (lf 12953444497)) (node (lf 13893181585) (lf 8855337975369133785142) (lf 13893181585) (lf 13893181585)) (node (lf 7584211047) (lf 1044957722653294666) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836931262867980292) (lf 3293511) (lf 1098971775351881770) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 9298239962830412316700) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 9150666034429723279432) (lf 1777753) (lf 1777753)) (node (lf 139104933028069) (lf 747672308961034248) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944730714125) (lf 3178869) (lf 8560262128882793775160) (lf 15944730714125)) (node (lf 68723570810925) (lf 1080983764853276712) (lf 68723570810925) (lf 68723570810925)) (node (lf 778327) (lf 1004423672578670604) (lf 778327) (lf 778327)) (node (lf 9445854497302006923448) (lf 6567707499954620760076) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 11208302727) (lf 8658034753) (lf 7231889370199221420052) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 6715425569931664982032) (lf 9003056058540317540434) (lf 88858040197222780681601030)) (node (lf 128107668906181) (lf 8264961099116549947444) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205353373736) (lf 122608700391484) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5301723143) (lf 3244331) (lf 9003001981259928535060) (lf 5301723143)) (node (lf 92487031319406406267060242) (lf 9297942725255005323292) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 120410953375891) (lf 8855337977568157040698) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856946281) (lf 1044953867785855064) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237127) (lf 3539279) (lf 828760191998033970) (lf 1237127)) (node (lf 66524816023593) (lf 1008901980485435432) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885015) (lf 8855446079352376918102) (lf 16711885015) (lf 16711885015)) (node (lf 7986798647) (lf 8560090965708674318344) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230805) (lf 3416479) (lf 1098986069003108412) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 900818886352863276) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 843877) (lf 122605479100436) (lf 843877) (lf 843877)) (node (lf 16846250171) (lf 8560036924712169029644) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205138888510980100) (lf 3195139) (lf 8707664924895688933396) (lf 9740205138888510980100)) (node (lf 1400875) (lf 9150422809263519252496) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 9150449850652492824628) (lf 14698504331) (lf 14698504331)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763))) (node (node (lf 1224996691971784716) (lf 3391797) (lf 972868784883204134) (lf 1224996691971784716)) (node (lf 64325524299827) (lf 8855274910680699322396) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241853509) (lf 8265042170506912530496) (lf 6241853509) (lf 6241853509)) (node (lf 17248952553) (lf 1099008059235991647) (lf 17248952553) (lf 17248952553))) (node (node (lf 14563942549) (lf 3318163) (lf 9002956961756329164850) (lf 14563942549)) (node (lf 67624059232307) (lf 1080963973643681832) (lf 67624059232307) (lf 67624059232307)) (node (lf 120410684874907) (lf 74771019038728) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440295481) (lf 972852292208787464) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 778273) (lf 109955995164712) (lf 1098997064119550012) (lf 778273)) (node (lf 1613893) (lf 900822184887795756) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1062930883168428052) (lf 7315726437) (lf 7315726437)) (node (lf 114852675792889672121417788) (lf 7969822179145682452492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1138823) (lf 1007711) (lf 8560181039900245147660) (lf 1138823)) (node (lf 1318945) (lf 702640709660016656) (lf 8117513256112264724548) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1080977167783411756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798663) (lf 1098969576328912934) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3457297) (lf 1098959680723976212) (lf 11476787339)) (node (lf 1433647) (lf 9298167898639304491024) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339945998) (lf 9150566944242804670516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429734148749317144620) (lf 1044943972181205062) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013707411) (lf 3522881) (lf 8707908129171172032550) (lf 12013707411)) (node (lf 1499191) (lf 9298086840443081441308) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 8043744296414825070664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131123) (lf 6789068426640514777096) (lf 8121131123) (lf 8121131123))) (node (node (lf 6107389979) (lf 3244397) (lf 8707746009480191049784) (lf 6107389979)) (node (lf 33539064504349) (lf 1008916274136809512) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305051) (lf 1004403881369075724) (lf 15101305051) (lf 15101305051)) (node (lf 141303956283577) (lf 9002956938666584981512) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1155205) (lf 2023615) (lf 747678906030800916) (lf 1155205)) (node (lf 319523) (lf 1116971880478474256) (lf 8560262136579375169606) (lf 319523)) (node (lf 119310502125765) (lf 1135043453861691436) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454243881) (lf 1099000916571226162) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 86321394720907) (lf 3473695) (lf 8707773011286746021908) (lf 86321394720907)) (node (lf 16107700398) (lf 810733698323677212) (lf 16107700398) (lf 16107700398)) (node (lf 1974497) (lf 8265105215404137693238) (lf 1974497) (lf 1974497)) (node (lf 7449731119) (lf 1099000918181838922) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312389) (lf 3490121) (lf 8117450191423830261802) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 100059182366760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 8265105228598277226574) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135043461982863588) (lf 8707610875103090622472) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 33537319477261) (lf 3277175) (lf 8707854095871248138296) (lf 33537319477261)) (node (lf 95509714830349899919687724) (lf 1117015860944044072) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1827031) (lf 1098955282677751820) (lf 1827031) (lf 1827031)) (node (lf 8389615723) (lf 7453151215494289850380) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208417415) (lf 17249050873) (lf 8560054943508725055508) (lf 11208417415)) (node (lf 127005875364007) (lf 7600869285471334072336) (lf 8707908156658962727000) (lf 127005875364007)) (node (lf 14564270217) (lf 7379535397975390371892) (lf 14564270217) (lf 14564270217)) (node (lf 136905372803301) (lf 120952655151164) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745239183) (lf 3391789) (lf 765703200144965670) (lf 11745239183)) (node (lf 102816485367955) (lf 7600869292068403839004) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970752647314) (lf 8265069188806141919290) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200723052) (lf 1098997064119607384) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14429642899) (lf 3424597) (lf 882803388063383602) (lf 14429642899)) (node (lf 12416639157) (lf 864790088797028392) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867454570696) (lf 8855446081551400173658) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130791) (lf 7305739390291907379208) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682637) (lf 3539325) (lf 1044943972181000252) (lf 121506840682637)) (node (lf 12953526433) (lf 1008905279020367916) (lf 12953526433) (lf 12953526433)) (node (lf 942187) (lf 1004411578487455764) (lf 942187) (lf 942187)) (node (lf 68727732084845) (lf 7231889365801174908940) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9740205152083120300036) (lf 3260675) (lf 7305739396888977145876) (lf 9740205152083120300036)) (node (lf 90068884478223274941366282) (lf 9150449830861283524624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941707) (lf 8043681235024925491252) (lf 1941707) (lf 1941707)) (node (lf 16040960235) (lf 990899676537126980) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187983) (lf 3359031) (lf 1098969576328626214) (lf 1187983)) (node (lf 64325255864341) (lf 7896071240443822080028) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973254165) (lf 7896134310629814681664) (lf 5973254165) (lf 5973254165)) (node (lf 1990771) (lf 6272523563778688778248) (lf 1990771) (lf 1990771))) (node (node (lf 12416458889) (lf 3473761) (lf 8707908135768241799218) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 900822184887795752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 945830694914506760) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528305946681) (lf 1098953083654209544) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 188431) (lf 98960543219756) (lf 1062977062656868412) (lf 188431)) (node (lf 1630279) (lf 1135009369000722476) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 860280998456541222) (lf 7315693637) (lf 7315693637)) (node (lf 139105067245789) (lf 9002839847275296391180) (lf 139105067245789) (lf 139105067245789)))))) (node (node (node (node (node (lf 155653) (lf 1153060609606975724) (lf 1062926485121630220) (lf 155653)) (node (lf 1319055) (lf 138546786959395) (lf 8117459212916736180292) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 1080969471201902636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908965) (lf 882796792805621798) (lf 1908965) (lf 1908965))) (node (node (lf 13490069641) (lf 3350935) (lf 8560117993903508357140) (lf 13490069641)) (node (lf 102266259726474) (lf 9150485859658302554128) (lf 102266259726474) (lf 102266259726474)) (node (lf 1810629) (lf 7896134304032744914996) (lf 1810629) (lf 1810629)) (node (lf 16846250155) (lf 1062972120760156228) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187981) (lf 3326265) (lf 8707745999584586399782) (lf 1187981)) (node (lf 12416622771) (lf 9298023790048298139676) (lf 12416622771) (lf 12416622771)) (node (lf 7852302357) (lf 8855446067257749012544) (lf 7852302357) (lf 7852302357)) (node (lf 7718199347) (lf 7305541231908302716936) (lf 7718199347) (lf 7718199347))) (node (node (lf 972865490509791368) (lf 3228003) (lf 972878680487854136) (lf 972865490509791368)) (node (lf 138001260044443) (lf 900825483422728232) (lf 138001260044443) (lf 138001260044443)) (node (lf 6510321755) (lf 1044909887320743944) (lf 6510321755) (lf 6510321755)) (node (lf 113643491687329514818043960) (lf 8560172030501967134728) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 872488965) (lf 2105595) (lf 8117540246923703418892) (lf 872488965)) (node (lf 6509830161) (lf 8264843985735028801552) (lf 8560262135479863541828) (lf 6509830161)) (node (lf 57730333745223) (lf 1080981565829988396) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1004418177033715754) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3277077) (lf 8117450179329202356244) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 810733698323644444) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 9150666023434607001652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 1099000917913403462) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161240211) (lf 3260741) (lf 7231952432688632627242) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 8265123215508996046876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 8265123239698251857992) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 7748299118475156291592) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627475) (lf 3375473) (lf 7969903268128231079992) (lf 12550627475)) (node (lf 35738221977645) (lf 1080977167783411752) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980386013) (lf 1004411577950584844) (lf 16980386013) (lf 16980386013)) (node (lf 141303956185273) (lf 8707854069482969071624) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1543577607) (lf 2105473) (lf 8117315071340380995604) (lf 1543577607)) (node (lf 1867956) (lf 864770297587662864) (lf 8707854105766852788298) (lf 1867956)) (node (lf 13490512009) (lf 9297996778346138517550) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642281) (lf 972882535221231672) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 702640716170477700) (lf 3227943) (lf 9002956945263654748180) (lf 702640716170477700)) (node (lf 1466419) (lf 927827290380140572) (lf 1466419) (lf 1466419)) (node (lf 1080987069697294480) (lf 9298276005921082507318) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16040943823) (lf 1044950569250971730) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 3260747) (lf 8707755008982864412714) (lf 1237015)) (node (lf 66524279136309) (lf 117653515894824) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 9298140911126400680014) (lf 8120901705) (lf 8120901705)) (node (lf 1135043461982748852) (lf 7969759126551875895304) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 85835946946058649289785356) (lf 3473785) (lf 891820483057057852) (lf 85835946946058649289785356)) (node (lf 516143) (lf 810743593928343596) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537184) (lf 765693306889125908) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599027) (lf 8707529812508821061644) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 22541129293831) (lf 17249018081) (lf 7231925398996240449556) (lf 22541129293831)) (node (lf 126456052375686) (lf 9297969740255699828752) (lf 9003074078436385194076) (lf 126456052375686)) (node (lf 12175328519692063694914) (lf 9297996781644673400884) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465828) (lf 134148203733052) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892968591) (lf 3522863) (lf 9002812839971183280166) (lf 13892968591)) (node (lf 1089971177462849682) (lf 7084369465202851627036) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5973368853) (lf 9298167921729048674362) (lf 5973368853) (lf 5973368853)) (node (lf 16175194345) (lf 1062972122370768988) (lf 16175194345) (lf 16175194345))) (node (node (lf 12416376981) (lf 3490135) (lf 7453367409167124955186) (lf 12416376981)) (node (lf 12953526453) (lf 1080962874132037672) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608357357961242) (lf 9298240000213807661152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 8560117987306438590472) (lf 16577781975) (lf 16577781975))) (node (node (lf 990879889489084556) (lf 3539327) (lf 1098989367538040892) (lf 990879889489084556)) (node (lf 581699) (lf 900819985864507436) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 972858889748545556) (lf 1990885) (lf 1990885)) (node (lf 68727329366109) (lf 7231925394598193938444) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 155655) (lf 1153060609204256988) (lf 7748515293456293724172) (lf 155655)) (node (lf 1269903) (lf 1135006070465789987) (lf 7748542345840383574084) (lf 1269903)) (node (lf 127008023060679) (lf 981894675969933356) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007269) (lf 1004421475300212774) (lf 2007269) (lf 2007269))) (node (node (lf 5033271307) (lf 3326217) (lf 891794094777925652) (lf 5033271307)) (node (lf 1053944579064422538) (lf 8265105194513416765456) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1810573) (lf 9150512901047276126260) (lf 1810573) (lf 1810573)) (node (lf 68727060930667) (lf 909835982755938374) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422724115) (lf 3326269) (lf 9002920926362240368678) (lf 3422724115)) (node (lf 16443154611) (lf 8265042150715703230492) (lf 16443154611) (lf 16443154611)) (node (lf 1761367) (lf 9298276011418640646208) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 8117197971152999383048) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878685320413320) (lf 3178857) (lf 1098979471933276216) (lf 972878685320413320)) (node (lf 1126004372998013082) (lf 1008911876090232872) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869853) (lf 1099000913752653832) (lf 6241869853) (lf 6241869853)) (node (lf 136905775554777) (lf 8117459179931387346952) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 4630618117) (lf 2105535) (lf 8707854071681992327180) (lf 4630618117)) (node (lf 12953329821) (lf 79167790317584) (lf 8707854102468317904964) (lf 12953329821)) (node (lf 48933166948361) (lf 1117012562409111596) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 122607492366386) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559941) (lf 3440925) (lf 7969885233938512265236) (lf 15944059559941)) (node (lf 96218744414351) (lf 900805692213231644) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695889) (lf 8265006136212335362102) (lf 1695889) (lf 1695889)) (node (lf 1135039063399416036) (lf 990902975072010314) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1946329107) (lf 3211591) (lf 882798990016872490) (lf 1946329107)) (node (lf 135802102669491) (lf 9150593952646429409308) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 8855446071655795523656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028083) (lf 9002677715489687502856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698373275) (lf 3482023) (lf 8560235107285029503032) (lf 14698373275)) (node (lf 68723839311917) (lf 1117010363385823272) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 972854491702034444) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360888) (lf 9003074032256896827400) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4765048839) (lf 8658067521) (lf 6567806583544469602324) (lf 4765048839)) (node (lf 1368103) (lf 1080943082922672144) (lf 8560280157574954451026) (lf 1368103)) (node (lf 14564270277) (lf 7084369478396991160372) (lf 14564270277) (lf 14564270277)) (node (lf 108807456308923179341512744) (lf 1098979471933562936) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3154255887) (lf 3424553) (lf 9002983966861419020308) (lf 3154255887)) (node (lf 92487031319406406334308386) (lf 1080949679992438812) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5839151123) (lf 9150449853951027707962) (lf 5839151123) (lf 5839151123)) (node (lf 16040714415) (lf 1099000918718709842) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838659591) (lf 3440975) (lf 9003001993354556440618) (lf 5838659591)) (node (lf 35737953542185) (lf 136347495268392) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272279) (lf 8265123247394833252438) (lf 15101272279) (lf 15101272279)) (node (lf 8121147447) (lf 801715504489578504) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663780156267462668) (lf 3219847) (lf 990899676335603772) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 819754091852234796) (lf 1564847) (lf 1564847)) (node (lf 17248821465) (lf 81368088805396) (lf 17248821465) (lf 17248821465)) (node (lf 16846315739) (lf 747674507984289804) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 40134925950981) (lf 9482761497348356702400) (lf 7969795161945964691476) (lf 40134925950981)) (node (lf 57728185999369) (lf 9297978747454954586128) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698537163) (lf 8043645206227906461748) (lf 14698537163) (lf 14698537163)) (node (lf 1117024664621449416) (lf 1004411581708681284) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 18143082815497) (lf 3309875) (lf 7969822193439333613606) (lf 18143082815497)) (node (lf 31339638579221) (lf 7084387479601361141788) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852417093) (lf 7600959383852160712768) (lf 7852417093) (lf 7852417093)) (node (lf 16175177961) (lf 1062977070374420584) (lf 16175177961) (lf 16175177961))) (node (node (lf 14564139159) (lf 3490139) (lf 9002893911361545863218) (lf 14564139159)) (node (lf 1116998273120780468) (lf 900819985864507432) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733439131) (lf 630578720997998600) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 891787497708158984) (lf 2039929) (lf 2039929))) (node (node (lf 270359) (lf 1008892084880695324) (lf 990910671452045372) (lf 270359)) (node (lf 1630403) (lf 1116992771199516716) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1044916484390510612) (lf 1990891) (lf 1990891)) (node (lf 114852675792889672658419804) (lf 828739301277106188) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1138821) (lf 1056863) (lf 8707745985290935238668) (lf 1138821)) (node (lf 1564823) (lf 1080973869248479267) (lf 8707773037675025088580) (lf 1564823)) (node (lf 7896134315035445444742) (lf 1135017065582231596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986815079) (lf 1062954526560845862) (lf 7986815079) (lf 7986815079))) (node (node (lf 10403029131) (lf 3326221) (lf 990873288056471572) (lf 10403029131)) (node (lf 59927477723149) (lf 9298140877041540218896) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 9150548929844295155764) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1004421477447696454) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570453523) (lf 3440961) (lf 9002983976757023670310) (lf 5570453523)) (node (lf 134702591025301) (lf 7896134290838605381660) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 8855365006862502707272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315699) (lf 6124985639985762959368) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660571) (lf 3342697) (lf 7969876246530466807864) (lf 3959660571)) (node (lf 35738222026781) (lf 927851479636181032) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 747674510333100044) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775325369) (lf 8560199052099731406856) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1122437) (lf 2056383) (lf 9003074034455920082956) (lf 1122437)) (node (lf 1843361) (lf 900799095143464976) (lf 9003074065242245660740) (lf 1843361)) (node (lf 12101460469257547055112) (lf 1135030259721961516) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1908841) (lf 1004423675128807474) (lf 1908841) (lf 1908841))) (node (node (lf 9887580933094851559428) (lf 3359007) (lf 7969903248337021779988) (lf 9887580933094851559428)) (node (lf 16174817455) (lf 1116978477548240924) (lf 16174817455) (lf 16174817455)) (node (lf 1843401) (lf 9150485880549023481910) (lf 1843401) (lf 1843401)) (node (lf 7584211023) (lf 1062960569982378058) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312403) (lf 3342663) (lf 7305793452179133595690) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 9298275991627431346204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 9298239987019668127816) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028021) (lf 7969741112153366380552) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537051025429) (lf 3277173) (lf 8707836081472738623544) (lf 33537051025429)) (node (lf 68723570810909) (lf 1117012562409111592) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 1044912086343999500) (lf 778319) (lf 778319)) (node (lf 9445854496202495295672) (lf 6789068428839538032652) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13355786375) (lf 8657969249) (lf 7305676346494193844244) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 6862999522521609830416) (lf 8560280160873489334360) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 8855256909476329340980) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803303) (lf 115455096930364) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301985295) (lf 3260715) (lf 8707908119275567382548) (lf 5301985295)) (node (lf 102816619602099) (lf 6862999529118679597084) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 9150485882748046737466) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926084186217) (lf 1044957723592818776) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1499287) (lf 3227987) (lf 7231952437086679138354) (lf 1499287)) (node (lf 11511056563710617616424) (lf 1116988373152940072) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101272265) (lf 9150593984532266614870) (lf 15101272265) (lf 15101272265)) (node (lf 7986667575) (lf 9002812823478508863496) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230797) (lf 3441021) (lf 909835981346619452) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 927840484519739436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876645) (lf 882786897200971796) (lf 876645) (lf 876645)) (node (lf 16846119099) (lf 8707610877302113878028) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 9002812830075578630164) (lf 79791760605864921497911300)) (node (lf 32438747504683) (lf 9297996761853464100880) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 9298023803242437673012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960491) (lf 1004418178778546244) (lf 7449960491) (lf 7449960491))) (node (node (lf 1224996691971784712) (lf 3424565) (lf 990883183661121574) (lf 1224996691971784712)) (node (lf 64324987412501) (lf 9150422815860589019164) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852499033) (lf 8855337980866691924032) (lf 7852499033) (lf 7852499033)) (node (lf 17248952553) (lf 1099008066416705644) (lf 17248952553) (lf 17248952553))) (node (node (lf 12416360585) (lf 3375457) (lf 8560262125584258891826) (lf 12416360585)) (node (lf 33539064422427) (lf 1116992771199516712) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407855771) (lf 122604673794056) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926621122665) (lf 990866690986704904) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 221207) (lf 131948911853603) (lf 1044956066809086012) (lf 221207)) (node (lf 6778593349) (lf 1008908577555300396) (lf 6778593349) (lf 6778593349)) (node (lf 7852597349) (lf 1062972117538930708) (lf 7852597349) (lf 7852597349)) (node (lf 114852565098911132447113276) (lf 8117396131735627300876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204359) (lf 974959) (lf 9002920912068589207564) (lf 1204359)) (node (lf 2214830097) (lf 6641530507245635469328) (lf 8560235113882099269700) (lf 2214830097)) (node (lf 1646665) (lf 1117005965339246636) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1099000915765919782) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3490065) (lf 7305793440084505690132) (lf 13624270987)) (node (lf 25841409253391) (lf 9150666003643397701648) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339913230) (lf 9298140896832749518900) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788193594314407980) (lf 1044957722384859206) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161191059) (lf 3547567) (lf 801734196187250730) (lf 14161191059)) (node (lf 31339772796967) (lf 8043744272225569259548) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 8265105225299742343240) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306159669) (lf 666607515668217864) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10537361555) (lf 3260781) (lf 9002893914660080746552) (lf 10537361555)) (node (lf 68723570860085) (lf 1080973869248479272) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 76972189777932) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238745) (lf 8560262102494514708488) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1220741) (lf 1958111) (lf 7231871355800711905300) (lf 1220741)) (node (lf 352291) (lf 1134986279256391696) (lf 8560280150977884684358) (lf 352291)) (node (lf 128106595147973) (lf 7084360467899201519662) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755017) (lf 122607895019576) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10537246859) (lf 3490079) (lf 9002920916466635718676) (lf 10537246859)) (node (lf 16107552912) (lf 819740897712635932) (lf 16107552912) (lf 16107552912)) (node (lf 1843345) (lf 8855401025763917086774) (lf 1843345) (lf 1843345)) (node (lf 16175194347) (lf 972892974609006674) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147990677) (lf 3539273) (lf 8560172049193664806954) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 102258474057768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 8855401038958056620110) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298276040563618513076) (lf 6789167505832317108232) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 33537050976269) (lf 3375481) (lf 9003002001051137835064) (lf 33537050976269)) (node (lf 95509714816837451367415836) (lf 1135030259721961512) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1827023) (lf 1099000914021089292) (lf 1827023) (lf 1827023)) (node (lf 8389615707) (lf 7748299120674179547148) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355901063) (lf 17249050865) (lf 8707628896098669903892) (lf 13355901063)) (node (lf 127005338427527) (lf 7896017190651223769104) (lf 9003056061838852423768) (lf 127005338427527)) (node (lf 15638012041) (lf 7600896326860307644468) (lf 15638012041) (lf 15638012041)) (node (lf 132506789388489) (lf 122610311200828) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745222795) (lf 3457325) (lf 7231889380094826070054) (lf 11745222795)) (node (lf 133603213615283) (lf 8264952078723155656732) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 9298086856935755857978) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200723048) (lf 1099000919121363032) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12282159239) (lf 3359063) (lf 972875381952970802) (lf 12282159239)) (node (lf 136901614297269) (lf 900818886352863272) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 7453313342881852227592) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572181645) (lf 3359103) (lf 1062958370958917692) (lf 121506572181645)) (node (lf 17248559289) (lf 1080962874132037676) (lf 17248559289) (lf 17248559289)) (node (lf 942147) (lf 909808494965243924) (lf 942147) (lf 942147)) (node (lf 68727732084829) (lf 7969759128750899150860) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 9731907719) (lf 3285391) (lf 7453313349478921994260) (lf 9731907719)) (node (lf 90068884532266470469812234) (lf 9298023783451228373008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663117) (lf 8265042163909842763828) (lf 1663117) (lf 1663117)) (node (lf 16846266603) (lf 1004423676336767044) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417976457) (lf 3424567) (lf 7305793449980110340134) (lf 88520417976457)) (node (lf 64325524299797) (lf 8043645193033766928412) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852466197) (lf 8265069192104676802624) (lf 7852466197) (lf 7852466197)) (node (lf 7852679251) (lf 6567671468958578475016) (lf 7852679251) (lf 7852679251))) (node (node (lf 14563942537) (lf 3490145) (lf 9003056040948131495986) (lf 14563942537)) (node (lf 94905178124558541550600218) (lf 1008908577555300392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 1004418174752014344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66527500640313) (lf 7305793433487435923464) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 778255) (lf 109955994976291) (lf 1099005860212703292) (lf 778255)) (node (lf 47834058006599) (lf 900825483422728236) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 860285396503117862) (lf 7852564549) (lf 7852564549)) (node (lf 141304224719085) (lf 882782497342455820) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 286725) (lf 1153060609606975708) (lf 1098955282677465100) (lf 286725)) (node (lf 1564833) (lf 138546787147820) (lf 8560181070686570725444) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 1116998268757737516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1004410480183771174) (lf 16443613413) (lf 16443613413))) (node (node (lf 900799099506311300) (lf 3178761) (lf 8707691946493453205524) (lf 900799099506311300)) (node (lf 128655344124075) (lf 9298059812248247402512) (lf 128655344124075) (lf 128655344124075)) (node (lf 1941701) (lf 8043708256622689763380) (lf 1941701) (lf 1941701)) (node (lf 15772246187) (lf 1098986074036666436) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187977) (lf 3359035) (lf 9002893904764476096550) (lf 1187977)) (node (lf 101716973740181) (lf 7600959364060951412764) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262711205908) (lf 9150593972437638709312) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577896691) (lf 7453115184498247565320) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878685320429716) (lf 3260771) (lf 990893079265771576) (lf 972878685320429716)) (node (lf 855786745484361882) (lf 927847081589604392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057755) (lf 1062924286098661384) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445145505848) (lf 8707745983091911983112) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1409359877) (lf 2105591) (lf 8560262104693537964044) (lf 1409359877)) (node (lf 6510092321) (lf 8855139796094808195088) (lf 8707836088069808390212) (lf 6510092321)) (node (lf 48933166964745) (lf 1117010363385823276) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 1004423674591936554) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3326229) (lf 8560172037099036901396) (lf 1155085)) (node (lf 16040452267) (lf 819740897712603164) (lf 16040452267) (lf 16040452267)) (node (lf 1695945) (lf 9298239976024551850036) (lf 1695945) (lf 1695945)) (node (lf 139104396091621) (lf 945866978798223434) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161436819) (lf 3293509) (lf 7969822195638356869162) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 9150566931048665137180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 8855419050058031251528) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566565) (lf 8117233999950018412552) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 3408241) (lf 8560199078488010473528) (lf 14698111123)) (node (lf 35738221977629) (lf 1117005965339246632) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101304989) (lf 909804096918732812) (lf 15101304989) (lf 15101304989)) (node (lf 141303956054201) (lf 9003001974662858768392) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 2617319431) (lf 8658067577) (lf 8560036929110215540756) (lf 2617319431)) (node (lf 1867908) (lf 900799095143497744) (lf 9003002010946742485066) (lf 1867908)) (node (lf 128107668906183) (lf 9150485876150976970798) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 1004421476508172344) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3260711) (lf 8117540251321749930004) (lf 1171471)) (node (lf 32439284441139) (lf 963856087935975452) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 7379562422871689527354) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1044957723190165586) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691175955) (lf 3293515) (lf 9002920928561263624234) (lf 3691175955)) (node (lf 35737953558569) (lf 119852807585832) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769417) (lf 8855446074954330406990) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 8560054936911655288840) (lf 2023543) (lf 2023543))) (node (node (lf 85837127537679366701088780) (lf 3506553) (lf 909834881834975292) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 864786790262095916) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695200) (lf 1004396185324437524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599019) (lf 9002677717688710758412) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 40133315338247) (lf 17249018049) (lf 7305712375291212873748) (lf 40133315338247)) (node (lf 31338833174537) (lf 7084369458605781860368) (lf 9003074085033454960744) (lf 31338833174537)) (node (lf 12175256455500754599946) (lf 7379562419573154644020) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1080992019110461640) (lf 134148203995196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7600842263877932630150) (lf 3162419) (lf 828753594928267302) (lf 7600842263877932630150)) (node (lf 1089973376486105234) (lf 7379517370382741323804) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 6241804357) (lf 9150666026733141884986) (lf 6241804357) (lf 6241804357)) (node (lf 16175194345) (lf 1098999263142862940) (lf 16175194345) (lf 16175194345))) (node (node (lf 14563860629) (lf 3277145) (lf 8117450195821876772914) (lf 14563860629)) (node (lf 136902151184565) (lf 1116991671687872552) (lf 136902151184565) (lf 136902151184565)) (node (lf 104576584825608357357895706) (lf 9298276029010826690656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 8707691939896383438856) (lf 16577781943) (lf 16577781943))) (node (node (lf 990878240020267148) (lf 1134986279256350736) (lf 972892974139195452) (lf 990878240020267148)) (node (lf 614467) (lf 963870381587218476) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1004421474092253204) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 8560090967907697573900) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 155659) (lf 1056891) (lf 7969876222341210996748) (lf 155659)) (node (lf 1564827) (lf 1135006070465912884) (lf 7969903274725300846660) (lf 1564827)) (node (lf 118210990497927) (lf 1008916274136809516) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876165) (lf 990883183862710310) (lf 1876165) (lf 1876165))) (node (node (lf 2885902347) (lf 3178765) (lf 909808493555843092) (lf 2885902347)) (node (lf 33538124898317) (lf 9150548910053085855760) (lf 33538124898317) (lf 33538124898317)) (node (lf 1941645) (lf 9298086853637220974644) (lf 1941645) (lf 1941645)) (node (lf 62129722712109) (lf 945864779774967878) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5570207763) (lf 3350935) (lf 9002956955159259398182) (lf 5570207763)) (node (lf 134702322573461) (lf 8855337961075482624028) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587207) (lf 7896134315027861192776) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 8559919828922833928200) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 3211625) (lf 7305793459875714990136) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1080969471201902632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 666609717040283660) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554745) (lf 8560181037701221892104) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630683653) (lf 2056439) (lf 9003001976861882023948) (lf 4630683653)) (node (lf 15100813469) (lf 810727101253877776) (lf 9003002007648207601732) (lf 15100813469)) (node (lf 57729259970569) (lf 1135026961187029036) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1004410480989077554) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 3473693) (lf 8117459186528457113620) (lf 24740957921293)) (node (lf 131403384938639) (lf 981870486713860124) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101190345) (lf 9150449851752004452406) (lf 15101190345) (lf 15101190345)) (node (lf 1957999) (lf 1004423676739420234) (lf 1957999) (lf 1957999))) (node (node (lf 3556941843) (lf 3227975) (lf 972870983906459690) (lf 3556941843)) (node (lf 101717107859607) (lf 9298167905236374257692) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 9150593976835685220424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641320629) (lf 6272640657369000624136) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8043618171440365453450) (lf 3506545) (lf 9002956965054864048184) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 1135024762163740712) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 1004421473555382284) (lf 794719) (lf 794719)) (node (lf 9445854497302812229816) (lf 6124985642184786214924) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 9597689991) (lf 8658034801) (lf 6789167512429386874900) (lf 9597689991)) (node (lf 30239724216359) (lf 1116971880478507024) (lf 9003002015344788996178) (lf 30239724216359)) (node (lf 15638012101) (lf 7379517383576880857140) (lf 15638012101) (lf 15638012101)) (node (lf 108807751456828358694338600) (lf 1099000916973879352) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5301739535) (lf 3457321) (lf 8560280123490093989908) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 1116978477548273692) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7718264915) (lf 9298023806540972556346) (lf 7718264915) (lf 7718264915)) (node (lf 8855513644349823500462) (lf 990910671653404760) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838921751) (lf 3457359) (lf 8707908131370195288106) (lf 5838921751)) (node (lf 66524816023605) (lf 138546786959400) (lf 66524816023605) (lf 66524816023605)) (node (lf 136903762043081) (lf 9150566962934502342742) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986896983) (lf 7453286321284087955464) (lf 7986896983) (lf 7986896983))) (node (node (lf 85837127663781805736230924) (lf 3375485) (lf 1044942872669356092) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 837768490630152236) (lf 1581121) (lf 1581121)) (node (lf 15101272225) (lf 105013293056020) (lf 15101272225) (lf 15101272225)) (node (lf 16846315707) (lf 7231871351402665394188) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40134926016521) (lf 3162371) (lf 8117369114535909539860) (lf 40134926016521)) (node (lf 1333096278779019272) (lf 8264979093723850162192) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 15772278987) (lf 8265006135112823734324) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 909834883244310596) (lf 1925227) (lf 1925227))) (node (node (lf 10035172900632860393480) (lf 3326259) (lf 8707691956389057855526) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 7379535384781250838556) (lf 64325255864371) (lf 64325255864371)) (node (lf 5570600981) (lf 7896107289032050409536) (lf 5570600981) (lf 5570600981)) (node (lf 17248952557) (lf 1099005860212703327) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805747849) (lf 3178845) (lf 9002902918560800620594) (lf 10805747849)) (node (lf 1531963) (lf 963870381587218472) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 666607518017028104) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440393833) (lf 909801896486076424) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270351) (lf 2953117731) (lf 1044953867785797692) (lf 270351)) (node (lf 1663171) (lf 1135007169977434156) (lf 1663171) (lf 1663171)) (node (lf 1089999768121016514) (lf 1044957719029415956) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 114852675792889672658419772) (lf 7231952416195958210572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1204357) (lf 1007735) (lf 9002893890470824935436) (lf 1204357)) (node (lf 1826967) (lf 1080973869248479299) (lf 9002920942854914785348) (lf 1826967)) (node (lf 8486430125394151096454) (lf 963883575726948396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 1062972118746890278) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3375377) (lf 1044916484390223892) (lf 11476770955)) (node (lf 1351112876580225036) (lf 8855446040869469945872) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 61028197556295) (lf 8265123228703135580212) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314408036) (lf 990900776048754758) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10134659219) (lf 3473729) (lf 8560280133385698639910) (lf 10134659219)) (node (lf 16443154581) (lf 8043708243428550230044) (lf 16443154581) (lf 16443154581)) (node (lf 103366625961301253300994070) (lf 9150512912042392404040) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 6272559592575707807752) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107144219) (lf 3178861) (lf 8117450199120411656248) (lf 6107144219)) (node (lf 68723839311931) (lf 963880277192015912) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369885) (lf 1004393985764278284) (lf 8389369885) (lf 8389369885)) (node (lf 141303956283625) (lf 9002920909869565952008) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13221568645) (lf 2023663) (lf 6567788569145960087572) (lf 13221568645)) (node (lf 12953329809) (lf 1008885487810969616) (lf 7969939304621831503942) (lf 12953329809)) (node (lf 12101532535098123534344) (lf 1117024657037197356) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642343) (lf 1062972119552196658) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652990688889487364) (lf 3408159) (lf 8117477200926966628372) (lf 9887652990688889487364)) (node (lf 16174817425) (lf 1134992876326158364) (lf 16174817425) (lf 16174817425)) (node (lf 1974473) (lf 9298059833138968330294) (lf 1974473) (lf 1974473)) (node (lf 7584210991) (lf 1062972121162809418) (lf 7584210991) (lf 7584210991))) (node (node (lf 12147925139) (lf 3424585) (lf 7453367404769078444074) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 95660598984744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 9298276015816687157320) (lf 5973401673) (lf 5973401673)) (node (lf 136905641205941) (lf 8117315064743311228936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 18143888187405) (lf 3342709) (lf 9002983986652628320312) (lf 18143888187405)) (node (lf 68723570745373) (lf 1135026961187029032) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843423) (lf 1044957718492545036) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 666609714691473420) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 8657969217) (lf 7453250299084138692628) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 7084360451406527102992) (lf 8707854113463434182744) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 9150404814656219037748) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 122609640030268) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956875) (lf 3309867) (lf 9003056024455457079316) (lf 9731956875)) (node (lf 100617462112403) (lf 7084360458003596869660) (lf 100617462112403) (lf 100617462112403)) (node (lf 981902380672499858) (lf 9298059835337991585850) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577380161132323242088) (lf 1062968266563772504) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1761431) (lf 3293523) (lf 7969822200036403380274) (lf 1761431)) (node (lf 11511308765289750364200) (lf 819754091852234792) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16711950553) (lf 9298167937122211463254) (lf 16711950553) (lf 16711950553)) (node (lf 113038991888536552793096246) (lf 828737102253850632) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88521223348365) (lf 3473789) (lf 972886377069330492) (lf 88521223348365)) (node (lf 11806492703664705601568) (lf 963869282075574316) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876647) (lf 1004410478975811604) (lf 876647) (lf 876647)) (node (lf 9298289549712696230074) (lf 9002758782482003574796) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 9740205152082650513412) (lf 3227907) (lf 828743699323617300) (lf 9740205152082650513412)) (node (lf 90067113590792198824411146) (lf 7379562399781945344016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663173) (lf 7600959377255090946100) (lf 1663173) (lf 1663173)) (node (lf 8255266859) (lf 972885278027612228) (lf 8255266859) (lf 8255266859))) (node (node (lf 1224996691971768328) (lf 3473717) (lf 1044926379994873894) (lf 1224996691971768328)) (node (lf 33538930286613) (lf 9297996768450533867548) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241853461) (lf 9150485886046581620800) (lf 6241853461) (lf 6241853461)) (node (lf 1974505) (lf 5460866824533992112136) (lf 1974505) (lf 1974505))) (node (node (lf 14563844233) (lf 3408225) (lf 9002983983354093436978) (lf 14563844233)) (node (lf 32439015923739) (lf 1135007169977434152) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 882780300131205128) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077785) (lf 1044909887320457224) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 221199) (lf 131948912074792) (lf 1062970465587003452) (lf 221199)) (node (lf 11953940559313576148996) (lf 1080966172666970156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 1098983322371915796) (lf 7047258181) (lf 7047258181)) (node (lf 114852675792886373586534460) (lf 8560117989505461846028) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1204363) (lf 974943) (lf 8560235083095773691916) (lf 1204363)) (node (lf 4362346525) (lf 6862891436130552741904) (lf 8707809066472044118084) (lf 4362346525)) (node (lf 48933166964805) (lf 1135020364117164076) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 122606955495466) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3522833) (lf 7453367392674450538516) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 9298239956233342550032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893198023) (lf 8855446060660679245876) (lf 13893198023) (lf 13893198023)) (node (lf 13429788191944845590572) (lf 1062958370959122502) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013723795) (lf 3178821) (lf 8707664936990316838954) (lf 12013723795)) (node (lf 30239992635415) (lf 8265105201110486532124) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 8855401035659521736776) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389599349) (lf 7231790284410349322248) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537361547) (lf 3309933) (lf 7969885253729721565240) (lf 10537361547)) (node (lf 33539064438813) (lf 1117002666804314152) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353243) (lf 882782499154460684) (lf 16980353243) (lf 16980353243)) (node (lf 136905641238713) (lf 8707836055084459556872) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221666949) (lf 1958079) (lf 7453232284685629177876) (lf 13221666949)) (node (lf 417827) (lf 810727101253910544) (lf 8707908146763358076998) (lf 417827)) (node (lf 110514274869385) (lf 8264952088618760306734) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500754985) (lf 882806688410271800) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86321394720901) (lf 3522847) (lf 7969939277134040809492) (lf 86321394720901)) (node (lf 131954281660560) (lf 837755296490553372) (lf 131954281660560) (lf 131954281660560)) (node (lf 1974417) (lf 8265123229802647207990) (lf 1974417) (lf 1974417)) (node (lf 16175194343) (lf 1004421478253002834) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925125) (lf 3162443) (lf 8707746001783609655338) (lf 12147925125)) (node (lf 1515577) (lf 105557411594280) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 9150548944137946316878) (lf 66526426882121) (lf 66526426882121)) (node (lf 1135043461982863540) (lf 765686707470549000) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 51129237020685) (lf 3408249) (lf 8707908139066776682552) (lf 51129237020685)) (node (lf 532543) (lf 1117024657037197352) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 860278798225293332) (lf 1843297) (lf 1843297)) (node (lf 8389615675) (lf 7969660049559096819724) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13356032135) (lf 17249050849) (lf 9002776801278559600660) (lf 13356032135)) (node (lf 100067236438150) (lf 8264952072126085890064) (lf 9003074076237361938520) (lf 100067236438150)) (node (lf 128107668906121) (lf 8264979113515059462196) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899593) (lf 127550328660028) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13892706443) (lf 3359023) (lf 8560054953404329705510) (lf 13892706443)) (node (lf 133603213631667) (lf 8855247889082935050268) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241853523) (lf 8265105217603160948794) (lf 6241853523) (lf 6241853523)) (node (lf 1657395039200706664) (lf 1044956066809110620) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14429642887) (lf 3408215) (lf 1044932977064640562) (lf 14429642887)) (node (lf 12953526455) (lf 927840484519739432) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 9298167939321234718810) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 7748461248061741924360) (lf 16712130743) (lf 16712130743))) (node (node (lf 720662262378037388) (lf 3383707) (lf 1098987168514752572) (lf 720662262378037388)) (node (lf 17248559265) (lf 1116991671687872556) (lf 17248559265) (lf 17248559265)) (node (lf 106994141370981130044981282) (lf 1004413777510744084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727732084797) (lf 8560054939110678544396) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13490004103) (lf 3293443) (lf 7748461254658811691028) (lf 13490004103)) (node (lf 90068884532267569981440010) (lf 7896107262643771342864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832722117) (lf 8855337974269622157364) (lf 14832722117) (lf 14832722117)) (node (lf 15906726059) (lf 1044942872669577284) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940489) (lf 3522871) (lf 7748515307749944885286) (lf 9731940489)) (node (lf 11363716799950966136882) (lf 8265006121918684200988) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7852499013) (lf 9150548936441364922432) (lf 7852499013) (lf 7852499013)) (node (lf 7852679219) (lf 6789032397843495747592) (lf 7852679219) (lf 7852679219))) (node (node (lf 14564139169) (lf 3514795) (lf 9003074055346641010738) (lf 14564139169)) (node (lf 102816351084699) (lf 1080966172666970152) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 972852292678778888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943320) (lf 7748515291257270468616) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86441664369572614215221262) (lf 131948911886371) (lf 1099008059235991612) (lf 86441664369572614215221262)) (node (lf 56630151028807) (lf 927847081589604396) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906709733) (lf 860288695038050342) (lf 15906709733) (lf 15906709733)) (node (lf 141304224719069) (lf 945832893065166860) (lf 141304224719069) (lf 141304224719069)))))))
set_option maxRecDepth 524288 in
private def p39435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46dc282908109da04748d453078ce60a4c34d52ff8452061a07ec0fd00a2013c0098e451c8e183c8ca802d005e3fcc84080ff25c703140e881d7043103f6028804f002618348db85e31c8a391c307919525fe449c9718ff3051603f410c81a101fe4aea07ec01301fa03140eb93058a0a4202971c60f232a18248da8055233e10841f292e326070a548c252e38c1246d430691b725c619c48d28479260313fc8d852e38be2182497191b4a5ff183c8ca8609236a19cc02a919f08420f9430691b70be2461414887e725fb0fdc34f92fb9246266e4dc899aa5f30a6c07486d105794bde3079194a5cb13648d448d1a5ca2342977c41d25dd4bd63b4816106714bce14992f18c1246d2977d2eb003600542178f6125db041c04352eb8c0a46ca974d1a90ad2136a973c93f25cb272c48f52df8036005430291b30c1e4654972842f25bd4b9630491b50ce6183c8ca83e30c1a46dc971c3f7124621e44cd869f25c31f9c8c252df810e3d8296ec4db23514b6e00d8015010d4b661f185052102391472383f7005a00a47f98f6101264b5e0b7816304314b563b481610a5922964d188a4a5a724fc4e5888ea59b1e2c3cb8842a58f1f242be52bd8c0a091295dc09701894a6622c8663251b1e443d18842a4f3189c350c32f0d3b016c13245d58d42175434e4e8782e2059410c43578ce21a7a129d09b062641da08cc007000a4aea08bc09705460a22035c119022e0862034c0e9019e01a403580cd04a63a1c01192bd0052009c9468357091e42a21abc023048e008c95c80290be21834304923523361de493c929906ad4a3601480232546091a93cc619257e193c4a3c94711813a1e9638029004a008c80a892d8c12091a129c0cd00d601a406780e9018e094c946480d8b7a1b34252480b9016209440648c3861e49e2129c253258e00a401380230012001c00280031d0e11f484f867108d225044a1887510f2230c49688e9257e4b341ab903d213a02f41f6805f0c62091c121802104ca183417582d7063642ac83292bb8dfe0b3a949c15506b6060a743c023048e18342f385e10052008c004800325263a1c745847d242e19c4234894110ea230c49692bf259a441c1ab920b03a2075c05e92d2a527008c95c802925764a4c1ab52d38432057494052bb8be600240018619257e2304461887110ea26344a0864f0ef211f495d9190a533008c949c13d04852406148890084a7094c96380290046091c465c6050c1a48ca129d2c704a5221644288ca926725cc49942538046091c011802700524b4c2fc80090006179430292b908fa12348cc9293245619c423487e5127e25044388875132e230c34b86d104a64a64881913d05460af2129c0070002094c18d831d22d2046c18582e4a5a74adc853528d819a4b1c94652aba5562342959c8230dba2774954c9df13494a564e5893ea51b01ac0348029004a009c0118007000a3ee496985f9251a4ae494a8fef1f9e1de412382430bc20bac95486ff1ffa1f9c39589b310e2239c95982cf1fb60c6c1518260a5a700a4012802700463ee480b92d1862e4b3e3068248925721c449552bf800e000430c8254a567001c00282f325654376495894793962632482c9cb11a1240600380030ce609ea440c15704310d5e01480270046031400d809701320d5c829909f091e19e485482470be61834440908a86af008c12380232572002400185e10c1a18244809105227e485491a919b04ca19e4234877904860c6c4a482eb06ae221448249018c1a17c42f0802325724b44967888121ba4afc892914104ca24fc17c877912012206004800700060a4413d88d111ae21c44408997128e1a7c23487e7242d4b3e30692cf23a54b463398671226d4b3e2f0802325720024001824305d6471c878918108d209943bc893f12030c6c438890106ad4b3600480012597185c20252c980be18c418d8264a58f008c95e52c590ea263a961c7e70d3d4ace1b886ff05a14a660148009000617c430292a3252619cc2468469245624fc94c87eb10e20a4495948eb8dd6199a43ec87d11d54b0643a892ca57f00240019137091e11a4338913ea57b183c12352bb8ce211a294ac001000e186412a88c110e226340148025004e008c7dc92b91fde4af412582eb25520c5c95d9294a57b17c4306864f25771de480b52b98622090a4aac9431372255295bc605048d4ad61f583f8a51b0094014802325194ace4cb869ea5634a7446b52af8d3e4ab649f92ab9396265a954cfb906163f92953c8490db94a964e688c2a5471814307860924614a8637b8666a53f046c0a1529d9102251a94dc84f0f054a66302860f239d4a560038001063a0d5c94a8252a52f272c46052959182272c48052938c0a183c909528da51a091a948c9b911a54a3e08e8142a51b18143079012a51703dc944c97b250f26b444d528582b6057c010415d82ba0564010528382a60544010528180be09921ebc3bf07ad49fe183874582360b9239fc7450bca1cfa657ccaf069e0d041a68b74995f49fc6578343172149fe1a2835116d549f693e84df09e6464a93ed19509ce46a293dc419094e106a93cc11b24ef1c341725275845205540c55273840a08340f24f8b884210bc2158f8aa4e320b441281a1071549be02b805b043149b64158825035a15f2935c4e109e64302934c22707a9) (ReplayFast.packedGroup 6 0x8c40c153b38f960e22978c0af25e2071a9d8c283071117262d785c8a75f150c29c8ba887f300dc1fc53ad8b7616dc2ad53ab8c4e19a29d4c6bf0d7a17ba9d3c3cb02aa0cd29d2c5af10a24ccc3bf93a392f227064e189c0a74316bc11085930b894e769ce93a10382070c77b53a19e4e06f4786539f8c4e19929cecf1d1e0206fc7ba539b85561b9c15d53398c1e4ce29ccd0ab24521394910524fa1a648bc277924ea72f209c417880289b31c5c26c536fa6de2c0c57a8393159d4e562dd928126ee1d94297510fa096443c2779106a72737e476684ef1d154e4684d91eb09de474a9c7c2350aaa061a26cc12709b14e367ff8fb709de3ff29c5c5af10b2171497083d68ac7065c2648562a7130fbc34385eea6df4dbc603839517f14e1e2db8555046a217c2e8438b87920e2a9c2c2010416060a9c1c555046a174246cc90f11b14e06104821703054dfe9b8937d8452082c0f1537b823a136a9bcd37326ef014c13253758b7216ec26a53738c5e18ac42142cf847e0b3a9b8c22903054dbe1cf83ab19994db61f8811d09b14dae3e5838a9c8b217472243e190c20f829b4c3f109b14d9e30b80490c9e01dc9b2c993111725cc44553638462062a9b0c15506754d7e3138260a5530f1c11983e091bf4aa446f461d819a0a82190c61d0e020c842ef8257110a262a1c6c3c907194d761e487cb07194d6e0d081e4a6b31a1c051828aa6af211c39087f084971834186824aa69f4d3c9a853558bee193a9a9c6cb0d8e17ba9a8c23d011609f2901d351244a10a4901527ba4f611829a8c42f084648ea9a7c905111d4d3641788250f654d2e42487f0a693055c29653478402082c0c25345847a024413e492792e6249a9a1c2010416062a9a0c60f0082092239ec60d0e794cfe37a86e710854cf601d8242a67700ec12548a7921e229a99cc041048d1f5e2f485eb0fad4cde2f185e50fad4a063189280a66b04c40e4425d906a20c412e82b0a667150c2e248d3878e21ac11c83e0918b16cc4a5894f13be26b444b896301e607b428d489b90c220223a8c22510aa16bc35b83c5019a0dbc4ba897b13be26b445a88df13ba226c4d59331054203cc07a86db0dba09cc30c80470116009433985f304fa235c4698973137221fc4c288c50022177c12b81470ea207fc411818f0f6e0e32998c6b7078a033414f532f93a2274c4d3532d8d6e1a5436d532b909a0f52994c5af10aa171a993c31703194b0e2fc92c2a64b4bdc42d88428f4b1e4c3d28842a647024413d48e79396239a990c311031b00f412441898312080c0c6531f824e1372192c3c306494c7601483f700e64c6e4448920a34b0efc8d2531980520fda98bc9df11bd4c562d785c7038e4c3e4bb930d93a622aa985c233260b055c0c551578e9a455a981c8550b5e1ad424e93018dba4be6954894aa5ef1f1c3e285eea5e70f1c1f052f183ee03ca977c7c90b4620225e5ca4905662f2a975c6b70db94ba635b824f05414b962d78227234a171c970c91912fb25fc4be52df8c0a4b7601d8246a36f0f0c1a391a5844e0f628abc3c3049e1adc15081fb064d42060aa823306be062a723c7c303360dea722c6bd108527362dc83c90faa210a0f4c717024e0b920f3c1e7040207a24c7c5df261e1a7a460c61f009a101a444c9cd111121d6080845d010d03f607e92ea87770dbc1e783ba90e3012403b40fd81fa3d8496e9081234a0f9c30685f10c1e18248ca91b5085e0fdc48f892110e221d446089831112263c7228e4725be43b48db92e1233e185c8ab930ca5c3179c2f0805f24f5455e2f185e1047a08fc893915705460a1c16a8260a36f46dc2f385e50dfa4c2c97252df84761864135804704aa01d497c864c9c8f03f47b0860f232a10bc96e9081234a0f9c2f88609236a19c496f8e4725f946a607482bc9c8f18248da824300764c0c7f94e458c1246d430691b725c24ba42f2860d236e03f47b092dd210246941f3860f232a10bc2f88609236a46a497782e502c239143b4833b1c8e14bc02f86710bc24bf4121826300760a8c7f992f3224d4bbe30691b70c1e4654974830b260946a609384ed23514ba607e8f610c1e465421792dd210246941f385f10c1246d41fb891f10e2260c30691b70bc239148ab92f5047e1bfc98686170c32467c94090ec8f6b1f2c42147b18f6a209c3d852df8c1246d430692e1236d4b7601492f6a103420423b9194a103183484091b6a5b300f412150818a0a13fc2769081236246a408e92dc927f1f9434f40fd81fa4bda43cd2ad0d3503f630691b7260203f423c91a48bbb24ac48f40fd81fa18348db88790dfa46a42ee85db0112007c2f885e70bca4bbc96c891f10e224fc235855d09b54b762f385e509da4ba243cd2f101fa022430691b70be2183c8ca83e325de4b6448f892310e221e44c192dd112246940518099224e3fcc11e8673005a0a4c05b85df01d2185c96f8445233d4b661f183f7005a3fcc04a92d8a5bb19c407e860f232a0f8c044801b0c1a46dc2f8893f130611a424a9313233e185c2ef92dd047a449c8c287e7012e1a7c14a8ff2a627179c2f08445082d4b761f18089003e179c2f2899710e224fc235855d09da4b72988c5df261f265c4e58982a61b0f9c33885dea6171bf437f91a9024e455a984c6710d3503f607e85e7006a008430791950c1a)) (q (ReplayFast.packedGroup 6 0x50d6640806f01ea033c2558c8ca867129c646540d897212b4a068c80a863227448c542f8a821722a16c85907ad50ae01a8248a8534d14a13d30f03954fae42c93eaa84b033c24d542393561b72a10c4a90976323465280cf283f1ad41fe849ca83b246c4d8541b90de247aa0cd4050b91505e0fb837ca82b4edc0435413832e1ef4a08c4c90ac9503e07a80cf09523232a06cc8d2817191ca04c6b50db9501e2e3940592fa26baa01c94b112d50063139376a7ff03d49b386dca7fb4a1c45753fb8f7a1592997d32f0fe54fe6109818aa7ef17149fac7f327e7268c4bb53f1a68a4fbe94480f4a7db005c9b453eb87ae24644be85c6a7d3249c45e53c191b222fa9dfc03d2773181412453b7809e014410c53b190fe22f2945d28b26894e960ff8988a73303cc36d9367913e26c29b0c40b0a5d4cce646932d819e03d2995c03504854c8e42585950b894c76093871705cd4c66009801d02854c563f885f90fe51d461e48750855f0f3415752fd8b1a4f02978c21d25e14b8e01c92e2a5cb0f8c97e52cb8e964efa934c593277146de2a193a4a2af0f2c9b0432184760c82722c42926cd2796110931493c70f8c98e49e18696455a4efd0bf2731158e2d8856293bb214499949d390924cb249fc5f9127d27461df92e4939716c49db49c3879a4ec24ddc7c71c8918761e2861c93730efc99549ad87c64c624bfc679264525ce1f292ca92db21648db4875806221d2165c23f05950f661df83d8853f0f1414f4279847a09e213ec23d04f909fe11e827e84f708f413d45c78b5e171a200c3e50801101e1f28406864f0f0c19342578476095a12ac23b04a90a861e282a088d30f9c2344277847a09da169c23f05a50b4611f82d0859b08fc166491d877e49a21eac3bf07a90f4e1df83d287a30efc1e843f787c60fda201c3e5080510161f2840488130f9420444d187d213422b3c5b10acd126e2da849a9173247445c491b923a246a47fc91d11fd239648e88e4913f247444f41ff92fe07fa458c97f116125464bf8950927725fc4b6489d92fe2272487c97f127500464878010921b243c4864895921e2252446c90f111923be48788ee90ff25cc43f489392e6224a4abc97312ad26ae4d689aa929f26b44a74939935a24e246ec9ad11b9233e4d688ce92b7270c4ad48f5938623d24b0c9c312c124de4e189369347274c4e8496b93a625aa4acc9d312b124264e9890891e7274c47948db93a6236a4c3c9df130d220e4ef888292d3277c4b4495d93be25724a5c9df1295241e4ef890691f7277c47d475793461d5a4dac9a3136925c64d1897092cf268c4b349039346240a4a1c9b9128522464dc88909307272c4c1486f939621ba411c9e51045262e4f088229313278c411498793ba208a3abc9bb0ead177e4c385de930b26142ef49839306177a45fc98b0bbd22f64c485de83ff22f40ff48bb917607fa45cc8bf03fd22d645c81fe910722d40ff40119106004243fc87f002121ee43d801090ef21dc008487390e60042437c86f002122ae11085af0b8e25dc4e988ab032a07244e887bf0fe225d44ef890705ea0dea9f3c49f07dd0dee1e0837a86fb0f041be45658b62159228ac5b30a2914662d985188a2f16cc28b451b8b66146a24ec5b50939119e1f3846688d70f9c235446587ce11922e2c5af0b8917062d785c08b8716bc2e1526b89f649aa9e5c22727954ece1e493b287f30fac1fc52c78b724b1a1f0c3c707c14e0e2db9382a69316ec9a4536b87924daa9bdc3f126f54f961b292a8a68b0894994531f90b2469212ec67926890386070825ca6271c5c98f52b980aa4c4a723c3c11c8d23061f288c09197183c4654579807a4ae2158c3cd056112962de84a488eb16e42bc43ef87de11d219bc3cb066d0cee1e5833a867b0f2c19e44d587e213521c7c3c9071d0e261e48388870f0f241c344dd87e2137226bc3f109ad10661f684188a6316ec298452f8b7614ba296c5bb0a590cd61e5833486730f2c19c441b87da106a20bc3ed082d104e1f68412882b0fb420a44db87e2136a294c5bb0a5114ae2dd852a8ba316dc2e845818b7216022bec5b90af915ee2dc857a8aff16e42bf45e787da179a9e7c363279d4f8e30492dca6eb0fc49ba53278c1a4c9a96ac5bb25a94bd61e592f4a7c3015c13148b7916e07fa466c9c3119925964bf896491fb270c47e53df8342077a9eec25f04c2443e00985e104914106820910ea7b70a9404d8288a7b3015c06e8262a7af18bc31387aca7ab08d42aa818aa7a71a8c35385eea7a3014c02f8460855f210c15782188bcf017c318841a81bb038406e8020803300642f38246a79f0f2c3af815506714f2e2d788590b8942fe85f84e309fa13e48505101872a4f2a85fd0bf09e213b485150bfa17e141490c50ff8f92168c40344d987e21362821d0ff2202141482150ff89fa13e481e5041a79e410428290fea79f13c4276903ca79b0eac9e5c59327154f2601a93770bc2091a9e3c19503914f16278921aa7871414278921ca77f21442d993b7099225a44b589df13a625d44af93bf26654f060ca85b3276e13244b4896b13be274c454895f03924efe0f68518a77b21442a1859327424eee1108981116607229dcc8510a864e841108981038e22ce48e88b2838f072414a81c6a717089c9c553b783361f0c2648564a76b) (q (ReplayFast.packedGroup 6 0x4fd2a62c275266253141be54d38342078aa68c7550649533e23981ab0afd51f6424821d0d2a02bc9cc494da8fa2532a66c18300c603d2a65d40301e9532645981caa98f22c448554c59212238245bc8b7039150de34a9436a763011c30c93b0a98700e495d54c180720312455c595115552260ab9360a4db06b4a44926ca97f02dca58c895125106460958190a943250c43b54998c9e52469628920a76f00cc9db8020a91747cc8498505239551ee9f985c4a86b0eac6315433a61a072aa10c155030d50360d6838aa6cf178c2f68740a667183412253038486091400a92f98bc60a22974c96112f132963e3828a994309cc1c64c9b8c021d0264ac22903c932364b58976990350c498f4c7386be234a631c3d70396315e45889189883033c079422f82ae14c20f8c22f097e07c25efc6050cd107c611784bd03e12d9e43e887a95c306545704a63833a067c01041f19942329453181ef03e2089c639822f095a323435a84b9190221541598c4116ce191ca069303134a0ff498b8c9525d20a840ab8c57049a0d7ca194a6394c63282570c3a32915298e11784ad191a329442a8a6301aa310464d8ae1045603041598b6718e62f7ca0694b113624d6c48d8c63072650b264dc22f095a323453180d51882329442a82b316ce31cc5ef940d075626c448d942c94c708bc2568c8d097232046528c9b25f208ac0608a6318e650b45ef94b129414be6652822f097232042568c8d19362b845318c73292250b264dc6b510aa246448b897d12a226ac2e4849d084a1b72531c22f020e21541598b67188250341e289af134a25f498b85c925d214cc8408c56845f326c25d822e918b191c03786d926ce03da199c21906660ac245dd287117508be6529333193608bc53185a7096a12a46408c8d019e4be4408884510ae1744639853311a605e42a681e7192a029ca1083fd11894be66528c9b0952323435a84b519024ccc2d3822f14c650d41118c7310d617445b3854d0c8e325436e92f9284150d65318c9b095232340678ca50d6a12d46408b67285f191c03793fe995306849ae4c9b9936298c6508225096e32046548c41056a31cc5b38859286a4a1c4bd942e9953298c64d84ab191a033c25b8c8117be1bdc37886f919420894999947b297e212c65485a910121f2c5b38c63293250d2a5fc225285d526644b8275262e0a7aa3dc6bb019e25d44bd931712964a1c14f849d01e603d41498429051e47eaa19c7690675326e6508c9b0b2232a41619333045a2184a19848f25de51eaa19c58303ca068ca3d4c9b97be32941618a63268a25ec4d5928712ea25a442a822526662d9ca19868b0d2a32a443085a925de20244058c9b0f6e1f143e58c630336159c23194bf014e5262a5fc493297b182c3a054338db61b6435a86472865529e35b80cd12ea25ec98b928713564cc4a5380f2a977209c4178808a9731a7ca5bc895134152d63e58808a9671aa440454b18b0616a49f583ad195152be3b08842a95b1aec24d54ab8e22210a14fc6bb053d52a6116935aa94f0a4c36d54a5923225f42e454a3805a02e2a50d35b0726318aa4fc7c90b3a2022a4dc68b1011525e0948186a91b033435b9398a89f0ebca27543f87f625e449b84368d730e8c35c540f83d21602999ca6315c22d9ca4684bb096a4ccc6528c8118e6191c037886b0472503ca1f88971092252c65494210b4a32542a685d0a91b2b845b38a63043a3284a4b8ca9293612dc37c86f1286a3204a46928712f615042e1549ba9363282a4ec8370561526e6528a6316ce164c42a821d0b8e25ec9438bdf015e526694580f300de033ca19d4331901525e10e8595292a25ec9439435194a2f7c1db9428a92b1654a49c84b0b8d50e64bd89ab250e25d498b80cd0d6e4bae975861d04d603d2999c4bb194a087442b9333287252461d58bdea91f0ebca33548d8b06162440487c91935522e3df837ca91307a41c554878cfe0a1aa42c60b256922062dd8880a90721341eb87f32903268c4894939927225eaa3fc13b026a0082a3ec9610a3551862a69304a667245c4d5891912a222742549461266551ee2c28c9aa883068ca205479844e4faaa3bd4190db551d694485c8a8e7084c0c15471846a1742a37c15d067551b606a849ca8d74d9c07954698b2a50a2a33c21f0b2a4faaa32c7d50b0106460c881c8a85308840579345285225ec0fb928701e54c5629d83fd0ea71d540a7851a8d731efc0ca83c10b2a212c11085af12ea25dc483930d13460df41bd81c903961fcc3f89315011619cc37f810d0d36265c48288e7130609ec16787530d72261aa31c1550671509635a9424a8c312d42548c81191a1ad4a2fc0cf093a10a436e545d8bca0b92a2dc3d7286203ca45bd30d116d22ce45989daa8b3066c3e1837ca7fb072c9fe80f2a86b12dca1a54578c4e51560298262a7eb4fd42e354538c4e098aa28d43107ad513e42683d6a89b1824122544b834615faa24c6b50935511e03780f4a88b18c420c5443832e163c3de8566a88311b42bf5429844250a2a1bc849286e4d12a0bc7bf13a61adc13a89a5262e241ca0b829ea81f12f4531821d00de503aa1fc21d0952503c646889d0d6a26bc36e543d88da1b7e0d687d50afd1b6636f88130db150ee10f9438a86f25dc4bd89a3135650daa1cc85707ad50de3f988190db5) (ReplayFast.packedGroup 6 0x8442dc8c211a9a16340f28b1e98433b84419882b0b2252cc60bc5bb0b7216146a84c01805e15e46f74be789c23b1a5e5c50509de3bc4590d5ed1d8d2bee42b86b504462786a1183d8936321549a285ada80a1b722b0c33f1ad616dc2dd85ad0b7216f457d8c251846308460b88550d6a1b744d489af134a26c447e897d12a24c5c48d931f18020d7c1b58b4517ce309c3a689e1130e2f2c06793450ac2126a57dcafb1dda2c846db8e61820a0b0c1b2933c96430a547304afb867e1a2c247848b29de3b846db85b70b76082410885bd1cc207940e18b1f162a2bec5908859234a1ad4a0e86d6a9df16e42de836529dd508ea118916abeb52043f855f38c0e0912af8c5bb0b7257aaaf7c50509de36f46d595ed8e164dd2af5c11d09ad57a61f89312abcf00d44964d979b4a179c6cb55e580aa1052af1c84b0fed578604282c2abbf1f540d6838ca88b017ca2255dd8b5e164438f89dd27461e0aaedc8630f651ed642e87b4abb3524432655d7885617dcaeac77d04d2193aae9c12126d157460268254ab9f1ea43345583811a560aae6c625082d572e3e48474ab9317ac13255c7892a56faae2c08d016d05fe0bf816d0431570e11481deab7f0234adf55c18c2e10a40248404ab7f19c423455bd8ce60a4c9a855bb86520992adcc7cb1009539e30c94e6ab6f185c214864eab6b4a9443955b386520b92ad8c1570a5556be20f83f6ab5b20bc41395ab8e722012a84c7692a114abe0468671255e11a2a79c30f29e556a642983d513921e0a631d44f11062442456c21f18c50a364e088ac8113022414655a7821a04caad2c00f05a1568e339869eab430e5c5e8559f8f421d024e4c91b1391567616888ef117d566e42987831392246c1ec559990a60f62acbc3af17f556562f195938bda1ceaac8c8851251563e43788a0ab1b19cc34d558b8bd6179433455898ce61a7c1d1825c8d3319cc34c5587808e01daac2c101010d560e2af846aab0310a4438557f8c1e4b72abed29508d1559eaa988d7112655526c9d5671b2555ee3859368aaf31e743315577926622f2ab4c26d005255a2abac0292ad5559e1e583cd2ace0f2c1e6825f2ae7004c1235571822a21baab7c56909a9550e1e583c72a8555b604580b6aad70fdcab4c929111a01daab3c5e104c155963398982aac719e423455618bea1ddc722555f8cc21eaa62bcc570391557630b8400aa9b015420c4e13812219e42354e03811a02e21fcc60b08a20fe2700c70b0e7523964d286dc904723944114d93aab6364a6ffc60d048d37f63f38c3a9bf70f241e6954c9b7f0a1c14285e3002a091a6c9cd931c0637fc6fe83c9040e083c1e583c71c0237ec70983171b7e077c0de8abd157e2b041a4839726de1cd45684e139b2638046fd8e031bfe081c10783cb078e384c6df81df037a2af45608e19868e2a8a709ce191c0637fc6fe882d107600f495b8e130f5a1de41e483c71c2b04f49b74dfb852a0a3c6fd4e039bfa0c4c1888e191b7e141499c8e029bf73854aac8dfaaab70f341e38105057155661e483cd290d555e1ca8c64aaab022c05c555386e219cc9a8555190021cfaaa7cad715aa0e5c571554d812e0a12aa5c4290c2e012420355498a3a4db2aa3c60b08ab11541fc4dfda66637f2aa1d54306d9115e22b860307f15516385937a9bfb4d047018dfd1c3255142828dbeaa8b38641e583c7007a09243028e132a8607c41b687791bfd550e416883b2a7f55143d64dfd905a0f2c41d83c72a7e37f4aa18e1905ea0bbc6df8dff26420db4302954582f21eaaaa1d53f1bfa085410383cb078e4c9c3068dbf04920bb401a8dff06da1e840c25541806a4b3aa9fc3c9079654f617182e10bca54ee00b8248aa730f2c1e6953780a6097aa9ac3c10f7e261aa99d53318ce0e5c62d5533873a0ea4663545b8446516aa55c71529551fce3df87f2aa6308d40ab85d1104e14baa56c0d5295954be0ab8184a9c3089406794e10b9154b6060822b03c9204e067896312ba253c4ba849d1026548a9aac42b26a915f60d687d50af9535e42594d6aa5721943d740d781ae03640104081833e0674040807d004150c6a1883d8aa530654a93c7bf06f554963b3833c988308946205523844a1722a90c755029e0c9aa8fc595039554769f987f6aa37057401082d70671546635a86daa84f509c2e2551790321b5aa8ad515237e1dec93355158eee1df48e155138c862ee2a88c1c103863efaa87d50f185e1624568550f8b0e1654564550d8c862f0aa04c6452811542e34a87f6aa13058429855078f7a4fd2a82c74b0f05540e0ce81de824304940908218aa03191c21b535b83ca4d6c0cf828aa9ff117433554fd86ca060aa7dc3c903420862a7cc1a1071953460a794d0831b0c2c0c654f79212244aa4cd49907ed50b6113942c86fb1f0c0cd890706f953d60d0936aa9e71c343a054f1832e163499a466d841a4f6c1c6466b8cd6178433652eb8d6e033445488af262e4a1c4d592eaa9df4cf412282432682178c304801507de124aa76c0cf043a5256a4a94eba51203ca936c82524d922ee45d80f2a9d300c406254e7808e095aa72c2212929538e3de87f28ea350e43a854c7a98e07220acc1590669538624d94df929e25eaa6ec1610a5d536e0ab852ea9b31644a1b54d78b8a53569f987f091ff23fc41153f59096)))) (q (q (ReplayFast.packedGroup 6 0x16e41a98bb69b3716dc10482110b7236f46cd81e50ef2359c6b08589166937d608d830b05ce17941244dc79bd637f46fa8e4b1bf21f94419882b1006001c6c8803b1bd637d40038d91041208440f18dd31c2e0a446e381052575385e2db85b91c2e2b42725c0071b22389601d8dfe9bfb001cb0b93e31b2135c608a87052b3911fe01e8246800f001c23d847e963b0a3c0e180b888ff001c21f8ea1163a38947408dc70be611fc6eb802d1ae237f41fb4e25887e3a8458e80071d02371c6f58e4b0ce60a4c2f9802d1ae23bc49724b1d9d42001c23c8b1c9bfb19cc149808b005a37f258ec4771d022c747138e232be2139c7124ea988564d54a4883f6963b11dc21f95f11db22c749938e8a963b10fc23b95f11db254fc33982930be60f8c0168ea929661bec58e84e71d992c763068317163a1d0aa9fc43f0c32185c9939602a96700b41f18673052608f44c2898f1122165caaa4ea9847a00f421f85b90b7a57ec774860d062e2c743a186fb0bda26141f78891003e3aa276cced909fe57f276cc673052608f42f98e752c1a39f41f487e50dfa263a765c60d26413ade3f58e689d433a840034ea9aaaa06c40a14ea19bea57c47658ea108fe3b9499384e91de93a866fa8e852be23b2c99384ed1de923ce47983029c9711dc6eb4d719ae210846ed4e3792522254ab64e17986a16246174e15822a0b426fec5b70b72385a6c4c42f1359001ea5995ff2c4638546c495f1090a37f499380071d5213b475d4007a96657fcb118e151b1219c404695f1090a37f4003843f0be616dc2dc953f1c2f24a44918895133602e434f81b11ad537f621f8833105620e49938e8b0af239043d68779100a37f472940098c32011c1358254800f00b400393391ce1001e0168d890ce20024003843f0be657c4242960d1cea4c9c74586fd131e1f9c7294d89ac52362401693411d0936267258d891c2e3adcb14808d07ce3b6448f8929112a00f47508109023621bc11f8e369db358a4af8803d264e09249a085f12a7e3a12750c143036202e2725d629087e085c415820910723a84029817702ea4bcc3d98ed91c960cec657877d03e13a8601995f11d9605dc76c8107010e11442708e849c2f16ec2de8049008e3a842f38e16ac530c5c419882b0b6e16e44029627827a16aa70ad6232bfe10fc419882b0412084441c96271cc600f496885791dea392c3d692f305f21de40f8830b07163852ab4c42f2ad1589ea598485052a57fcaf8803d25a2394c72b84ed1cd1589614a8e52ac47122ca5956219d9a1de4721561f8cfe0a2ab0ec31d1c0d585e01e892caa7f10fc41588392a7e586c1fb9617083a4eb2b0dc42b07ed5866113885907b24b849e556179cf23b742768ebea96352c41fb55ffa966377caff84851bae00b421f85f708420fdc2458df5011a248c4cd85b70b72585c0d885ab0fb25862b0bc48b1bea375c016843f0bee10841fb8929112a585c05c55ffa96657fca598ddf1bb610fc05385b7041208442dc85f7005a35c41fb848b1bea586c3ec81df0b55586e491899b0bee58661ab9617852a374a6b8c5bb0b7a1074217841500aa35c2affc4851bad52cea5995ff1bd637e4b02d60509fe375ab0ac5bb0b7a186430b8dc30bce376ab02cdf92c0a13d46f35613962216246975605ac0a13a46f156058b7616e49ba84d70bca580600b8560abff52ccaff96052c0257c4b0984df09ea3b32b09cedd09d23afab08c0eb01da4e92224c5bb0b7a1122b07c0cf044a51d6a3a80f4ac1b16ec2de86190c2e582e70385e71cd958262f58412ac0f57c473a5605814e00f449684929c1b16ec2de8e0d0bce3a52b01c5bb0b7a38742f38ea4abff52ccaff4ed5820e13126c1cd830c1e3b52affcee92be23b0c05395ff092658042718ed0ac0320ac41c844d275a05e43d655ffabfe121c73e55ffabe257f62768ec2abf716ec2de86190c2e57e670885e71d3152ce99394b2abef19fc35654ef90aa14cca3b54b3abda37ac6f184e709be375c6f39423aa8e52ca778c7eb1ba53b86386811b061e0b9a76ac45125693b1e026861f08092f2e9d18786887f10fc5e54b218bc60a2a22ac04710dd10fe24284551d8e10fc77884e91dc11156af882170b7608242dc84d726ea005c2f292b508a211340c2443f9642182c21f8ed508aa508ca59d3810f4211349d654238c163a7601f8561889a4ad221fc60b0ac2085c10485330a1e3a7421f8185007e10e495a443f8b7616f402a843f082946962f684dc9ddb0d7c9794eb38fd6070c5684e818b7216f46f7c0a30d0e0fba6dbc70d05cd35ae3ec85aa81a7006c06240d181a2034c4374d518c1a4cea600c5bb0b7257a258ec8331056202214fc0d5053d15862b085b70b7616e46008ee1163a35346a895f11d8e157c2738eb308ee3a026a8c217041237bc0c393810a06140477895471d012c7677088331056164460b8b1d1843123c4044b1d8b763b842c285b90b262c74104821103c930062428bcb9d022f2c6f795f11d8e13b49938ef088931124af24be7844216b42e345618ac230042428e8117ce2f2c6f74be782f257c45f38ed498031b447708c21091e122423e8eed1d023acc2fd8c010ce235442c88697133e249c1fb85410a023b540bc8dee9aa316dc2dd85b91a9a157c28084ff1d8e37bcaa28ef098433b842db85bb0412) (q (ReplayFast.packedGroup 6 0x539498781ce9157212c45556ab971e0d245b956a996e60d045b256a7a37e3d9c217919aad4b0dac33556a390a25a02b50c1ad071d5a7e02f8262a6374c6c03d49478c3200244a3864cad3b0f54b4dc9c90f0d3e2e3a695389f033e747c58f809f273e4c7d584211f115a663949264ad2f429cb1990d681a7004c0695689844e5a22b4ac54d29b55a4e5a19693168124e649c85c8ad270ff45a2569184425a02b47c3fd0a355a363a68782ad1710a42179208923b4f2c970891cad132164a52891cad0f1de492f568588b6172c2625683803e0312b40c54717972f2c2e4567f8e9a1e1ab3dc0292cf559f622580552b9959ee03a931b135959e69d185c8acef06841c55675938226a236bc9ab0dad59ce4938d8897f759cc1d4839117f559ce5f8839d181159c659f8b4f072e2cf2059c893016559be3948725187559b608f82e4acd700a421780470012384403a56698456077ab33cb9307422de2b32c29b0011598e02a8416acc31bfc08682d0abb357641fb565f8ce2471ab2ecb93076e2aaab2dc1bd154559661b88b3cacaf0434acf5655969e2a8c1d78b3eac37006c1444d7187d235c2754c5f71d51574eaf695d2aacf0a54ab352e58bf64b9258ec08b16395776016961aab5f00b4ad75539908e5772a83c5872a0d542e424950aaa3f0884a8f54178742505a965c53d259522ae1ce88aaa6f354e49bc562d824658b2afdc5892bf51ed61e487b4abaf1864aeb4c178b22305ab29c5fb06ad554e1489552a9fb08cca7e5469876e51a29f5c22527d5504e2c694128ac716342b149dd8b5e2772b26c2932c99550e1889542aca30eaca1d54e784d6539aa98c54d2a6154a61d19528a89f087ca275461846a5182a20c5a12881270e3e989c292ff08f44bf491d90b22472b27c035256d4f9643093e49b1317dc6c4564d811619cc13d564b80d6050aa6ec76929b95926300879d08be4eaab23c6210c46210aaeec5432bb959163a68324ac87171ca6f849cac83017420a563f8416080c0f0563d8d020fbab1dc5a109b558e63148416ac6f20fc41b85bb02be14bcb1ac059043158ce27f8505219d58c61ae8260ac5f186412a510b885e108c8855543a64e4c843029542a4df4dcc9378264ac5b0844107962ba9560b9aae4c53d2b9158a61c8839515b9517e35a80cf1232245c44e89511356517c07a46c58d8a17baa1ac22110b250d24e8c85913a1588e34a88490db5588606786b50939585611c886b0ba1583604b828aac17216c3d556038f960b541c5820b0669580611692f2abff1ad44d855fd86d2061a989c4e509fa13ec9898e8aabf7065c11081caab932144a82559f8dfe0b3aac2d479177555960299547820e00d404353819c16085c1048186a6eb0d7c0c35313abda39d2968ce4b022d25764ae89bca51718349454ef58b7616e49ba84d70bca005c95a4e4ba5a2551c72581290b7616e498993810a0a4e4c77a8e1ca70316ec2dc8e071cea3bd626b9375002e00742f585e51dea0922989c2170b7620e42dc93811c0e39d41f8931309ae4dd419c801d2b914e0609482170b7620e42dc8505272638741f8931326ea4e0419c85eb26ed54fe306953eaa8f4b4427784f11d16392e306945d1c9654fe1898244a9671834189959ea8bb18349aac035048d4b4696885e526ea182c242945ca5a3121409492d126aa508ca2ed45d29233ba42788ec2a8bb140c2758ecca6ab4b442dd85b92c02135a968d2d12bda4d5477484fd1da14d5628184f71db94b4696884f709d63afa968cec309ca3b4275bc02710e13a8640285aa9c4f007c1f74e0d8c6a045c7068eb71d41383608b8e271c1a158630780410ac14a2e18982489db3085c10481849d4316ec2de960a9cbb10742ad432986520db2713c4fd09ca3a826e3c4451b8d382e18995409c1300c4ac2449186520b9400e95ba887718d408b86170c323b64b0186110922383472e960d08763824713928b09e2382a945d3410b7616e426b801d1deb0d6c132443b8b7616f421d84129de30c4c9a04ed98c2e3974b0681290c321244a118e0c9cbb185c30c8e5d1d6f14142778ea1ac0657b47054d979246266c34b44918c2e18646cb96032bda124470584e12c19365e31a84fd022d124630b86190c6a57b470584e509be001cafd84911b2d389e31a8117042e082471394969c1716ec2de8e0b0bce3a4272ec635022d389e31a81171c4e392e09493809c4f389c600861708923a440bb96150c2e186427784f12c1a551cb014e279c4e085c41c83390c2e1864308938108924ddc7044e278c6a385e09481169b2f16ec2de8d969c234a5c4434dfd812e0a226e3c5bb0b7a57925dbcde32bd2372208bc117091a2eda6cdc425084239e25dbc117000e2edc6c84cc5844a4a2a5dbd3271b7a57c46d5848509da36822afc23d0be6559208bc833105637f44048dc71bfa045c01e92d10abe3bd475b8ee88abf157c3f287e91cc5157e77287e71cb9045e6e3803d1bfa001c21f882b10724b442bc87ad0abe36cc7728ee91c921de461d8bb725ba178c08b8e27052239725dbce49042e20e419d8e11198a0c7471a818d82360c2ca2e818c8abf20ac41c803d25a215e43d6843f0b6e366c5db95f10abe58842c28d668abf157c274847d1d752ede104857910564bcc01e92d10b72358468195f12c422edc2748e4e976f) (ReplayFast.packedGroup 6 0x5f7c28284ef1f355f7e7c484f11efd5f769738468afb70c540c257d98c4217fc33357d796fe0e5455957d58a723472be9c22f0ab556ae4188829100a56ac39893a8ad575aac5df574dae9a14fc2a38ba8afa34ebc5cf57cfa1da46cc1358f60af9b2e14b448b9aaf972e6c2c98aacaf932e7c2a18b9aaf8f17cc2fd9224af8b4a0c0c5531b935a00a498d471784625ec2093c717024d5f0e11897c189725ec2a5cc6730526022ca5c80b6af735ee457f57bf86922742bdad7b515f22ff41cf8cc6af7b20c44148808af7721542d657b999920e7c60157b78aa24c12bdad7b507560e545f957b595860e4c57757b38ab64d0abd8c1830312055c2ad57af8242135abced79d159a0e4c57957adad92190c2d654c98c861b7241ec83f107a5322860d0c109da4292bd5c83110520c4c40357a990ae0f62bd3c8570db55b1eb639405a80a1b62bd2d4a5263d5e8e211901aa8ef2154a3b542d844e21642e492e128595cceb998af107262b2abd0c829106e5e7e39a87acaf3b0eac1ca8bf6ae670eac1ca8bf487db4eccb99936a87d70fb41f58460af375e6c1cb83af15e15e6e6728395165d5e664188829100a56ac3989352aee75dcc1cb83af15e95dce59a839519d559e641b9772ab93214429e96792b915e5e0988302af2b5914bc9c1f506f55e4638f85430b22535abc7c58309254fce9f99356af1b29f41da8a56af17013412b578987360e7458248b3876a22cabc3c54d030d5e162469614af07089c2e447ed93461fb25e5c8510e9614f45e554898aa25222093c12709b55e062ce8802aeff04f49b8573f85aa5cfc1c5577d8e9a0d24b4e56bd809a5af2bbdc84b2c855de611296a2aeef5ddc1d483af14395dde51583a714c910462088060aeeb5bf469a577389425a5270ac6ff1c29467e8cf91b308424652bb8c39b198d51ee2ca947a927324e421b576f90a60f52bb6caff19920e8c684576b872e2bbabb4c62908355d9e418882929662012bb2cc6b18b2272c6365755aeaa31c4665839b1601341642888531a095a76429969c81b303640304cbd8e961d3465e5763990631f42c38c7aaec35d8421584311ed55d868e7842d1eed5d7e8f791cb085e3dcabaec6290825454e17891588f13463483b82f522a50fc61f88788aeb70e441d383a915ed442630c9108ae8b214c42b8d3299ff33fc29c9744aeb314ec59157578a8e14f46775755aeaa2b7c1ca8c60aeab0e9c1c88af2aea7190c7d1923da47a108c915473d8e1a1cf2ba8c0950126086202cc059082d480e3a583fd2406146aba7c2c729a15d365dd853b17595d2e04f8218ae935014b6357478aa2536ab1bc829106e1534b4a96370ba15d1629b8cf699ff33fc2a28ceeac6f18a4b1b5737a5065cdc01056ad84425ab2ba1c5472df95d0616a936b2e7f082c19c573d885e3c2aa8fc19703fd22ce3de858f032e22ca987c595261e547ab9dd6750f0959de01d92ba85bb0b74b3b5739874e53c2b66c3fd0b92537ca365637ad9a58dab9bc13703055c661ad9718ad7f0d3cb5f49b9843e0ebc4dc89c92e4d1b3e2f585ed0d9d22ce0e488b326ad503616e940cae6b5cd455d8395179d5cd61d38391157d5cce0d48288adeb165cb7a56fd908e0884b7e4d71847e35c2b98c19507364cd2b97c67b0d595cb616a838aae574e8c3c256fd876a165439096fd0b89262e4188829100925ae4e787f08d9325ac4c546c58d921b12b94cacd075e30e2b93c8470e3e1e0ab92c3b515815c4eb898c0b0a72304ab91c31310095c862d58492ae3f14b4294815f082d0fc61f883ed0a515c764a8941eae370d24b3f571985b2518ab8bc7c303361592b8ad715186614ec61357158a8e14fc61157138a6e1514613494d819e2532408c6430c922d2a3c4d2850a5d1e163c488110f0958deb318413082e54bc00e963703a6050ab88c1a309b55c3e41488370e6e0da43d6570d82ae154c297570b83460782b84c3970f7e5c1e38f87f0ae0b088451057038b3e15fab80c7290262141ab7fc74d2cfe0b1cb4089bd03da23ecb22569190a25a42b7ec97912ee27044d18783102e4d5a0adc52f02b614a2b7dd3690b015be669b872519055bde06a894d829e2532b7ac7f111660722b79c72903e15bc6a9a88a8addf0eb4b44547ba8f61fcab6bc7212dad25361fe875512995bb68859102add70ebc56556e98c1e183491a56e78b46512ab72c89d12155b8e42885c8adc30b5497a416182c20cf2b6fc5930b855ab61da96acabc751ecaf156dd829e1462a85c3b12a1554762ca94e5076a5472a85c7212a154eee9dd85c6adb70d843d6530fa61e1712b6cc851177d5b5e3f788170f0523fe1e1875511fe5482b6ac84b0b2217124a6c94d09395b4e2ca83af1239056e0ad84daa15b428c856842121915b4616a936aad9f01d4444c88910e55b360098416ad9715fc23a81a726d15b2642a85c8ad8f21542e056c58b3a15fa901c1fb09393e069018f80ad8710bc79f56c18fd61f9c8de56bf874e2472b5ec61f08115aee0d681a509b55ae60b0833aad6f152c3d95145a29e44fc2109144a47f3ea49188423247d574630f95d0ad6b23ec1934e119c220022b59c21f075e26e2b58c96b1225532609084da83d7065ca6494e2839f1ea433541cd839a07ac0e755ab906220a4ad556af82624ef2a85c59529ca4fcca8556ad8b2a))) (q (ReplayFast.packedGroup 6 0x4d863ae854f26c127264e48780b16f265cac658b58c021ceac59c36b0581069e0d38020b1630da40c458af90b60da43d75465835a51923e8c7cd0fa217ba95ac03f256962b601d80c4b15713fc76758a9805a625c97383f6b14f147474646e38dc6210ac52c5b30b5e337c61183a11aad628e431875d0f5562862d885af0b42169c692589f85360af2c4ec51d09a9625e2da85b1312d626e00e936888cb16d42d8867108c955762da85b32ab962663088666b12f02342335895823a0082c49c0490805066696f8dba811f2414047827d033221bac48c705059d01f603e9362b11f19c42355569808e55a2c46c6b50b262f9ac45c76d0e3e1cfc92e58898aa601ea974d6c925d2146a471c0d511c550aea1585e128a9621e01a8053010d621639687330d89620e1e5875f1085620602f9880a27b196c32a85eea26b1d743d64f41a26a44f42148f40a033403c80c8421204d62063188416b0ff30545e98721182561f63b2852eadf352ac17154c7ade65be2570c195298e2b82b79c71f2de51c3e389870f108561ee3b088430e2614c2c3cc62704c961de3848707108561d610e83b7015e072ac39c60d0e8561c611183ad07ad511e1119446a9ab212c2c887290f7e53542e0586f8d76093c30e57a590b25e92c36c91912fa548ac35c23510be4bd42a692d50ba2167409358698bfe198ac33d30d12260f42bd2c2272f4961963ad87590bdd618e43383672c014f4e43193d30eb21cb43d65431844650c2a95c155046a1d7c9e78363030e3b84a9558618446033c42b86b527fd617e1b4866ab0bb0d8c8ab585b8cc2576aa18d43101e90b261648324b0af1964c2b560b8f921f14417854f2c161ccc0ad840d25ed616642a9522b0af197c97b585590b6200ac29c75d04720dac0ab94db28c2061c0199851888a5f5ac27c84f2a4625e44bd89c113561dfcc26c81d0db901ee3ae852e80f301ec0008078b0971adc066942e8c07180c95a41418282030c0f358498e4a1c7c641584797fa0d4c609584588265d74c21c62d10856106b238662b06f1c94c1b582daa6660b2c1fc60f2569480e29f9202b07b21942ab85d0b077139c27f9252b07304ec09a83cd01ba08640cf947eb06f07c43948bc2b02b190c5b254c9897a60542d3983329925852c1ad359056160ce25d82c2a93b527419e58318d6e52b2c17c22307ad60b667c839119ad60ae111885728be0f5a46fc6b70542237ca5654c991a605e40f354ad909e5322471c6bb295a238c15048238b6a0f1435d88230541480e35a884f0c861b744d489af12c2480ac14d43101e559d63219674b04f05540c15825a39247a42178f70a8a348ac275921ca407254490140ef8446514407755938c0e564c35658238e161352b8ed71d135d60862f58662b03f190c3c35801b00248cac0ed81d17a62ff41d48c14b03b606c63383ad1905606e1d283b319f160663a5853f2d1d605e2f085e90d5959d6b3a86dcb02b12ec06080c3058621acbc98242b02708340f155a1979e56845f057d780aa021ab4dd69b07b107ae10e83b7015e07aabc9c3652c01197648a891111fa241cbc983248caf195c32e92f6af5b213cbd657d584660f82a52c853044e4c7c2a394a4ad4b196c32a92f6853f0a7ca5688e392a2238aabcd6a505852f9e42a8be68c431884abc579b96f62ab41ca8b84aedb5e6cbb657d197622ef42c78ab0955f164c55757198c8e1b62040c231027a02040ef5675acea1dfaaeec5f72bb956be2fd95aea5971614965473d861a1cf2682c84f1a095b163e496c4a81b1f54a0656e98c125ba2a36c6bb28d95b9e3b1971885bb1f3c16e56b98f925b9ab4fc7692d715676318969eab1308fcace527b85225622199c3cd06650fae1f5927a9fe33fdc7f884211fdd3486bea8d2f0a6a3482bddc6cd0d820aea65ad7bb2d9132aebeb8cb506960d4c655574dae9a5f4265accb5068e33dab1cc4a12c71604632286491a5a349c2c48b0eb01f21442e24e379c6e0fdabeac5432fa960360b48218b01721645c8580993be42fc27d84e121895f8602997e0b00f02842b981ae846f041c11b58059ffe13b4803580389e24032c00d25309de435a11bc6e9046d5fb6bf697ff868e0d4c66057fd961a1514596511b827a446a315c62b04c1501e42a94070db55f5e5c28b9f06922db2bd3d7a72f515c8e16a93b2a2374d1cb344717afae2e3a11bc7172e4608dc00c911aaff71884bfcc6050ccd5fde607947917f95fd69c58b9aafe72ff44e88c0eafb32e144e88b9a9e5f3d1c1348f2e9df33c3c1348ef8af332cfc5a683491675446ebcc82ba9e77446c7d482691e75446e136826722355ee67b390ef233659ac8df5723906220a4b9157ab9eae439c1359188ae675cccbdc575faec25d7a38bc4bd0e2d5e865c68ab107562d2238bc4b92fb25eacbd086090e2d5fc65c28b4107562ab2bf7ceff085e3fbabf6cd07069632b2bf5cb8d16e20d245dd57e9844e5fa238bc247007a1c5abf4c22115555eae24597aa9e0b3c142108f0ea48310bc2119240af4f5074bd355638122558abf3d79d18095f9627f84e71f352abe2c28aae846f08dc1f0507fa0f24224276907eafc70d4c1a58be2afc318ac131566b84d659aa8d7d7e10a0a13bc8d757e1a33a13c48c957df8b3e06ba7a8c6fd0dfe3d42792d7df1e3e3c942768f2cafbf) (q (ReplayFast.packedGroup 6 0x43cacc1c86528e166062fd89acb2ff17ec149869b25f626b2cbec82f104a1eba9eac15506c64f52bc5c61f2f1565ee25c82c2b2f34334277924ab2ef20bc40259758b0a2772c04c533301153ae11280f2991b0894a7585c68b8b1654110884b0a6a504c64685c4a7ff213c06786b50c8a4ffacb9c225280d65c6119835f07c165be1b288d28fe71a543f9596d84024bcacb5c22d07c165a61af92a8b2cf1ad4a3b5965819e1ad4a3e596392f64a1c6205961852a3102cafc1310e525bd2bd6c5472f5913364378149099a1462c1ec1570aa214aa98ac2353079204e1fe93150a76204acaed24d09de433a902c42924092036072880c92d71ef4a0988470e3e25a44b5595b833a04e40f159598e261352330c6610a9e628acabc22929f55d6e1d7954eaaaf553cbad9556ae1708a4b8557c9af9215042a28bbaabfb055c2a995fcafa31f2426d4aaf955e5f42caac8430ae26412ca9d085233213bc8d659518e6e1ec2ca7c62d0ed255320f6c74d03d9653696b81e0b2972ab44558b7ab2932dec4788ba0a84f164ca135947844216249dd59458a8e192449c53f58b2a08849fa594381420fbaca0c62d0eba5532c9fc67b0cfa210ac9ed6d3143164ee3858742b2730eac51559378a862d8ac9ac85b0f654b1e2cf92c6b267216c3a159318e16136ac97c83710521ecac96c72d0e6617bab43d68724b560fe433983eb25708a4c1c8186a917522cc95908b09f2426ac95c4fb09fa474ac94c3b5199d2eb62a18535175956e643095b8b24f138c8ce525fa15613d485250cba4be432c27c90d8a4bf13ec282925eb24b183418b87428a5b1d742965921b242649cc928313236613ec842592789f214148645925a1ae13ec92e592186220c5cc905923805e0fdac90d1b309f24702c8fc6ff05a16476016991b8bee1864aec4a3194660d2451855a586e2569413e591982ae1d742a9852cb1df065cc775917819e14eca0f94df30b1645611085890b8d31361a58c4caa035b244bc89372a015b8e11296e2b227055434e4e358dfe0bbc71a41618ed20582c88c569024d643e1199826adff190cb7f55d58c325752c86c04732194c863029320b21b099c03b590b85365932c84c49f3101641ec5f82c0b20b1c3c26d59038bd6179433159018dee19aac7fc627254163f63058742b1f31c2c2b484dab06f0bacc1b551f819e087c1df85b52f522bec48c951f31f161763af985cb1f714e43c358f9922e26ac48c8951113a215c11195190d6a033c2f9849b01e619c405780a90d3e4ab4c4758f78b262742c7ad52b31e70b549e7581f8e9614fcc0f543b872a50eac78c2910d3e4aac12e41cb832a0e8c0e558bf90ce62fac77c2210b124ca46468564aa9f553cbad978915d963b608484dab1d710bcb3d58e9914a04caa57c5bb295d6256a5582e883df0aa413140f780666252078c0f103de03dac26c84f122a245c4e089ab309a1e1ab7fc54710aa5bfac73c207042a06124acc20b0715142e2e2850b12b225daa65c223019e532cb1045678b8e32342b358e5902e0deac71c7cb113563862f085eb0e85586e130825f0bd2586ac6fc3b3286d63764339600b1b750149a256b9a3fe0a4c89948f1873a23c2241c1a32d72168c977848303c963660378f9cb1af16a4405574b850a026cba558af8f922022c48c353263d0b3637f8371059960fe1b097e18ebe1eca2d6c8550b5a6162bcac855294e61628d7c56b09a941fe8d7907eadef1c7c5b456b5824e5422b40c115312158b68188779206957e641b97e1067556d62fd85f70bfa499aab0c5e90bc6198aa48d4dd2b3a5a7aa11c75f06714a96ada82549deb0f1c1e682b9857612fc15c4ee9805606f405c4ee58c321932768c3c907960c1c1704ec38066592c0e992d69d3305541e588431d32455a757c15507961da4b4f88431d330cf41ad83832c5939f635d96f683db151c42886490696093cb3f9681137a07b4b5a4e498e6a62ba71ac619063a09a4327898d252e239c12b800d059d37ae01e92b690e737ac08b88731cfa63642778e351dd1391611e808b10dd37ae95e88731cfa636477483172bda37ac2778ec29c6b57b47614873808221cc21f8db3889e60fa6c1c041307d21ce0208d83091236cc31a811700565e542438ee50be610ec23b8eaf0ce202341f385bb0b7216f4afc8e451d32383421c823b0826105443980110bd6007495288bf09ba539cc6b8ec306363ba43828e35061a0b92722c4891b6618d408b802b1c2e121c7728e451da21134a118ef5292139169a08635022e17cc722826b1c953916ab08e451dd21df41898e48b1b3141427698d91bd552fea5f89acabf316ec2de8047009257e2c6cd5f11d855e56087810d2f29635e37f86fd2f2b38d46008ec2abc7212caf15173a2e641d4276906aa2e71414277917291e30d1416387bf0e425e5447882feb1ab08b40f1579591f6241cbca58d38b2a0884a6b5517aa2e1fba970d85925c25ea2c29c58b1395152e2a59852b1a3033445d58cf8dee1eca365c3cd0d96210aa13c221284d06ae3128412834f06ac0d358cd82ae632e1148184b193396c72885011ba15dbe186838a9d8b139c76254818fe25204bb758c7869226e2c62c35911a563060d6946509b26302c61c1ad31831f541c558bf86d64aa2c5ec9db12360f5ac5dcec909de3a0ac5cc6252a99) (ReplayFast.packedGroup 6 0x20cc41585b7042216e464b8d0119c26774b0082dd339169162c182090422078caf881e5091239d427f93271d99690e2db85bb0b72355c2648d5e952b164454a4c218b06082410881e5106620ac6105a419b96045c3d48de69c1b011c0248e0cb47f1bf437f8e75180238bad1ec543274151561b1875f30ba1ecc313945504c6062493a9318900f136c38587c5100d66ce19d833d06b60b9acd3c5e1082d65b639485970fe15daebb58af8adbb1d54b6e573f86b265b4b9f8339104a66ca9a5c84b334e4d2a377c8673366508a371c6ef0dc51aae35286ab30c9603604f817b30191cde39b872f0bdd4376aa5826d21b968ee0d687d52bbe0e2cd1181e928c952560579494b473223caaa56ff868a5bfad1bd0c724d64292d1ac8550db968ce06693f0b437163cd0d52adab464ab47095875a61a61d280dc41f203568c69418184b45f18043a15a2d98f214d463e563580ba58d2d15c65f0cb217ba0f5c58f03d55cb60d687d52e5968a60d687d50afa13641c55a278ab2616aa2dc0af28b568969db81e0b447028c3438288b4430684d0f432583ee07ec1925a1f8452078acfac229270a077a9b9c24d26e6189c968579181c60082a10c35b28414f861d59478871f0894bc842ad871e086415693e0817f1efccfa40bb8452082c0ef80bb017e4a0ad0ed6bb26d5686e0cb93fb2d625acad0cc1970442159a9f8c22527e155deabb8404b42f189c312806100413abe1088eaeb42b255c4cf5a138f922012d08c83710521eb2d07c5ef1376198a329c53528591946a9d8db68ba7194c2e98650b257009c03b58438c52610a044d2972c5e21bc14d808880330064c95592d803264b207bc01901ed1f4600c87d0834f00640d34a638032298ac2bc01930ad582e00c960aad4b0064b5253d380324f4ac32c01930c960e600c9838a8df0064a3758858032621232bc0190cad44f600c913caf8b0064be2408180320202ad5c0192b555cde00c97368d8b006436240d78032035aa8dc0192a3551fe00c947ea6a700649a953b780324eda9ecc01927b14ea600c93a8a64b006499252f780324bda0aec01902b94a0e00c9282a50b00649424021803200822f7c0190bdd0c9648a891111fa241c1925a0d8c8a6132d05c5fb13c550d62c49434b413043437f9588b31b083ccc6547b844251ea4acc22112b1679e42699e6b3c70ebccf1573184425cc23f9c3a10fe55de63a69778aaaf0f3caab42cd85e60b32c0fc84f303d4b8611392e08593051c1645447819e511a310c6010c4158de11a96369cfb14ec73e578390b25e0a8d7c713235d5c0e3e49702b21f0d7cc87407d82a601f2a95c5572a553b4608d8ed081bb006406e56d7908e5b5a9ddc221277551ee425947aac6f59e4b1b46bb8a761aeaa8ec84b2a3923fe2d988feae132134b8455d38e16574abc4c3912f115ce610f9738ae37214cb8d5a07b17e07c2a46c855291968163cf8740a93f217ca4f5a03868e274243bc99b10ed68061109328b3ff041406259fd8f92226acfdc91707b167e60aa833cb1e319e4c7859f7805a5552cfac19532bd67ce32286dcb113055cc4459f18a865b52cf7c0cf2861278632389e0b37b088c42b99bcb3db088cbd459eb86a619144f059e98b1a272acf3c397305d53be35a94eeb3cb1f2440359e38b1e6642cf0c86925e5639637b8664864b639419242b78aa60ada3f9c8490fe5677e1b292f28fef0dac1b2873e856f1d74a6d815704660adc1b5930b030e00ccbeb47f58fee203c3fa59dd86b25802cb6c82f104e65b41c559db90a259facecc51d2889675e35a89e085770a8c15d59d58f1a1e644214d978bae365ace9cd31161a163c69259d1a88a653eca79156b39f140427791aaabf31b0cafc59cd906e20a43d559798eb618ca4efd0bf13be6024cbc5813840a604a01bc037010d57d642695f507a5672e2ca89d0b39349fc1c54f9b84d641023e9c0190f9e1f4c89e4f519ea23d543828f9ab38f00a497259c589ea13cc26f9220b38716342cb85931abd67061d18c7494f3088410f821d14f1278642b89e0b37f66fc7b58429239d66fe21184211eed66f6a2f97a8b307155ccc156ed86d665aaa46c2252919442e214918ea1fb5bb4885842921f9557e431955eb3773d6c2108f64b373108c21791a2b1eb155cc7a58718eaa61c2cdbc38d05d1660e2d29982b36b129426257318b265cc2bcfc85b2f3d66ce10192f2b36320c44035143885e450a631c3bf032e318acd7c4c9335b14640fa93fab35721442e059a9905e201acd3c9d912fa1702cd2c5cb092522264448076b0e31324b6e50dda1ba56da7c6cf831f1a10847d157798c920d2cbbc586d818e03ca5f3c6b717cd5e561129794a7df08949f756cd909661b4c3846bb8d765b32cd1c349294966861a996d2b33f21a4b0053c787464f1accec3870712080441292f28fdb1fb44bb521b8f96201a272c4e52435666e26f90a0b3330ebca3c59978452077cccac20b030d664e11493dea3d747ac27091d2b28f065cca34c5798ae60bacc8c7bd109a1fc2a7bd4f72a51663e05788acb31b0844421598b8de20b0a973d2e72b7d66260d08386b30f658cc2c58b792fe2414c5b51d7a3ae10848f7575b8b6616c42685557aeb6555acc2c4b50b554c3e368849509892566425930e866f0b5419b8335105e25627e8cfd1052a))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac21d87af02ee1eb42de85bb2bca021422483e30112085c2dc845f1802135c26a83390212007c37d85ed28020fbc1678df93482376c5db8dc31bbe372c11f831d009a3644acf802d0a1d0b3e2de85bb1066579422483e3011200bc2828ea51c9e38ec70e8ebb1b9608fc18e804d1b7a0b3c287c08d16cd117e2248ecd0a0a378a21dc76d010a1124af6845f087e4b4421d85f7022e00bc2778e4304d2526222fd5ed011216ec2dc879d1d7e117c63c84c918f50216499844910fe107c042850f08920fcc61095ed1af1338637b985e984320cc22e844907e602242db85bb1842378c6bc8d2119c268b2610c44907e64c4a52ec6f729fd24ce22483f32626045a43fc2dd10e621fc499848d1b4924ce6e3883290ff24cc053887e926720cc2de967d08920fcc6bc84e11b5502160428533011216ec2de8c8508be16ec2de85b71a76150c69f4085810a112420f85b70b76348441982dd10e6123422e887f88920fcc6bc84e1262657b4a9640858892107c2998833011216dc2dd845f18f232440428a5d126612dc649445f85ba21cc10b85b7041220e42dc8e4906d216ac09e8186889369644198107184239e46e58da11066116c2248e6d08be21fc7459a3f05ba21cc2db85bd098a621c23c848b0da2381c7388e850476187c2fc86711306265cb129308997717ac2f28666926720cc03182dd1265308643f8d789267033c9f848ed8c3e260a43fda5910fe372c6d0487fabda696473a88330112085c2db85bb107216f443f8e791842375c003967d0c0239b42878dd329e605d4b0e83391c5e390447694011266381c740831d0a8232ea6e9da591cf257b473a85bd106659f4736850f011216dc2dd8ce11922374c2a09a2c9ba711744194ce185ba21cc2db85b90e6a589a610c87f02524e04419487fb4b233846108007005621fa670c08d0116388a43fd5ed34b239d40878833089239b461092d1009a0604720843f04d208ec12683e910fe2324bc5831d19c238ba6d5d5ed1d21363638282d09afb17943324bb78b7616e45db4d79a62635e47458df909c257c47664d79a62613e427196071bad20ce41982170412060c6f58e169aeb0d4cbb94ce1861a54ea419da491ba6372c6ba8dcb19c220cc08b843f34920224104821106263bc496881df1b42394c7068d7899c3372c419811719c213bc6be95ed0a0a3632670c2dd10e611e44198117087e69240448209042213bc67083132bda4b446d581df1cae383613581bd15493386419843f1c1a045c01783e31c9657bc282823b1d7633846c4808d2835374e16e848b10e5372e16e848d10e520ce96f92bd0626692416e8873106620ac2db8209042216e40ef848b1d41372622c866a9aeb082410881df05ba21cc419882b0b6e16e47504c178bd61d0222fc3e307ca39b2044c089182e117caf68c011c751946306865088bf305c175933308be692417593412725305e2dc85bb08be69246ba95e9182d35d60448e2d05fa372260bcc1705fa13c472b4c1785d6117cd2493411bae13b46f1445fb4a20bac22f8e4f1c7a0bf46e593bf022d210600f828a88bf69440448e290e1a0bac41c821708be4b44126833b05ca005c967445f842e0824420845f030d21063009a51011238a438682eb108220cc10b882b042220e44618ee1349e0cea044da5101120bcc1788d75182e4c9c6e54d759bf2695c70b4c17822e1e7c60b8117042e08249908e0b03090226162823f34a20bac4198217041208446e98129021a0bd471e838b1cd257b47058e571aea1c140138ed9087e4b440c28e0b1aea011c135843b05ba21ccaf68e5707d21e849d694b32aa210742f68e6300ee221c2af80891c3d3b66af6860d025216dc41c879f0492004cd268ed908b25f4a76cce0b1db1696616e848510e5695e9908e4e9ba7694471e8dd32642045a5d6cbad1775694617592bd34a1695617592bcb4a7004c1315a51a5a2045c17b82fb1cd2045c17682f705d6093419f8e2d2a77183441c821706761c34a9d82e4b49f53cc9b985ef071a1e741419454ad0300cc0a1561d9c82085c41c83391c5e5004b0e9680b49b16ec2de86250835692e3138666b4934c8470b51a5a34a0fbad23d6131a513a0628788c09c4739c47408e22b48b151c29e8d22b487190c3238ab4aed75dac5894d458dee16dc2de845d1da90b7641982dd1056160c6a28808ac0b55a46c4552d800e36aa6a2d52d2bda58146a2952d2bda581428093271bc5581624384eb09ce54b49938dd6aa5b20ac419858305ba54b440142dd85ba16dc2dc99c32c0a16142c58b2eac0b16e42db99c316521644592552db48a54b4af89a430a065812d21cdf90a02690ad22c4e909ce690e2438e8aaa5b3b3427f8d45890e39d2681c0cf0d6a1a549cc445f842e08243ce93ad08be060a670c5bb0b72042408784d71d9930be25b82c298431e7460bc45927590b762dc8c2105ba305c2c88585185d305e1088583041207940f18c2105ba305c67080a72a5a16e42de85910b0a14d46a28a95044a033cd218d0333921722681c85110b23584c318d02b48720ac10485b9193a0e9468199dd8af24bcace4c97b250e53aa670d5f13392395a16ec2110b0608240f29a4519c20b74ce4c48909ce394a670c5b70b7616e461184c918510b766109a453486160c104821103c60ecc1d683a10b16) (q (ReplayFast.packedGroup 6 0x5cf62f6828aa037406c80484252025406e215901aae3f08941c788172a715c1e4788d2eadf312c42f34a958b0a2a52b6dd92d342143763bc90dcad0f08cc4215515aa2a5a1ab45d0d5215210bc795565da02e1de4809502389de141481156578e1e592e09093689f7b3ee47e384ed1f79591ec408f80a37b46f42808503233946f68cb8505237958d627f9082ac5714142819222a15f13ec27e84f7245d3c8679090a71e52108c8584f21a15e10bc2108f20a15f3c7c214909c8ecf42bc85284231e4d1d8e3b387630bdd15fe0d3857eac4f0a2c2f682e8ac4b1a0c167437d86fa25d2b0ec5e32c191e6e3c7879b059d36be1148daeac0f16f493f47a78f2a1e9c1674dfd9bfa178c96e467db0d210ec33e9496a6f3400c9bc8ffca30b08141098e710305332e04d80e696032c041cf8cca8ef74614b0391fd0ef647bab03c7790efa47ca91fc02d25c5450e8a191cf084a47128a1c41f0856476a7c8d26b23da14048494f47a47e3d0eb458f8708423e427a0cf411e8e450c7a14f478842108c7a355f18a3a1052717ce2f231557be43187372bdb61943d655e9815e2be2aecc16702e608629c9d9bf27264712abcd0272e7a403aaa8d7ef1fed46168c691890eee461271ac7790bea38d2951d2a324a254ee2769266aa5b51cc417979ea9f7025406251d587ca0f9c8ea465790ba195c40254ab8c1257da9dbc5e104c929f69db8a7c8acb15948015497a67e1ab2717ce2f23f551ce39a945590b62012a0dc26514c6057410c5415905e20943d652ffa82a4bfc57c5415875a0eac58941d583b6075410c54018ab21daa9dbc3ad327129f651083b714f94eb6b2e83ab075a2ada9c9d1db085e3db29c0c22911014de62178f00a69f14748f4533fb0ca1122992d2831b354c4e3fe8932a62324cc2f752ff876e33e2292c52508294b8e2fb95d8a5af05ec0b489baa5a305ec0b48218a59f05ac0be82188acb1de48034517abb61ec430398648207298c10c40f9820603e410c451592f225d44b089690a2a145c40b81f50ac94b36305993aa5334d3cab6528da5064bfa656c345195949be5228a410692293a8eec7d108e920d641a857e9cfb2d2459d8b4116862d1473e8b368a574a1429550c18eba5c7a778c0a1013a20e276ec5bd05c915de2bb8ed98d060fba76ac57533193b361c2828a9d871f442bf4ebf8ce20f9c2fc86fd26224c2275dc3c90fa60b3a752cbe115762f445ed99a116713a661b588670f5d3a567458218835306a40104e91ae2a304c605853d181d2c2e2ca858716153a2e0d481a500413a1e3d7875905c93a1629d8c6a9cf30e4ca1646c7840a51ca32fc3cb02aa086232cc3630ebe156442d99350f5e196432f992d08921b1ca2a4e7590a2089403799449ce304dc09f80dc81b708c406d82189cdb0d6cbbf4e6985aa5cfa731c1f106ca34322e8c85f0b3a174272bd7db0315394e293856b0ada0b3c6ed96389c9f217c2d285d08423165c1084e4b846a055cbc34e4381ba0ac2720c2a3344538f624f85e680b7016c02b82189c5f426471791dc9c7712148e84e2f9ef238bc446892902520cfc6c491d10ac20622717c04904da10a4c954e2d88ba1bdc08395789c530bd4b2b4e2383a2086270fc75d0aa61eba70ece1d1c3e431427f90a09c3f139c27490aa9c3b43048694e17813e0862706c75f2db5381e3df83a331a537e606786b5285d379e11693de8a9f1d742a787b29bc7111422d852e9bbf1cec5ab87070e121ed25abd8210e750ab66578b5703e20d245ad4007800e0ab26edc0072c69375e00398429ba7001cc064dcb800e68926e3c007341d1b8e00386e29b87001ccea4dbd800e5be26d7c007329936ae003993e9b4b001ccaa4da1800e64126cdc00732ad006600380189b23001c946417f800e05fa6bcc0072e95351600398948d97001c3654c95800e3a6263dc0071d85308600397ae9803001cc3d4bb7800e58aa5b3c0073081297600398389377001cba8470f800e1c3a499c00730ed2476003984490ff001ca0a4873800e620a421c0072c9520e600392d69067001c937482b800e591a3dac007267d1e9600387b48b7b001ca5545bb800e53ea090c007024116e600393b68667001c19942af800e0aba2dbc00725c5143e00389ba88d3001c9bc445f800e1e92224c007264910fe00392cc8877001c94c42dd800e3a1a035c00700d50b3e00388428433001c10c42178346168c64a4211908e5c1a104c21f074e619cb9c4117845258fc0c340b786a6150cb0c4089801e001405b40858bb61764234800b0809001e04480850b7a16ec4198007083a5794224882b1072045c21f8421275a06043d695ed09de3a42044c007083a20cc2db85bd0dee3b52042c085000e107422483f30b7a16ec41995e51d2a366c6a2843e800f021422488330112082422e82111d7e13bc16e8873000e12346d74211810a0824af882cf1bcd0826044845b106502260428089042216dc2dd855b0412085ca4b8dcb1b5e001c52e883284230214419843b042205d46f3443b830220ca108c449010a20cc0c08211089257b42778ebe859f1124af682118a0a3b72044c0851066022416e85b704120844167833f030205d41b4836b348231f46338dcb123a36bc0de81df15b10b3e2248833105620e421d87af02ee0b3c277844909da37e2167c8331072) (ReplayFast.packedGroup 6 0x47b2958c84d33dd384e4bf92b11c25080e10181de9d77218c75d465987961962c41c42710e1516e1d5945ab0af1624d0c57018b2e5c021cec155336502fe1ce80beafa30ed4cb64c63843e318ab9ac7c52fa129761148a5c95ab2b54b9a5725b29a5c9256ac3a515a958ae27e962aa817215ca05560bb0ae582a6fac03d1be94c8e4279882879b088499140db879a036a736c1551cd9486e430921ab1732144d1e46ef86c21bba225c44b3171364e1268d92b31f18bc1674c57843a315a952c23b254952fe01494be98c716c4631595f876a657acbfc67332fd023e11e808ea813213ca0458b78bf662dac3dc3ab331d25ae2c6896aa9ab0e74a6a4ae187462b824a3c26b128d497ed518c06a15f13ccc3d50a3a14642bc92f50a3a44648a428190a29ba7026c6e9587b89f261ea467c8cf33f56b365198b6b1712204c5c35acbb5966b341d483af15b95d2e37286f333195496a928668a44313acba59220b59f17a400d8262b59b31bc1da8afeb5972cbc68483a7194552064239480b593048c10c5ac7955a2e841d78b84aefb218c3d64ae596060d2c5725629826e061a664d77d2c5231bc1cd8cc8ac5358a41d38c5eaefb2bfcb148af09047208c56c569d843e5df4b4e874b16dd6b165b88bbd16c62eec4788b7c9047208c5884cb1996234c2d61cb63177a0ed455859c18a82150c67b5929b3823162bc4d7893251477638791dcb5830e5466b5abfa75264e2d5eda13035d63eeb52995690472bbc58988f115cd035606a8822ae7f2c4469b88ab19a94f163a598faa49f493cb9f93c51c396aee2df85411a416ae656c8c67075e320ad5bc1211b411fb642587ed0b8d6ad66098bfd06922f92b3ed88902ae154cb3e818ab5430ea45a754afa95e0b3ad4ccbe135422f42ad0cbfb2b415c96d4c9725181151ee1d1947aada72b0c60a8c0f2da62ff2d59d9130462016c06d8262add75bac6015ab1807a0c2c121512b84c244ac12f5aaf981e5e945fe5aad86a26a9460348238f7e208ad55c24f17995cae42887252e5668f2d54c3a317e16a9ed538c0f0a8a30cad53c5410a86304ad52c34d06a607c2d51cacf075e30eaacbc3952b2d6a861d78abab53f1f2ccab5a9daf4a30cad47da8f2a595baeb758c34b53730541d78ac2b5330ea41d38ad0b52f6a5c7bb826721ed6a5e13682691e656a5628284f123910f4e42983d2b5276a4c619853918456a4e2a18535184d6a4609f813700413a9675281f09d2314cc9828e90afc75f8c603834717d9302e5fe8c0f0ca6302ad47d3d30eb65e7a39bc6bd0d7e1cdcd0856a18afa1364b505373849a09846c9cd9326e56a368e790970a0a47f2d45da87239d6a267bb90f704ce4622d43cf6b04d643c2d42d0e904d63d62d41cba117361654556483583ca079c0198a6282bb083c41a40a5841602940ae5a81b29a2b5c1d68ae2b4ff0e7c56b4ad587260eac56a56fb8faa5bead3ec60734e169ee06a8822a7ef212c9fb5a79939a16aad3bc2d52fdd69d62c98591156d69ce29993052e9969c6499873ab3a71654af14caf87920862156ccaf05592a9e55a8aa706922aaacdfd9d31616164c5894b298b0a2ca202ec05d02ae106a9dad3b5337e4b6297cc01300364be412350db84d6436ad37c293226169b697f81a132a9682e0249a0ab4a7091412185e134a53f667ec82911fd969ae2f085eb0e75631ec6397c4b3434a0c010806b030d2bdecd08af715da0e845825a6985223f6ad33d05d227e14148a85a659e7e0a4c7805a638d0a0b3ad30cb85285a2e6ad2fcb852f4a2e6ad2ecb85173639e45bd5a5b96ba2e141a08b6cb44b218c3d5883b344969661c287a6b4af027c0104b97972e14d45cd5a51977a50b45c945259bb6149410c5a4fa82a44d448e5a2590c61eacc519a24b49b69348ff4fd5a0623c441358fd49f930a541488fdf1df609ac7e45a4da3a2141484c5a4999ae34c473c8cf8b48347447bc842f23f53f7e14a82911fbd55ce209841522571784ab950f9a1f23de413591faa247448c14a828f2255448e8c58293224568fe7828f4105263d1ad16c0fd1f0232aa893d127236a0a4c7f94c019e0a3d1c14a93928aeb05541e587692a12300416781250ae96896417891c989b0584c4094dc8aeb082c298857509b50ab615681f106a63132d07cb7717260d245e159d5870a6632cdfc2312e6e4ed257bc393075a2bdacd0c3ab076e0e7c6675955b2aa33e41d08cc6b2af21744025955875a0e4c66b594d874a0ec41d98b04b28b1d8c19c593f8ec6518a19ec763067964ee29382ceb2731a242f7592b840e08540c15905813e0a2ac66c5ff30d154969d59524b18f00e40c45895909e1e1ac41c851108e3592c3dd0af21a55cde09f9736b0ef20dc41487aeb0cf20bcc3358699b561ab2c33c6890ec55a863ea96a08a9f219c2a757078e1e4da2658ccd119625c1c63e5845815e2b7a706c8671c19610e6ed8418a75f24cc3a085e10ed52eb69d78bac83c308ac0f057a38e9a631a003c2d5000d5e1e2a898ccaa172e745d08b9f16ba2ab4a858b9a9e0b5e1c782842f2f4561067cf9227085e496ac1cc85b10e56086121824500264edac06c15300c15fbe1ad9462afb74dcc13257af8442087451b5787a012404c2148f02aea30cc4167574b8a023872b9fce1d0a0a493aa57d4af0eca17ba656ccad1a0d))) (q (ReplayFast.packedGroup 6 0x17699c803d048e11842f0805c8b6f3cd40c485b7012e08c4c634ff3af923f7273cc4ab236a06247488e79236a3cd467281892ad20ae43618ff305624ce496c830b2df25f24c408fdd1f022d027f9d56905720a6c73c86d1236a33940c482a3096e4ce496c830b274e5f24b238f9f1fe5591e5a48b4d167e2ceccd18b40aad308cccf04e798956062479a84bf0b6e46d410396470f6264bc9a695691cf2667cd845569abb61d6c431934d325e00e425f80d329826b6c04c82b12ad20ae4ca89686ac8f591c11480bd318d591e0c48f35097e16dc05391b519ca034c37484b7091260d415c82b1310263acba696472fe35fc4d3058eb82ae5374c3e8264b06b08cc985818b34e659047c08b9b173e28d45ca99632dc55ffec5f82c2af9f150429b8ba8840f081c10a818aaad320bc3ac9abe8b6f00e404b8dfb250616da9fccb4d16760d1459c4f45973e2db41a28b5c9e6b08149fc4a31946228ea672cce5031246d4748d3270f6139e60c4934324ea08a409e818b106664cc34e4ce5af9e55a40c4934319ca0ae479a82a326724b64993830b007a04f41c3892d048e3a44a3192f52b5a511473c9aa701fa3e04c234e7995ee5d7c3bd8d2119aa33dc73c8d2e9d23062401e824719ca55a474897e3354e03f2748c18925b204f49a18ef519ca3cd401e82470bc26acc13280d3125a0ae415197cf2ad23d147488fd8aec36a9467b835118cd3cd6be7956903124d0c79a92d9061604f49d39aa71d225eacd7792ff26d65ed2748ccab0a821514bff8d0699cb062411990810316339434e85e108fd339698582332f9e55a40c493431e6a3a4499c92d9061604f49f28d2135764bccbb097fd104a0e7c1db838b19c95f3ec809569897255a461757c7b54a6ab45e8567386a20d0c5f655698466062c0a9930b031246d499c803d048e0fae2f083eaa36b37ac0c451b396925e9459f51958d9a20340729834a29727bc5a489f115462d3c59e86b98d720f328a4ccaf043144be27e919ca24f20ac2f75113ad3e104cb20862d06753f46004967311913c2ebe38fd1224e3c2c8a4842f225d43b67b091b3236a465487680472f8e63aa7cfd11330823e7a889d14b224e3c2c21791489f3f496c7cf9227222617dc897514baf8e449c7e88f0b0012232449389ad2293403c14a91ca9e173c2c14a8f72a25f55a44d65127a04e0a548f74f459e6a0a1c7a2912704da45248974f359e6a5f3a7cec8291c853cd67ce914b1e6964763669b0aa293409c1499148adf36c04b7c4f9d84d2099c7ce514b84da099c8884ff39ec246cc8ca842f1ec243b48d98ff3232a09acc8e512fa4b609b47cf5029897e034c25584169fbb3f74814914b051e47c2814c295052644ba7eecfdd20520a448004f459f3e3c2c1498f44ac8f12242559646b617039415854ed955a28d45cd8ba129da2e52d67ca81015e2c327fccff91df33be413682671fa50a1e151961b057239a41439acf05095be6b7c8460b6130ac415c5a85b50a46629aec3e104024d72b0dc2a32c3501ce0148072a24717dc2fd91be8f2f00a40178f1a8f1718043c587970e6a61a27fccff71dfe09ac7e54fd9a2463f647fc5b07823e0ba2d82c44f0c0700fc3015b0385860ae407d82b0b603118497a928083d71a5442481eab5ff0ad4ace5afd92d24fead7dd96b05856be613a8b7cb5ef5014c2c5af58eba576ad79c75f2bb56bc6a48825f2b3a09840af987cb5df6bbc218842d26724662d77cf65267210ac7ac55fb815e57ead76c6952a296b9e4339ae6b5d718943335ae996c650b45ad5ae790c60b0ad71c11f05cd695e37b82c2b46f637416144c389861304161599baf520f646828d629a1b2ca4ce18afe9653670c2c88b28999b695c66683a31a1965b6d718cf9076a2be2935c75f32d9139693584e509ee666a272d26b09ca68da7c8cf91239542be85790a2b2db4d4ccb652398bda48e2d72ccf70c8a33d2a89d51317756b8e1d483a716256b8667c8cf30b0e33c2c16d5df0b5554cea99982d19056b7e2c285911a556b5e35482c2b2db65b422451c989f2138c8e45ac9b29240440e08fb8b4af5dcc5815949838606f48525769af765da2c33da570431080e1058202afcf069c2c0579d906e619a927c2e70d9e2eda08fc11f35912c06bce8b012fcd48865b69949173d38769278e1d0a064882cd9c86510be1cfabf0c8652fc164ce2f085eb326520b641d882d0f595a4ecd99ad6a3472d04b498b4d102248ea8cfd1a3233d6b565a08c130c8a3042356c6071b561fe4356596d84b665e276ccb5b2f4a2d8a76ac7fb0f923b642494caf9daa6ada171d2770e1a048e091811f195e0b8ac0ac1f1302a2d743228c7eb02b1924c0a569790b61eb2b12d69735aa65b2340c6812c491a0e34086830f4d6b763399298adaf27044d196d6b5b721ccbed5ad9876e0eac63a51a3b5b2466420f91a2b5b31094215918eb3671924cd98d0ab5af66cc5c75ad5ad2e58ccd69c50124c557b642d95ecb5376a6c5fe5ad1a04a06f486352258bd2178c33350c9a44a4324282925cb547164c2c88b12b48720bc41287aa9afb17ac6be524b89ce492ad1ec3af198d48e62f286aca4474954911842124716866d218b310c922acacfdcab317822ee4a3d8b7ea307460c8c48421230166ce3238643172165b69198503245565368f990930a06) (q (ReplayFast.packedGroup 6 0x3f2e37b873d22160fecb539a632aa2468c25f82fb2ad2107436884bb0956339487382952ed2591c89187cb1f964ccccab5123ae6639d49b750e7af56439a87ed1850516005400d99a7048d34260d698c305b65bea39ed5690e7a12ec25b8d08a1d735d4bfb4fcb8f96655c759d327270a5dba684c05d32aa32aa39ecd0934c61bdc39e4d098dee698c17d8ff9350a00b43ec86d10d5243bc89183f71246266ca8a85d48e7b12fc368873d096e3a42575c59715610bee37882fa95cb02bc4accae506a60d1c57548799a125baa39ecff91f950bee43c82fb096e12ec255873d2ad22564d3186f71efa33947a38f0521d63acc9c950eba9da43f47d182691e6d256643c9a63096e12ec255873d2ad21bdcb7789588e7b698c25584bb096e21e437b84bf21d61cf217dc4bb05f6160c25b84ab2ad25254a76caa3169e2cfcccc8b48a92b5254ab489589a1353b468483b715fd53b61d683ab165d256643c86f712b24eb4d395495897e1cf2752c225292935d6af49479359d256620e84bf00ba2a9c5189647341e14cc1db80af12b11cf674894ec85f712ec02e85330dee21e479d9a63096e12ac87595692dde5f8c9d38ce50e7a6ac479090fd1f260bec75282d5352e35d4cdc56ef9e765db47fc50eb9e763fe4ab4976d308d21e6ab4887900ba14ccd3186f7097e1b4425d8fcb146612dc25597f122163394b2393ad015e694455596ef156121e6ab482b90d860174d3184bb10f2124c37c84b7095643acd32918525b21b1a875d3591bde15f44e6851f0ab521e625d86f721de6a142fd9a631ff21b4423c90eb011a19c42d5855d311e545443c4e919d222d027e5d5511f95698e25f9a6300725304a7d809300ba6a8677a95d8b4cb0ae437482b0b4c7698cd325a7399ca4e4a4accaa714625fac53c949503ee2562b66cb8517422e6c51a96cd1681699625f933d2cee461615c86e92309698e11984bb096e5ec2656ccad03e231bc1a48c52b45b21443bf42efb45a0bec1779062b45b426c1769162b3c3212c9dd59bb967e2d341a78b38b3731f9c6044cc1980630cc1a48be8995b32b41a0834f1981668e9418060b2f70a3cab657f5970a6b1cd4197f4aeff658cbbf596d827a67d2c33d28326e1385e04d8e16a30b46141585683802e5a0ab39ce71026e04fc030986705614fe69fc967303e20d2c5e65963818602f49415955ad3e156ac9ec167326726eca6056b78eba5adaabcd57932663c3c2158f02b26710b42189012b18f65545fe8bf3072e3052c1ad2ff3535442e88599b93375369628f8da4b00b4aac98357cfa0fe5eee792826720815e6e3d296db8d7a1afcb6d546fa8de2ce4d508b3eaf335054cab578d83c612340ef50fd84ce43f2af4d5e914ed5b0660497a5186946eeb6091c30fd246eaac7d58f02655dded328f78aee75a9c14a9550a1cf46248c08f57085e439abb6c295352d104656183a317e5057e0af8410946728cc51b993d14791046071841094435ddcbc68a20ac6b65b4d5c4ff7a37a41e4b1a90889bf737ecd31960c9f973f2c7fb5769948a5e94525510ba332442c7ac5761837a2b4297dd2fb07ed029610980a4a1bf60147fe4f2f9e5e09b413390de9f973bfc7f780291f9618647fb92e31fdd5be65de97a5172551bea378b93074a2da25a9daf916a5469e55883b7177943ae8d390eb04d63d72b78cffd225b44b414991d0aa2b5eac87782951ff1418617982fd20c1439e8c48f572302439c014991aa8df0ecc1d68b5aa75f2cfca168b489b2f0fdc6cb92e2a6c70edc1d08aa899d70e7c6754af5876e0e8457a530b8b1e35728f3d6d12f3546d625b97c8a1df3d9c877826b237d468e8d1919908623d628d1c42b085a3d92889c70f09a92a3e5478a8d0a722a62876d1f3239613b48f34b97af9e2e5a666d76d0a8633327f9c05f28dd3e7ebb08b8516ba0d3c5cf4a8f8a8614d45474ccdaee633327bed7e32f313c2e3238c369d2328d40578aac9cf32e7434a8ba080bb01744698e79097a0b0a73cc4bb00b93396c40911296e341447db82932131179e5b88bbb068a2d8a02ec18925b201740c4813f1259017602e81890b6f04f496c44b396e22e341a08b6280bb46d402e8e910311081e2188f7c80fb4ebc167405d9cf2017403e84ad058501f602e84b31cf246d4672934304664c2c97983e1104a20a41c6807d34e6081c5a68aa316822d3c59e8811074647ba103cce5040e3cd49a18ff3318e4b7404c85e11f3d01f6253805d896639e48da8ce500ba0b0c03e9363046205540ab85b7097269cc8d18ff3267268b496e45b78bce5da4d81405d9cf246d4672818902524d0c119908126164bcc1f0818b108a20941c685b700ba69ccb208ff326724c9c96e8f8101fa2e7c5ce9aed174101768da805d031116de5a48b4d16962d0c5518b3b169e2cf42d786b504421d342ca96f1278d12ce73c82071e6a06249a185b71e160b0cbdd807d26c608c4259815721d93c2e2db82071e6a06249a1823326164bcc0c5882902a63c2c876d2d9007a091cb9b85e101463e7ec2184a49e17129c2dbc5b71cf246d467296f91e160b0c15d82b901d24d8c118829b02ae5904d3991a326723e7c8764f0b8b6e39e48da8ce5031208cc840930b031669ccb0d964123464ce4993803d048e3e0407e8b9f1e165452b7cce7932f646d40c482330316) (ReplayFast.packedGroup 6 0x16fc99141cf8dee073ab5bc8652d6d15de05085768ea321543a840078796001a9fec21d27f955de1f29576905b20b4d2752a38c0a4a8a6efc6011bbd5fb617a9a08afd71f64c45572b8a865caab43d7ed2fd54e261e3968696532ca49c459a386ca5132894c28f2251666635886b3130530a661a8c290b1e2b2a6b0c6df0f92533cb0f4b279ac22cb459a8587164d659e38f8ad0b2b341fc2598269208165567c8972eb2971c540e181c11f6964ee24581e69fdb0e6c59e4aed87622b541cc8aec9acf2f8455d859517b5333e1d283990766333a6b0cd670b2a16246b04745843a659a38ad077230e06fc7f6411b82361d1438a82e0b2674f941615929814a0ce2970cac115962b349708a1a89bb14bc26e54878cfe0fb4a4358d197c65e945f4484190820b3ac23caa516720e7c5ac583b88822032c1bcad518b269fc5e8580790be1674cf258038aa24d22685cd632f4a342ac00c0832fef01fc010483b904e20eabf2c22514ad5c161129704afc73da47ac84ed1ebd1e267818f0909da3c4a177c2ef0f11299e1a9834b14cd477608f82e082bb17ac0ae91dcadf74a0440696faab7708d42aa8184a3af450c8eb91caab67005c9f8d5b30bd656ea436c5cd10d947668ec91f5084247328a4c5210a3e4522683d3f11a0d5f3e1e482e0af8f0154222963898f731ec0ef57bb8a7a324abd5c7f90ffa2d9a4aec74d0a7a053c28d895d33b55ea6cd18020af332e84ca58b9aa6172064a034d67a616359abc8cbc31776165455a5789b3921702bbfc4d513bd1b6e42786daa3d721443c151c9a39247aaafac70f2be90c1e18398c284ef0dc413b576d85d654ca62dcc5b18ce0e5456c576b87222aa2bb4c50109fe094ab9bc20d040a077a1c1c32b065a0e0ccc68218a49b5dac9269a3d06de0e8cbb5573399ea34d41d78b0eadef34dc1da8b10aa9f5bdcaa795572f115beeace825f0c56015c25256f7aaae64a4aa75323a646212c42a8d68addf037cbc856eb87222bbab69c22532cd3e4641499b09ab3209ccd444e589ca3e42661d9f906d932f665e8cc30eaa35626aac5450a6e3552b61c1d9030959ce2ff9aea83b307640e98218abeb4dec2b5993b29d957be1cb95f4952b2a5452f47158e2a53e2ab5c42f1ef50e0e10c838335c554563e49958a05706f4815550d896a19aaa76c70f26d95076a868bc0a43b60ec90e84e924654936d608cf8a497498c91584ed24993dfebf28f7f09d23e22875d9c5249613fc875524bb38a492c91453e78b0a164464e514ba2965ea293fc82724fd1c4eaef812707120e1c38996baa787191436c538d834615ea9c4cb2f0b162c9297dc47b336949fe4178837295d490693f82e502a2061290cd219024d073e22c81cea433577c98e520b824a601a1e2c3c531a1452ea0e86d8a1fb06f4d0c483b905e20dc41d94ae8247048c17250eb89d24862873cdd70bdd408ebe399ba9f270b54d3b882f07111d6e97d869a85b70e7c1db8cd6855b2d64552839516b50a0e156828305b662fc122824325b2178c00a86c70516699239bc4ab082512cec0093c3218613b485342db8de20ab437b805d05b65b6cbcc878d0f490b6e37b82ad0506408c25f84ab317e01742ab85590aa614ccc2e82db34b651bc7c984b285b701742a9933325b25054ab542838de20ab437b805d0aae154c2998283097e0bac43186d12ad253b441687ad0eb20b6c0b98167027a4db4c9997990e6e1d6c8a550dfb536302a3adc2ad0dee20b402e85570ab2218c25f8af721be1d6c87e93928eb72bdc8754737855a1bdca7682db00ba05cc0b3830b282a15642a9838b0712083404f973721ce018216dc2db055a1bdc43194ed0f5a1d6c4169569097e1cdc02e85570ab2154c299828305d661743689799063213646a2801d02a210649b8968322962bdc9c6939321d53e4ea169acc8d0f3e4c920920b085248ca16dc6c7270a0ab437b886329da1eb43ad8759282a12fc02e85570aa65e6418c838d05b65454cfa95ef08f21a1c9c480a334520904941802127ce0182af7d6fb2e414616b61913090831a141c088411a893cde134826d1e6d0a0eab4918505720a9477a805d050657bc23f95d90bc66412af7c2ad00ba154ca7695ef2045591e00b801f1642091aaf7c31909b25eea141c6f7055a1cdc4319569230a0ae4a7687ad00ba15642a98ef505020a0cc328241250657bc0b990e72ce557be37b82ad29da505402e85532ad74e14ab550eba1d655ced518d310b2e2c32ab5c38b09b25f3aa8ad77f2ced53b637b82ad0e6e01742ac85531dea183418b8dc30d8e62fcd3286852bde439ccbc5495b4ba2d02811c6f12045468e3e88580a1fb12acd275023a04643f4891c5b733e943f615686f72ad201742ab85590aa614cc89190fd34bd448e15686f7234655a402e85570ab2154c29990232a2a448a8d1d52d26665e62891d6d321fb442c873c4ab2ae5408e01d84bf2ad24cf4811977f2575408e8c2933c9f9760dcb7b81f092b3354440542ad855a16dc4ac4fbd8052011cab5495992b24dfc1564aa79f7a408cc01901692b3256402e9569055a0ae477a99f5026a04ec0e980dd2bb12566156977f26791cf64ac8aa6855b1bc415642fb8ab60172156c6f705f655a4255805d34c612ec7e5873d083a156cb4f82ad1efa300477a95ab00ba148c3d2850f21f9)))) (q (q (ReplayFast.packedGroup 6 0x12fc99c936f31a246cc7cd856d024230840d784b90a3a0dbcbf988112eea3c143438f471e4217e428281bd220645a490989eb04a2527633897eca6df12e49b7407989663c947cd807920814dbe25f949d095a4dbaa4ec5331a166a34bcc82952462499c28290d4a6df14cc25f97f107a65e84bd2969315562e3cc468b8687a714cc25f83d32a766a3208fc09f023e0dfcb134eaf86520d9415c8823054e03ec77a831304620d941b48179097e202c43693391c3a04848a4970699874d640d684ad1bdd208e411848b0972208c2c1832906ca0cfc6618313267205b415c80db039e0da40bc8533097e03a42ad97f3102212cc389856d0a3a16acbba8f051e821a1c7a38f210fb24dbc01587232971330e25c8329060a0c4c99c882302da0d9415c80db039e0d6c1b48179067e14cc66185ab2bbe15b457b8ea1954e2dc49c885052259330e25f823727666c0c9409a3f2f6a5dd2411c32906ca073c1ad836902f20cfc29984bf10464ce41898305125a1824009995536064a041329817276612e4b128d0b21fa52525f3cf41051e3c12411c16d06520d9415c80db039e03ec1ad836902f20cfc25f933906260c14411962509722042411c5330972202c4119281347e69b4bba4823856220c41c4849324163872194d33319860ca4159835f1dea05b411888231af268ec2d5848b2b71208e661858306520f74159836b06be3bd40bc833f0a6612fc07d81cf02fe4d04121824534a651340098015002e178475085ab095a12e4d1d856d082e208c5f39a3f2a15208e25f882309653a86adc9abc97cf07c455d8bdd178a2f6c59c864517cd330e999832905660d7c9ee832905664c0c194836b02f24d041218245257a513400985e1097212fc66188112c49330e40584bf2a166044d1f43299dea05b40bc80e9057203ec0e780db2682090c122944d0026005400b85e10bc61794194855306c6156420c936930420b9466182a734b20a2a661c2450bca4ccc29982b110625d9c1c496891f365252194c2450bc6090c00a944d266605b415c80db046203ec77a84bf1d5e0ca415d973d0516330c0d68385104e3a82194c24502da0ae406d82311d5e0db42f28243002e0054a269341039e03ec77a833f0a66527419484b92c7a339cc269774ac7b4eccbef549d85625274bb3982d35c53abe1b682450bca090c00b8015289a4ccc9a0816d0572036c11880fb1dea05e425f880b10da67e4b1e82a71d5e5c1c70e59f9897e202c436836d02da036c07d817904620aac1988caf1c3958f6158991d293a6b8caef963d09255d461559750ae7b027c1bf973d35c514c641d8530af9b68fc7be5775897e03a49c997751a165f32cf2c2f523f9676e1af9157104e4bcace4d5b5336248cc2fc9230b36317cc2fa9234ae4b5c948545771aee22be2b92c2fd2469339eb928ce6af7739e45a0569d96820ec45564f0baf7607c2708c157030d339ecd89a9895df339c16d8b1307422bba682c4ad2c81339e2088c1496a767ecb638b53229d32c65cd8d051a5d20464088e109047339c411969d19612046d6a88111e15339ed0c99c90c8e19246b48ce71156358ace4dac5283a22acba18b8083db2ae45518ac315962b3c0f68abcb38b13fc8fe50f5a3ea3dd413590f4b09b017c31884b9302312b420b4bf197e20e6c560580b897e12e42568493244a650abaed44505626474bae50dba1b63cfabccd0131f8614148195775a7265cfaa9dd7a52d254946928953b246143f678290fd27255a269c9968906de553abacd1fb21aa0bf493350fda1fa3c82a85d50b1e9269345b88679052644b42829132ae7f47ec8e78f773416476ab4ed8152f325cfc3229774ad133c14790802b347e3d047829add1e8d584e34395138fce3d1a8d2c1250141468641788250d592bb65769836814302842b991a49d0b46e47b184292341346e7428c669a17342cbd28d1a87a72eec5c68bb907a62f2e321984c96df2dbcbf897a12fd25e945c48b912d262f2a68dd69335c9342e6828d1b1a15341632486451a592dbebf88b6f2a263414c054b6fafe2544cbf496892d262dbc5c8551397762ac45c68bb90c865a72a87d7a52a2538465a68811168101e67088078964f66fc5939811283a6714d0c4d4fb3922a8a614d50f1851346e3238d2e8a7714ec2a3853d1a3514ee29d96130b125d6229dcd290a76353a68dcb090b12346a5b7c5c9179625e45b789c133b567265a78595169167162c7859517612e0e1cc83b3170566ee8e9915b05ea422a675caf519d62cd2870c393075a2e0a7eada6920293d267e48f49051e3f527a4d14f21c209ac7a446798cf2400acdccacb186a0e8c5fa59b5805a3bdacd8dad935015f3e629875319213b76be78edca1c740ec17a90e2b3530bcc17e9036b34f3bd4c3450e79b56439a7e6c365058519e6780826b1f9909fe33c827eb34702bc59a4f9b9e4a3e6c259598fb346662ac9bd93703e12aa61d883991551622e1f183e52401619627591929a7716bc2d985b51a752baed3a8aeb17795f9603f9a308d9764b4c3286caa497156439f4ea98efa3aa23ebd7e518dd18ae130862b0fae663a90ed21d24954f9e10282131ce2061a557c57b155d145e3768516a547150c29c8b1ea2374f9c651858b192d42be30492a29a07212468140818102446a667c533215d2fee6678bfaa647) (q (ReplayFast.packedGroup 6 0x16aa059d63d101501b630592b480d712fc035845900da155c335406d80d6116403680fb097e02cc06c87910f4662fc77a82b9244a5764153809f1d9a0b3a06cc4bf0cd502ce035845900da036c11897b10f3a1e443d184bf0462609cc9597fb257a210418c406b897a01acb0b80db016608c425c98bf2f6102ce03682b9054e036c118818302ae609cb0d806b097e19fc77a84ad09725904bd899790c12525a035cef500da036c11884bf00d6154c2ac98bf05720aec05982a7264e18343cc8dc3030624cc34285ef1a0a65e2059c06d00d64ce42a98ef501f6036ca0a80b308fe4b64aec94550bc6179404f8cc305163424b9040b380d6036c03698bf0ab2154c2998231030612b4b2098272c36505499c84bf01d20ae414d945501663fe406c815f306a0e243438f210fce5d820afd39302bd02cebf880b31e423c149d6965a82bf302c11b86950351036679d97b881675fc49d79a511e8e1a545dc942d171d01ae06d823100d64c9cbe04071a32e673c841406ba6723bd403680fb01b614cc25f80e900d60a6c15982a705460944094816708fe6ac496c95d90bc6179419a82eb031e027c66193b50516010c06c836f070a5aec1fd84410ab6057c29182cf0926211443685830fb201c41de81c719565ee468591ad0165071e1c481c6877b20447be91ad23310e267fc9773052a3cea0e3c389350e6a22038c4bf2fe201c41de97a10b8225dc98691852fd25dcc39e96ab038e1ac4a0343bdb4820e24b2f425181b65f0a035cef500da03ec06d823125f25f0c01e806a846f33d4a168d2c835334c4a168cf880d7059c03595d9035235e2059c0b320260a548e740b381660a547f790171f9e38d47f240b3a1e2474c8ad8e35230101c60748237082202cc34f8997133e2684473888b112624341288389077a10cc038955113ca3302038c02d00e257147ca4433897e03a42c0842f13ca3d44016808905a257147a74251897e03a412883bd086616046609198886717044f28979126e10d40128070882356d42f985f9246502ce0598389052a104481984ed203d1046217878887136094276956b23f902ce1288295202640347e780b31fc90946878982522b602cc8e74237a4a20944cd8823684a310bc7d684ed1f3108de8b59105243e02ce30c8d7080db12f425f806d016611643ce866a816701b477a80db046212fc05982512b261ff43fc96172666609c9c28833046d09463038ef50f321e3435698691b5662fc36582b8816712e4036932700da1c6477a80db0a6608c425f80e9304e060c9c297b102ae4ce412893331bfe183418698bf0e5e1cd4011838705724d4c14d8dc30f6e0e2486f8f211e8e3c147a09393011659340de80b311ad0e26d1f8af7349238bc6b398d30d2a34b2128c15725025904250910280db12e41288deb04a2585c03640a190b61eb42458d5880db12b4208806d1dea03ec12895d9031e08c4035812901b6620499c803d048e6ac42f085f10866154ca0a98bf07120ae414d80a121be3d1c78286871e824e4c3f395a325565932050c0e9347e3f6405092ff2e7e09b4bbb44338a6612fc2ad92f504c20acc219881110463aba219da3f19563f62208c06d04a2036c2569881007a091c96c85e52a5a202cad6859f26f65f4a0f6c4790d1101b61288deb00d906eec5f82b880db4ce48968ef501f60944aec84ad25b2585c09f80db22d2063c0948533097e01b40dd830b048e49a40f68eaf182a303c561999d0b2e1044cf041ed9fb23d24d4b41bb96822e845cd8aad3506212c1db93ba80db04fc06d9169031e059c0948533046212fc074830b048e17949348b531ff243f4408882305664bcccce81ed108a6a24cdc806d104e0364be981a726f501b629993a112f224dc0dd85e50be20fecaa4893900da10cc85791ad1e5e52e433983a3253146b68e084ed2359208e7be88232d4e47043f396c0a1fb3d2487e5269ae1e440a5a9c4bf16a646165a18b4915462d2c408988c96a712fc87e93ad234e0acccce9a7526c633aca0e8ab724d22d4a8b4d69f30ba156a896c251046e4b6288bc34d06862f8a128c4b904a108de25f93e5046e6c0a79bcf371f46099c88b425184a2036c11897b10306054cc1384bf225a61e4bfd9102a25b08c4bd8818302a24e14c139415225a644c2f599b7063144b625f82312f626844881d8bf3605094606d8533289a08c4bd880fb097e62fc0c1815702a605449c2982705725d748819455071a339c17082ef04a23f6495e933930426a5c5f39a5aa20720c4a0a98793605305e2f08c1686531f541944f7f8f925b2a6b3cd6716192f9e5f39392814303a457b90fd2de256d405085ab0ada4c6c3c48f7905263cfa050d5b501d212b4249931b01423dfc7ba50fdb4824de4149918522593abed5a9aae9acf50b457c4823904646048c684ff1acd208e660942d1046301a6b3cf572302462421797f290474ef456045819862190c61943298afa11e42c0425199ce2f6c6b3938b17a1036e25e8ef502da05e419f84bf06520da41b282b9039e036c41182a7013e0944b0f867f070a3abcac987fd0c0e52bc25c855a9d5f12fc2438533091612e47578d0b2c493abe2ad85332fe23874b12851d21f909461188ef506520d6c1b280fb02da0ae406d8823023e330c04f961b039e0da40bc833f1d5e0c4c2c182310a66) (ReplayFast.packedGroup 6 0x155c50d86bd158a033ccc18ad110921aecc9786352cfa1b74b8e8ac68d7701ac50d833f06d61aea35ec6cd00d61ba415e46bbb37a2b02266c5bf099a160c35d8acd02be1afc35e883f106220dcc9686e330a91aee0358a1b044a12bc56188290d5e20dc36086bb0a8232d431a87b30f5a154cc428ac7322e2b12360c06b143608942578ac30d5e0cfc1b58ac113c22a8a35dc5bf02be13360358a1b095e2b0c35784cd159a3b344d844cd899a2b4435d885915820dac37396da8d7701ac50d86c1158a033c3618ab9044a12bc56186af106e1aecb218ac707f65c32266c06b14361b0456280cf0d862ae411284af15861abc425977b0d760fec260d889158d12be4148837095e2b3435e86bf09822b2c2668acf0ab2689caaf833f06d664b47a789d115811336797806b095e2b342608acb099a2b12257c4af112f12d456544af8da212bc7978ac500d6133650d80cf044a225c26680f29e9f160c9c1815e895f2b3c56684af159a2b3c41888290d5e20dc035855914361ecc19f836b1582088c25a8acb13a25e9c2c1949b02bd12be31a806b0ab2286c7a784af158a117402e833f06d62bec5604f4f80d6286c31a86af106e2b2c1128cb50a6a2b1c22197469e932154a0c94089e5f1b0436691a900d6286a29fcac50d9a2ae4066853f1e5e2b2a46fc53d2dc514fe3668ab90d822b343578837095e59e45618ac70a7e52b432188df135209344e0981f067e455c55e971b068a2b04cb78aba9e5f2b143668ab90d822b3442786af106e0894bd68ac329122b1c29e96e328722a8a266c543044a225c99680cf10a21abcb7194e112ea252c24e83fb00925b8c4bc8961011a009441b89eb13d25d1c563874b017213344474897819e1abc41b8897250e252c4bd849d2dc60fec29e9747158d3b363238aa29d873b0c42a96d89d872ee44278bba9d43110cae64bc5978a6aac59c427d8ce609f271ad0170fce3ff2717c02d2962528a6efd4f7289d2d5e3008b56936749f48cb91ab09c246c2474c5f911d221f4473899b0bbe26cc34b8d718c6e1caa6aad28901e1348669085411aa9359e94182889a171fac34f428985160a2406e8d9a9a0b2a140578b1099ff1e7422c8dde99871bdc6e44c9b85ea598262dc2a3050e4c0a610d44d181701ac5f84bf38b52079a043c017003a021a040c081221248ea5c1c42d17052fc63788fcc9707107c7c74331866209825a9cfdf16a52dbe9ac849296a740c48fd828f229d2c0ed3791fa95db43e433c829321b644c2554c6471ad1235e7bd91d3085e47f2436c86d2a226b42436d093200206fc8f64845903a5a8a41ec3b7160520ce565942d15810cae195973d04311ea6d4e8c068d9f5ca4602462bae06605c761452195aa2bb45f8983684af2f4c60a8be511e22fca118c5212c9503ee6f7838681af6aa460440c1837a405205dc3e500925b3a040c6170c3e444203cc61904ad01ae77a806b0182041c03c806b01ae020405d93bf031102ee25f80790972035c11880fb00d602ec10c81852d86067c0ce81a302766c1431540d781f612fc03c84b90cd601ac3d499f5027604d4d8281672bb2035c0cf81a30c57685c33385ff301510ce6be8c9a817701ac0b280ba80f3041c0828078877b696cd2f41e18a8a07c203cc0790b6e01aa06bc0d703b101e603582311066078425c806b046203a429985530aae67d40f395c32e6e62fc19f836306d21e842c181a303420ae4610829b095a16a4242848b0b020914c1085e3320a20f49c9807883c301ac1188833097201ac11883bd270a5ec42e581e0877b01ac25f862b06ca079c2e586cf0b52122c4368313067e0d9403582b9097e12e429984330ab6079c2c197372b8608c41de8845054e452425948458ab614cc46b883d907a2f9cd36483dad82584cbf946cf80d612140f344339a1610ccd2f462b897201ac0f395c3033e068c0d085a9090a122c367835f05660f74315828500d6079c2d4873f2b8606841189503097e09142f2963b09661cfc40898151d423e6c5c146cf80d6079c2d4873f0916121425c85cb0ab6570c0d082312a065cdc19f8533097e0db443686cf108a20f446bc51d096520f603581a12eea15d4c0e95a128de0aac15390fc8d9f01ac25681a1034608c425f924f02c261342ba95090d9e20f2422c8111a1610ccd2e4833817606120a8c1512c51182e40b8780842b6414158406b820e08c4305821500d6062caa198e68c17041c305806b00b91d0e3d899350e85182e30584b91b051ab6b1a936b0d11182e08384b90c1612fcc2f92bc8c171ab407d836500d608c43054823ad3a2d72305c57926660914a9785e50c151cbe6eb84188d5b12e40358231097e12f42bc818502aa4d1ca9786ad31624ccc121824530426734d2180150bc61794d81828b24820e2a356c579067e0db418986ad2ebe208c397971519fe6aec1d597fc90472eb45b746ad8d5a3484397cd0b21911b2e1e9813130291ab6be597d88d13316cbb883a72dd5182eb2589de8b834e8cc4a4581882a443c2094523811a623a219d6931a16543a1e9da19155a2c443228b0e877b12fc3358533351a342c1e99a5e8713190c3c2406b820e01aa15dd6b525e90946b79966f17c1057e0af85930b222b42035c10500d5071e5f7834b1875057e61a85971595036ec238aa91fda2a8a06cd5df2b72))) (q (ReplayFast.packedGroup 6 0x106c8be85f304da10a46c1957522d9106e567860500be45bc09c8f55159645fc56191590bf6108c4d68929111a106c23f90748837108c75b826731fe439202fc1391eaa2b0c8ac805f21ca4ce420d916d050658148be8ad58c0a6baa567cd8322d9111e31292a08837017c87281391eaa2b0c8ac933900ba45b4223960522f9017e09c8f5501323fac565917f1586017c20d44c382723d5404c8feb159645fc56180430092011c8b790e508374a0431892f508361254a22841d1c7a10e48b8916d25ce660209cc1072c9e45f404c8feb159645fc2619163052a04e4561915902ee058c8bb87b10efa0b0c5a688d304d26a4c87292f52729130e561831882732b2c8bf80991fd604e414a916282732b0c18c8ac32ad24d543028ac302720ae48b184bf15962b0c8ac8f7d274e518c09e8177310e0a8c4f5917709863e4c666413982ee1ec204cc10501322b0c09e8318813304e401d8ac322b238e406294fb01260b0c95b917d013209b41348f5521ca4f2441c92cf06eb08cca10409982722b0c565917f00760af414d933922da0b0c062809922e259dca7d80a72242458c18c838711a60a440948b3d024e2d2470998b706ea21542c489e482732b0c18c803b158638e456781d103ae04e405e80210b72016c99c8282959f2b0cab48acb22fe458ca6191210522530404c91710da24ce48b698b705360ae2565cac32c2e0c62561cc2115852b160748bf095872b0c7aa8ac515962b3c8be934122da108c216916f158e45da567cacb158a2b0c7aa842f159d2b2e2bc8acb22c52b4662d90e4959f4d048b64acb95962b1499e4acba0ea2b145618f5522fe3fac14a81bd159645b42fd8e2f135a002c046808b123e45c489092971c824af498190e522fa2b3614d826b2c5d2b2e9a08ac586222b148b6856122ee121483a84f722f12b2620e8d82958b0c4483a9163158a3fac0de917f052a2b0c7aa84fb22ee2b24217842322fa2b1c8b74ac98bf641d4717808d0a0245c423c9178958f181431284472b9d2b16082933922da4b742f892df22fa2b0c7aa831120ea009c8b1917f085e0d941ad82c305721b4414d894721ca586c890867305221d6a561d32b062241d499c916d09f606048bb489181164a44448899b2b7a02e41d195a295832b047d58f8908563e82560cac1085a10bc92e4ac1a46610c49144abf957e0ed41d78b5a957f2a941d48aaa93d318043ce89e931692af61fb89ad33692aee017802d1f8d2ae6830915321112a8e5bc97a516f9286e12c82e893d7209ccbb49e98ffe1fec499912682b7056cbbf49e188b621fa4e5cc170c1a4c424d8d75d101925b672182bc929b00c4080887e926f12a46f74897adde5762401d415100520feaaa94b72b4520ce51f8bd300de2ce238ed13d34851b86035998a870701ac15e4215841a068410a41238706048a248c5e50bc21242360c85d0c021fe435186e12626449a35fc1070d7700d4beb4661832e50421e3d45d00b9049e0938acb078e12ec56644c18da212be03582c2878f049c56584c1158212d45618661078e2b3c4278643095d19860938acb0d6a12a456244af824e2b2c2608ac1096a2b0c11a866100d6286c36e89a9135e25441e38acf0a8a1aec56280cf283e2b1c2a684af1c9e659a35dc12709522b2a1e3c127159612a41e344af926e270421b877f07f61d1cb4a43c7958a049c56584b5158621ac1e38235095e155c1b593150b362b2435d967d03562b1c88983fd099214dc91b46bb86d6049c565855700d6286cc1f96b7157a2b1c29b894c8983049c565866100d6286c35d8ac309522b14c3094cb0c860fec1fe84c1159d1aee09388968cc3049c565806b14362a8c03784b5158514fe5e599ec824f01ac50d82250b7e049c29985430a6a15045678ac715861d74c44815726c20fec56280cf0a7e2b440af884b2ef6171c40c86b512ee2b344d1866130b61c641b5836919ce1fc229fd9190eba12bc42d960b1c9221cc1678abb03d22af41e383c915822afc56a82c71c55049e0358a1b044a1aec566812715a25b544ba897b262e4a1c29f86bf00d6286c55c80cd157a2a8cc3780f5158a01bc2588ac28d7f1aec56686bf056a2b0235fc53f157a01ac50d8225024e2b44b6a8981123625b4551453f80d6286c112812715a25b544c0891b0b7e1afc3608acf0ebe14fc41946c18d7e2b040358a1b044a049c56896d51302246cc488aa28d7f1aec566823310d23bb2093c6bb159a217435f812732d22b02093c6bf15465e0cbd2897506a625a40938ace8d7f2a8c55e86bf27ca2b041a397a48d7f2af455186bb159a01ac50d8abb06865e9456098bf159e5de425b8ac28d771afc3ec86bb159e01ac50d82252d92260448d897b135627ac4f48aa331224f0c3228ac1196a613c9f286b10d6617e44c7871d15751afe56886bb159e01ac50d8aa30c8a1af638f984e8d7701ac50d82252d92260448d897512d21b442df86bb157a62fc5608e1925c11aee42a875f024e62fc0358a1b158214fcc174127a79e12bcc1c87cb0f922afc56481270b0a272cc8c8ac68a7f2b040358a1b15a2339ccf39a77157d133648d99e6895f12bc3748acc895f133456784af15861abc41b94ad135e25f44a8806b143614fc9019621158e0feca6d96950a66616456544cd895e2b0c35784cd15961ba4566806b046a) (q (ReplayFast.packedGroup 6 0x3cb4136826b2096422437890d902d23cb4368933918b642ac82f842f32fe10447e3445f8dee435a225c05325d905ee6c8845f00b905a622590d71bee00d449690d902d2041c9aa9339057a0b0c2f185e521560a6c480841d08b611140bd90cd21663f1cad7891f1242241449592c52c9a417c9ed8c5b2096230474095d70a1a431484483db2c95240699c90ab02d2112c86b8035125a436408382c326565f5cc4383652166412c9f29089084209a4bdd4139957604e20bdd33908b625fa0b4c035125a436422590d70be61b447a7841d1ea242ac9aa85e31bee240482f93db18b6412c30c8169211209a49718ee5157626346fe929705364afa0b4cdd3051601fc0bd81691d29240601a892d21b2112c86b85f30da24cac7c980031202422412983050522017cac68371132e241413e49019f2600d449690d90896435c2f986d1097e0cfc84d82912b1a265c482890105361c8c15c4f93806a24b486c844b21ae17cc3688f4f083a3d4485586731f1f1d6c148909a9eab19cc7e38abb05261d6a7a8c4511e9f3d3c6c190aa9e9f112c86b8035097e5f5c8598617310e412c9768051009e4b6c04386d1125a10849aa932b0bc63d3c4a6828b0512034c7e3923f04d2094cd4f98349e9f12fc9958365056a1c8a797d3e31f8d112e22584572155112e37b810729fe3cbc22599069e5f1bdca7f845d1976041c04390cd1e5e117435f4f2f87e662249b498088897117437b94ff1976041c04383f30aa6155c9b4844b098a203423c8e1c9cc311e44064c2fa19a11e4667497fa19a123466747cda5ba178408298873226116c0c38233185d104601d810508fa42f496f90d727c6436420890ab1bee4b7499e909b0bc2178c73086d10f9a3cb4217897e8f9b04143e692d7018a123425b937d30260d940438289129925fe33892df21ae00a44bf875b05360a446fe905e92ff660448f8eed120a412c62d905f052225fa776c91f252e00a430c804704d6646c368989f04a93b76243848b199d3a1e0378b689b5f1ef42c393f698f7079c0934531a50a14c262cd55b18b2106c63d4ccb847e55c263dcc592982024c99e803929f60c44aad883900b9316609e933c937f1784131425784ae304a479c8f3137d2fee43187ae96af1e745ab496d929a5804ccf882912d92536d3282c28fa746ec8c691870fca462a3e7c5a103cd1b06185803d1dc2183494f809b29e5198e30386c12f5516ee2ff98170b76198a3d5d60d320a077a388c2292b86540cc00934681bf037c1e4439397f61c441c947a38452078c0f39347012a067401897f6872731d45f0839318c91c463ec95a107420eb462c43c980d668da0eec1a1079221fc01893de823716a40f140df86d612ba04dc09b1db903760d0978c8137046c06f809b02ca04ec09a81a11b3603740ee94f507161f3cc929a4283bb0d8c1b58175027a08a4035924111861c443d588630581046e04d81651b3604ec09a80dd06d60f24035879305821f4c3da409b827604d406f81a1079208a40ee8281013620e404992728137026c06f813d24ea046a04dc2290792068406f813502760a040ee8097013636bc02e42818b725f120eec13d026a037c0d098bf129a1e8c08d82bf03ba04ec09e813503420f2411480dd050231ecbe242bf80d60afa08dc1a102360e1a4a6c13b026a037c0d083c9045201acc2e92750cbe016c06e96ef1996515c9a694f88f47218c3d1838b11863a1a3d1c7d326991e46bbe82c28b7b360c14145bb8f461e44c6640e3a43e48d427890a881bf16f425581a1079208a403580df01ca57642dd99631bce0b0a06fc5bd095606841e4822900d6037caec85bb32c6379c16040df8b7a12ac03580df01c651fc4a698b30d8d25362de80e301be51fc2ac81a1079208a44a693de8b7b15642ab81a1079201ac26288630b7a3b7409a813b2bb2037415c4eddb4421234cc945bd86d65802060c0c12151048e2de81229d9b069c26d4763ab5a1d8a75bd0e12ce138f637b8e398c0a692a13dc00b008609ec14d8262866320bc4138d9306610cb6413832d1db91c8eab482bc8a2b14d426485850a2a4f2a38dc71b0e46263a715c85306a65a6a70cda8f0e6a63ea294c8510a8e01bca3a4213a4fe14a2102c2050426061a53fca8514fe14f45404ccd803e00541408e42982f305c20b4bcb837a049a568c62704c6004c30293b92c624e7a567c66b27560a0a565c44131011f361ad93768877189408e95490a3a135c2f287cd0356128421d4ac3885a6432468c0531c11106e0b9841a8efb2344b26403788a200da261c06b026a5a0a20dc06b32790d761ae942280bf106cc5f84c322c6017c99e944d1fd60a548bf44c380be2b0c8ac841b26564b64c8793f88837017c20d92bd22f9106e02f932b1eaa0ae49a0916d158610bc20d86d105060a8c99e944d22423faccbf917e88372b0c8ac805f26563d54136934122da10bc2fb82c301d24c6a09cc3f71122248a02fcac322b22b2c8bf81391eaa106c02f916d22c6113c226848522fa45dc3d89179101609b43be87eb1785026622c805c80bf2b0c8ac81391eaa017c136917d1bd60c6202fcacb22fe02647f5841b083a17ec09c8f55135a24a4446892300be45bc0128ac322b2620c8bb916308b20a54448917d22425814568441b80be45bc26181391eaa2b2c8bf8ac322b2) (ReplayFast.packedGroup 6 0x9ac7aa8695323503e67a783130622002c18282eb052a4ce477a8c5b01f240f47dc90651bfa4b7c96e86ff0536429c2f185e52c1a0dbcc618f8f1e3e0024463887d05a2385408484db214103e67a78c5b1dea0a54189831100160c1407c86ff1f6640dc6fe92df25ba0a6c83885e32c1a3e3c7e88f1881f33d3c62d8ef506260c4400587e7052a17e418282eb01f23ecc81b8dfd25be4b7411d829b20e2178cb068f8f1e3210bc6b8894681f33d3c62d83130622002c3f382950bf20c14175823f154e00a427f8481085e35c407c8faf04d6365a07ccc5b1dea4ce40058dfd00764b7404b829b054a178c2f289472c1a4114c61904120865aec26a81db250a03e495d448186260c4400582eb09fe3d3c62d9339060a0cfc6e992df25ba411c86785e30bca5834c6184810c3e42c47c9c4b3313a6482240d60d06de002c2fc84b309023e4c33890b89ba70c4c188800b052a3f0c27c81cf1f7d2a9e14a8f4f06222a9c6e9964f25be3bda6e9cef506223ca47e192d725ba3e3c5904aa79e9e3bd499c831306220a547ca8ef726aa178c2f28dd327b63bd41458aa72d764b427cacf4f18b63bd499c83130622002c2fc830505d64b7404b85e30bca0a2c1b798c31f1e3c5430c8f251f2619c423e8f229f270f8cc7695889f1f37f415280ff2cee06849684f55885e00a46b892e29e9f0c44797831326723d3c148908b00163d4627f848d21293d3e189831100164ce48298f2f09fe123482c4d7187c617e43478d89123e24944c189b51ae13cbe3458b7105220a547d84f2d9e563eb42828f869ddb588c34a8849265d3b9614781269dab213ccf9460b901e182a768c5ef25ee36ac4044caf811617ec1f18673036e06cc01292e50eb626b4a5f8849123e03ac482964d0d6e1b744d781ff021601147224231820a31620edc1db04620752107c20f195d332e768960687d30fa4665441baab6106a740c5fb26112b0e0148ac28cc3163433049b181ca26c2711c23333b5152e035854a925b217c496432d906e0cb201bc107006d0f1ea9f83c683df015c0f741d787ce622a01cc039018a075caad8e229b4b089c03597048ea308943a84d978be6365a6b0d31f33350f2e1e5926a9a173694b83475b8bf61d6a657c201195d34263fc8ed4985f167c6b04b93a81a3422562c06b14592afe1cc945892ff3394a6e492d8f925e02480cb4116925a445a64715807e4a3a2ddd22116b9117e9c99a6088232afc5c98b69074e2ada202d94b0e2a3fd40de908284a75564989870d054e521a0b4c367058104e609c885110a633ca09ccd2f10b233da06ac1f10696314a005c0d5219a101499c90ab0b7643642fd81691e5a04e4825800b25be435c48084112111002e2dd90d91f8e002c14a909a801704e482581691e5a03548668405267242ac21685bb21b217ec7e383f712522234561800b21ae4af412980d5267216ec86c845f0ce230bc85e445f8272412c0b48f2d01aa43342029339215610b42dd90d90bf63f1c1fb8929111a2b0c844800b21ae4af4491899b112a117c68590d3125a5714562492d81d23f32005d3392156035486681691e5a10b420285bb21b217ec1fb8139209609ac77680e9001504e662d905f02d2035499c805d082216ec86c93392156035486681691e5a10b42fd8fc7052604e2202d339215600a449640d581aa101462d904a880b05a479685bb21b24ce48558ee521ae18142028e811e5d101699c90ab0b7643640b48f2d1dca435c302840508be108c4bf4f2fa67242ac2dd90d902d23cb477290d7008e17ecb3d80e9080a117c96f8cc305864af47e398631d21035620281691e5a4ce485585bb21b217ec22f905f01aa412c77290d70c0a4b7c3338fc70c4a0a4c8598423027304e484d4ee5808e17ec2178abb84d655d2126c4232ba256444d640d5880a05a479693392156117c71c90d71b1210bc48f929501aa2aec85980491dc903560b48f2d267242ac22f84051c72435c6c4891f252a093406a90b315772aec56540d5a67242ac2dd90d90bf6108c4d689231336247c49589050ce60f8c13686172b82552c844855f08221d3c7e38f55052659349a886d501aa568a202c1691e5a4ce485585bb21b217ec1f1841d08b211044d690d72166247c491861700922414495899b080e1014772826d04d6422482584111f8e316c82f997f0abe593436a874f34f60a4c3dc95a29dcb16ec86c933921563b762fd95749d2b157c04787b9274937de0249574958b11e485e400b885e17dc00545bb9e5e16ec76e90cc8b7705a479686090b76513474090d704da37dc56290889d03117c22c9a4b039e412c13390889bef4ce485581691e5a00a46c4826d04d624a4129904b112a316ccbd905e8b7737dc03585ba9bef05a479693392156117c20e842f0846435cb3990b28b77117c6fb8e8121ae11640e785bb35f63a42740c48b21a64ce485581691e5a00a46c489291dda22548258c5b20be2c7484d4d918132692a55dc495093e558c85e497fb5d642ca496c1691e59240621895d526ca6432005d67b001652fa22fc90120be117c4968fc688bf1bc486c81691e5a4ce485586d132fe10bc22f492d8de24364480905f0ce64ce485585fb02d23cb401486d125be435c2178f8e92034ce485581691e5a1bdc86b842f005224043688c5b3236412a480c45f02d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x412462d905c864319145414169a67200160c0800306260c44af3800481f3587496e400f98420da4c80800306220c4c0e7844f000b432c854400386260c4400582eb0bf203e400787e7000605a419083f3000a00b427f84f9066217544cf899d124e26d41fb872b083a1db41bc86050cd2562c311862506e6060423c876686f30c4c188800b0642003c3f380f9066217544cf892709fe000c1bc818108f258cc6c48f2686f30c4c188800b064213e427f837900050cc6189831100160c8427c84ff00060cc41bcc479218d0cc61bc833106420c4c188800b001e1f9c27f80030d1606042208479093e620440596331e4e4114217826b17410de6198832106260c4400582eb001e1f9c0b48005005a0fcc00180f90bf2060479092e507ee19cc4948925111a24344da872b06f2415482d8f170c8a21c21bcc6d10fce0bac035935907760b0a198c6d106260c44005832105d6003c3f38169000a13e401684ff07e6000c2fc860506620fdc49289b50e561db46be86650c4618946e48373801642fc863856902b50cc620e985e800b0c84001800506260c44005847909fe3f02190c3110642001499c8fb88643000c23b83110662429c1829065064205a400180050626002c00787e701f217e434581811e3e0dcc84e83e50c2e0de4829935908f2630c0f3880b214a24dc6144379847e19cc9e0955286e711e424f84413102079c4059949207a09ac55b4331839e0c8619083110626428c23c8002864311dc001416986260c4400583050dfe000c0b4847720c905a62ed80f906260c4400585f9001e1f9c18280050dfe3ecc34f899f124e1bf483586fb000600b427f84f907ee41bc83681692add000e00283130622002c00787e701f217e418293390006176c37d86ff0dfa1a7c7d9906920ca41ac4cb899f011a00b494a892708d60fdc2ae84f909aa41b40b4c51d0302419c2118f1880071a2c00293392f1e0c440029339001e03e4189800b060a0bac0018fbb20d2427c016837709f2415c85a81cf217206047918d89085e24a462d888d207e0466135958680070c44002933901f20c4c00585f9001e1f9c338869f132e4a54232830505d604647dc8fb309f2000c7df81cf1f850466188933901f20c4c00585f9001e1f9c338869f132e0c14957849502320d6c9aa8e2d27924ae40b49065207a427411f833082d300b427c92e5030242b208cc3110d16001499c80f90626002c2fc800f0fce19c434f899f124e0c1419f81690232124a0b4d0651e3213e46c4906d039e41c208cc2eb0bf21f9c338869f133a26d4395876d133e249c44983e7047e0ddc4c786110e92046462d816906423c5430c8f288643023401295c501720c846c4861920790c868539921157a172c20e806f120105a630298e482331f9c2fc905302322af4190841d17bd04666e2904d20ae000c8294005891a05a2001c3e30dfe08fc3f385f90ce2594c474898f132e26743098615252a26d439584ed0eea18fc31b863d1b2e000c002811908d6647c1e183730d925c5a1bbc7e70bf219ccad1899703b7241447381da864341c485c905b04f70dc4c78416988fa0c4c188800b04f619c4abf816884f70c4c188800b060a09ec37f906f064255fc832432186260c44168c4ff001509ee07c83130622002c2fc800f0fce1a7c4ce89b525be1a2c4058a07140a0bac4c7872b2afe589431e8637182a12dc61c41db8dfe56920b4d09f09fe42da007c00f06260c4400593391ea2422a007c3130622002c18290630dfe08fc2fc8fb7001e00d40b4908b09fe42540ed92ed00aa014c846903b0302424cad7891f066219c423c908e83b70c440b4800f0626116ca454169801e012e2288d82801f0c447db831300160c1483186ff047e03e42fc81db20a219cc007908b009603a41688673120a593414d8169212e0c8481d861913060f9c23b908e82d3113c37b81693201012e188800f21163edc0ed9051011619cc78e80250626002c18290630dfe08fc07c85f90096425c1bb89052c9a0a6c13d903b0662423421e8d8286630f94476427b920a183c1888dcf060a418c313927904f60fa49af8ad12b3a0cc4a2996312122549437a86e70f6a0074229870f0fa213721bbc67305a3265c49f82d080972b2401286ff047e17e4025903b0642223cab64321920a593414d959d211a0f9430b855e809719cc01280470c3209ac03a888713060f944f984392119003e1888fb703b6414478e831300160c1483180f909fe003c1bc8377011617e46e68dd10642012ca5f4321885e1202025c0ed01d6022c2fc83e30ce6009437f823f135a4b94717875b123e1f840e49999120a22a4b2693171106261c975861d00960c820edc3111f6e3c740128313001603e42fc827303b64ce484584ff001e316c81d93591b7e423c14d8671011a22dc07688c725ca2b8471748c7883a10bc6709096916f59aca5f8481a12e10b40e7909285a3121484a41db86220dbc0078089a672422a007c3111f6e3c74189800b060a418c37f8dcd1ba203e42fc82eb07e613fc0078d89157a425ca458423158e4232007c91f1252239c44a82d1001e04440448113294603ac07688b681f30c4c18880f92672076c84b81cf2915076e18880f905d60c4c0058f4f060a418c11f86ff03b63c7499c81812915076e62d903b0c324ce48458029085e) (q (ReplayFast.packedGroup 6 0x6f4781426f8056009c137848d1f0506e618983050006302c007800d1b0601440da80b933920c4417581b923a248b49188f8722d6123423c810d202a48540468133126a26544db84fd244e172c1b387df0fc60de21c2d6fb31010de6175833f01c61c7c1bc851d06d2156a1bcc3e7047e3e1c9048f43009256dc30b840712e6125c43d826b11fe21f4acf436789fa489c37f84f10e56487c3b6855b0a1a1474aa5920883730c4c18280031816003c0068d8300a206d405c99c906220bac0dc91cd2456459c3f3823f0dfe0d5c23e921107ce19c413d88e92276326c1b780f886af473480881e7066106e618983050006302c007800d1b0601440da80b933920bac24684790372471c8ad91cf1ffa0f9c338823f021a1bfc0998949117e56fc30c8617092a43c418fd881238906e623c848d06260c140018c0b001e00346c18051036a02e4ce482eb0fce06e414a90131e063f947ea900b050e08fc37f83e70ce23f3c474826b008e186464d88bf06de22141c28dbe83730c4c18280031816003c6c18051036a02e43f384fd067e049cc6b85a7169e305461a96c106ce0d640358c3b17de5de452840b980be474c91792351f1208fc086848d08f2009c80b9217052a559c1f3808d228202e462d888f08aa441a0dac0511b0600340078c0b00060c1418982eb005e0d5c02f810d036a0c7c246926303723e9a18fc2eb0626000c605800f001a01441ab830500be04346c181b5063e0c441bc81e723f20cc4817437985d60c4c0018c0b001e00340288357060a017c0868d83036a0c7c017847906f240cc0dc8f1286f3000c182831300be043411f802f07c6302c00699c9001e0c441bc8f7b1f2e0a5404694a31c5e3c944478ac10d0e4a54437851d2b7e010c24a841486f3000c182831300be04340178c0b001a67240078311067e0de48f29249052a559c217914718b62d04135910c86f300bc175808d026624a44a489ad09de3624adf988f15821a1c92984950aba3e4c28e9608863f00bc9338fad037336244948133914e04ca0dac1b523fe49940de848d206906d60d8805f021a08fc01783e333920de4088847900ea235c8038f7b23ca648c046891f1252004494a8047009256fc87d91df092a620203ac02f037a06d40dc901d20663c4c6dd8d89085e247c4948923120a4a5c446899b24f63f8462d8fd704d6011cb1794e7063e0f1403a4111822247e21bcc03b091a202c8fc92631f4e10bc0828aef29f659dc1c343738c8a2e821abc5050005014660583131b06000c188858306f201440f385010a06474c80b923506630a54093405186f2302c189800d1b0667240078003060a0bac23e83730662017c086850124663e2490b80270266302c18992350fd6003c7c488a111464a5c4cd835700a2316c88396651bf90e1614d962e86e70c4c188833f06e50de61898d8300060c4419f81c106e70cc4bb491d28663140c00142cda3ea498c3f3926084ff50745d0427784ee07040df900284ef40ac8fa4271805609be013802f1e050976d4a9390801b1bdc006424f845a077a0edc8552f1105a624984a71bdd02ce5f980b28233087cacc4113a14658ac667850124b104460e081bd205d03feca684fd09ee47e2040c8cf04e101468a082912469003e00780ff006a091c2f1835b27920d9402892ed25b6021c02780d31ace2532028c4b72bc1003e1b2831106260c14605803506b64f2499c82470bc6020400780512bc20c4401a8313060a302c1ad93c92672091c2f18081001e12dc028c35b00c60cfc9768b4113fa2f9400d801d00a201ac1b28a4717fa0da41118c1310a60f6448a89191226233449d89a304de09c430c824f102219145e486c31c860a24145812731866a7c6068c15306a163cd0d999128863afcd26400f810200d412385e326720d6c9e4964f1816000c1828313020e1074976805500a2013c00e801b06ca060477a836925a212bc4a684bb09566414144836f31866a7c09383ef001e497c43c81bd0a8e4062040c035048e17942f185e126720d6c9e4964f1816000c182831305d60cfc00684bf0222107497697d706ca060496d8087009e014477a82b906d2253496886c3097612ac37c82890516063c1b798c3353e0e141f782cf09261dac2c1852b098e003c43c8a7d044a27440408547107a398a040d0190b8606f44ba8afd35fa2c12007c1d73392450c040800e82234ce418983110302522c00684b7097e00d412385e306b64f24605831325da0d940278ef525a22534c829a9f34d9003e8f8915d23e652748f0400d86ca12ba001c00d2afe003401d82470bc2302c18880030626003c0b4847d217642a4b45800b21aa0c148398f2b213200a42fa83f7123e24a448282cd111a0c6c08881192091044662d826120ba0a6c1b8809104fd003699c800318160c447e283130016003c86a85f502d23cac854968b00d6003414390490c3209ac55e923f123e1b4494b8073acca0af2006c311181605a400780032d163cac18990d5060a0bac00585f5215200941fb800b0bea42a482e808b21320a3c83983711be637c448f89291242241447381db111a4b1413b991f0bae19dc33a829b001a0444089825d05821b4432580730eea1dbcb08425da13241cc82e8371123e0a3c482825d217624a448683cf0772070c23c90d0859b239c94b94e7059a) (ReplayFast.packedGroup 6 0x308414d907700ba0024136903b05464144ab1849515965604846424d8dda0a1478e85ff090e422c1c1829b184241dc6c8805d207611646e482672ce61e74846800b0bfa0932142c1072ffe53fa03ac07522a20a3c81a427b8c9238aa13bc81107a602bc74883211a0909c630587ee8457000c99e41db8e4a1d348f541d78bee52620dcc6730eb506d63fd87ff1b2504ce30385172752370a089c51d2af504463bc826d2b6d038e001934081833e94930843124ad02e606080e3034202e4cc4857900064cf412297371bce59a4248894c81c7000c2bc811101c645aa088c113017244fc8e8800306e24cf45e7828f202903062bc80b9227e474400180c081c74c7407180030221044e2bc90a923a2000c178972522d6044694580171b6d030699e901501823b9207fc03d028502e605c9227000615e412290a909fa5ba205cc003267a47440489231017203447c38c5b0af2091412193332606441406085f10bc60054b92829b04d60a2c552894727be379c368822b05850346001932a8173000c995841d01223d1c05c8579215102e60018129048a090c99985e10026106428e80e28123000c95e407585220a547f040618c0a111a028c53d301d0036148869880070034001850500c1003603080030a060144006957f091a4732006c0512afe018400685f500a2302c001830505d602448b3922d0fce11f4908807504f60dbc07c913a8123123402840758ce20f9c11f86ff11d2326a006c051001a55fc246922a80a30034001807500a209dc0488485239d0246001800d037a4ce4809405180ea018402880030622024405c844d090a13f443640b980c202e43f38003037a17d4182831105d66b247f2823f021a1bfc23c900b07ce19c40da88e90c32185c7148fcf25924022048c0750172003c001809104e247347fe8061060a456c37f8003021a08fc0078f6b0bea014423c91c707ce19c404693b121e20de445f84fd0c2e472c22091c48173302c00181b91c76000c60581b906221214060407580c20144605800306260c4403a8091097212dc25a84a7089a11dc242880b03ce02e427e925681731f9c58d8b3314562cbc27e80cf03b601cc921409180a2000c189831101fd01d60308051001a003c6058003060a0c4c17599c904e201d48ad91d1239e473427e823f021a1bfc8e584790882471c8ea91c50ce2024203ac003001e09c46058313001a67240308051060a0bac03a8fe52026404423c901509fa403c37f810d047e402c22083e70ce24024048c61731d2177a03ac003001e09c4030805118160c14189831105d601d4796922d22d608fc0868479242a0f9c04684fd244e110490480492b1d01d6001800d00c201cc03a921308f248aa03ac00300c201cc14a8c0b06260034ce4800f04e21f9c41f84f11dea01441828311097212dc1ab847922ca483411f86ff09fa483c220920103ae185c4c7866f226e0b0c9ed82bd024e0f6c1ee82a70b426ada039c2950ce2023496194b71dd10186028800d001e302c001830506260c4499c806100e6474c9199235202e06f405c85830fd6202c24981e7214612e425b84b5094e118c2998a2b16662cbc58d86d30daa5382039c0030a020184001831318160c44039902f03ce4994088833123f101ce17583130006302c006830500be08fc0868075267267240308051083a648c494891f252a24141f1802700e639948ff8e67200e11e48f2808d2b7e21bcc47813301a201140238049032e06dc45c90fb12a6316ca36964d226501ce17583130006302c006830500be043403a933933920184028841d324624a4142891f252e241425c84b708f2044c81a901d01223f8462d80731fad044e20e99231252009c0894285804e47f48198113837a04ca030c313001a000c246806135a6014420e8c0b0626003499c99c900060184c91891f252e0a1424684b7097201d4280807322310186142847d091a014425b84b90076302c189800d26726724001830500be003c18891d3246a48bc90b87eb04f6044c8a084412cee604c9be806114c66354161428588fa12346058313001a4ce4ce4830500be0a148e99235245e485c3f5827b18b64502142c47d091a01446058313001a4ce4ce48003060a017c20e9923123e2414142926523f2491c0488c5b22990a16280800281ff113424280fe80eb0c14189805f00a21074006800f1816000c7bd8fad00ea3e2422684851f4213dc7d340759f5617ccc918929112a14047d3848d08f23c4c03a8f97052a0234a51426f9b06473a048c29106e2024413e41c1885e09acc8d41b9837207040de902c837340140df91f6836b08fcac4839f131d0146006800f1816000c18283131b06672402881b504de06e41b38285037a47348ad91d123a6473c23c823f021a1bfc8e383e7011a19c49d890f106f2252445f95bf0c2e125418f4379821a08fc47780111c52012418d928123890a16001800f1b0601440da826f037206c46058313001a672418282eb06f2202c8e6922b245e459c91690110fce08fc37f847d24220f9c338827b11d244ec64d80972cee0dbc1cf839518120acc14243798006003c6c18051036a09bc0dc8c0b06260034ce4830505d6123423c9017202a3ff48098fe5201638d411f86ff07ce19c44748e2919360c6c1cf898f0c32185c7e7838520110d9e7c18f6b091a))) (q (ReplayFast.packedGroup 6 0x4c12449c7cb24da2022446c84101ed09ee111827a91071c848e048818d2a501a422c4b51b0518cea5d8633108921fe0ca837a90f3296463b8c6715f631fa438c2d7097a60ca436d82b16bd211677a8ed082673bd409948439dea6c1a140cef50501198e77a866290833bd4778443b9dea10ea41ecef51c2d20e677a89ca90573bd44f442139dea084a3f7cef519fd1cbe77a872e86573bd419541239dea048a03ecef500f9047e77a811e8fc73bd4b9e47b59dea5d423d3cef523b91e6e77a90e68f233bd4d3e478b9dea21023bacef522911dbe77a94ec8ed73bd4afa41d99dea07623b3cef51a151d3e77a911283ab3bd40ea47499dea1e2a398cef535c51a0e77a86828e573bd48d0470f9dea592a340cef50d011c2677a9ada8deb3bd4a5746e79dea69c2292cef50a491b8e77a98428d933bd4bed46999dea1e6a343cef50f4d19f677a93808cef3bd472946759dea4cfa02dcef500b519be77a941a8cd33bd46ed46659dea375a32ccef51b95194677a8dc68c9f3bd4371463d9dea370a313cef51b79188e77a8daa8c273bd46d0417f9dea05fa2ffcef51af117c677a8d448bb73bd45db45d99dea2d9a2ebcef51375175677a89328b733bd448e455f9dea21fa295cef51085145e77a88808a273bd441c450f9dea20aa090cef5024113f677a850e88933bd4224443f9dea10fa167cef5059d086677a821889bb3bd4b2b4497832e50d2248c46d1019120602a8e0888ab670c594445399622e845ce8b9f00d628d41128591265225ec5a089ab1cf2588c40c871f0fd90b4628082d085bf0b7c6084407ac1a2dba1e5c0151a110d9e1d88131001d0b5e43582391c9e0b5c2d2836710124bcc38494b286cf08e443592f3097a663a16fc0af161d0b5e2d2880b10d608e497984bd17e2513440541bb85be0d8c3af83672d2e1ccc9e7870d05ae1964c2e99350aa651141e581ba85bf101c9e782df05ae194221ed8bf095d101ec5f840686cf62fc1b342df85be62fc1b1875f00d61e44c2e98bf0ebe01ac9cd843c85bf4f3c16f82d730e5111e019929e887b3aec16142d7b17e3bd43af96e731ea61749e7836300d612bc4319a2705ae621c1868d831cda4e143d693d71c3e196c89e92df09b2143c3408dab23465c8216bcef50ebe0d8c2579a2710c64f3c16b9a772dce63d4c2e8ee1027e04f43d687af27ae4f6432d913d0c06106caec93a90a1e1a046d5998d0fa25c8206bcaf701ad101e3af836300d60b0c37b977c87d34f3c1b1875f10ca63d42ab952b0f5e5f8416f9a2e878b04f4ccb40d7824e565c06b43bb8fce1a1a1dcc6872a264e4a1c2c37900be0bf48328f19085e41c21bcc2f105e6002a0e9cef5026a04ec0e9889682f73bd40bd43759dea05bc2dc436780d6695a1abd7ad0c862112190c2c50e32021218fc7310e7217ba188d1d70b96476216ecef51c2e6682081cef50452040a160c15500310a867229a38853f3bd428e95d285133bd4035817d13c10a1638594b2849b0a5496141119dea0b72044c00309220922042c0030631003e044800582223c74035800f310e116c849803530a2423420e83f3049a426462d90510ce600147db8b71005a56bc3ad891f0da22414b26829b2a6e50ac1ba82c0800b1f34002933c801f044478e964f02223c7401a806b212e003c20e84210509003e81d90970c32044478e80350476093484c85fb07e60f8c0359851211a0a7c0c0845b20ee551c96d808702d609a41448fb7005a003c91f83f708c619c4368891f0926260c49592952d0a12540424289809e00d496e80d30bc60a244b6429f82223c741f9945d2915003e12690990bf600b41fb8923133624a444a891f252e24ac81d861902223c746e68dd1009a101c763800f05260a82007c29f2ba24cac134800f20ed0a86482802d0c3217ec1f18673260e5934cfb956d0abe3914ad186d30daa0a7410e874f02923a52133c5fb07ed04461f9806302221074211842d085e42348499097158e38f414183108223093484c85fb02223edc4d68923133624a444a891f252a24ac18f80291b9a3744133908f0ce20234adf95c51d02594c2358e2f019e1ad407688490b1e065c3de81c9115222bc4a589691106261c4d5962127f6144caa586dc84cf093484c85fb02223edc4d68923133624a444a891f1256241418f802908c6099c81d8c5b20a25934983956d2b460a6c06686b711c62124ace82a1211a4c5cae088e484cf0c8484b835704ce024483b4357808e093476e9098866300a403b4321808e093484c85fb15750446126909933020c7c12690990bf6248496292df212e018c712822b001641dc02e811104da42342208b40863f093484c85fb063e316c8288f2f047a4b7c712822b267a425c005907705d61de4136832112424b142e9864f0d2a17646b84321849a660484c431fa0760c7c0e0909701220c841339076838300a40e04321a0760c7c03183f301220a0c02e845917390c7e023824d213217ec03586d1135a247c4949297111a0c7c83b960504ce2b0c84b90930c0a0af414d825508b2626218fc04700d6024484b8acd05790c4e031805c862310742178423212e2b5484643059dea1bac33e424d849a579c78e4285afae4232126c24d091e3eda126c24d212e4ce4845842f0bee009403186f108f6423c1fb891f12524a5c94a888d0706) (q (ReplayFast.packedGroup 6 0x340465f8349221503fe2e58569023a074c07f45698b6a16c42d78d4b0b3e350a21dc4570806000418285f902ba39ec0cc84ed1d8222e421d802d31520fdc756891f088624ac45b8e9688cf100c00083050fce119c72d443b884610bc74b8edf0dee10ea233c15d08ce00022a4ca930973356ca178bb088cf119c2e5871f104216d40f981fd102a16bc03585531a5e2a646a484ab1ac650bc5dd44678b9620840f981fd102a16cc2d78d1d1a7601ac2558a8d1aa650bc5d4445782ba360a201c00102ba13fc274850308ae100c6c18e7288af13d427f8d831ced100e18280010b06057405384031b06018473584430925100e3f285b50b6216bc6c18dd50e6e16644b7892b252a100cadf8e6e8807047433a80490b6a16ccae084091cfe187c7028e390dca1bcc3b3430582ba018400085b50b6216cc1828e8308063b5c2428ee309d2140c7648df3256a11dc30185e51d6a3bacaa4808d08ce3a7c4a092c12a9605dc6c3440380c20c147418061000213d42428ee2860b0184000830509f23b5a182c00102ba01841828e9f08063b2428e850509fe37cc9b68ee32bd617ac2b681730dc5110e28e849f082a34ec8d285cf0cd1100e2768000860b018418284231b0e00042828402860b018400085fd02ba62a42768eb51d920c1427f8ee2880705dc6f943058b6216bc2e585691a49057620e8061000216cc0ae8305089a1164220845b1d0639acce48e7f1aee557486e89351c7e2364001840304d6381462d9a5332163882201c5b321ba38fc2bc8dd50006394414a82fd16710c160ae8061060a4ce4741430582ba10742da85b3060a110c22b844f08a23a6c6c28049080624bc4a195bf08ee3ac222bce7f08ba024402e44438872110c73f430582ba107400085b50b6616bc1828777097210e427a8e7b08f239bcadf8457128912e6000815d060a12e4735800109ea121474b44b9860a1ddc20e85b30b5e5574498845792ce1522182d3391ced0576182815c8853107c1334305860a107400085fd315201842148eb509fe11e477144298bfa62a40168267123e24acaae8e8d08f213fc74b415d860a00b420e806102ba116422d8e9b1dd6361413385dd116d057620e80010bfa62a40ae4305883a00042fe98a9088200040aec4f9110a11e475540618002057424383050bfa1074345847b096e122c25c84b5094e0184c5484ff1d590c160ae841d091e16d42d98d9f060a11742218d771cd60124201892f1286100623d98971cdd0c161828e7702ba000473f8777096a05742da85af0802663c3d884a71a91100625c815c860b057400085b308b2110422d8e7f1cd635dc2fa90dd184238fa0aec487115e21d4000847b0d7e123c6cf84571baa122c73d989712824b040ae84e91ce50576304815d1cd616d42d983052aba100473f861111d50c160ae8e6b0c9a1bac0ae8e6b0bde19ec18281771cfe10a46bb46eb8b6a16cc3088409009219d2326c64d0ceb05dc6bb464d8bca16d42d98429009239fc20486eb0c3e692c702415d823a552428e864d0bd617b42f2841309ae12840ae86750b9a156a457c8750d7e00042fe88af315213b427f848b03323b0445f8e972a92147432685eb08261aa4254843d0ab522fe21188b982ee3602457c48f000213fc2458db090eb121c000848b10ea221627c98aa90eb39dc27a8e7a8e6f070c72846bf890e11ec0008e6f09fe122c756464daa9214742f587372471115e00084870a0a140c2458e7a883f1774aae419989fe14146f44061904216d40f981fd102a16bc54593991a8d00060cc8d8b00c20004779848f090e11ec6dd8e891d72625c4a092952582247c45b8d891d463bbc31286eb2ff1066600095e71de5018625380011de64f8c6dd847b0de212d42da85af183216c46a18609091612e43158a8b034602bc58c40018002066475c84771d1201842208edb08f213cc77340618002066475c849f00c21a2c2da85b10b5e3444689892d08f2346477387eb1ccd0b4602a84452a8d066603081991d1217ecc5484651b76250c4919923020a316400541998002040621c8d8280c3000420e80611dde10740808d8b085e0b42080c41d0d7e00067518001083a0404777842105a104060cc8ea3000210740808d8b08460b466c18e8882033a8c000841d0b6a16cc01a8457020e4bb474498870086107c70d8edb0c3e05dc204892f128656fc75c82d108f23b9a000c8af1b1621d4495891f0002115c74481011b7609560168266800322bc6c588b91c3600d4777800104d239340018242800322bc6c588751256263445c8e1b0c3e3bbc2f98001126a221412a864d05361b441c148b9915e362c43a892b123e00d4029803725da3a2422d81011db656bc6dd4001915e362c43a892b123e0004021803704ce3a2243ac0350b6a16cc201955d00863bbc22e92ec820322bc6c585b50b66040462c800b1172247c49584032aba010c43a8eee917300bc13348af8b6a16cc0248403125e250c45c88af1b7522e62da85b30092100c495891f125e250c01295bf1d72099c23b8e88915f119445748b78b6a16cc0248423080522be23e8eb88cef15349a494db046a219433b9314914f020c03f947f2519228e009801b2fc9228611198288e23570c0cf8710884f3e04103c20708562e0a103c207084e10947c24207840e481a44bc1571bc6) (ReplayFast.packedGroup 6 0x625c4aa811481cf00042da85b10b6608d425480e72a8a34e4c8c854d02ae56c49a48765096a393cb318e570e7d039e25a8001095208d40b0870b26da15340ab80e70ba269ac39f8e572cc6166ca98416180b212a4094859b28ca5324ae5847502c220bc2a6934881cf1d7433b405980b212a4000831701cd05860008719103616d40fc81f3102a16cc58a8d4108023362073c05908f200042da85b333660584073806b2a624c549c18a891a1e321469f873f09760b5c2a28d3d19f60d3c29f4161a9924c62073c0e7262a1cfa073d315270e305a02cc0e702c264242d885af0b6a08bc6a18473016a0fcc000806b098a016418a9a9100aa0a0a02cc161045e01ac26280e70b6216bc2da8d4308f211ec2018001103607e40f98815191206646a5873f31c2657c2a990c100b22c642b9867c83332174c57416181ce16bc11785b502c232e42d88d4308f211ec23884730806000440f881b03f207cc40a840f081a12dcd48947f19122c64caf8d4b11261f2444d992d19b633f46648cad058e19746b040e78b5e08bc2da85b11a8611c42398403016a0fcc00080e70aa256c408e857329b620ec300837508c1039e07385af045e16d42d88d4308f611c420180b507e6344c0f7817900d605dc14184c481cf100cc448199000211ec201822f0b5e16d42d88d4308e611c468981ef00d6059c0b984c508125f4c2b885733542016c0739a91055e217439f44098b6216bc2da8d4308e2100c000860d107507be2da85af00026224a6d8d49107615143008ed71d26040476941998b5e08bc2da85b11a8611c42398403016a0fcc00084b70aa256c438581990c0268ac9cf4199a7a203dc23041618806066497a816102f253720b0c5b50b5e08bc2d88d43080606640b084090c6215cc97a817103de145a204d50915964b52117c001045e11b4aa2422f893e100cad8846d093e11e420180b50b6216bc25384ab08de356c11785b10b5e34941f980010eba20ec6ae81770c02190c7629752880716c42d985af1a7611b46a6440187465bd20ccc6c10001040603080b5005a108421440ffa35e1cba05ac0b5159203fa05ac0ff083a01840008101016a39fc30086f7349638140cc8e6f312e25049608400833339ec37b80010c021074d258e051ca211ec741819912de24ac200c1d315aa39aa05ac1011cf6018400080b51d0639440e18295264e31ea05ac1011cf601840008607016a35dc012847b1cde625c4a489450de222544b884012bee388458e8e50880316c42d787d90e6e166205ac1011cf6018420180ff016a107473586170b6a16cc2008941258210240219546816b018c29983fb086a24f444f81771baa00ac0df81f303fa11ec2008e6f1292023444a80f50169100e07f8e77084a39ac21882d11aed0406201800100c211e47378101264e3752080c5b52b7e252444a808d0ad23ba472840ff8876129c22b806101fe040421d84430b6a16c42d787cf1a85115e25a843a8887375425a85b50b5e129c2218b18887703fc0808dd500c210ec22b8e7b037e041222bc5b50b62115c254859b1a21115e21d85af020203fc6ea8061161a110e0de8e50887703fc2d885af29921f3c692410181fe12140f3810087f3625c9698e02820301842428101020a06fc0de8e5a820b16d42d7843b096a129c58c410187f211dc6ee989712824b0408281011bb10fe6000844307f235ba221c48500020fe46c081bf09ee10ec2268d7e887716d42d78b0709522c32201c48b1d050c1621c806c833316c42d781c30fd6166208ac705022a5d6a030c0611b1e03fe993800080c301846d880ff060a36d422c850103310c160308db1060a368c20185011b3d100e00085b507f235b424384772b8236e46d3892f12861192182c0ff00c236c4000844109d614046d48d9f0e1614749f694848333360c6cf40ff80c236c427b8dac80c301842428d9e80c30004277802f09f636a46d6870b0b9601846da84590c021fbc3ce87fb0ffe156c287851f0ca101862e580010bee122c23c8db91b4e119494a891f07ee362420e84211ada368cbe3851d235e18f42ad40018332018407f80011b0612142268db109ea36b20ccc48900c104162da85b33125018607f800100c204140cc8d9f1cf6140c62c8dd48333041403080ff000213fc0cc8c591b61041603080ff060a03fc00084ff020a36c2182c1051b3d0576220844280c303fc030848d08f236e46cf8da70ce211944a092952582265c07f80611b72000427684f91b5236b42e58d9d0fce4b0c2ee82910a3a36646d18c5b03a6365207fc15d0002100c07f8305110a360c73d430581fe0c14000843b090a115c23c8e6e88af16d433895bf252a265c1268e50887717e42da84f9087611e475592af0fce396221dc2951cb103fe00083050bf216d422b8467087603fc23c8e6f255e15a614a8e5081ff0574233843b0b96000418285f90b6a13b428285dd0bea15a423c80ff1bba4abc14a80048ad3172c2b48e8f1bc2180c2d485b50b6216bc23c84ad0b3e3a9c5498b25015e4aba301c5cb0b5e34c421181771af517d62da84790a3a3a9c95782951ca917762d885b30b5e355c2cf8d4c83a716d42d996bc81ff0574233843b08ae04742e585690b6216bc0bb817903a603fc09f96ef354215b469295eb0b564dec28e855309564f94b7399031aba)))) (q (q (ReplayFast.packedGroup 6 0x181c070c741016b1cd407080b5264e5504cfa40e1adda08a43c7872d0e66216c05a843d05724ea427e82cf08921fec0f3935b01c20a7a0b2c16502c6059c02e42af827a08a4a5d937d3026534c9bf85d7108600c4a8d805306750a7e0b28a5c83ff52d46fd4001800232ba0fec001256507e6000953483e7000445d41ef800222d20e9c00103fd070e000898882c300044c3415d8276040a099d023026606ec88b8b3f06822cea02dc05b04c904ce59c8bd120460d1c0dd8bcc822b505438441058c8a5caa080ca791aea4f8467c8a7729ca3a944bb81f72865039e6988a81161a33cc607884d28b607dcc3d40b58e6a1ccc99d40618ff204ca02cc2332a5d00163ce8cc28003000496e800480031834000400581ce11e405a80590a02040476784ef1d82057474b8005022a3b7a002c0b500b214040808ecf09de3b040ae8e9700021c2c00280e700c200b430084590f3a1fbc3a094c90cc60584082892b123e099c211830d1b02687401a920b0511041600088b703a63604b248e0e80b3040402c80b5000237a46f284e71bc205746ec81151bda04144b7892b116e074c6b796491b8105760ae80e6822b02d42fb8061005a108420f83f6820b000402c80b51bd204046f283f30b6216bc3f787d90b32070cc64410180b2041405a40e780b202d40738101020b13ec2798de88203039c02c80b502023ab42808ddc8203039c08080050b9e01840739897252a247c02c80b5000207bc6f484e71bc204146f685f71b1262a46b7841d084204546ec410581ce0014082800083df039c00280b5000214042778ec103de3b7c082c1050a9a608a0f7c0050b9e039c05a80010bee3624c918d81083a108474b81158a3a5794251829e820b1c2c2e686010fde11643ce96c50f923dfc2ec851f2e95040602c80b51d9e14046f240e7800a166c07380050b6a16c425485a7162d039e00285cb00b202d4030800101ce37746f2989709c24a546f084a90916247c38584db1be65774ad7801d1bda3a846ec40e7816a100c0304005800a16c42d780e71a4a16d46a184ad152607cc0fe8821102a12ac25c40e78b6216bc00285b5094e350a002c00501ce167c245847900b202d400081051bc237cc15784e11bca1fbc6f68101085e37641688d6e820b041400280b500c206f42778e54820b0014073859f091611e408a8061016a00b42da85b30b5e2c7c58c8105165e07bc2558b2b0d2a0fd41fc84ef1d4d0016073859f091611e408a80b5000216d42d985af098e07e40028b1f1632041459781ef09562cac1fa84fb062a2d5c200400581ce15ac2b680010e16167c245811500b202d403085af081a37ccc39976f000a0a54cdc440d80c216d42d7840d00d62a2c0578c18881b02d427d8061037a039c2b580010e16167c000860d0e761b1431e8e58881700d42af41f981ce122c23c8115016a018420e84a7020a07e41578403837a13ec72c42af80b202d40308ddd1be617ecc5441f98aa234ea073c0b507e6039c2da84ab0b5e045458c81c300b26322073c115016a0fcc00080e7055e50f4253846d095a124c303872b0c56533c23a820d2c3e1c2c36284a5081207e42939593334e219c57b840283f3206c0fc85b30b5e337cc528a8d1aa626c4a628c4a8813181c3fe86a50cca17ba157c1150b6a16bc58c81c30805039e03582af022a20840f981fd102a16bc20181c301cd100e02c80b507e66322157c5b50b5e129c60c41c380b201840de81c31bd1045602c993b022a12ac25381b1016a0fcc00085b10b6616bc15784790b4216a4c508d4d1ab6357c1fa84fb09de0c543f784011dd662ec210851d1d3d100603080b5005a1a541fc8eb11d4e0404c53431580c202d40168ed7062a3aaa1fac05900c202d40168ddd1be60c5634a83f8855f045425684ab094e02d41f988210b6207cc0fe88150b5e124c23685491a4908be37c82ce83df016405a83f3000237ccc5d84fb09a63b5c08987ef1d3e1084775416180b202d46f985011dc504562d885af0b6a350c02c87ce81cf2c345128b2b285e2ac202cc001022a1c2cc928001022a1c2c9b6816101ce016405a83f30b6a16bc3e497030b3e082c24986070ffa1a94617883b0bde1bd43cd850f30fa1b140bb8c190aa22f9c689411582520164073816103de02d41f98001022a572c23a8493104a20c4c8c8790822b058402c946501ce018405a802d1042206c2da85af0b06122c2cf85a1045e04144f68b19165e2bc42558b2b022a0fe41d08eec822b02d41fa800102c20164a328ee107c63a9c75a8e3109c20454382868d1d56255c45e87ef0c723ac2117c1610b3e160c073812900021c64410881b0b6a07e40f981fd102a16bc15781c9116227643f8822e855f039c41085b503e607f440a85af055e336c25384ad095633445378ce3285e2df2157c0e702c216bc2cf88210b6a07cc0fe8815074608be6a584a7095a12ac6988a9b1aca50bc5de41efa8ca000438c881b03f207cc40a85b30b5e337c11785dd0b4207ba117d4650b5e16cc66f80010e32206c0fc81f3102a572c9c68d5703df100458f416181ce16c42d785b51a8616cc6a680012a8a1c64410881f102a64646ae81610a66154469284ab2cea356a0b0c0e70b5e16c42d98d4d00025514c8c8d5d0b6a350c02c80612b624b5420588c31a4a15147558ebd1c66) (q (ReplayFast.packedGroup 6 0x216c35582ce820f041c04345af98b60a0c25b9355006a021c96d85e31acd0c4e2d9932702f63f6424385b10b5e16d428083128b673f642d9961702f516d689491868b673f6424391bd0b63122c7ec45af9fb2122c7ec84871fde16bc7fd84ff1fe916be2438fef09163fd4993850102f5169e37c82c28b33301425f8a448adb305460799cb17f915a6429884f180914be42698bd33210cf698193dd267a51340488aec84c717ac2f282630679112e0948583037e31ea205d79d32510b762ea98fc857b1e643ff8e00840b36cc3d84135b17e234c1198135040a115cbc68517057904d6ab488d300d6131411992f31052102c0c58033026a0b74976413584664bcc41398bf2ad219ac118813511a601ac26297d508ee127c23c846d29b6112c1e28d2124461cfcaf590ea889708ccab488d300d61314c5f849f25e6209ca6d82bd9a420af2205c16300b90b7602a82dc85c309dc035818908ae157a13bc035007a062209ac277026a665a15ed8bf2ad20174335827704664bcc41488d32faa01ac15e92db29d2131407282e10892124425292fb08ee475c80c922318522c9c14a925a85c30b4402e4277aad2234cc5f97d500d609dc17080fd0cd647bc229826904da43ccc438f7287a734dc6978b1128d234ca170c23325e6209c46998bf05c109de02e806b317e55a41e9823325e6209c46997d515de102c03592db29d219ac22b81ad027e66fc2d597d729b63484812827724a90f4ec5f97d5089608cc97988272ad2234cc5f97d50a5e01ac09d83d28a5f320c56c83b717a50f4e2978721076a2c345118b0907a62c3c29e984e8a5f2e846988351348a03f2225d6f703e10b86690813b82ae110c297413584664bcc413813b089604d409e806b0ad20b840d0855f00b915a6c5f95690cd608cc97988270276112c09e97d50e7e531c46992710b76017409d806b25da5f5c02994db1a42445407e826924b900c60c4999700624a32070c11d0e1603820f7c0cf12c207ba225d0810896455a2a7c1552cd9152603f80831d1514fe31193db107a587c15399d50431149e6d28a7915fd0c4e8c0828f22490be639f96f300150bde17c82f7001503f61898f6101fa4d52038c071339e6192248c49109890ade23282b68a3f58fc9b8451390a621346b44125824a5c42013c02b004e3c02279d3ad2ca90c665188a67063112b675b96672ce1108eb4192bb1c8510862a99368863328ec53d834714d50b9e08397ff0cd505ee28f817b090a41e20bdc51f02f6122c843417b8a3e05ec2468fb484cf3984b42417ba0ee0a5401683f30a3e05ec78d964f210a1084133892328ba4cac4cd800b06321f9cb2984ad20fd05ee83b8295005a17ec34583f30a3e018c2798513210a181437b866b0cce5fec912862520f6108c1338923256e4af402e817b11220054173904f06320e041454513852a00b42fd84211b12248c5a0889104d6144a28fc51f1f6a14fc8439077052a149a29fd3390de214fc84292bd088e330c3a48ff68a7f579c78d851f1f6a4ce483c802d210610846c48929112a152429f90388a9317dc1358fbc8a7f316c8278b1d20ed149e28f840518f5147e2448e251fed108621784211e360b4483d4513a072316c827450f8aa25002279c41d20f21e5c84382671246266c83b84f3267a38940058319258619c483f84ad1fed13ce20e90790f2e421c133891f252e248c2fd805d1e363ed4448904f18b640e414184f305360e0a279c00908b2421225cc22d29a512b6c88907c891f12fc62c933d1c4a0c6223ac60d0dcd018623a969700c227aa23ac6ed31f50a7e42e87c921fe4bbc14f82ce80c34f4c35186a70bd60184af644718aae0d8c9ea845d2fc111a616298c284e3212423489c104e21e044eb881d0dad11a642489a913aa545a232c23302ae0dac9b0967d0a9d115e1009994888f593c02e438b89b25a7c0f441e5904a0e2a0aec85f28e1006600c845727910066029815d00664bb400c846908c90066029817702ea058c09e801928550576029803325da05dc0ba81630466111c0ae88a714c6024c0f2444782ea111c11992f3104e518c9e4446982ea0aa423344478616111a233c06b0e45119601993890a264f940d3998488af08cc0aa937481c300f43068317324a03840a144499cc21312221c06b02ae4c149a4818700aa4b6c07b443bae9268d221ac70f13bd10c6618942d180910a600d8ff2883f2f4c641869518fd03e66aa96e2807312dc25f803900624b6c70488d1018a62fc027809b01f2253201cc489083e0a0c37b86e90df2389425f87ad0f62505408a875f08d2004c00d803930ce0312212d37d3195107e1b4933c88371ba4167440f881e10b42158fa8881f48c42188f8685bb013c252416f82de0b72206c2292f61100ed0a869a80af450489c84f120a500e60b381730bae106c01c805728fd100611a865e85cf1e743109561320620aa157c06b145d0ab615682af15560e6c5bc42af874e5daa08dc70d055e1ce420082e7033a3b84114811a8803068465482af0e72178c11493db0cbe0b8a1fcd42108b645a2157c5a9016a0abca7981e686134a24c2c42af816a1c343a0870d06120aba1fac4a108250cee24787f90ffa0a7c167864f07060aac11488010c464d6c93981e7026a04ec035998f12d90a7e14f86f1062b01acc99429f8e0e) (ReplayFast.packedGroup 6 0xb8c59c83b51156064459e97d10e5204c499a88192a3a5ab40fb8193015a03d417a8b430652129c2638b412e0210b428442f58936590cc47804929410b8e0938b49169e036c1b28233317e119c09e871f0a86381c59e81ad2bbe0a9428b82b788f2630206dcac50b56049c4f78b4913e2160c06d8b4b268a260448d848b056e2cfccf6943b02662cf43e5875128e62cdc7be9a7705aa270c3b142b78b062d242d580db16964d144bc89c1317e04f42a193e52faa2ce419f835f0e4a2cec3a6929a81b716ac5a485830d52036c59f9479167e049c1d3839516722cf43e59473027a150cb0c833f1efa0ae4b0182a32e45036e09385ab0d522d1c5a485830662049c17a819704424f9459c82b501b653c49de88a9027a25a415b86611689036e11993e501b662fc3e595b932e24d9c33682e307d90cc6110880f102e1f0c2e38b3d12f256e44e0871932e24f94c5f93f9027a150c8f542f582624f9459c41cb8b2a1ae405781ca84f316dc5f941df955234da0c2c1850452061c0e88202830b020c114934703be020c11499630309014629e9505274601420dcc37903324cf4803419986f20bd40074115822a002c00782f320e1045608a915f05fa017a08ac2f133c900a612c915680470bcc1bb400d80060bac99c80c50da20a0c143800d022a37fc1869327002e008c0cc802905364f9415c4199850e4ecc13681991fb63ff47f28fd52cb106663ec8199326206e47e284ef204106e6217826d0da2365a08ac00d10ba1f64001933905060a1c31a80c52a5a655cd0981150f8a06e4136813d0ef258b4b2e8fe100ea10bc33999c683733c0c78987890a0a4dec77b400d801a000cab441158c6a1594780826d02790036001933905060a1c02e82eb018a1b4415c829b001a18346ff830d264e005c014826d022a003c7fe84ef1ffe38043858420822b12b49c2838680533c0c7888f011df63bf477b867305220dc40868501316e09e47868f0711aa63e443e8d8d1e110036062933900060ae414186c3050e18d40148779001a3c0c7888f011df61f9c1488c3b0f12141443191350ede3bda006c7790c6a672414186d104da04f4431941510e604549408f050ba6264c4c8888b133606e480a8fdb1ffa38d400641b980860cc2014c6d1202e3c4c81a90071fc201d421780290371035e14a8bca818b031405e933d0006667c01d84bf18b216bc2469813129a1f34c3340c5a67a000c01d84bf01a6031406b82b525ba4ce44df8283096e4b6a06bc0d70d521234712880a81af55fc99e8003091e12fc06992dd0bc200ec06280932576253413282d501ae4f8c71292df18b2123425d84b70f9a17bc02e93930a6655cca4a81a9059a461c1368f748b5f4cf400184bf2cee12242d743a5874e0e9409345f58c0a024499c8ace8a53089429440fbb28603ea2f7c4b72051112e053844a8bb30bdc55c420f841a083a289c8570a250fd631483f48853004c21445d78122111a08fc20d023d12f610684bc8ba30a4c41f453b85222242194c1ad065113762df853a8983216c40142018eea137208fc201023d12f610087e287af0b5419a43d387a62a121c8c391219e429c27390c287235144280995c853f210c042413d827a2eec1c8813d17760a7c25d8bbe853f04f45dd829f05ae2f0c5a684bd095228eccb28ba6853f04f45dd84b5172204f45dd94c9156a087c14f8bbf10ae0f5c09e8bbb29922ad42eb8b9087af0f5c5cf8b91053e2efc42b813d177612f42548a3b28be2e9a1c8d4c915690a7e2fa813d969a04f42df829f2f222f0c55a8391177e12fc51d84979d4a53940fb987512ed0e4614f8bc3027a2ad429f8b4c853f2d3409e8ab50b260a7a159d40318810a7e1598bbf027a2ad40358a3b28524f8414f42b3897e28ec09e8ab5169a02bc2558ba71882226498685d1176a125cafd829f97220ec49f281f0827b0acc5df85ff027a2e4414f83908567130409ec13d177e17fcccf413d827a2f0ccb58861045a08accee8bf2827b08b45a686950bb22d541598a3b044a180c2f7859131be093c09e81f08bdf2d340d085ee8c0708945a68695014e030c05e99631a062e9c0729325043217be5c081a30742541c5da45d9969a1a54a0b8b810bb201ac51d45d98d6e5234cb980a70b0652a21c8cbc30b7e16442ec85ee853f65ac2df806b05860a7c5da8b910b0a0e4214fc06b32d60ae416186c3053d17fe19f85ff172216fc25b97c92f4917fe2ff82b5097e28ec1b2835f34762ed42c286028bff08b415a8b55169a2e0413a886906ca0d7c0f88b7507320b1c30386e90c4e457488e816d0bfd181e2df91b48c072d3415a85bf0c062f0c112836506be07c4b799a3b07662ed43de91b529ad180e354953f31ad17d625d8bba8bdf12ec5dd85dd8b2251e22ecc39117860eb45a643919776216425f8a3b044a56142e3897b250e12ac5d38c41014e0e4455a85d787562d321c8c6a902362fcc5c0813d072207c22e8c6a90333167c0cc453f876e08842ca8695110220649fa44c390c256e4652880486775134999898a823753d408d9a9e83ff0b0c0ff8861067635647c8937d302614fc15841ff85862184a5d97bd03ce604c0ff82b0850303f427d817a83a302f4946822903a2130c14045bba03640622dac21f044628721bac08725b60dd2173c6f705cd16ce4209a908b63))) (q (ReplayFast.packedGroup 6 0x2dfa233cbb900d628e422b8b4a822f16dc08b44578b2a125a16bd8bf05ae65bc5b242d798e6115c5bf82eb027a01ac51c821d0e4a04c416b8bc10e7e0ed44598597176647e4c6181ad0faa11e4a074457827a31cc5b988f105ae2f0221ac54d29b910c62db87a2882b33dc1d78b1088070654a1343fd86a62e821a4d6e501e90d0635a885529c10c862db98ca860f4a8c5968535164509ee418882508e903de8e490ec8107020c03f928301ee061a104c4570a2e10d20ffc28b1c85048610c81211d9907d63d8813c829b104c20a85eb313505262a884d88113000c04480132b6502fe3df95ee816f01ac16180bf184a02dc09394c9186214d40358a4d317e30dc3a596e312f225d44b0896902921684615814d0b5230e20a6c4c90a6a1644cd64149b17e30dca648c310b6e02fc61284b906622fdc0d192cb185502de0358a4d017e30940a48c39016e0b5c25a9983180a304461b97130e9609ec5a540b780d6293410e80bf184a30c42c985350b8625e44e080b704664f945ee997107c262fc65e833f03fe30da05bc0bf184a30c429a81b1180a10c405b98f6829301ac526821d017e309450089ff0b2e07d4618853529ca25e44bd898112c22704943891b289e30141838c370e961c7cb938209236e07ec0a78149029a53ac07a8beb015a02a4031826d210239744444307a9ca260448d944f317e3012104c0bf184a30c42e28c2b0a6a1d2c38f85191c0e131c1948bf683eb02fc61281f504123014a2789151232258449d94131856166c2549315096a306c61b9819182108260fa80bf184a12d46088537060e30dc10483b532de2f72183c06b149a087405f8c25262a06ec2cd84a917d630ac60d83c303df61c40cb81ee841302fc612853703ea01ac526874b0952306cb4780cf07fa257c4b189a3129e084440c849c83eb08d40358a4d017e30940fd814503ea053c5f581bb186e1d2c29c820918e63012104c8470b2e08741d7944f1372315c48c833f02522274a6640e980c603e205fc0e9186202fc2a58208860358dc3b5420981d230c4a64812704122f7409880bf186e1c94469830100160b5c3fb430181d230c405f8c3711a62d2c035854d149a05d4a8684b5182220442a298d8841365bc05fc2352992301405f8c37262a06ecc8c886531122fac1048bdd06d257f4a3097c70ed5082609383410412166c61540bf980a01ac52694c9024e08741e28c390d9e165ca27871f122a246448889130a5e23d44588907134630ac05f830717ba04c41a7846906010c1e60283c52992049c61c944f123222c448889071226268c05f8307067e0d241904307980a15a41e294c9024e30e4a278919116224444838913134602fc0358a4d043a165c367871f0a5e30ac3f888172b36151460895e102ae56ec1839460878b15340c8c2351c9d03a60748191024e164c1e28403180a274419f8467186e150cbdf834f22022fac5ee974117ed119e0dd85531c922fac1a08bdc88070f141198403186e154c221440381d24f945ee8131078a164c0358a4d3172150c392897912b6141c263980332e230445f5977916950f162c980e90e8e1da43ae8beb186e62e42a1897913825efc60293e517ba0d140ffc72523d5064607485a901d20e0c11485b700d6293425796ed32d6218461b835f05ea0cc45a581ff17d60674bbc9281100e60f460840e99872164461c80e9091e049c0358a4d0a1a0f142338c370a8606442014467987203a42328c050d9e51e2201cbdd067e28044ff83cd0d7226045fb891b2dc2513c5f58c0508ca100a1e2c33f01d2049c425806b149a08942868c110a8217244ba8981120e246ca278c0503222f741e298bf17d6100e2338c368323212c11285c912ee268c986897912b60ed4be881310e525c040c895e3328e1ee43dd850b09a217ec201448f824e30e4ce58c0509363044247836b06ca30dcba18bdc8937672c60284650aa230dc2a196fd01fa0d945ee448f909601ac5268225182215042e480fd12ea154c4838c372e863e2c5ee83c517d5110ec44846506d6110a074c06b149a0894074833f13a230141b5835f186e3e2c5f540e9845216dc0358a4d044a055c0c393710a66154c2a880632daa30dc60880f912f6029c94380f5018e366c5fb8b4b29aa5de40748bea878b0f1497a4321adc22faa05fc1271872165c602884d0d9e087c5fb87bf278e02fca9487f102520c845ee43c5858a0b54a948bf6816f30141d28bdd16021b3c09383c5091e0cfc0d68c2b0b1215249a18559186e02dc5a543c5824e0f14602848fada22fac1a38b4a878b301442c8c11041a06b46158589322a27444bc8975067e25844b483c5184a150428a856330e20fec2318beb2e8220dc1fe84a518350f1619f96e117d60d2461b812590b61cd470f40e981d22f740928c31318a0b0a092cbdd04065cdc5a5822906b65b9c0dd865f078a366c61b81a3024a2fdc61592cb184a1544a848c1107f639d2233c34b169510b6136826b064d100698e8c4c85df17641774387826205ea1bbc3530c8a67ac1ec881d13910dc60d183318b6e687a17ac22d034616dc0f142e3a6863cd42004193a89e5ac4a2140db81b62d242c18193167e51e42cf84f28327036c2cf806b145a036c2ae8127169208844f789f10b062d3c42594e512f225d44bb897b12b6252c98689a3250e) (q (ReplayFast.packedGroup 6 0xd3c07995e917f91486ba69a608a3f511420c862d22ad146651a83531509105620a946716211456031853301f111462db851e881b16dcb8543c9843a088c57c42059f1a48f4217920482e753242db840c82e32984c2280b6807f00dc0b88173040a4d0418b803702e605c422787b0806f038c6c18559007e06244518036807f360c2278451007e360c1e485590f620c5c29544519b0615642288f34840b01b401f82048a1734842ad80fc899b6ad4266450980d656fc98793088a0f09741bc9173091d097612e800e8843021c2104159ad3e13640ac936889fb00b471b44d1a6161fb20dcc295037113362b681268727339c0d08392899309544d68efe89731de409e44b3a2160c4cd57449d862e67221aec6430c8e04f20e5c06b1842072a1acc3170e7d0cae1ee83db0f160a941ac832a86730ce4ca2835d2976565224dd42529be4d1224bc5ab08f25f9a1dfc85b077d0266b278091317e0264335448fb3760de402f82fd20c911d619485aa88d30a9c3c542138e824d9c38582128867098c00293272c9e06221ebc3d704c711a4001879f08660db40aa928b00261cfc42e84750bda1c342ea86c304c511d63008003340911a6257843380061e7c02b843288cf1ffc39f407180e205ea1f6c6b507d9110e35a9301289110d66978cf719aa44045884429a97613f21f6c84f0db90f5e002805c87ab06fc2e841d583aa202a1e2d6a5087d0efec3b87af32fa16c49cb40ef915a07340fb812901de018ca97438b8b6e1c421a7c5b726e10cf62db8714829b14740a64311ac5e3f3a17cca19146e165451e42d78ece15c471342758a421f2c67341ef8fb20be20edd34512f64a1c112932d04da57fa0e5d7d535ad07060d696ed058506b605a86f131ad06462db9786820308d42a6952e81cf60d4ab980e72fe604044e88af880af0d9402b8242824b0834bc640b986d6640202bc0d1056a0d7c009825f002e12dc434836506d61b4403580c50bea0914a9f8c210af24c0c2f282e5032206b402b8075824a01d48034057802e09142f282e50bc64c0c2bc8c212a7e4ce4009825f00ae0cf47e480b934ce0a3c2828fc48373447c1478fe880af3f2c1f69a1309b6015a0d6d3030af23084a9f85f5267206b40dc8725027906e6a9f857903324c0c610833d1f920bf48394191802e09142f282e5260617d499c801304be06440d682513426136c3928f9b027906b602f83790372474c8ff88d7226665fc7bd419183e22ce45e98bc51066192479c413faa9a4d0c371412580ea5ae2090c30d071503762db968080af2d645a8827509663c9482081c100ad001e2578007156653245dc8121176616140358a39044a62fc09e89dd0a8625e44e080dd17825f549f2833f06be2d940ed8b7281bb001c55994c9177204845d9806b147262fc09e80b7045216dc3de838f074203745bf4121800e2acc028c1a30b420cc2003c06b147227dc4fa821d02422eac092813d0a72001c5bf80511772164c4ee8977261a5cc40e5813f16c901460038b7f02422eac092813d0e9614e40d8823505ae2e3c38b8051067e0d3cb558b6502aa06445d9858d25fa04a49c79293173a19acce8804b0621064609282d7027a2e3c0038b7f00d628e40c88bc10b2e5c2426689da83230b5c5c78125027a01441a78b652d565b9c090859d1efe11eca4f4051824a04f416b8b8f10a606c4003871716fe04845d5874b0a7201ac51c821d07aa26e4ad4891917821c6449d980733d22eca003c1211756049409e874b0a7201ac51c821d000e2d94392805105ae2e3c1d3834f2b510146092813d000e2d94392813102422eac29c806b147208745dc8ec30b262774b5f805112f225dc5c7834512b6268c5b9850732e2131c2648bc117660644be8400782422eac18a8bc1000e2ee42e28bb3056e68a2003c315178204845d58125027a1d2c29c823505ae2e3c4dc83af067e5aac4b5815534ee0f5c5d9882f0c5e06b40034191a8ca2064231846d29c22e9209fcbc127ca44045c74125b17e04845d58125177214d45c78469027e2d940358a39043a04845d58125177214d42c985c312f22584c798b7330e25b745d984c7065104fe0908bab024a2ee429a8593317e123a092c2d70aae2e3c0928191027e0fa4b54413f82422eac25a8b9d0a6e0b5c5c783bf262a01ac51c821d31ea2dcc0a7859b09522ecc0f78ba4824b155c0908bab024a03f429b8442824b0b5c5c78557046a0da45b281251c9e2f02092c3a702625acc394842912290486092823505ae15345c783c517820ebc090875d027e0cfc1b496b316ca24540988729085323d4181413f912e04ea090c12505ae2e3c2a6823502ae04f4233833f069e5aac7258b65086a5b9c3b4949125aa10a409f8e710241119e0358a39043a049416b8b8f078a2f042cb871f075e520440b95a90a8a110e25a8b9c878b0f14092c06b147208745dc859308ce2f040928b6508ea110c09e8ec313ba1c94b5f8979171e2704430823332e24bcc5b9833f2d19110e0358a39043a2ee42c98467178211d40928b650aa61d7424b82330885125e2c9848f971e0e9c9c544759772055c0358a390a82150c5ce813d26c21194b05885b0eba62245d28b8f059e0fec06788590d5e590a092c46717822ee423a8543027a0da4092447588ce2f045dc93e5171e4f345a54469a202) (ReplayFast.packedGroup 6 0xbc8e799c500ce003c0088ecb2311019e168802f80220b02012d003002208ac8c44011804a003c0e491cf002213ec8f740118392473c012800f03ea0dfc801847923c60234012800f0b9614cc137868b0392473c01783e3067e01ac28284ef23fa47a4306870b00222c0c62d935521ee6a5c09081591eee08ec8af804705da043443d88a510fa240c1444011804a003c0e491cf0a0a47f4306837f200611e48f1808d0b9609bc0178397112a380cae2812d06fe400c13781c9239e00940078e5f002244c4033841d08b600047bb4011804a003c0e491cf005e0f8c62d935521ee3ddc11d80470021019e1bf900304de009400781c9239e00bc1f18e5f047a004402195471eee019c00043978bf624a44a489a104aa1074284437f891a47d40e491cf004a140400742d18a02473a137d1fb004a003c0e491cf091607d628091f4839315840258025067e0622076d9a50989023e20e9909272500961bf8f77067e4c9c8fe82d104de107401281f5089a11048e78df723b50096137841d264e47f4168837f1eee01ac62c9003004a585c8fd8129352e316c8988b03011619cc1cb91cf07c613fc12a997f09fa38bc972891f01da01943f08905011e0724975964c872f4c9c8fe844d090a47bc27a91f484df09bc1bf961723f60e5cd4b806b18b2400c62d8b03226219cc11e932723fa0b447bb8e5f07c60fcc27691e90e2637d48af83550dfe67648ed939304aa65fcce3891f33321f843ed89830c3607f21cbd32723fa0b441bf8f77072e473c1d491db272637da1d4c33f264e07d41cb91cf23fa11fc2f2954909da47a21cbc60f25690dfe99391fd06fe0cde19b800e86ff012c8e7817706ab13e48f7435388f2478a19bc04b066d0b462fe85f905a2473a19bc505239d0b4624391fa8583038c8c441f9a64e003a0fac77b03e90616282800e82d72e6c5c29a83358e51e2081c1f912e9014e995816b0206014cccf84bb030a16dc11482c105a233048b4942085a312ec081999f02d606146198c0310a612fc03184ab072d0b066198c0310a612fc525806308b612c4a108c192d0e67ba0c2c4bf02d6040c0c286d1333e166402984bb0b6e08a416083f924dd0b062db816b020612ecbd289d10a666a9c2c187a2830b05ac081999f030a0b047be8103097608a42db80532d3e156ca1042c18976040c0b59aa7044a014cccf80630f525e9416088512dc6653c19b960f12f62ffc943919501ea03345e342c19d5e1ea4bd28be32ef20d4a14fc22519024cb20b5c16f08b605ac0b741038206061622d816b8b6e0612081c5b704520b8437b829e80a7667c02982b905520b040b5803502050b06029999f05720b049e441bd9fe206f48c1404f82ee05f4ab28035097e517499592ed0abe013c168956903b90b4625f82cb2ad22532165c11f01090a7ea2e84bf097605bc0dd83a9311212ac6c1817702fa559401a9a112efa4d543ac84210abe178ccac8e1d1cfa085406d4289821a569c18e80af05960d548808a6882df559425f956902de0776aa393552656006c02785e3066e0a2c4a6416f806a4ce4ab480c50dee05bc25f81dd0b6e05dc99387b1045e1aec18c873d015e16ea0eec0c503ba08a49ef9737048e090ca2e85e5053d077699c9569018a559437b816f0de212fc0ee945d2a8e4d5499586e90df20b4400e804f010a17c44a6811f353e0a2453e983509e6654457285ba83bb517499c95692aca1bdc0b784bf2a8e4d5499582d1009e02144a6811f0512475cca8822e82df0314189803503ba12ec37884bf25b6091ca2e92ed0bc64be414582b5353e039c01a824328ba12fc96d82470bc60a2c99c86f702de467c0bb828906fe02121d4d9410956576c2a995e483bb08a42db84bf06264d5496d81dd164105be25f86ba821700cc0b74045808a042c43743979806292ccf78c18872b15fca2580d286f76014b26435396822cfca528b4885ff119c169d367107108de1869218825f01ac1e78d2d025e31fc11b8b0f01360704bb685dd1a6908de69683a70b2651e2097c369025e2c3c11b83ab016d08de69683cf046e51e429985830b2a34d439a83be825f34b4035809b038216dc1148cd31a6a57f41cb86531a3d031e1b588d2817f0d6cc248223067e566448989a3122a270447a831b142628445cd8c7d0752031c9ab87f5017e182c3dd87b90be618fc2ef887d06060bfc09782d2818f0d6c63e83a910a60cfc2c1957306a616dc11481a32e16197c05380c711410d4eb8f858b1a4908463df8210867308bc257430f861e1ce419c422f99560cfc7cf84152d3e08bcab28e6c845f14ac6558f9f067e1054b70854b25ea0b142a48ddf045e214c09c986b1a6d08be2958cab1f3e0cfc20a96e10a9208bc02e94610a66152c2a48395086a0d4cd30422f8a5632ac7cf833f082a5b842a592f5058a0e540ca84bf0a3260bc488890706f61edc3b481552bf208ba20ac41500c612ec09c84bf0a56146469085211a5e583c2558d168a4312ec690841500c604e425f852b0a320d4c5cd960f09562e5220ac4bb0a5632ac0aa8f9f067e0d3cbd98d21082a0d4c29091e72fe910566978435082a5b4469b454b96f60d4c66a4549955a0d4c588452b897633dc655813919e612ac19f8ce519da14ac29994dd2ead14ae25f8a77019e08940aa833f0b92583c4bd8063250e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc400690311fbe009205fc05706d9019e25d8067067e06ecab4822e815301ac51a8aad1736115c5a04067817e043c0358a7701d633cc07780f303760d6c67b8c6700ce33bc39295c880cf02fc0878bfd01de03cc1ad8c670376019c663839919ee01ac53b80eb19e6046433e81a319e21f0c08d80a919f1046e3b4885d0dd232542ba84ab3101046611485b70249019e6338bfd0de2046cc0d8066821f03bc02b80f281df03bc07bc0572ad103be05f806b19e62be429380f7250e25ec087813901dd043e3af8363027614ccb6f40f780d602fc57c8cf314ee12ac6768c41015e2ff2077d9c1274102fe25d810f06c603bc1ad8c7d01de02fc697810f067e2c3408c891511ea0e9c3929796817f12ac03580ef29922a041e7810f06c604e46978155067e344ccf78063064214cc07b87d9017d03dea6483cf027203dc698410f81e6043c42980ef00d604ac25d8b0d0956344c067945b181d043e079810f01de518c162812f09762e6c586814718fa0d3425d8b0d02860e1a0a3c4bb0de263cc6688ddf1c3234c20a1c8630dee4c9c3d6413b90c6633a097c4bb1a5d04ae25d8a8081e70554079410f879e1d7c11787690976142a077c0ef02aa03cc09540ef86c6043cbd289d10b0603bc2df86f100d604bc09d835b2f7a14cc42e87a5059e1f2426e92d50956100209dc85d0de2046c37482cf0f8a14cc0aa822906424b6c043839d11a2348432c820f25a904be08789d10b0603bc37894ba8257043cbd289d10b0603bc37894bb0a6604ac2c1885d0b7e1bc4bde82cf0f92150cd23412b8dee6bca087c0ef079e0cfc11781ad0dee1d7caed979f2f3614cc344942c81df04ac0aa80ef067e03ce029834e81df0554095806b10b2089c2df83d92f4a048448c853312fa0c8403180ef14fe67bc25580f281df04ac0aa97a50a660c84035885901de27442c38583024216dc2df94dd021e1204b8584ab1a2104ae09585bf079e08bcab989d082570f3c2df816b00d62164077948f024204ac1a68b0b15b251e4c79924c8257048419f803900d62164077948f0b7e0f3c09d816b025e0d343af93cf15b204ac16a8533249a50b209dc33f0b6e014ccfa412f879e05ac1a38ae68257218c3d98bfb0cb6195437287d1087d048601c85bf13a2160c0909adf13a103be0778a8682431034ab9410f82ae01ac24a84c510b214cc1e7822f021e67bc031832101cd043e03585431509042621987b281ef0f3c11797a51a26033c45080a7355e02bc13c8b0c81e7345c68988df1a1d03be5d084ab097634c407780f301ee0d1c0dd8cb681ef348c29a97a481e73464c4481570aa66204c2e8cb7068e0a7c4e8806306426a8a077c223079e08bc69b83d9123225f425d8d310a86548a073c4bf0976039a075c22507925324679406799f233dc25f8a77045e019a054dae127e6524a033d71f19e500be054806729924c540758d350952166c01740eb8152660c03340a980ce62fc05440ad8466154c3ae813a8153019c0978cf480cf34cc0548b0f00ce33d40568d2d0a864f3405b40ad80ce0ce469980a9161e019c67a8119123222740358a83043e12a468a80cf05be03ca033c06711a634cc0548b0f1a5a150c05680eb18fe4f9469a871f1c0e334c73480ee81d734cc0568351000d02b603380ad2faa34d2056c06711a634cc38f80a9161e34b42a182212a725bf47038f8b0e8e31fc6699a77196502a6699806700d653242db8229150634b4bd882250a8603ac054996b015a34d47c58cb2815302a469640eb9a6603ac077ccb30696001a075c0670b6e08a4a6497b1015b532403382290b6e05540c3956522d102a6bd28cf480cf019c610833f00d60d941b4835b150633d469997451966088cacc8915123225844be88b1015a2c3cc5c8d2d046a02a469a97330b2e5e8c29985391a3e0b7c07740a9846a527c7278d270a66153405440ad80d62a0c1119599123225f4a648d2d33e20c5469a40a9b0e2347a033c067161e31fc19f806b299208a45418d2d044a12bcc5f835f1a6632cc39285431f161d3469a91eb10c2271c241897d32ea349a033cc7f00ce0ec405b406798fe04c40d8800f02f2360c01e93270286047407b4047867e01162db937e805f349c587858f0f7a065c68a87d9142a285c03583e9150632cc10e80cf005e4ff405480af015a031c67a81930a5e318ca4187270296051c43b9308805f62fcb9940238522008a008c4ef09f63dc41428f72800300448c48121005e00049c9975f083a00448c480030af24ccc1218245001e47f400985e109e24d3c20c4001800243dc7bb8047047600448c48003184247ec012802f239e00b41f1806b04aa247c033886f0212011458192d904864c0c122800f002a0a9c2f1810d0516457c1c0832d0656169c1674045804a3ddc01791cf0022462461091fb04aa000487b806707c608ec48f802d008e21bc00185fb1cbe05640948e2f297e01140d981b701d6043c095810d03a647a48af891903d20f44c878bd080cf009403391f5011a0d4a0acc011231215e400740018022462401791cf00024c9c8fe817906a900060ac8f77004a316c898801123123084581800300ce47d401791cf23f6397c007818523fa4a2c0098001083a5d7c9c987a12c720bfa000c08b0bf60004717415980224624090c0032a8205d419b91fc80cf) (q (ReplayFast.packedGroup 6 0x3140f3432d844208740d6430983961bc430498172e5e52acaf386e11842585c11986c70306643c0a9826505620e0a107c30929d5036e10780da854362fc2ad40db9b4a036c15042c3b0fe1c84161432b96be0abcb698b628637308418d431f8916486a18dd5e700b90c6632196c685ff4fbcc2c42f98b0e50da176c9e503ee3232054c0a917410a261448c1285b30b64c9f410990ce042215fd353057d0b861ad80f285bf062401f846081b7088c06d42d5af7a18ca168c7b50d910b3e03380be80d701ac54a417180d605c2165c06b07290b0e03583d2858301ac17c41c180d6070215ec06b0b690a860358526853f01ac211426780d6099a14ec06b08910a660358490852301ac43c428b80d66b9a144c06b1a090a1603587d684f301acb41426f80d63a42136c06b146509a603596cc84b701ac51040d380d6034a12ac06b25b5094e03597ae849701acc56423d80d659da10fc06b29f5083e0358a78840301ac26241f980d6279a0fac06b14a907b60358a6483bb01ac52b41d780d629620e9c06b14a507260358a5e837b01ac50c41b780d629420d9c06b147d06b60358a4a832f01ac527419380d629020c2c06b14e105f60358a7282c701ac521416180d629d20acc06b1531052e0358a86828f01ac51a414380d6291a09dc06b151d04e60358a96825f01ac52d412b80d62982092c06b146d04760358a84823701ac524411980d62872089c06b1479043e0358a6c821b01ac55040ff80d6289a075c06b143d03760358a2881b701ac512408780d62a7203cc06b153d013e0358a2a808701ac54d403180d62a42013c00104da0032012c68109520fba008d32b004a06040278025030212bc46984af004a05f403580350abe0044ab284c502fa060401a92f3104e455c6ff838305966472012d32b00d6000c09a82c30022000c170823500d64b6c01881351b06000c0b7964f004e00d4976806b0d7655940ee802501a6049c7be84cd037a05ea013c2e7000665449aa401182ee05d409a806b02c65594993964f0f624cac161830b02de12ec19a8f7d354e03f2007c11d01b9003600693391ed50036006800f1ee603ac006850500223dea007c4e109f613e47b8800f01c23dea006c00d001e01e4013800d001e010c043408f85d64cca043c60d021a3c042258f750b9600b402680010bee0fcc04384ef1ef23dc415e80db324624a444a84791ede023470181b1011d036e20e93930226147400e80fe811f19c448f8923252a266c23596530aba35aa013c189001b585c7bc8f57009a00049938f7b0ef2010c0868f0107e613fc7ba805d0a66172c0479a9718b600340138f3e811f04f49d798dd01b5010e0868f0100863cfc1498f792c2e003c043c50109163dd2021cf57021a3c04016804d000217dc1f983e318b63cccd4b8283047618640878f791d523dcc021844101da127c25184a1010e3dbc4a18671130a1bec047849302323dc428e9549235e156c007863d00f1046637e84ef03f23dea047c5cf0b9a172c100808f1ee903b6220806b01da131423c9359344637bc2e782a50afa15cc2924087821a3c0424a849f010d010e02680010c320434780802d0bee0fcc7b6939307ee075c48f8779252e3dec021978b1e9a0c6c125830d002e49da087c04d0002316c799861907e63d5cd4b8273021a3c0401685f70d160a6446d89a70232043c7b6939307ee075c48f86db12561ad4763410f9eae013462d9a9700020fcc14186092bee19fc0878f7b2bda12e208cc3f318b60a0c0268f57352e001a087c72b04a61022086c06b18b2003c2448f6b0a0a38947bd40eb82f2003a047c4e71ee1021eadf8f6e80f314147bd404d80d61bdc2eb97ff1985010e18e804d00f1009e2f982930ce608f413986470c76009c0758f6b0be618d4053810c804f1b54369863b0c8e17cc31a8293014e19cc1398d73010e1bfc38087031ef605844e793270c1a003c013808f1ed6038c02093411eae1214d4b84770085023e97285010fe1021e7a686470be60a4c0458673010e038c0448f6b1e6600b412a92e51c5e13f448f87b9043a2414b2695bd053a0d2443f40878c76191c2f986350526022c33982731eae09a4d4b808f1ed600b4043825525ca38bc470891f12122414a9495bc811f17cc053808e821b038c7ab9a97011f11dc04740eb87c64fa412a408fa682183c020848500873c047b783e71e7e19cc345823d1eea023c14d80431ef61f94274898f255a3dc428186fb0aba4dec00740439ede0f9c7808f3f264e0c34007939d1e9a102c013810d04be010c150408f8ce659347098905132e162c34f400d98b63cfc000868b011e3c0499e800d016d023e33980011ed617dc016958d0eb6265c20e808f27264a547b795c73101021e2f986470da6095427e861d0ef9009601283c7004a017402986f12b56217425f9a13353e12dc96d8087035e184c1ba933913bd0096075810f0de2009432b85f4804b03ac087933905061bc442e9a13101614cc07b80c5050e172c25b855b32da12ac56584b3057600947be410f88b6013a077c4ab19c903ae42e800501ee031499c932728ba37fc141801301d61b243fd81e7004a049c7be8404804b1bc499c8283050e03dc06284bf1fb20c6439e80af004903ae378873928ba4ce414182872b5603dc15c825b063e4bdc0f68428804b) (ReplayFast.packedGroup 6 0x22e01185fb0992248c4cd8eff264e3da412686711eba13fc0ea402387e605ec0118f59046205ec71285051ed1008e09480231dfe3d6401685fb0a0a13bc28082811ed23d7c7b183d70e16022c1fb891f12564a540ee850d0a3a3d6c4608c5b1e61077626a956f0aba148c7ae408b883a442c2e5821680473bfc7ac85fb1e7a008c7b483d7011604a4277850105023d7c7b185cb03ba132420e910b042f147428591af07ea18f20eec02d0bf6248c29d800c81173d6477f8f3d0526008c7b483d71eca17ec045888f123e265ccfb84c92b46165c21582171ec603f446c84790b960e5c7ae408b82f6008c7b48eff1e7a022c149890503b9085e0bd80231ed23cf477f82930116077613e836f1dc23d2caa9800c80473cf40ee802302f507762828f5880476ac47a580230019075623c8f6283833d8c77f80e102f606fc070817b0056316c79e8237001a559c7a541af9dfe06bc0bd8d83090a11347b184f701f901ce039800c835f18642f9860f090a3d8c74e80fd04761a2c6c19ab1087211dc7a58f5b1eba137c1f286711ebe03843e98f69001a1bfc14a898e815b1194056417582ea003203dd31510ca01ec180852c82bb00943d8413f861e202a061c13f0c4a18b43d940b58d6265ca050c0a1035e31ba050c15d03ba028456b821d018631c405a86b5019e21542a185932c8614d40f883fb311231aa0aec15d03ba028456b821d016a51340618c710d6a033c5048a0b035e31bc42a85930936590c0ea8c75042e19c40e0844f090a1224226902524aa02bc30b85f3131e1bec02094bd1015070605a81dd018631c40508ad7035e31bc2c9849b042e19c40ea8c7508c61ad410e80cf10aa590ca268a091416070405380af092657fc2cf86170be631b44c787c1099e63ba0e0c0b503ba030c63880a115ae06bc0e0421781422b5c0d78c6f03ba030c6388745016907560d78c6f03ba028456b845717a106be25a815d818631c463380b503ba028456b821d042e319c0508ad7016a030c638804103e2190c0ae988d18dd05760ee815d18ce01040f880b5018631c44278643014e513406788450b4a124c231844282bb319c05a80c318e2075413a85a5008207c40ae854d035d09d663381dd01422b5c10e80c318e202d410bcc75109237e45ad41d581422b5c0ee80c318e202d40e0c0cf18de215405e41afa40631aa05acc69016a129c0618c7118ce010463a80a115ae12a463781af0382539461e8975101a25a414c8463288631b205acc69016a07740508ad7043a319c0ea81f1018631c42548c6f2f5a20640508ad701ca1b340618c7118ce213c2548c6f035e0a642528c6d08c6615a0eac1f1018631c40ee8c3d0d6e028456b821d2f5a12a4637416d8c8a03a62d696c9103a1702050d4c90141030e25d80c318ea0774637828501422b5c25b8c6729ca25ec94384ab18d209d499640c38976030c25b8c66818731bc0ee804103e212ac63480cf0a522d6a05ec5931919028605080c5095d02d62538c68814302d4050838b18cd02d663780a118ce0a140ee85330ab215440f88c6b10a21d2c2e4897912ea25ec4e08969250e02d419f816d2e4e541463a87190186085c05e858518d9030e053986d03a902f62db8229042e4f7cbb240b58142319c05a845b224502d60508c670ab207c42998c6f03ba029c05e80c301d20c92050cc6f03ba02d4050827580de2d6a05ac2cf083a16dc11485331c22346a050c0b503ba31bc05082850b9225ec94380f1014e31c417f80cd187a10742db8b5b2a020fec14e81e6816b0b3c2db80530956062463485330169097602081f084930accb1041cb8a7a1d2c97481fb041d06be6388b5b0c8e06ba0e0cc6f03ba2154142984b16b506be63781dd18e20fec42a828516b601bc2a08938816b31bc050960f03b90286428884b03e2010463a4071804a02842604061840211dc4064041804a0104030843c80830da401281cb101651540e08485317e01042a99515087a01840bc827504b901060e5802528aa1f1c3e2871d0879009621987330e6a092439a944d057e010401e80170e5a216c40487c909b60e4400a803b06aa1e8403880b50f9606bc39a97bd0bb61ccc3c6853306a60c6c2498d09093e009425382d506b60ab4013845e855b5d54356864705590d6e377982086ab0c6c15f8735016a216caf988090f965cd427284931a12127c2538427317e1a221a9c2bf0e5a1ccc42d86f1018a4ea41e28353095620249a680e307964a2a1a9c73526821cb439993a9095618f406287351a120054124431b8636116c008431b8866382c39a831b057e1cb439994bb0e850afec5f872d0e660d4c9d482be86a71cd43fd86990c7a1ccc13bc27704910d3611494c92f6108461d1821083ab0c240ea40fbb18603ea0e8c0c303a10c7e18f95b8815b0dac05641998e32066219ac30931ad0b9e2db95c285c7155c1b182e32fc211c417343258b6e619a167c41d059d078e24681e2859f00e425742c7858e0c9201cc5b7059e026c1b481c10072570c0d18011268e1ba4343933704890b3e00183350b6e015c2d4834d091a570c1c986f7090a0b3c8eb818127250d3619a848d017e0cd42d4873f0b6e08a4ae1950327be121419a85a90b6e015c1c985a104ba4c7426b851d095631321a4c385091e0004217800c866f1be420d43358b6e))) (q (ReplayFast.packedGroup 6 0xe4378813f0311027603884ab00da33943b483370f920aea038c06d01e60044038809c80af121402b409d80da009425d82fa80e301c403680ef00da020e3b482bb01065422038c01100e1023603680ee80e301c425d84ab00ce01b467280c50de2360c141820518b668fc6a7407180e2019c6c1806d0956339425d80c50de20a0c62d9a3f02bd01c603680ef004a3cdc038822f1b060812038daff26720814033406d800600e202bc55b084d014e2db81e680731bdc9a08011007203143788067048600f40298f471e0a4e4c79080d7018a080c04640538486004c25584170bc2091201cc025017e004499c98210505009607b802500a600e4012c0410dee01b462d80110956620402b8533004a12ec06286f10da24ce415c829b00e2000c2598027306a3d1c7a08f0501ae0dec24e8f2080e34ce400884ab00da620437b808b30424e4c033406d80da0044038934105060cfc02080e680e30044038406d802201b4038c0030b7901b60088057004a1bdc374886309764d041418795008201b404e807100190276d3c954e80db1bc437b802500224d0402b82830f42218c374868700821e5425580c509261a0c2bb806c80e36a2c217800080db4d0406286f109260044141833f0a6612ec036954f04b66b2c4e6806f2f4a0fbc686801b013a08147c18fa32be20444070406d91ae6a2c27f90f480af004402e88630dd2015c00181a680af010437b87b1267200442559a25084e0cfc07340259b060092029c0c500a6448a012c0250dee12ec02b805306d205bc0d7804109e64eba02bc02506d21bdc01284ab0976031437881af00820a0c1349881050e68fc9d78b4f09e612b41dc830d33110096008804128de009437b84bb00ae01b422f40578082009402b86f709760cfc0608427040e4e4c3d083bb2df1009625585810dee154cc519af5004a030401c841100225d7a02bc01102821bdc25584bb0de2015c0368071050662047a38067077901c602b86f70dd21214038806d0282218c25d86f101461044d289ae905ba2bacb4c406d8a66017202bc0c100da0cfc02084bb0dd25be40a08ed9018212ac431803906c6036c208826d00ae2e345c38aab16d636bc40988ab17162e24551875d1399015e25d833f008200e413696f909565e944268ba31562033ca2d805681830cfc02084bb170a04845cd406d8a6601040a086f70de2103c23b8485018205ac03692cd097600e49a38aae82d714cc37b84bb31462e5a0a0c36900221bdc37881af008205ac0a08d831e8e06fa0a0c6f710c612acc40882d05065214242814082d70044255816b310216f20b5c4bb0dee01040b580110de2360c7a341bf897609a20d7c53309766bd45cb41a78baa0b4c020987280af015c8d9415d8502007a07ac0cb01e9014e01c8052829b0b44158413b864a67fa070c42f1e49028e01c808d32c61142046c039069d022e0208ce6810715ac19b407380c6593c011402b870603dc15c401f804601cc00f823102f6004422d80fd25ba1834897401f804601cc015808b002212d47f7845b061211148c7845d006a01fc046801f0146020c1198011096e12ba051c0a3232211e44d940a3a32603f4231849309c6125c8ce934d04f5007e7f79199233617cc30b83e501fa007c0519191092619c42d5855d0a46250c07091932fce4d3413d992681c313649b491550df608fc4c240a388f211cc22a9196811b004403f84b708b60c248cd8445231e1074286974731d656c43b090e9118224bc4a180e1003e136c2ae84730a464642015c02300e6022c00884b7096a3fbc22e919908b60c248cd85f301fa11148c7841d0fb2057403f802b0b0611e42cf91910ce2023436a80a302765d1cad880e1104e20dc00f861282771f6409d8307015e4abc24c99ef2faa341a070c01108b61114ad88083046612ba051c01108ba466422d80fd096a12dc0ae84450eee19148ce8bad0c1a0c54109408d8be6463c30b80fd0d2e265c4cc892b258a192c2a185391182354cc7590e88057004422e87d901163fbc8cc8309233617cc8cb8493011a028c420912502f600ac1ea408d802201fc22e845b02ba129c25a830901fa111401a9801011a0fbc2f182770b6652ec20283f1060d02360d392c7111a134c0bd81bf060d022e008845b071501ce025802380463d6401684871ecd00b60118f59005a02340bd80231eb201cc7af84eb011501ce0118f59014e01cc7b483d71eca06bc7988485038101ce0708f5d011a01cc0bd40e1804611dc7ac408d80463d6404680231eb212147b1856101fa038427a8f6881c319c41f382311dfe008c7ac83d7060a0c5c36080e11eca3d6c0a68f4b1ebe17cc30b929d047e1c1445e414d80463d64242833d08ee3d8c7af95831eb9023623b8f5c811712147b1402d89123bfa011c02306123d9a011c02d00463da2016c02d09fe3d8a011d327004500b6045848d0059022e01185fb07c6123477f808d1ed213e423c80fd1eba19c4d588f4b001a08fc37f829501161f9c20e92af131e12541ff814d1eb502360708022805b3d7c27080fd07e65f8c1eb84791eba3bfc01680230bf60f8c2e581d5083a442c0068295072e225470181b1011a1f64957849515960a0c100408d87ae3d947af8671011a16ac194855d1dc2623c7a59295253a08fc3828997117a18e498441d5801a) (q (ReplayFast.packedGroup 6 0x14cc07081f10c8605dc0bd85010a0a0e244e389c5121e26ac21b983107f630fc0168005045e46f2016c2172371003e0d585b701c2072463e820101420104cf681df122a258400785330aa605dc98c910b0a3e0fecbe7400f8392038405099ed1226268c63e99bd1912328c56e830901fa467c9a687b10e32127ccf18c97001e00b4207400f8066015400797e6840331f40568c91040214dc07e420198fa07240bb81d10045077e0e480e10c6a16dc56e821d2296593c016cc7d039200b40e8c06f16c506ae0e485b715ba087407081ab0c6a62fc05099d7035106ae0d581b5b17e02820d5c01901c20724cf6891912a2156411d83fb2c4206a62538c88834f0064011418b8b420bd20c3d4c9057905969bd95450f8a20120add8bf3201042e00c801081a3192412f407f826203ba025c1a30b460cc201ac64511050066a2e80d108b6020c0158035048e1794995804b00fe4f9c1198019021608220a9c0bf015e021a0a8c8d30105042e99580d1046605449f3803502ca677c0858f9c804b4d4c0da82a30049052e06d81ed1946661c647411780066082084c0b90d2a00ba080c0b9040219240ef40c39d0e07b201bc01101860da403d855710ca12a401b84130b7206acc709a4280f7155c0ab807b020100de98a859b018608d401b85570172109c3c981a704c64c840ad40c38aae219411a80b9022e0044a30818b0186054c08441178aae095402e4109806e109c0c49a91277d02e60228d31013633e405c810905c6061c65b4109813633e405c83fd1a6d02e604d8cf9029600bc0228d3101722bec2548d18817318d405c809b19f2011469894c91626052c01781091a6e0b8cb5b84a9196e348c68c814f2a3d02e60a5809b19f200bc19f80b915f6346402284a91a6102e605c8d3702130dcc01740b9813633e40a5802f067e67b448c88b1008a34c4a648b13262a0da4641859b2e7234aa04dc02f174204241b58d370c8a02e404d8c83008a34c4a648b1300020ec460a4109808a234c698409b808a65bc69840458b7e0424299809b162655cc1368d2b008a06a4b1a924d04d25cb465b4045b17e011204dc14b044a00bc08485332d9225e447e80450aa6348c04d8cd7022e618c0dd8c83196e5d3c1a18ba0822f0114084809b0a6616fcc6381a8821301140a5802f0b7e09d40318109198a68cc0538c4903a2026c08b8cf9318e51e208bc229015a219c1b580c3042e045a0e8c14b04ea018c0178109198a2c4c0578c14821316fcab981090b06074408b410984ea018c0848cb7008a00bc42a814b067e0dac1b49aa319f2320c04d931f2862335ca9982c684eb09d42c19aa30b6e109213ac109196e0114c5f8268830f0d1c5d04109808a16fc3af815506c6061c0848cf92ae651e4b1a9a77249904261b1875f02123a62022cd3704ea150c02242759a6e32dc13a8d37029600bc1128ba10c8a150c0744045829600bc69b8225008a0dcc0744045829634dcb71898112362e841a89891190633e460a804504ee2c4c13ec0111cd909ee3a696e312f223f4112834501d20c9c16486370c8a4a92022c58302960d94d5185b703ce011409a80a70a2909de0a580af04da34ac0d8802f10aa6804a148c8d12f20b6c97f83b103f623f4c618c83058a39a465b98bf1a6e591413ac34b174109b60d8802f10aa052c2df8589322a25dc4bd930d250e3054057942925e2331497f83b10252018c64198bf04660d94bd842699742680c67c4187845216dc0c3426780822ef2130c4a71745097e1ae8006849b5f54041401b80361b2a11fc01b058508ee00d82de80c3006c030402f803600ba076c01b01d900fe00d803e806f006c01b4171803605c204cc01b0131001e00d800683bf006c0ef40b7803602da11bc01b0a2508be00d8266842f006c14e421380360a62103c01b083d081600d82908407006c2294201803609fa06fc01b01bd077600d8ec283ab006c78541c1803620420dfc01b264506be00d9814834f006c65d4185803668620b7c01b040105ae00d8ade82bf006c62a41418036061209fc01b18c104e600d8af28257006c64541218036354a088c01b165503fe00d8d5a81ef006c09c40f3803604aa077c01b01fd039e00d8c9281c3006c64f40878036021a03cc01b00f1036e00d8ca681af006c67140c58036358a060c01b166502fe00d8b308147006c6b2409d803633a2046c01b1931020e00d84ae80e31f9c000406d874a049c603839b076a2fe4adc8c3a80cf30eccd1810c80af56e4430835f0c4d00e62ac8188804b4bdcc9c401b896e1bdc008803900da360c14192810036160c01284bb22560ad402b8f7d22165fca02bc06d00720a0c940912b056a316c01280c50de268fc19c83128037360c01284bb00da004402e855b00ae00e406286f109260a0c00d99091c820ad4be6833880af004403684bb004a142c01c80c50de20174299933909260a0c00d99091c820ad4259401b8dd21be4255806d018a1bc424982833212098412f9af126e617842f4801300360b5c2984039810600e425d8071004a0b8403680570a161da48b480c5050e023415d83370626019c0088e850f92057a041c06d00ae03bc03684bb004a020c285407180ae01b401284bb0a1612ac4bf40578022027401284bb01ee12ac0368ce5045e015c038809d004a12ec2ad815500da) (ReplayFast.packedGroup 6 0xb400f8005036605b459c40338e9a0d2c3229894805b02dc00fc0830056007c003800501e60894016812b019e00ccc5f81f110a214a40178551008a25ec943932d1882018c0c88170808b001400f80f3044a0c242e38583086205ac22b991501b667f40464033803e0014c5f80e701e607c40ea96e312ea25ec4b492871882029c0b885b705ce2fcc6f381a301b604fcc29808c805b681c253876d003e001c0798005061200bc0d799010a8e01bc73a800101f20fec0538171052a0a3c4068061042e4514116846f26b5007e00f804103e20014022805300aa14cc03b80f9008a001402a8533008e007c0298077041e032c02081f1005a00cc349957500e501de02081f100ee00b61128645005901ce029804500e601de0578aa480e7001402280550a665e54019801f0612083c0348077110e4a5c03993411ffa3f5495e8c5b0622404a039c48d12b101560228033003e01040f880470d1e1a4c002830900e66164bca897b250e02f407c820f1882018c03480c9019601549a080cd2aea01dc061957d110d0336112864500ba0cfc07440c388fa483a02ad341257a015205ec0a7052a3f740859341257a316c00691cb00023f448794073819a007a02ad00f204e1914aba4045803e0154022811880ab007c02081f1000a150c02081f110aa4e844bc89811382246cb2880a12faa0d7c157833f03a61914b3f4033803e01040f8800510aa151c0198053023208849d0835713020cfc48d97d52ca20282029c01f008b0cd42d485b71aa2079a019c005003e01040f885470c860894016c0e9067e093200fc047008a00140f68033003e081c2db8229005a15040f6985912f64a1c06180f0805b07b405382950526079c9ef85830b4231949a2837d1939007e02281ed008e00cc002830900a64d144bd9287045216dc2538c8f09363104cb08463014e00b49ef801e80a701140f680330b0601ca023c0530b06011c02a80738662068c88d4047819a02f436c89af12fa26a44e0830900a6160c40584330e3201040f88073000a2154c27925b0f0a4e8422d80470231033600280410a8607c205ec04103e2191405e8041326d02f603984a7065501ce0298583000a0c24039804110161c6405e81af03ae1c640f880050a86613a05ec04103e2190c2a386d9135226bc4e0897d0f0a5b24bc1833f04360f840504073808a00140f680b900d607c4321854735ed01aec5f808280ab011401981ec80a70114002805331b6015403580410172191c5b4406b80aa001402981af31b501560028053268a25ec4d5804532e61ad402a804103e24f0c2538b5e80ab129c6474053808a00140f6804103e2150c002804503da01040f896c70c8a0aba028c5470631011602880050a7e1f64022811903ae01542a0869500a65b1c1138643340e028202ac58306e201aa029c6952d9225ec4d59719055d01462538051094e1a543ec8005044a00cc11485b72f1a082c0ce81a10346067c00f980107420c84a778c5c80a3001429f87d9025e046435a82290b6e588cbc689a70342068c4d181f500d61fca022c695000a08940228583286e13441d680a1317e5bca022c03300a601140b784950d2a00141128309014e122423e80510b0e5d8c4628b6080a31a5442a82251102636c9228c8d198a48b435880c92fba3622022c051006500b62d081a3005a079a019c00500662b8c2c88ae30d2a089444098db0d6a2b6c5528647094e2b62019c005015e51a40198055193a162466280c3094e011202ac033000a51a4057885508da015463294650dbe630c2c181e9285233141768ce700c604a4c874055800a0e7c01fc593285100ce0029469015e215464780cf017900b62bd833d0925007e002801f191e0be4643401f8d6a00b44d7801f2c463272016c00510aa08944be911b0b8d007e06786b5000a2154112890b135e588ca8c86dd141a283c63286930d1e0f040cd87c328b2391c0e182930e0218540a5824903e6177c3b8851106461d5a002c083000a30fcc5f802c800b007c6518bdb000a0cfc07081c90d6e03344e9941728fa269462f8add262e58040d09331104a3282016c1f117b6038400f8ca30d2a001419f81c916c603549e189a50466055448392f3104e455ca3182a905460b1410c818f005a317c6cd95df15ba07ac64b402d8742549a00fc005001f0cfcbea400581c207245b1800506122f6c04183dd06d60d7c0f88c53109e19141e1874d001e322435a80cf281207f44d489a70f6e27044d187810e322014651869528fa1f7c3ee94e315ba062c64b400f894e003c63e80e116c6191c1848bdb0106056c000810b1f520a5499e8f0e801f31f40e881c8800b007c002800f031214cc0bd802301c207245b1806f18fa643c01c855118a607c4648884f0c8a4f144e389652dba13c427788cb0489007e002800f031214cc01180e103920284cf68b6300de683463e803903e1003e0e480e1005a0284cf689171356003c0f8801f16c650240d4402d81c2003c0f8884f003e001411997b719221d2c5b18645005a14cc3c389c513560fb40d4402d800a017200fc1c9000a008c0e88c7c801f00fc0074005803231f400f81e1000a03f200fc063003e0fcc016800f02f500b6031801f07e6006463e80e1025214140ae855316c6041c3238073238255ecca9400580c6007c1f9801918fa)))) (q (q (ReplayFast.packedGroup 6 0x64740b74047861200540859901008e042405c8039000604f4025c005076643e2023c0551a5e011c08e802f027a64040858015091a16a41448cc51df2012a02acd2f008e020c08e8225005e21549a294a7188e4ce44308309002a638c0b7991d080e1a14404404b823a34bc017804b017200e42c8800331be0012025cd831a5e018c1848015008e274467b8861027a08cc9f299dd266609141218f9b0bca005cd0984da808f34bc2c285931a522c443e4944102dd00e60858109004a0424085802f01060174299814702a22e6c054985912f626ac36c98dd0405009618480151e7643ba00ac065002900760cc801d03724584149911c803b06647f182fd1f65005662d830900b6011c0859339010600ac24980990552005496c8579264e6ac423f8fd900ea66742f085e5003a1a740ec97d5317e012a00ec03d0216096497a9929014a4db49f2882f069e125a00ac0150bd617b42f28245048e000c00982d904c90056041810b321e0054039805b0612042c00180472672124c0159281042e007417480850c1a37fc01280130072015200ec017003a4edc123407398b6016c18480030106011c99c84932bbe379c9ae85aa802b316c02d830900560aa415580830132011c99c8493000a4ccc1229821048638342f08259002a005c03993f107ba0f6c0a686a1043202cc2b793373312036202dc083046600ac1548083008a4b742f285e11c4a4cf401d8231091a016c04a821f32b6021450d866e80b708c499e802b05520aac96e85e11c4a316c02d83330109011e23e847900ca11ec01582a901064ce40858e410132011ca9f83dd07b6045c044857900060cbc3da880b00ea0d840f3800504320d242bb84a7047e02e2023c083013211e423d810b1c820c4c03b81e7008e2094145886100f601d40259385071901ee720847b0106026403b8047051601cc00288610c1a37fc186801300a9011e041804700ef020c03b92a88097012c675877916a501de08593391c8211ec6f5847f0bc2020cd58999d264e01d423c880b06260f7c145804b00ee016c2db920b19d61de490e4077904e6ac4a31407382160bac9998fd900ea0bdc025406581060194cb7824480cb020c032996f04850196085808310d608e4cee85e10026643c1324061810a001202ada6b2b2a64fc132404b8002009c25c40478216643c119811725e5011696e803b267a1784734804501a608f4125821f04ca0e340498831056200aa022d33d045639a496e85e10076042c11681a12c02016c414802b199a0c92016cad3165e5e54060401f8e9614e4cd7400f876a0002002c005096a003c002802d0142031c02396f310e2513439f9901035e081c933400f808e007c002802d0142031c0f88545008a190cb79800f10e21cfc55299010b2e012a00fc005005a028406381f1008a190cb7988710e7e007c037990102163eaa023c00f000a00b405080c703e20114427801f10e202e4571821d00c237e42548c8e808b0014a648005005a0284063887101b65bcc39f886b02d6165c02294712706001401680a1018e330c0d79262808b00142e5887101b600b405080c72de61cfc0b88005005a028406384b52f0a64040d79032806f1d2c29c9726805b011400294c9008e00dc00f802d00aa21b4002802d079e21c42084061800a21c45b44047805a2d7201bc007005b007c1118005005a6a941a3803710ae12a401b800505c6007c6278df918a100de00282e302bd00b600f802d006e0154030802f00de011a030c01f000a215ccf68647122a31dc47e99ef00c609ac03d82e318f2548462740558952001201bc005095200da023c01f000a21c406d92b1025500de00f83cf040a01bc002802d044621c401b884d010100b600f8223000a21c40f89901035e5664a648919113a00b4a2384a9191e2b6c1d78000805b0014438823703e2007c111802f298e0dda00fc005003e031c05080f310e207b4a648119005a5acc48b89ab055e12d425481d7281604ba016c01f000a0b8c0e980c701420d1c157401f855e00b40f880f3000a21c40f680470142061c15780a1354a07c40798645005a001443881ed003e1f948a540478c8a160cb0a88d30a66073c19f80010fd61fa4b9d93c2805b01140f880f303ae190c016800511a6056c610887103da1cfc2a280470599012e93180478b965faa022c4b5000900b605081f1000a21c40f6800f057a5bcc00fc0a101e6001443881ed10920ddc157400fa9920016016801f000a011c0d993451302246c00780a1026667b2007c01f167200140d98225005a62fc0f885430c8a613c022800f04a1011e00285850b22011c00f812717c2012c5ec4047800a164c02381f100aa62fc0028221005a4ca40d8801f014251e4a47804104b6283c50687512aad01560028221005a164c994898112360154030931f014101860239a0680ab0014110802d0b264ca44c0891b00aa018403280a100e6028402381f1000a164c0d8808b27d501cea2781ec80cb018402381f1000a08840168593265225d44b4897912c2007c0d98be1015a06ec5eb8b39179a14d4a0981db0ea62f645ea83fb094e084a030c04704b9015602381f10082310c002804703e2523c0da405380ca03d2023c0050a8608840168593265225ec4d5801f036627ec4fc8b390c8a4f0c76a984f0d661ac438f871a808b) (q (ReplayFast.packedGroup 6 0x688a012c025004e15449f2800510c20c24bea898b342605e402b874f2672141a013d3e526650096009801d0a6615640df802d004a030403c809d015e0e7c201402588b615440098559005a06fc20e8533004a009c0fc810d00620584c5c874b073e06544bc94272d5e4ef44b089c1015602c40028129025a53f4c878145021e146c00680330175009e2999795015e083c0fb80cf007e009c01c8c44807f337401cc39f284d00962df801d0a66013c59a8025044a009c55b8f49163500b600e8533005a00e434a8591007e0894a6c84d10e3e2bd201fc59101d603743df83a10e3e4d2a01cc695076e0884a34947b33a61c7c0be402d805a0f344bb89a308ae021c1088140805b04e405f80ef0f7e0e841c74025805a013a009c5550072004c2ac80c48027116c02380130d2a012c22c8024802700e401f85550056116c02180af00ca0014009806080cb00ac22d83b1002a004c04c867880c300540018066808705640208042808f00e401f8555027a094c0238266807300fc2aa803900c2001c129804680c300e401f85550056154400a845b00c2001403280f706ca02bc009806781323fe2032c695000602640124061876e0d4439080610d2a19141384061876e048407b8597026200dc057828d039900e601f85550aa200e405180f7000e4f94057821d000a0ec41a881310e4a0c0c47c88f7116223740e294f1039a0a5c0ca80ff0b0609ccb5080d680730184322803f0aaa00ac2998065000a4f9402180af043a01a46a5803900cd01a61b2801508b6647422c807b0001019e1f68d4a80cb19141d8835102621c94479878480c31db401f85550aa20c24299812517522ef412980af0e964f94002813107621c94030929b138e22c40e681c50b060654c718b7c80c34f94cb885e6808f04940578d0304c100fe2aa8551003a005422d8ab1163e1564596803f067e0d441a5800515d2643c7348df5274d00fe00e81110c8a213c29993c5138e26f44b288fb007e011cbea8b2e808f0c2434a871f004a10cc8e1403f86ca0d7c0028ae92e9e5344c388af1058a630c5924039819e51aa00ec0090072007422d803b86ca448a00ec039000a08b41849333048a4b642f185e500e65cdc3d58731003a01d201cc01300550026004802a804f002400a991d26b260ea009c03b002a004c14f883108fa12341658279091208c41238e250bca136c70e4013845608c401d8015010608b412396010bc620a410a81e28013020c00480130eda640403b8039007e009c0008309000608aca9f8579000a3f7cbac403f8026002401c810b0eda6404115933900c100e6009876d3202234c023802702690026041803902125f540178013007e191401c810910e205bc00a991d01061db4c80833f0012004c3b6990100020a54032887127ca0f6c1848d2102ae20f499984c280cb08ac813403f8072042404193e5010600e408488711736051c017806532d6208c01f8aac80cb00140418147007204244388b9b13e605bc00a991d005e004c3b6990105360c2419f800900ca02f410780f903f60324065806904f60d7c5b6406590e2004c3b697c8807300e40328067000a0c24040882304de2ab4802823106cd0206009876d29925f22033c08306ca019a032c0130eda020cc80802f061200543228081237e0f741ed8065000202e4438816f0d9a0394042808986ca0012042c015061202048df82eb024645eca9f857906f100e6009876d320200bc1848039000a02140448645237e54fc2bc9758811300e404280050106004c017884f061200540a3808910e221840b78b9b323a6164112827312f225d4a3b89c1120e20743c1871934260c7c5cc8abf16f5022601c8085000a004c017884f0eda02e41d9872104e2080c2548b952a3226a4b6b89a6810b004c3b6808332020c2400a80811c463d1201cc039067e019e0418067026902060858f3a807300e4033c0130eda020cc808015004e6474cb7816e8073000c07e402780120cfc01380832faa00e2013c009067e042c152801300ce0cfc3b6802700f6001c03b8015010608cc979882722ae5f54469830922464ce48d38c0107f6020414a805101da127cbc74081800e020c1198309002a40c47e98695156e044c5bb8253063a072c7f38baf023e145a03dc015004a0a540338ff880ef1db406840278002009c12f40678076025c09d40098106042c152800902fe0d940bc809f097a0014041830926724ccc2618349021202e41d99a4c8013020c085829b2faa019c99c803900ee0022033c0832faa042c14d933900724cf4004c067001101de15392dd012e0114b2380150bc609040ff406786125dca004c3090216300400a800d000269049bc842f21e25bc400480ed1192125424f929d2b7e471a030c3092af25d7c14a840f3081015617780608027020cc5f80130105011e00a80548027042c03383dd07b6016c0238309267215e411580032a7e0914121802b180200142f080130692105cb1c80e50245019e033810b02e5019e469802b027a640400a97d5021600940b7991d047a3fe40a9869500cd01ce0228de6808f042c0238083018e01cc43881093202009409e4073808e21c405c81090106031c09e80658216012a02dc15b0105011e02380df008e010408580a901720424041804b013200e2025c309002a0244001804a80ab) (ReplayFast.packedGroup 6 0x6c00280070aa2002c61d801780662fba005c0b730b225ec4d5800b002e1af401c400b816e61644bd89ab00420894943805312f223f44b088550c8a18ec5018bed184e16440a796dd0ea61d5421684cb2c1e55dc34680b4800f020c005809a800b02dc42a853300462d3c09e855100522d1438f8591003e00dc3b984d1168e1b4c2538027000e2cf423180048073129c60e4025810600745a48533016e30d4424933900d6000c6198c0f0c8a1544611871f0e961dfc4e3896500362fa41a596dd2382131c1ac99528037020c119810b0036643c41399dc8037042cc87801b00490046175801080630bac2a7402d85d6492a002cb93000900ae17593f8804b5fbc002401da7ca001200dc30b0009003e1758244801b00340128082801b020c006801d0456003c00d804100120bac2db835f1bce54f499981c10229006e007800d0012020c00e82eb0035003e041800f0082003400483dd003a0bac1af933325b2070401c400f81060dac041800d0136007400481270382003a00dc35f06d6006c12b400d821654fc0158031003a0bac01692d9010608ac12781a32e6e379c00a82eb25b20f6ca64855906be00ec3d3800c8077064409e8b47167a2d149658b48806354fc19f801d005a00542a885550ab200c407182eb25b200ac00681491f3500c609e812716922d1439282532b9100b62bc802c805f0bac96c402d810600741ed82eb00b2228c016400d822a00341bc805f05fa66a41358f18801b003413590e321f500b607183eb048900ae041801d05d60d7cc10402782061722012c36b0001008e00080091681006e2db807280234b640bd400b805e002460981c102861af46074007816e2d245628341168500060418003299221c420e8001020265bc003801b03dd001e00194c90002061420e8871020265bc00283b5000e04f41ae808700de05d44694001800e000ca648871083a6404004800b18420d943fb800500da0002005c8d30005001e00194c910e21074c80807701060044003996f000a0d4439285450e7e49748e0818102f23eac005806f00fd004600194c9083a002409380250022087403793ff00ee000c20e99010012009c01188710952307a013c08332de000a012c08300ee000c20e9901001265bc43881b70047003c00240118006020c438841d320200245a7996f000a004403b800e8023532420e8009024d000e041802303ba0094001802700ee0c2420e9901000200ac1ee835f06ca00b401880390e32004201cc005022a262cadc862680631074c8080270006008c0ee8077000200ac1af8365005a00141ee830902f200c438c82f313d6684c4c5816519964d24ba691748063009c0018023004a0046008800700ee151c1ab984f04a606f2016dac30a8e00e2015c41d004e00b4011c10b006200140128003004e01dc20e800900465cac0934023883a000c0048127083a002401380770006009401880053202000401583b500de008c61a9901000200141cd830900122fd4a9f95b880630094001802700ee1074c80800906ca3d94037802b816e049c19683570359009620e833f026a009c0188351000a00ac9f2810b067e10742ad802506164bd2015c02700620d4400293e50216643c012c0270696000c03b841d32020024015812703262fa40e3806f1cea16540128fa2807310740038077001200e4160984f2a462d3c3f294048073001c03b841d001266ac21d805112f220744e09a2d00e22d3a018c41d067e009c016c1352faa14cc03b841d001200a60038ac516921af45a74011883a00245a44003804e000c08580308007009c01680030b6e01cc015841d045a01dcc8080110216643c794802302de0d940728001000a1e9c1788f5280231074004802d004e000c00883510696001413e8be8802300ac20e800900ee151c01c833f06a20d2c0028029032603e40538011007500a620e81352f2620a44138547045a39b48ab946300520a8c15488d1066620d40d1858305420aeca1f99aa807316dc039841d001202dc1ab822502c6042c05b990f0046064c1b296ff0009000e2db8073083a002405b8063321e00c40378163035a064cb7f800500060d32018c5b7083a002405b8ac5169208941ab833f069900b620e85b7059e042c1a64027804e10740049aa6804f00ac20e8009016e1074004802d06ba04f420e80091866065c42a8cb5004e01bc6fc881907f60bfc60e880d042607dc2318c2d0b0a159a016cc33044a065a013c06f2a0100961fd82168043190434886d8803b000c00240178d6a4a9a00ac083002700b41198025008a0c2400a845b002e0d947ec92f30026059cd58803d026e20f40f28021041a1104c064013804a005c1b2845b04664bcc4128eb327ca004c2df801d00aa00fc0a48474802f156401285510612005c43095b90f9665c419d807c802f4d040168025008a004c2df8551003a0c2400b8fd9006268a40b44017803a004c2df8025008a4d042a884a706120f741af8245048617842f185e5002e143c172802701f65c82016c025067e08cc00a845b25e600e401f8167008666740f2883d007a08340d2802c808700fc00a823325e6209c8ab818c807f00942a89a2904664bcc41280450612116c9c2838d089a05a201cc025067e5f5400985bf0aa20074018c2b70b5500b622097a8804f577cc6198c108d2))) (q (ReplayFast.packedGroup 3 0x30d400fd96b0262049a00ec083061202dc001801b00d6000401181c1181e304c112835101d214cc09a401b80b60032005c3090006002c0028015b4aa0032005c3090016003e041801508b6000c01787d9046600b40c1800f00aa1794018401580d60c2405b80030002008cc808c13001a0d4404780348007020c04480028017073c00640038106234c0018009002a001e00c805c8007000c223800300d6330a001c003000b042c02e40038106007401280b706124ce40358003000a2b140db81970286191400d85510326046c1a5895d034e46fc8cc80490d22278a002c0030a6602dc112985912f225d44b089c112d2) (q (ReplayFast.packedGroup 2 0x6a001c08311a600060018309002a001c005805d00d6000400c81428017020c0038ac5035a02dc001800f036e65ac093800b032e0d44082400b800e003c02081b6800f0c240018015003a001c041806b003a002c05b80030a6600bc22d990f00560044010985912f2270400f80b71876005c5a740218106) (ReplayFast.packedGroup 1 0x20c24026800c8003020c000800300260012001c009000300040018c21096a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39435 : (runProg 6 (evenMask 217) (s39435,get4 s39435 0) p39435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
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
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h42 h76 h82 h84 h86 h88 h94 h102 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39435 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3220,(R Z6987 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4303 u86 86),Z7733,(R u79 Z742 79)⟩,⟨Z1786,(R Z5367 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2569 113),(R Z6250 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3326,Z7113,(R u76 Z178 76)⟩,⟨Z1063,Z4864,Z1063,Z1063⟩,⟨(R u102 Z1959 102),Z5549,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2738 113),Z6560,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3581,Z7357,(R u104 Z392 104)⟩,⟨Z1311,Z5145,Z1311,Z1311⟩,⟨(R u42 Z2154 42),Z5743,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u49 Z2927 49),(R Z6720 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z611 76),Z3764,(R Z7633 u94 94),(R u76 Z611 76)⟩,⟨Z1491,(R Z5256 u84 84),Z1491,Z1491⟩,⟨Z2347,Z6015,Z2347,Z2347⟩,⟨Z3093,Z6843,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u63 Z3244 63),Z7025,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z762 15),Z4757,Z7758,(R u15 Z762 15)⟩,⟨Z1821,(R Z5403 u86 86),Z1821,Z1821⟩,⟨(R u113 Z2621 113),Z6311,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3412,Z7131,(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z4903,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2009 104),Z5582,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2779 u38 38),Z6596,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3633,Z7422,(R u65 Z447 65)⟩,⟨Z1356,Z5180,Z1356,Z1356⟩,⟨Z2219,Z5777,Z2219,Z2219⟩,⟨Z2978,Z6739,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z647 79),Z3817,Z7656,(R u79 Z647 79)⟩,⟨Z1509,(R Z5276 u84 84),Z1509,Z1509⟩,⟨(R u102 Z2383 102),Z6064,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3113,Z6877,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u127 Z3262 127),Z7062,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z910 82),(R Z4786 u86 86),Z7795,(R u82 Z910 82)⟩,⟨(R u104 Z1849 104),Z5429,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2660,Z6456,Z2660,Z2660⟩⟩,⟨⟨(R u102 Z288 102),Z3498,Z7159,(R u102 Z288 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5077 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u104 Z2073 104),Z5648,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2840 127),Z6659,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z502,Z3663,Z7452,Z502⟩,⟨Z1395,(R (R Z5198 u84 84) u86 86),Z1395,Z1395⟩,⟨(R u42 Z2253 42),Z5827,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3015 u106 106),Z6783,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z690,Z3860,Z7686,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5311 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2475 u40 40),Z6107,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3136 63),Z6897,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3294 127),Z7095,Z139⟩,⟨(R (R Z965 u81 81) u84 84),Z4823,Z7849,(R (R Z965 u81 81) u84 84)⟩,⟨Z1868,Z5529,Z1868,Z1868⟩,⟨Z2690,(R Z6524 u94 94),Z2690,Z2690⟩⟩,⟨⟨(R u79 Z343 79),Z3538,Z7305,(R u79 Z343 79)⟩,⟨(R Z1282 u81 81),Z5113,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u42 Z2138 42),Z5698,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2886,Z6692,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z557 79),Z3719,(R Z7586 u94 94),(R u79 Z557 79)⟩,⟨Z1427,(R Z5230 u84 84),Z1427,Z1427⟩,⟨Z2303,Z5868,Z2303,Z2303⟩,⟨(R u127 Z3056 127),Z6824,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z719,Z3882,(R Z7707 u94 94),Z719⟩,⟨(R Z1655 u94 94),(R Z5339 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2525 113),Z6147,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3188,Z6945,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3227 u94 94),Z6992,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z4377,Z7739,(R u79 Z746 79)⟩,⟨Z1791,(R Z5372 u86 86),Z1791,Z1791⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6260,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨Z194,Z3352,Z7117,Z194⟩,⟨(R (R Z1072 u81 81) u86 86),Z4877,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5562,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2750,Z6567,Z2750,Z2750⟩⟩,⟨⟨Z406,Z3591,Z7365,Z406⟩,⟨Z1318,Z5151,Z1318,Z1318⟩,⟨(R u42 Z2161 42),Z5749,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u113 Z2943 113),Z6725,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z615 76),Z3773,(R Z7640 u94 94),(R u76 Z615 76)⟩,⟨(R Z1495 u94 94),(R Z5262 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2352,Z6024,Z2352,Z2352⟩,⟨Z3097,Z6847,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3250 127),Z7029,(R u1 Z39 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4766,Z7762,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1828,(R Z5408 u86 86),Z1828,Z1828⟩,⟨(R u113 Z2632 113),Z6404,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z249,Z3451,Z7135,Z249⟩,⟨(R u88 Z1161 88),(R Z5061 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5586,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u102 Z2793 102),Z6608,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z459,Z3641,Z7430,Z459⟩,⟨Z1369,Z5186,Z1369,Z1369⟩,⟨Z2236,Z5781,Z2236,Z2236⟩,⟨(R u42 Z2984 42),Z6745,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u79 Z658 79),Z3828,Z7673,(R u79 Z658 79)⟩,⟨Z1513,(R Z5299 u84 84),Z1513,Z1513⟩,⟨(R u102 Z2394 102),Z6079,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3117,Z6881,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3266 63),Z7066,(R u1 Z92 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4793 u86 86),Z7816,(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1853,Z5472,Z1853,Z1853⟩,⟨Z2667,Z6480,Z2667,Z2667⟩⟩,⟨⟨(R u15 Z302 15),Z3505,Z7164,(R u15 Z302 15)⟩,⟨Z1238,(R Z5083 u86 86),Z1238,Z1238⟩,⟨(R u42 Z2084 42),Z5659,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2849 127),Z6667,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z525 15),Z3670,Z7480,(R u15 Z525 15)⟩,⟨Z1401,(R (R Z5204 u84 84) u86 86),Z1401,Z1401⟩,⟨(R Z2267 u12 12),Z5833,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3023 63),Z6791,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z694,Z3864,(R Z7691 u94 94),Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5317 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2479 u40 40),Z6120,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3153 127),Z6917,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z153,(R u127 Z3299 127),Z7099,Z153⟩,⟨Z979,Z4834,Z979,Z979⟩,⟨(R Z1894 u38 38),Z5534,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2697 u84 84),(R Z6532 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z353,Z3557,Z7333,Z353⟩,⟨(R Z1287 u81 81),Z5123,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2142 42),Z5706,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6700,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u76 Z599 76),Z3733,Z7594,(R u76 Z599 76)⟩,⟨(R u76 Z1436 76),(R Z5234 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2326,Z5872,Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z6828,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4125 u86 86),(R Z7720 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5348 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6155,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3196,Z6969,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3233 63),Z6997,(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4573,Z7744,(R u79 Z750 79)⟩,⟨Z1809,(R Z5379 u86 86),Z1809,Z1809⟩,⟨Z2594,Z6280,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3375,(R Z7122 u94 94),(R u1 Z213 1)⟩,⟨Z1085,Z4893,Z1085,Z1085⟩,⟨(R u102 Z1968 102),Z5573,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2764,Z6580,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z420 1),Z3614,Z7389,(R u1 Z420 1)⟩,⟨(R u82 Z1328 82),Z5155,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2197,Z5763,Z2197,Z2197⟩,⟨(R u113 Z2953 113),Z6729,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3795,Z7644,(R u15 Z619 15)⟩,⟨Z1501,(R Z5266 u84 84),Z1501,Z1501⟩,⟨(R u42 Z2360 42),Z6032,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3105,Z6854,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3254 127),Z7034,(R u65 Z62 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4771 u84 84),Z7766,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1838,(R Z5412 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2636 113),Z6419,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z264,Z3456,Z7142,Z264⟩,⟨Z1181,(R Z5069 u84 84),Z1181,Z1181⟩,⟨(R u104 Z2062 104),Z5613,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z2808 63),Z6619,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u42 Z478 42),Z3647,(R Z7441 u94 94),(R u42 Z478 42)⟩,⟨Z1376,Z5190,Z1376,Z1376⟩,⟨Z2241,Z5785,Z2241,Z2241⟩,⟨Z2998,Z6767,Z2998,Z2998⟩⟩,⟨⟨Z671,Z3832,Z7678,Z671⟩,⟨Z1517,(R Z5303 u84 84),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6087,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3121,Z6886,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3270 63),(R Z7071 u94 94),(R u65 Z116 65)⟩,⟨Z926,(R Z4798 u86 86),Z7840,Z926⟩,⟨(R u104 Z1857 104),Z5513,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2672,(R Z6495 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u15 Z315 15),Z3517,Z7168,(R u15 Z315 15)⟩,⟨Z1260,(R Z5087 u86 86),Z1260,Z1260⟩,⟨Z2109,Z5668,Z2109,Z2109⟩,⟨Z2859,Z6676,Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3686,Z7488,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1409,(R Z5208 u84 84),Z1409,Z1409⟩,⟨(R u76 Z2277 76),Z5856,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3031 63),Z6812,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z702,Z3874,(R Z7695 u94 94),Z702⟩,⟨(R Z1627 u24 24),(R Z5329 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2503,(R Z6127 u94 94),Z2503,Z2503⟩,⟨(R u127 Z3164 127),Z6927,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3318,Z7104,(R Z162 u12 12)⟩,⟨(R (R Z996 u18 18) u24 24),Z4846,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u102 Z1905 102),Z5539,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2706 49),Z6540,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3563,(R Z7343 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1294,Z5134,Z1294,Z1294⟩,⟨(R u42 Z2146 42),Z5712,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6708,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u76 Z603 76),Z3746,Z7611,(R u76 Z603 76)⟩,⟨Z1452,(R Z5243 u84 84),Z1452,Z1452⟩,⟨Z2338,Z5960,Z2338,Z2338⟩,⟨Z3079,(R Z6833 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4191 u84 84) u86 86),(R Z7725 u94 94),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5352 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6161,Z2541,Z2541⟩,⟨Z3200,Z6973,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3238 63),Z7004,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R Z4751 u84 84),Z7754,(R u79 Z757 79)⟩,⟨Z1815,(R Z5393 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2598 49),Z6290,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3393,(R Z7126 u94 94),(R u65 Z227 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4899,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1990,Z5578,Z1990,Z1990⟩,⟨Z2775,Z6588,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3618,Z7394,(R u65 Z437 65)⟩,⟨(R Z1337 u94 94),Z5168,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2212,Z5767,Z2212,Z2212⟩,⟨Z2965,Z6735,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z630 15),Z3811,Z7649,(R u15 Z630 15)⟩,⟨Z1505,(R Z5272 u84 84),Z1505,Z1505⟩,⟨(R Z2372 u38 38),Z6043,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3109,Z6872,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3258 127),Z7056,(R u65 Z66 65)⟩,⟨(R u79 Z794 79),(R Z4781 u84 84),Z7787,(R u79 Z794 79)⟩,⟨(R u104 Z1845 104),(R Z5416 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2653,Z6446,Z2653,Z2653⟩⟩,⟨⟨(R Z272 u38 38),Z3463,Z7149,(R Z272 u38 38)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5073 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5628,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z2824 63),Z6627,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z491,Z3656,Z7447,Z491⟩,⟨Z1390,(R (R Z5194 u84 84) u86 86),Z1390,Z1390⟩,⟨(R u42 Z2245 42),Z5823,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3009,Z6776,Z3009,Z3009⟩⟩,⟨⟨Z683,Z3854,Z7682,Z683⟩,⟨Z1521,(R Z5307 u84 84),Z1521,Z1521⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6095,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3125 63),Z6891,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z3274 63),Z7078,(R u65 Z127 65)⟩,⟨Z960,Z4816,Z7845,Z960⟩,⟨(R u104 Z1861 104),Z5521,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2681,(R Z6515 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u79 Z331 79),Z3525,Z7172,(R u79 Z331 79)⟩,⟨Z1265,Z5105,Z1265,Z1265⟩,⟨(R Z2133 u106 106),Z5681,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6684,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z550 79),Z3708,Z7577,(R u79 Z550 79)⟩,⟨Z1421,(R Z5223 u84 84),Z1421,Z1421⟩,⟨(R u76 Z2288 76),Z5860,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3045 127),Z6819,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z710,Z3878,(R Z7701 u94 94),Z710⟩,⟨(R Z1631 u24 24),(R Z5335 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2515 49),Z6135,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3177,Z6934,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3322,Z7108,(R Z166 u12 12)⟩,⟨Z1045,Z4855,Z1045,Z1045⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5545,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2719 49),Z6552,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3569,(R Z7351 u94 94),(R u88 Z382 88)⟩,⟨Z1301,Z5138,Z1301,Z1301⟩,⟨(R u42 Z2150 42),Z5716,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6715,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u76 Z607 76),Z3760,Z7629,(R u76 Z607 76)⟩,⟨Z1465,(R Z5247 u84 84),Z1465,Z1465⟩,⟨Z2342,Z5992,Z2342,Z2342⟩,⟨Z3086,(R Z6837 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z734 15),(R Z4257 u86 86),(R Z7729 u94 94),(R u15 Z734 15)⟩,⟨(R Z1762 u106 106),(R Z5361 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2546 49),Z6168,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3208,Z6980,Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3224,(R Z6989 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R Z4305 u86 86),Z7736,(R u79 Z743 79)⟩,⟨Z1787,(R Z5369 u86 86),Z1787,Z1787⟩,⟨(R u113 Z2570 113),Z6254,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3327,Z7114,(R u76 Z182 76)⟩,⟨Z1064,Z4865,Z1064,Z1064⟩,⟨(R u102 Z1960 102),Z5550,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2743 113),Z6563,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3585,Z7359,(R u88 Z393 88)⟩,⟨(R Z1314 u18 18),Z5146,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u42 Z2155 42),Z5746,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u49 Z2930 49),Z6721,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z612 76),Z3765,(R Z7634 u94 94),(R u76 Z612 76)⟩,⟨Z1492,(R Z5257 u84 84),Z1492,Z1492⟩,⟨Z2348,Z6016,Z2348,Z2348⟩,⟨Z3094,Z6844,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3247 63),Z7026,Z35⟩,⟨(R u15 Z766 15),Z4758,Z7759,(R u15 Z766 15)⟩,⟨Z1822,(R Z5404 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2622 113),Z6312,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3415,Z7132,(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R (R Z5057 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2010 104),Z5583,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2781,Z6599,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z449 65),Z3635,(R Z7423 u94 94),(R u65 Z449 65)⟩,⟨Z1357,Z5181,Z1357,Z1357⟩,⟨Z2223,Z5778,Z2223,Z2223⟩,⟨(R u42 Z2979 42),Z6740,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u79 Z648 79),Z3823,Z7657,(R u79 Z648 79)⟩,⟨Z1510,(R Z5288 u84 84),Z1510,Z1510⟩,⟨Z2384,Z6067,Z2384,Z2384⟩,⟨Z3114,Z6878,Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3263 127),Z7063,Z88⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z4787 u86 86),Z7808,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 Z1850 104),Z5430,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2664,Z6472,Z2664,Z2664⟩⟩,⟨⟨(R u102 Z291 102),Z3500,Z7160,(R u102 Z291 102)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5078 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u104 Z2074 104),Z5650,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2841 127),Z6660,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z510 u106 106),Z3665,Z7458,(R Z510 u106 106)⟩,⟨Z1396,(R (R Z5200 u84 84) u86 86),Z1396,Z1396⟩,⟨(R u42 Z2254 42),Z5828,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3016 u106 106),Z6784,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z691,Z3861,Z7687,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5312 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2476 u40 40),Z6108,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3140 63),Z6898,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3295 127),(R Z7096 u94 94),Z141⟩,⟨(R (R Z966 u81 81) u84 84),Z4824,Z7850,(R (R Z966 u81 81) u84 84)⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨Z2694,(R Z6528 u94 94),Z2694,Z2694⟩⟩,⟨⟨(R u79 Z344 79),Z3542,(R Z7321 u94 94),(R u79 Z344 79)⟩,⟨(R Z1283 u81 81),Z5114,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u42 Z2139 42),Z5702,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u88 Z2889 88),Z6695,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u76 Z593 76),Z3721,(R Z7587 u94 94),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),(R Z5231 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2317,Z5869,Z2317,Z2317⟩,⟨(R u127 Z3057 127),Z6825,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z720 u94 94),Z3885,(R Z7709 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5341 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z6148,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3190,(R Z6960 u94 94),Z3190,Z3190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3228 u94 94),Z6993,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4379,Z7740,(R u79 Z747 79)⟩,⟨Z1796,(R Z5376 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2575 113),Z6272,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3357,(R Z7118 u94 94),(R u1 Z200 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4879,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5563,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2753,Z6568,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3595,Z7367,(R u1 Z408 1)⟩,⟨(R u82 Z1322 82),Z5152,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u42 Z2162 42),Z5750,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u113 Z2946 113),Z6726,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z616 76),Z3774,(R Z7641 u94 94),(R u76 Z616 76)⟩,⟨(R Z1496 u94 94),(R Z5263 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u42 Z2354 42),Z6027,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3099,Z6851,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3251 127),Z7031,(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4767,Z7763,(R u79 Z786 79)⟩,⟨Z1832,(R Z5409 u86 86),Z1832,Z1832⟩,⟨(R u113 Z2633 113),(R Z6406 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z255,Z3452,Z7136,Z255⟩,⟨(R u88 Z1162 88),(R Z5062 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5598,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u102 Z2796 102),Z6611,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z465,Z3642,Z7432,Z465⟩,⟨Z1370,Z5187,Z1370,Z1370⟩,⟨Z2237,Z5782,Z2237,Z2237⟩,⟨Z2987,Z6746,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z659 79),Z3829,Z7674,(R u79 Z659 79)⟩,⟨Z1514,(R Z5300 u84 84),Z1514,Z1514⟩,⟨(R Z2397 u106 106),Z6080,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3118,Z6882,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z3267 63),Z7067,(R u1 Z102 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z4795 u86 86),Z7836,(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1854,Z5495,Z1854,Z1854⟩,⟨Z2668,Z6488,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z305 15),Z3506,Z7165,(R u15 Z305 15)⟩,⟨Z1256,(R Z5084 u86 86),Z1256,Z1256⟩,⟨(R u42 Z2086 42),Z5660,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z2850 127),Z6668,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z529 15),Z3680,Z7481,(R u15 Z529 15)⟩,⟨Z1403,(R (R Z5205 u84 84) u86 86),Z1403,Z1403⟩,⟨Z2274,Z5834,Z2274,Z2274⟩,⟨(R u63 Z3024 63),Z6806,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z695,Z3866,(R Z7692 u94 94),Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5321 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u104 Z2491 104),Z6124,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3154 127),Z6920,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z154,(R u127 Z3300 127),Z7101,Z154⟩,⟨Z980,Z4836,Z980,Z980⟩,⟨(R Z1896 u38 38),Z5536,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2698 u84 84),Z6535,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z354,Z3559,Z7335,Z354⟩,⟨Z1288,Z5125,Z1288,Z1288⟩,⟨(R u42 Z2143 42),Z5707,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u104 Z2897 104),Z6703,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u76 Z600 76),Z3735,Z7595,(R u76 Z600 76)⟩,⟨(R u76 Z1439 76),(R Z5236 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2327,Z5942,Z2327,Z2327⟩,⟨Z3068,(R Z6829 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z726 15),(R Z4127 u86 86),(R Z7722 u94 94),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5349 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6156,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3197,Z6970,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3234 63),Z6998,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4575,Z7745,(R u79 Z751 79)⟩,⟨Z1812,(R Z5380 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2595 49),Z6282,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3378,(R Z7123 u94 94),(R u65 Z221 65)⟩,⟨Z1086,Z4894,Z1086,Z1086⟩,⟨(R u102 Z1975 102),Z5574,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2766,Z6583,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z423 1),Z3615,Z7390,(R u1 Z423 1)⟩,⟨(R u82 Z1329 82),Z5156,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2205,Z5764,Z2205,Z2205⟩,⟨(R u113 Z2955 113),Z6730,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z620 15),Z3799,Z7646,(R u15 Z620 15)⟩,⟨Z1502,(R Z5267 u84 84),Z1502,Z1502⟩,⟨(R u42 Z2361 42),Z6038,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3106,Z6855,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3255 127),Z7035,(R u65 Z63 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4773 u84 84),Z7767,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1839 u40 40),(R Z5413 u86 86),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2645,Z6431,Z2645,Z2645⟩⟩,⟨⟨Z268,Z3458,Z7144,Z268⟩,⟨(R u88 Z1216 88),(R Z5070 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 Z2063 104),Z5614,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2811 63),Z6620,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z480 u12 12),Z3649,(R Z7443 u94 94),(R Z480 u12 12)⟩,⟨Z1381,Z5191,Z1381,Z1381⟩,⟨Z2242,Z5786,Z2242,Z2242⟩,⟨Z3002,(R Z6768 u94 94),Z3002,Z3002⟩⟩,⟨⟨Z676,Z3842,Z7679,Z676⟩,⟨Z1518,(R Z5304 u84 84),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6088,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3122,Z6888,Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3271 63),Z7072,(R u65 Z117 65)⟩,⟨Z938,Z4813,Z7841,Z938⟩,⟨Z1858,Z5517,Z1858,Z1858⟩,⟨Z2673,(R Z6496 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u15 Z318 15),Z3521,Z7169,(R u15 Z318 15)⟩,⟨Z1261,Z5101,Z1261,Z1261⟩,⟨Z2122,Z5669,Z2122,Z2122⟩,⟨Z2860,Z6679,Z2860,Z2860⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3688,(R Z7567 u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1412,(R Z5218 u84 84),Z1412,Z1412⟩,⟨(R u76 Z2278 76),Z5857,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3036 63),Z6815,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z704,Z3875,(R Z7696 u94 94),Z704⟩,⟨(R Z1628 u24 24),(R Z5330 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2509 49),(R Z6128 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3165 127),Z6929,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3319,Z7105,(R Z163 u12 12)⟩,⟨Z1023,Z4847,Z1023,Z1023⟩,⟨(R u102 Z1906 102),Z5540,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3564,(R Z7348 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1295,Z5135,Z1295,Z1295⟩,⟨(R u42 Z2147 42),Z5713,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u104 Z2902 104),Z6711,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u76 Z604 76),Z3756,Z7622,(R u76 Z604 76)⟩,⟨Z1454,(R Z5244 u84 84),Z1454,Z1454⟩,⟨Z2339,(R Z5985 u94 94),Z2339,Z2339⟩,⟨Z3080,(R Z6834 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z730 15),(R Z4215 u84 84),(R Z7726 u94 94),(R u15 Z730 15)⟩,⟨Z1712,(R Z5353 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z6163,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3201,Z6977,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3239 63),Z7006,(R u65 Z24 65)⟩,⟨Z758,(R Z4752 u86 86),Z7755,Z758⟩,⟨Z1817,(R Z5394 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2608 49),Z6291,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3395,(R Z7127 u94 94),(R u65 Z232 65)⟩,⟨Z1129,Z4900,Z1129,Z1129⟩,⟨(R Z2001 u40 40),Z5579,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2776 u38 38),Z6591,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3619,Z7395,(R u65 Z440 65)⟩,⟨Z1341,Z5171,Z1341,Z1341⟩,⟨Z2214,Z5774,Z2214,Z2214⟩,⟨(R u42 Z2968 42),Z6736,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u15 Z634 15),Z3813,Z7650,(R u15 Z634 15)⟩,⟨Z1506,(R Z5273 u84 84),Z1506,Z1506⟩,⟨(R u102 Z2376 102),Z6056,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3110,Z6873,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u127 Z3259 127),(R Z7057 u94 94),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4782 u84 84),Z7788,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1846,(R Z5417 u86 86),Z1846,Z1846⟩,⟨Z2654,Z6448,Z2654,Z2654⟩⟩,⟨⟨Z275,Z3464,Z7150,Z275⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5074 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5639,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z2826 63),Z6628,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z496 76),Z3658,Z7449,(R u76 Z496 76)⟩,⟨Z1392,(R (R Z5195 u84 84) u86 86),Z1392,Z1392⟩,⟨Z2247,Z5824,Z2247,Z2247⟩,⟨(R Z3012 u106 106),Z6777,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z685,Z3855,Z7683,Z685⟩,⟨Z1522,(R Z5308 u84 84),Z1522,Z1522⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6099,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3126 63),Z6893,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3291 127),Z7079,(R u65 Z128 65)⟩,⟨Z961,Z4818,Z7846,Z961⟩,⟨(R u104 Z1862 104),Z5522,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2684,(R Z6519 u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z334 79),Z3528,(R Z7296 u94 94),(R u79 Z334 79)⟩,⟨Z1267,Z5107,Z1267,Z1267⟩,⟨(R Z2134 u106 106),Z5683,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6687,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z551 79),Z3710,(R Z7578 u94 94),(R u79 Z551 79)⟩,⟨(R u76 Z1423 76),(R Z5224 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2289 u106 106),Z5863,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3049 127),Z6820,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z712,Z3879,(R Z7702 u94 94),Z712⟩,⟨(R u88 Z1649 88),(R Z5336 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2518 49),Z6136,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3182,Z6936,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3323,Z7109,(R Z167 u12 12)⟩,⟨Z1046,Z4857,Z1046,Z1046⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5546,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2727 113),Z6555,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3572,(R Z7352 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1304,Z5142,Z1304,Z1304⟩,⟨(R u42 Z2151 42),Z5726,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2912,Z6716,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z608 76),Z3761,Z7630,(R u76 Z608 76)⟩,⟨Z1470,(R Z5248 u84 84),Z1470,Z1470⟩,⟨Z2343,Z6007,Z2343,Z2343⟩,⟨Z3087,(R Z6838 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z735 15),(R Z4259 u86 86),(R Z7730 u94 94),(R u15 Z735 15)⟩,⟨Z1765,(R Z5362 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6234,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3209,Z6981,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3225 u94 94),(R Z6990 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R Z4309 u86 86),Z7737,(R u79 Z744 79)⟩,⟨Z1788,(R Z5370 u86 86),Z1788,Z1788⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6255,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3328,Z7115,(R u76 Z185 76)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4866,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5560,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2744 113),Z6564,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3587,Z7360,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u82 Z1316 82),Z5147,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u42 Z2156 42),Z5747,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u49 Z2932 49),Z6722,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z613 76),Z3769,(R Z7638 u94 94),(R u76 Z613 76)⟩,⟨Z1493,(R Z5258 u84 84),Z1493,Z1493⟩,⟨(R u42 Z2349 42),Z6019,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3095,Z6845,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3248 127),Z7027,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4764,Z7760,(R u15 Z767 15)⟩,⟨Z1826,(R Z5405 u86 86),Z1826,Z1826⟩,⟨(R u113 Z2623 113),Z6328,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z244,Z3417,Z7133,Z244⟩,⟨(R u88 Z1158 88),(R Z5059 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,Z5584,Z2029,Z2029⟩,⟨(R u102 Z2787 102),Z6600,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3637,Z7424,(R u65 Z450 65)⟩,⟨Z1364,Z5183,Z1364,Z1364⟩,⟨Z2224,Z5779,Z2224,Z2224⟩,⟨(R u42 Z2981 42),Z6742,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z656 79),Z3826,Z7662,(R u79 Z656 79)⟩,⟨Z1511,(R Z5289 u84 84),Z1511,Z1511⟩,⟨(R u102 Z2388 102),Z6068,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3115,Z6879,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3264,Z7064,(R u1 Z90 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z4788 u86 86),Z7813,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 Z1851 104),Z5453,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2665,Z6474,Z2665,Z2665⟩⟩,⟨⟨(R Z294 u86 86),Z3501,Z7162,(R Z294 u86 86)⟩,⟨Z1235,(R Z5080 u86 86),Z1235,Z1235⟩,⟨(R u104 Z2081 104),Z5652,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z2846 127),Z6663,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z512,Z3666,Z7459,Z512⟩,⟨Z1398,(R (R Z5202 u84 84) u86 86),Z1398,Z1398⟩,⟨(R u42 Z2256 42),Z5831,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3017 u106 106),Z6788,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z692,Z3862,(R Z7688 u94 94),Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5313 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2477,Z6111,Z2477,Z2477⟩,⟨(R u127 Z3151 127),Z6899,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z147,(R u127 Z3296 127),Z7097,Z147⟩,⟨(R (R Z967 u81 81) u84 84),Z4825,Z7851,(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1892 u38 38),Z5531,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2695 u84 84),(R Z6529 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z346 79),Z3543,Z7331,(R u79 Z346 79)⟩,⟨(R Z1285 u81 81),Z5116,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u42 Z2140 42),Z5704,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u104 Z2891 104),Z6696,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u76 Z594 76),Z3722,Z7589,(R u76 Z594 76)⟩,⟨(R u76 Z1432 76),(R Z5232 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2318,Z5870,Z2318,Z2318⟩,⟨(R u127 Z3061 127),Z6826,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z721 u94 94),Z3886,(R Z7711 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5342 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z6151,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3194,Z6961,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3229 u94 94),Z6995,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4417,Z7742,(R u79 Z748 79)⟩,⟨Z1799,(R Z5377 u86 86),Z1799,Z1799⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6276,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3359,(R Z7119 u94 94),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),Z4890,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5564,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2755,Z6571,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z414 1),Z3604,Z7376,(R u1 Z414 1)⟩,⟨(R u82 Z1323 82),Z5153,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨(R u113 Z2947 113),Z6727,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z617 76),Z3793,(R Z7642 u94 94),(R u76 Z617 76)⟩,⟨(R Z1497 u94 94),(R Z5264 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u42 Z2355 42),Z6028,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3100,Z6852,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3252 127),Z7032,(R u1 Z42 1)⟩,⟨(R u79 Z787 79),(R (R Z4768 u84 84) u86 86),Z7764,(R u79 Z787 79)⟩,⟨Z1833,(R Z5410 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2634 113),(R Z6408 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z258,Z3454,Z7140,Z258⟩,⟨Z1167,(R Z5063 u84 84),Z1167,Z1167⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5604,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2801 u86 86),Z6615,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u42 Z466 42),Z3644,(R Z7434 u94 94),(R u42 Z466 42)⟩,⟨Z1371,Z5188,Z1371,Z1371⟩,⟨Z2238,Z5783,Z2238,Z2238⟩,⟨Z2992,Z6747,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z660 79),Z3830,Z7675,(R u79 Z660 79)⟩,⟨Z1515,(R Z5301 u84 84),Z1515,Z1515⟩,⟨Z2401,Z6083,Z2401,Z2401⟩,⟨Z3119,Z6883,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3268 63),Z7069,(R u1 Z104 1)⟩,⟨Z917,(R Z4796 u86 86),Z7837,Z917⟩,⟨(R u104 Z1855 104),Z5510,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2670,Z6491,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z308 15),Z3510,Z7166,(R u15 Z308 15)⟩,⟨Z1257,(R Z5085 u86 86),Z1257,Z1257⟩,⟨(R u42 Z2087 42),Z5661,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z2852 127),Z6672,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z530 15),Z3683,Z7485,(R u15 Z530 15)⟩,⟨Z1405,(R (R Z5206 u84 84) u86 86),Z1405,Z1405⟩,⟨(R u76 Z2275 76),Z5853,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3025 63),(R Z6807 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z696,Z3868,(R Z7693 u94 94),Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5327 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 Z2497 104),(R Z6125 u94 94),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3162 127),(R Z6921 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z157,Z3316,Z7102,Z157⟩,⟨Z990,Z4837,Z990,Z990⟩,⟨(R u102 Z1899 102),Z5537,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2699 u84 84),Z6536,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z364,Z3560,Z7338,Z364⟩,⟨Z1291,Z5127,Z1291,Z1291⟩,⟨(R u42 Z2144 42),Z5709,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u88 Z2898 88),Z6704,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u76 Z601 76),Z3739,Z7596,(R u76 Z601 76)⟩,⟨(R Z1442 u84 84),(R Z5237 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2328,Z5955,Z2328,Z2328⟩,⟨Z3071,(R Z6830 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z727 15),Z4173,(R Z7723 u94 94),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6159,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3198,(R Z6971 u94 94),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3235 63),Z6999,(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z4577,Z7746,(R u79 Z752 79)⟩,⟨Z1813,(R Z5381 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2596 49),Z6286,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3380,(R Z7124 u94 94),(R u65 Z225 65)⟩,⟨Z1096,Z4897,Z1096,Z1096⟩,⟨Z1977,Z5575,Z1977,Z1977⟩,⟨Z2768,Z6584,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z426 1),Z3616,Z7391,(R u1 Z426 1)⟩,⟨Z1330,Z5166,Z1330,Z1330⟩,⟨Z2210,Z5765,Z2210,Z2210⟩,⟨(R u113 Z2956 113),Z6732,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3800,Z7647,(R u15 Z621 15)⟩,⟨Z1503,(R Z5269 u84 84),Z1503,Z1503⟩,⟨Z2364,Z6039,Z2364,Z2364⟩,⟨Z3107,Z6860,Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u127 Z3256 127),Z7036,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4774 u84 84),Z7768,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1840 u40 40),(R Z5414 u86 86),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2647,Z6436,Z2647,Z2647⟩⟩,⟨⟨(R Z269 u38 38),Z3460,Z7147,(R Z269 u38 38)⟩,⟨(R u88 Z1217 88),(R Z5071 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5615,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z2814 63),Z6623,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3651,Z7444,(R u76 Z486 76)⟩,⟨Z1388,Z5192,Z1388,Z1388⟩,⟨(R u42 Z2243 42),Z5787,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3004,Z6774,Z3004,Z3004⟩⟩,⟨⟨Z677,Z3847,Z7680,Z677⟩,⟨Z1519,(R Z5305 u84 84),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6091,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3123,Z6889,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3272 63),Z7073,(R u65 Z118 65)⟩,⟨Z940,Z4814,Z7843,Z940⟩,⟨Z1859,Z5518,Z1859,Z1859⟩,⟨Z2678,(R Z6511 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u15 Z320 15),Z3522,Z7170,(R u15 Z320 15)⟩,⟨Z1262,Z5103,Z1262,Z1262⟩,⟨(R Z2130 u106 106),Z5670,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2870,Z6680,Z2870,Z2870⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3701,Z7568,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1415 u12 12),(R Z5220 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u76 Z2286 76),Z5858,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3037 63),Z6817,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z706,Z3876,(R Z7697 u94 94),Z706⟩,⟨Z1629,(R Z5332 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2510 49),Z6131,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3166 127),Z6930,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z164,Z3320,Z7106,Z164⟩,⟨Z1025,Z4848,Z1025,Z1025⟩,⟨Z1923,Z5541,Z1923,Z1923⟩,⟨(R u49 Z2713 49),Z6548,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3566,(R Z7349 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1298,Z5136,Z1298,Z1298⟩,⟨(R u42 Z2148 42),Z5714,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u88 Z2903 88),Z6712,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u76 Z605 76),Z3758,Z7624,(R u76 Z605 76)⟩,⟨Z1455,(R Z5245 u84 84),Z1455,Z1455⟩,⟨Z2340,(R Z5988 u94 94),Z2340,Z2340⟩,⟨Z3082,(R Z6835 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z731 15),(R Z4241 u84 84),(R Z7727 u94 94),(R u15 Z731 15)⟩,⟨(R u42 Z1726 42),(R Z5359 u86 86),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u49 Z2543 49),Z6164,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3202,Z6978,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3241 63),Z7015,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4754,Z7756,(R u15 Z760 15)⟩,⟨Z1818,(R Z5395 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2609 49),Z6292,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3397,Z7128,(R u65 Z233 65)⟩,⟨Z1141,Z4901,Z1141,Z1141⟩,⟨(R Z2002 u40 40),Z5580,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2777 u38 38),Z6592,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3620,(R Z7412 u94 94),(R u65 Z441 65)⟩,⟨Z1343,Z5178,Z1343,Z1343⟩,⟨Z2217,Z5775,Z2217,Z2217⟩,⟨Z2969,(R Z6737 u94 94),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z645 79),Z3814,Z7651,(R u79 Z645 79)⟩,⟨Z1507,(R Z5274 u84 84),Z1507,Z1507⟩,⟨Z2377,(R Z6059 u94 94),Z2377,Z2377⟩,⟨Z3111,Z6875,Z3111,Z3111⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R u127 Z3260 127),Z7058,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4783 u84 84),Z7791,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1847,Z5420,Z1847,Z1847⟩,⟨Z2655,(R Z6452 u94 94),Z2655,Z2655⟩⟩,⟨⟨(R u102 Z282 102),Z3465,Z7151,(R u102 Z282 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5075 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5640,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2834 127),Z6655,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z497 76),Z3660,Z7450,(R u76 Z497 76)⟩,⟨Z1393,(R (R Z5196 u84 84) u86 86),Z1393,Z1393⟩,⟨Z2248,Z5825,Z2248,Z2248⟩,⟨Z3013,Z6781,Z3013,Z3013⟩⟩,⟨⟨Z688,Z3858,Z7684,Z688⟩,⟨Z1525,(R Z5309 u84 84),Z1525,Z1525⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6100,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3127 63),Z6895,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3292 127),Z7080,(R u65 Z129 65)⟩,⟨Z962,Z4820,Z7847,Z962⟩,⟨(R u104 Z1863 104),Z5524,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2685,(R Z6520 u94 94),Z2685,Z2685⟩⟩,⟨⟨(R u79 Z340 79),Z3531,Z7297,(R u79 Z340 79)⟩,⟨Z1268,Z5111,Z1268,Z1268⟩,⟨Z2135,Z5686,Z2135,Z2135⟩,⟨(R (R Z2884 u24 24) u40 40),Z6688,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z555 79),Z3716,(R Z7583 u94 94),(R u79 Z555 79)⟩,⟨Z1424,(R Z5225 u84 84),Z1424,Z1424⟩,⟨Z2295,Z5864,Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6821,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z715,Z3880,(R Z7703 u94 94),Z715⟩,⟨(R u88 Z1650 88),(R Z5337 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2521 49),Z6139,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3183,Z6941,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3324,Z7110,(R u76 Z172 76)⟩,⟨Z1048,Z4858,Z1048,Z1048⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5547,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2731 113),Z6556,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z390,Z3575,Z7353,Z390⟩,⟨Z1307,Z5143,Z1307,Z1307⟩,⟨(R u42 Z2152 42),Z5728,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u49 Z2920 49),Z6718,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z609 76),Z3762,Z7631,(R u76 Z609 76)⟩,⟨Z1471,(R Z5254 u84 84),Z1471,Z1471⟩,⟨Z2344,Z6008,Z2344,Z2344⟩,⟨Z3091,Z6839,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z739 15),(R Z4273 u86 86),(R Z7731 u94 94),(R u15 Z739 15)⟩,⟨Z1770,(R Z5363 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2549 49),Z6242,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3214,(R Z6982 u94 94),Z3214,Z3214⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3226 u94 94),(R Z6991 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R Z4311 u86 86),Z7738,(R u79 Z745 79)⟩,⟨Z1789,(R Z5371 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2572 113),Z6256,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3351,Z7116,(R Z190 u84 84)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4867,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5561,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2745 113),Z6566,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3589,Z7361,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1317,Z5149,Z1317,Z1317⟩,⟨(R u42 Z2159 42),Z5748,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u113 Z2940 113),Z6723,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z614 76),Z3771,(R Z7639 u94 94),(R u76 Z614 76)⟩,⟨(R Z1494 u94 94),(R Z5260 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2351,Z6023,Z2351,Z2351⟩,⟨Z3096,Z6846,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3249 127),Z7028,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4765,Z7761,(R u15 Z768 15)⟩,⟨Z1827,(R Z5406 u86 86),Z1827,Z1827⟩,⟨(R u113 Z2624 113),Z6336,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3420,Z7134,Z247⟩,⟨(R u88 Z1159 88),(R Z5060 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5585,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2790,Z6607,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z452 65),Z3639,Z7429,(R u65 Z452 65)⟩,⟨Z1366,Z5185,Z1366,Z1366⟩,⟨Z2229,Z5780,Z2229,Z2229⟩,⟨(R u42 Z2982 42),Z6744,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u79 Z657 79),Z3827,Z7664,(R u79 Z657 79)⟩,⟨Z1512,(R Z5290 u84 84),Z1512,Z1512⟩,⟨(R u102 Z2389 102),Z6071,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3116,Z6880,Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3265 63),Z7065,(R u1 Z91 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z4789 u86 86),Z7814,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1852,Z5471,Z1852,Z1852⟩,⟨Z2666,Z6476,Z2666,Z2666⟩⟩,⟨⟨Z300,Z3503,Z7163,Z300⟩,⟨Z1236,(R Z5082 u86 86),Z1236,Z1236⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6664,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3668,Z7467,(R u15 Z524 15)⟩,⟨Z1399,(R (R Z5203 u84 84) u86 86),Z1399,Z1399⟩,⟨Z2259,Z5832,Z2259,Z2259⟩,⟨Z3018,Z6790,Z3018,Z3018⟩⟩,⟨⟨Z693,Z3863,(R Z7689 u94 94),Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5316 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2478 u40 40),Z6112,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3152 127),Z6900,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z148,(R u127 Z3297 127),Z7098,Z148⟩,⟨Z978,Z4827,Z7852,Z978⟩,⟨(R Z1893 u38 38),Z5532,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2696 u84 84),(R Z6531 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z349,Z3553,(R Z7332 u94 94),Z349⟩,⟨(R Z1286 u81 81),Z5117,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u42 Z2141 42),Z5705,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u88 Z2892 88),Z6699,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z595 76),Z3729,Z7593,(R u76 Z595 76)⟩,⟨Z1433,(R Z5233 u84 84),Z1433,Z1433⟩,⟨Z2319,Z5871,Z2319,Z2319⟩,⟨(R u127 Z3062 127),Z6827,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4045,(R Z7718 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5346 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z6152,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3195,Z6968,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3232 63),Z6996,(R u1 Z12 1)⟩,⟨(R u79 Z749 79),Z4419,Z7743,(R u79 Z749 79)⟩,⟨Z1800,(R Z5378 u86 86),Z1800,Z1800⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6279,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3372,(R Z7120 u94 94),(R u1 Z211 1)⟩,⟨Z1084,Z4892,Z1084,Z1084⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5565,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2757,Z6579,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z415 1),Z3613,Z7387,(R u1 Z415 1)⟩,⟨Z1324,Z5154,Z1324,Z1324⟩,⟨Z2191,Z5762,Z2191,Z2191⟩,⟨(R u113 Z2952 113),Z6728,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z618,Z3794,Z7643,Z618⟩,⟨Z1499,(R Z5265 u84 84),Z1499,Z1499⟩,⟨Z2358,Z6031,Z2358,Z2358⟩,⟨Z3101,Z6853,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3253 127),Z7033,(R u1 Z44 1)⟩,⟨(R u79 Z788 79),(R Z4770 u84 84),Z7765,(R u79 Z788 79)⟩,⟨Z1834,(R Z5411 u86 86),Z1834,Z1834⟩,⟨(R u113 Z2635 113),Z6412,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z261,Z3455,Z7141,Z261⟩,⟨Z1174,(R Z5068 u84 84),Z1174,Z1174⟩,⟨(R u104 Z2061 104),Z5606,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2806,Z6616,Z2806,Z2806⟩⟩,⟨⟨(R u42 Z469 42),Z3645,(R Z7439 u94 94),(R u42 Z469 42)⟩,⟨Z1375,Z5189,Z1375,Z1375⟩,⟨Z2240,Z5784,Z2240,Z2240⟩,⟨Z2995,Z6764,Z2995,Z2995⟩⟩,⟨⟨Z669,Z3831,Z7677,Z669⟩,⟨Z1516,(R Z5302 u84 84),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6084,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3120,Z6885,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3269 63),Z7070,(R u65 Z115 65)⟩,⟨Z922,(R Z4797 u86 86),Z7839,Z922⟩,⟨(R u104 Z1856 104),Z5511,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2671,Z6492,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z309 15),Z3512,Z7167,(R u15 Z309 15)⟩,⟨Z1259,(R Z5086 u86 86),Z1259,Z1259⟩,⟨(R u42 Z2089 42),Z5662,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2855,Z6675,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z531 15),Z3684,Z7486,(R u15 Z531 15)⟩,⟨Z1407,(R (R Z5207 u84 84) u86 86),Z1407,Z1407⟩,⟨Z2276,Z5855,Z2276,Z2276⟩,⟨(R u63 Z3030 63),Z6810,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z697,Z3873,(R Z7694 u94 94),Z697⟩,⟨Z1606,(R Z5328 u86 86),Z1606,Z1606⟩,⟨(R u104 Z2498 104),(R Z6126 u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3163 127),Z6922,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z160,Z3317,Z7103,Z160⟩,⟨(R (R Z991 u18 18) u24 24),Z4845,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u102 Z1900 102),Z5538,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2700,Z6539,Z2700,Z2700⟩⟩,⟨⟨(R Z374 u24 24),Z3561,Z7341,(R Z374 u24 24)⟩,⟨Z1292,Z5128,Z1292,Z1292⟩,⟨(R u42 Z2145 42),Z5711,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u88 Z2900 88),Z6707,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u76 Z602 76),Z3742,Z7604,(R u76 Z602 76)⟩,⟨Z1447,(R Z5241 u84 84),Z1447,Z1447⟩,⟨Z2331,Z5959,Z2331,Z2331⟩,⟨Z3073,(R Z6831 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4189 u84 84) u86 86),(R Z7724 u94 94),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5351 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6160,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3199,Z6972,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3237 63),Z7000,(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4579,Z7747,(R u79 Z753 79)⟩,⟨Z1814,(R Z5391 u86 86),Z1814,Z1814⟩,⟨(R u49 Z2597 49),Z6288,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3392,(R Z7125 u94 94),(R u65 Z226 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4898,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1989,Z5577,Z1989,Z1989⟩,⟨(R Z2774 u38 38),Z6587,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3617,Z7392,(R u65 Z434 65)⟩,⟨(R u82 Z1334 82),Z5167,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2211,Z5766,Z2211,Z2211⟩,⟨(R u113 Z2958 113),Z6733,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3810,Z7648,(R u15 Z622 15)⟩,⟨Z1504,(R Z5271 u84 84),Z1504,Z1504⟩,⟨(R u42 Z2367 42),Z6040,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3108,Z6862,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3257 127),Z7055,(R u65 Z65 65)⟩,⟨(R u79 Z792 79),(R Z4780 u84 84),Z7782,(R u79 Z792 79)⟩,⟨(R Z1843 u40 40),(R Z5415 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2652,Z6444,Z2652,Z2652⟩⟩,⟨⟨(R Z270 u38 38),Z3462,Z7148,(R Z270 u38 38)⟩,⟨(R u88 Z1228 88),(R Z5072 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5616,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z2815 63),Z6624,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z488 76),Z3654,Z7445,(R u76 Z488 76)⟩,⟨Z1389,(R (R Z5193 u84 84) u86 86),Z1389,Z1389⟩,⟨(R u42 Z2244 42),Z5788,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3006,Z6775,Z3006,Z3006⟩⟩,⟨⟨Z682,Z3849,Z7681,Z682⟩,⟨Z1520,(R Z5306 u84 84),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6092,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3124,(R Z6890 u94 94),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z3273 63),Z7074,(R u65 Z126 65)⟩,⟨Z941,Z4815,Z7844,Z941⟩,⟨Z1860,Z5519,Z1860,Z1860⟩,⟨Z2679,(R Z6512 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u79 Z328 79),Z3524,Z7171,(R u79 Z328 79)⟩,⟨Z1264,Z5104,Z1264,Z1264⟩,⟨(R Z2131 u106 106),Z5671,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2880 u40 40),Z6683,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3704,Z7573,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1418 u12 12),(R Z5222 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u76 Z2287 76),Z5859,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3042,(R Z6818 u94 94),Z3042,Z3042⟩⟩,⟨⟨Z708,Z3877,(R Z7700 u94 94),Z708⟩,⟨(R Z1630 u24 24),(R Z5334 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2514 49),Z6132,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3175,Z6931,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3321,(R Z7107 u94 94),(R Z165 u12 12)⟩,⟨Z1044,Z4849,Z1044,Z1044⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5543,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2718 49),Z6551,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3568,(R Z7350 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1300,Z5137,Z1300,Z1300⟩,⟨(R u42 Z2149 42),Z5715,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6713,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u76 Z606 76),Z3759,Z7626,(R u76 Z606 76)⟩,⟨Z1464,(R Z5246 u84 84),Z1464,Z1464⟩,⟨Z2341,Z5991,Z2341,Z2341⟩,⟨Z3085,(R Z6836 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z732 15),(R Z4243 u84 84),(R Z7728 u94 94),(R u15 Z732 15)⟩,⟨(R Z1735 u38 38),(R Z5360 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2544 49),Z6166,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3203,Z6979,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3242 63),Z7024,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4756,Z7757,(R u15 Z761 15)⟩,⟨Z1820,(R Z5396 u86 86),Z1820,Z1820⟩,⟨(R u49 Z2610 49),(R Z6308 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3399,Z7129,(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z4902,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2004 104),Z5581,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2778 u38 38),Z6595,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3632,Z7421,(R u65 Z446 65)⟩,⟨Z1355,Z5179,Z1355,Z1355⟩,⟨Z2218,Z5776,Z2218,Z2218⟩,⟨(R u42 Z2977 42),Z6738,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z646 79),Z3816,Z7655,(R u79 Z646 79)⟩,⟨Z1508,(R Z5275 u84 84),Z1508,Z1508⟩,⟨(R u102 Z2382 102),Z6063,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3112,Z6876,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3261 127),Z7060,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4785 u86 86),Z7794,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1848,Z5427,Z1848,Z1848⟩,⟨Z2656,Z6455,Z2656,Z2656⟩⟩,⟨⟨Z284,Z3467,Z7158,Z284⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5076 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5643,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2837 127),Z6656,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z499 76),Z3661,Z7451,(R u76 Z499 76)⟩,⟨Z1394,(R (R Z5197 u84 84) u86 86),Z1394,Z1394⟩,⟨Z2250,Z5826,Z2250,Z2250⟩,⟨(R Z3014 u106 106),(R Z6782 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z689,Z3859,Z7685,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5310 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,Z6106,Z2454,Z2454⟩,⟨(R u63 Z3128 63),Z6896,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3293 127),Z7081,(R u65 Z130 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4822,Z7848,(R (R Z964 u81 81) u84 84)⟩,⟨Z1864,Z5528,Z1864,Z1864⟩,⟨Z2687,(R Z6521 u94 94),Z2687,Z2687⟩⟩,⟨⟨(R u79 Z341 79),Z3536,Z7304,(R u79 Z341 79)⟩,⟨Z1274,Z5112,Z1274,Z1274⟩,⟨(R u42 Z2137 42),Z5694,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6691,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z556 79),Z3718,(R Z7585 u94 94),(R u79 Z556 79)⟩,⟨(R u76 Z1426 76),(R Z5227 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2300,Z5865,Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z6823,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z718 u94 94),Z3881,(R Z7704 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1652 88),(R Z5338 u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3184,Z6943,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3325,Z7112,(R u76 Z176 76)⟩,⟨Z1049,Z4862,Z1049,Z1049⟩,⟨(R u102 Z1955 102),Z5548,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2733 113),Z6559,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3579,Z7356,(R u88 Z391 88)⟩,⟨(R Z1310 u18 18),Z5144,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u42 Z2153 42),Z5741,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u49 Z2921 49),Z6719,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z610 76),Z3763,Z7632,(R u76 Z610 76)⟩,⟨Z1490,(R Z5255 u84 84),Z1490,Z1490⟩,⟨Z2345,Z6011,Z2345,Z2345⟩,⟨Z3092,Z6842,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z741 15),(R Z4301 u86 86),(R Z7732 u94 94),(R u15 Z741 15)⟩,⟨Z1771,(R Z5365 u86 86),Z1771,Z1771⟩,⟨(R u113 Z2568 113),Z6246,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3215,(R Z6986 u94 94),Z3215,Z3215⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39435 ok39435)

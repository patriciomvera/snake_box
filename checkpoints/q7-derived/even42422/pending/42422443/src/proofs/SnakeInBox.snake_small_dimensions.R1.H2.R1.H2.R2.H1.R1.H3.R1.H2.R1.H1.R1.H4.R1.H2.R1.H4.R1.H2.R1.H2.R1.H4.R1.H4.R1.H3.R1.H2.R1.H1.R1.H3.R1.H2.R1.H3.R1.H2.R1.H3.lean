import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s15061 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008906379606097974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 1098989367538040880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53332555816989) (lf 3416479)) (node (node (lf 13624500363) (lf 9002902895471056437256) (lf 13624500363) (lf 13624500363)) (lf 4094058533) (lf 15906676901) (lf 981891931620196380)) (node (node (lf 10330428900450345598996) (lf 9002758786880050085908) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 17181376672) (lf 8389566549) (lf 1116999922454822970)) (node (node (lf 15100813469) (lf 7305793448880598712356) (lf 15100813469) (lf 15100813469)) (lf 8781650092016033906830) (lf 1153058960071049438) (lf 9150404794865009737744))) (node (node (node (lf 1089541) (lf 1135030259722092640) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 1044942872669356092) (lf 33538393350157) (lf 33538393350157)) (lf 121510733455517) (lf 783715955024183312)) (node (node (lf 9731956875) (lf 8560027917512914272268) (lf 9731956875) (lf 9731956875)) (lf 11363716799950966112276) (lf 136355080093924) (lf 92369916395560)) (node (node (lf 10537361547) (lf 1098959680723976212) (lf 10537361547) (lf 10537361547)) (lf 1026937276495052932) (lf 13872528070710259417144) (lf 963886881576763476)) (node (node (lf 1026913085091496068) (lf 8707628905994274553894) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 6510157841) (lf 3408153) (lf 83570400493592))) (node (node (node (lf 4765048839) (lf 747672308155727880) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 9002902928456405270596) (lf 1433647) (lf 1433647)) (lf 1827023) (lf 878287699444989976)) (node (node (lf 720655664502898824) (lf 909804095509233676) (lf 720655664502898824) (lf 720655664502898824)) (lf 8120639513) (lf 1941613) (lf 1135001675037114412)) (node (node (lf 121506572230797) (lf 8560036937906308562980) (lf 121506572230797) (lf 121506572230797)) (lf 7047028745) (lf 8255135803) (lf 123158389456992)) (node (node (lf 31338833174565) (lf 8707908129171172032550) (lf 31338833174565) (lf 31338833174565)) (lf 12618104422856248672278) (lf 3506487) (lf 774711502401011752))) (node (node (node (lf 92918464454789) (lf 828737102253850632) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695672361) (lf 9003056051943247773766) (lf 62125695672361) (lf 62125695672361)) (lf 1990891) (lf 107212585173016)) (node (node (lf 7822122132367603810436) (lf 8707773006888699510796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 137451504222362) (lf 16040714415) (lf 954870335600754742)) (node (node (lf 1826977) (lf 6789203550022498926628) (lf 1826977) (lf 1826977)) (lf 7315480589) (lf 139104664527069) (lf 8264843985735028801552)) (node (node (lf 101716168335497) (lf 108856349261872) (lf 101716168335497) (lf 101716168335497)) (lf 1117015867253227672) (lf 3408225) (lf 8265069181109560524844)))) (node (node (node (node (lf 1335429) (lf 1008908578629353530) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 828760191998033970) (lf 26941055131685) (lf 26941055131685)) (lf 6510321749) (lf 3359103)) (node (node (lf 95117487743115) (lf 9003056017858387312648) (lf 95117487743115) (lf 95117487743115)) (lf 7852154917) (lf 7047274535) (lf 107212853608476)) (node (node (lf 10268893321) (lf 1098959680723877908) (lf 10268893321) (lf 10268893321)) (lf 565315) (lf 1135043461982863588) (lf 116561319460936)) (node (node (lf 15100813457) (lf 8707745998485074772004) (lf 15100813457) (lf 15100813457)) (lf 647185) (lf 8658034801) (lf 8265069165716397735952))) (node (node (node (lf 4630814725) (lf 630578718649188360) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 1062958370958917692) (lf 59927477723173) (lf 59927477723173)) (lf 139103322218653) (lf 107212047974416)) (node (node (lf 11745222795) (lf 747674507984289804) (lf 11745222795) (lf 11745222795)) (lf 101717107957927) (lf 136355080093864) (lf 783720904101576748)) (node (node (lf 14698111123) (lf 9002902902068126203924) (lf 14698111123) (lf 14698111123)) (lf 963883583311200390) (lf 16712130793) (lf 1117009268907638868)) (node (node (lf 30239321546759) (lf 801731997163995174) (lf 30239321546759) (lf 30239321546759)) (lf 1744981) (lf 3391773) (lf 1116976278525575192))) (node (node (node (lf 13355786375) (lf 8560036922513145774088) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 9002920942854914785348) (lf 131403384971407) (lf 131403384971407)) (lf 15101304993) (lf 783715955561054232)) (node (node (lf 5570453523) (lf 882782497342455820) (lf 5570453523) (lf 5570453523)) (lf 16711622839) (lf 8389500973) (lf 107214061240366)) (node (node (lf 990879889489084564) (lf 6789167521225479897124) (lf 990879889489084564) (lf 990879889489084564)) (lf 981897982089117834) (lf 16980598971) (lf 1135030264486920288)) (node (node (lf 26940786663433) (lf 801734196187250730) (lf 26940786663433) (lf 26940786663433)) (lf 9076798001593970114710) (lf 3506491) (lf 927833887450136616))) (node (node (node (lf 756683911430455428) (lf 882780298319200264) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959873587) (lf 9003056054142271029322) (lf 3959873587) (lf 3959873587)) (lf 1990819) (lf 756694358065217564)) (node (node (lf 5838675991) (lf 738671705970737172) (lf 5838675991) (lf 5838675991)) (lf 8389107771) (lf 7584161841) (lf 1008906383028650038)) (node (node (lf 1237135) (lf 8560090981101837107236) (lf 1237135) (lf 1237135)) (lf 761869) (lf 1056887) (lf 8264898028930557345808)) (node (node (lf 128104447385737) (lf 134148203708464) (lf 128104447385737) (lf 128104447385737)) (lf 67626206978131) (lf 3309923) (lf 1116987273641852972)))) (node (node (node (node (lf 1335431) (lf 116555749425224) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 1098976173398392882) (lf 33538124898341) (lf 33538124898341)) (lf 68725987057693) (lf 3506559)) (node (node (lf 702640716170477700) (lf 6125057699778824273932) (lf 702640716170477700) (lf 702640716170477700)) (lf 7852236857) (lf 15638257863) (lf 774711505823563816)) (node (node (lf 12416393365) (lf 7305712375291212873748) (lf 12416393365) (lf 12416393365)) (lf 1663171) (lf 8121147447) (lf 13087146056)) (node (node (lf 1368227) (lf 9002902910864219226148) (lf 1368227) (lf 1368227)) (lf 7584096335) (lf 2105597) (lf 9298167898639304491024))) (node (node (node (lf 13221568645) (lf 9002677715489687502856) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 1098993765584617532) (lf 130303739125925) (lf 130303739125925)) (lf 1135030266232471708) (lf 981891930814890000)) (node (node (lf 1187857) (lf 6789167508031340363788) (lf 1187857) (lf 1187857)) (lf 1107986675685179542) (lf 16846266603) (lf 963864889196724268)) (node (node (lf 8043618171440365453450) (lf 9003074038853966594068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 57729259987013) (lf 136905641238713) (lf 117660831318102)) (node (node (lf 127005338443943) (lf 1062940778772791334) (lf 127005338443943) (lf 127005338443943)) (lf 64327135043605) (lf 3359007) (lf 927827290380369948))) (node (node (node (lf 13356032135) (lf 828737101985349640) (lf 13356032135) (lf 13356032135)) (node (lf 130853629116558) (lf 8560280149878373056580) (lf 130853629116558) (lf 130853629116558)) (lf 1925349) (lf 927848735823216664)) (node (node (lf 12013723795) (lf 1062926485121630220) (lf 12013723795) (lf 12013723795)) (lf 16711622809) (lf 138554371817644) (lf 1008901984982138926)) (node (node (lf 270363) (lf 8707628904894762926116) (lf 270363) (lf 270363)) (lf 761931) (lf 114852675792889672658419804) (lf 138551552344176)) (node (node (lf 26940786647049) (lf 909820588183748650) (lf 26940786647049) (lf 26940786647049)) (lf 16711950551) (lf 3359063) (lf 8265069178910537269288))) (node (node (node (lf 5033517067) (lf 1098953083654209544) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 9003074072938827055186) (lf 133603213631667) (lf 133603213631667)) (lf 7315693605) (lf 878297595318222876)) (node (node (lf 12282175639) (lf 7305649324896429572116) (lf 12282175639) (lf 12282175639)) (lf 8389107757) (lf 16846332147) (lf 1116992774085738550)) (node (node (lf 2214830097) (lf 8707691955289546227748) (lf 2214830097) (lf 2214830097)) (lf 7315431437) (lf 2105595) (lf 774698308261478416)) (node (node (lf 1044928033423917192) (lf 990899676335603760) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 138003542139083) (lf 3375481) (lf 1008901980485648430)))) (node (node (node (node (lf 1597579) (lf 136347495825480) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 9003056040948131495986) (lf 59926403964941) (lf 59926403964941)) (lf 123709890978005) (lf 734172510832263184)) (node (node (lf 774704907479523460) (lf 738667308729532428) (lf 774704907479523460) (lf 774704907479523460)) (lf 4093943829) (lf 66528037642313) (lf 837761900606865448)) (node (node (lf 3959660571) (lf 882786895388966932) (lf 3959660571) (lf 3959660571)) (lf 5704818693) (lf 66528306077753) (lf 1008919579315667022)) (node (node (lf 3020234789) (lf 8707854084876131860516) (lf 3020234789) (lf 3020234789)) (lf 925793) (lf 3293443) (lf 774702706307989528))) (node (node (node (lf 11074183301) (lf 738665109706276872) (lf 11074183301) (lf 11074183301)) (node (lf 129753983303844) (lf 1099005860212703292) (lf 129753983303844) (lf 129753983303844)) (lf 778319) (lf 107212048302096)) (node (node (lf 3288473613) (lf 8560054939110678544396) (lf 3288473613) (lf 3288473613)) (lf 8120639543) (lf 16040943787) (lf 94568939651116)) (node (node (lf 85837127663781805736280076) (lf 6789149506826970382372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 57729259986953) (lf 16712016057) (lf 119859854573658)) (node (node (lf 8486322021408760414342) (lf 9002893904764476096550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14832803989) (lf 3309863) (lf 8265069172313467502620))) (node (node (node (lf 40134926082057) (lf 1044909887320358920) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189333009) (lf 9003056050843736145988) (lf 26941189333009) (lf 26941189333009)) (lf 1925351) (lf 981891931351760920)) (node (node (lf 46731190542357) (lf 8560172032700990390284) (lf 46731190542357) (lf 46731190542357)) (lf 94905178124558541550600218) (lf 7584211023) (lf 1116999921649516590)) (node (node (lf 86441664369572614215221262) (lf 909817289648767012) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7315480645) (lf 114852675792886373586534460) (lf 8264825971336519286800)) (node (node (lf 57727649128457) (lf 8707746001783609655338) (lf 57727649128457) (lf 57727649128457)) (lf 15101239449) (lf 3391835) (lf 8264925065921484406828))) (node (node (node (lf 13624254603) (lf 8707745983091911983112) (lf 13624254603) (lf 13624254603)) (lf 8929061901273685835922) (lf 15638241477) (lf 107212853280796)) (node (node (lf 14429905047) (lf 6567788569145960087572) (lf 14429905047) (lf 14429905047)) (lf 516151) (lf 2007157) (lf 1008913531397734458)) (node (node (lf 6509830161) (lf 909817289648865316) (lf 6509830161) (lf 6509830161)) (lf 1071978770998051014) (lf 2056439) (lf 9150368766067990708240)) (node (node (lf 102816082665643) (lf 1044943972181000240) (lf 102816082665643) (lf 102816082665643)) (lf 9224371956382669815962) (lf 3506553) (lf 1116988373153480750))))) (node (node (node (node (node (lf 1106053) (lf 1116992771199991862) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 1098993765584617520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6241869909) (lf 3441021)) (node (node (lf 1155085) (lf 8117513223126915891208) (lf 1155085) (lf 1155085)) (lf 4094058517) (lf 16443547845) (lf 1008895937198424092)) (node (node (lf 10330428896601853558792) (lf 801722100888240148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 2097312) (lf 136905641320661) (lf 1135009371618508858)) (node (node (lf 10805780625) (lf 7453367401470543560740) (lf 10805780625) (lf 10805780625)) (lf 647241) (lf 8658067577) (lf 8264979093723850162192))) (node (node (node (lf 1409359877) (lf 1135043453861691504) (lf 1409359877) (lf 1409359877)) (node (lf 59927477755949) (lf 1062957271447273532) (lf 59927477755949) (lf 59927477755949)) (lf 139103053766813) (lf 819744752043212816)) (node (node (lf 9731956871) (lf 8707601870102859120652) (lf 9731956871) (lf 9731956871)) (lf 1499191) (lf 1117020816129425576) (lf 107213658914856)) (node (node (lf 12550643867) (lf 8117450179329202356244) (lf 12550643867) (lf 12550643867)) (lf 1630279) (lf 13872528070710125199416) (lf 981901280086278228)) (node (node (lf 1026915284114751620) (lf 91263492030502) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7584096273) (lf 3424537) (lf 8265069170114444247064))) (node (node (node (lf 9597689991) (lf 6567788562548890320904) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349415) (lf 7748542345840383574084) (lf 26941189349415) (lf 26941189349415)) (lf 1843297) (lf 878294296514854936)) (node (node (lf 87970662170764) (lf 1062926485121531916) (lf 87970662170764) (lf 87970662170764)) (lf 66524279021593) (lf 8389533805) (lf 819750800632234030)) (node (node (lf 88521223348365) (lf 8707610890496253411364) (lf 88521223348365) (lf 88521223348365)) (lf 6107553867) (lf 16980599027) (lf 1117015863829921888)) (node (node (lf 22542605918217) (lf 9003056034351061729318) (lf 22542605918217) (lf 22542605918217)) (lf 12618104422856248573974) (lf 3522871) (lf 783718698971414568))) (node (node (node (lf 92919001391241) (lf 7231952413996934955016) (lf 92919001391241) (lf 92919001391241)) (node (lf 62125695672337) (lf 9002956974950468698186) (lf 62125695672337) (lf 62125695672337)) (lf 1925315) (lf 1116982327987077144)) (node (node (lf 954846693886673028) (lf 8707854071681992327180) (lf 954846693886673028) (lf 954846693886673028)) (lf 1126002723126591642) (lf 7584194665) (lf 963877534855512118)) (node (node (lf 1269911) (lf 801730897652367396) (lf 1269911) (lf 1269911)) (lf 761925) (lf 1153060609606975708) (lf 702640714223419408)) (node (node (lf 128105521160359) (lf 111055640952880) (lf 128105521160359) (lf 128105521160359)) (lf 136354475983000) (lf 3440993) (lf 927836088755142700)))) (node (node (node (node (lf 1597573) (lf 1008919572671742024) (lf 1597573) (lf 1597573)) (node (lf 33538393350187) (lf 9002839868166017318962) (lf 33538393350187) (lf 33538393350187)) (lf 53332555767837) (lf 3383707)) (node (node (lf 95117487743109) (lf 6272559594774731063308) (lf 95117487743109) (lf 95117487743109)) (lf 7852154901) (lf 6912794663) (lf 1116982328255512604)) (node (node (lf 12416393367) (lf 6789203541226405904404) (lf 12416393367) (lf 12416393367)) (lf 581699) (lf 1117027414004498644) (lf 117660831105096)) (node (node (lf 1843361) (lf 9002893903664964468772) (lf 1843361) (lf 1843361)) (lf 6510207049) (lf 8658034785) (lf 927820695592353808))) (node (node (node (lf 9463472261) (lf 8707493781512778776584) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 990902974870536252) (lf 59926403915789) (lf 59926403915789)) (lf 1135030266232520916) (lf 927848735286345744)) (node (node (lf 11745222791) (lf 8560036924712169029644) (lf 11745222791) (lf 11745222791)) (lf 828762948696850582) (lf 136355080077480) (lf 819749701120606252)) (node (node (lf 12550627467) (lf 7748542319452104507412) (lf 12550627467) (lf 12550627467)) (lf 1035941177349128326) (lf 136905775456441) (lf 1135023667417153620)) (node (node (lf 56628540153895) (lf 9002812839971183280166) (lf 56628540153895) (lf 56628540153895)) (lf 64327135158341) (lf 3440925) (lf 756690504137375772))) (node (node (node (lf 11208351879) (lf 9002758780282980319240) (lf 11208351879) (lf 11208351879)) (node (lf 96218677297294) (lf 8117513256112264724548) (lf 96218677297294) (lf 96218677297294)) (lf 1153045214564941984) (lf 878301993096364056)) (node (node (lf 10134659219) (lf 891789696731414540) (lf 10134659219) (lf 10134659219)) (lf 136901614297241) (lf 138554371817700) (lf 954858789453594670)) (node (node (lf 990879889489084556) (lf 765702100633337892) (lf 990879889489084556) (lf 990879889489084556)) (lf 1053955576127045770) (lf 16846315707) (lf 136350381572208)) (node (node (lf 57727649128487) (lf 828755793951522858) (lf 57727649128487) (lf 57727649128487)) (lf 15101255893) (lf 3547567) (lf 1008898681950765096))) (node (node (node (lf 756688309476966532) (lf 891787497708158984) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3691405331) (lf 9003074068540780544074) (lf 3691405331) (lf 3691405331)) (lf 8929278100447367282850) (lf 774708756574732316)) (node (node (lf 5838921751) (lf 6567779561946705330196) (lf 5838921751) (lf 5838921751)) (lf 33539064438813) (lf 111225898279995991999184944) (lf 1008913531129298998)) (node (node (lf 999887088542466190) (lf 9002812838871671652388) (lf 999887088542466190) (lf 999887088542466190)) (lf 892941) (lf 1056863) (lf 756683909751963664)) (node (node (lf 128105521160329) (lf 891820483057057840) (lf 128105521160329) (lf 128105521160329)) (lf 67626072694859) (lf 3178857) (lf 9298276000423524368428)))) (node (node (node (node (lf 1597575) (lf 123152819290184) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 9002893911361545863218) (lf 24741897609229) (lf 24741897609229)) (lf 8389369941) (lf 3539327)) (node (node (lf 774698310208405636) (lf 6272631652368769122316) (lf 774698310208405636) (lf 774698310208405636)) (lf 3825508373) (lf 15638257831) (lf 783718705078321192)) (node (node (lf 10805780617) (lf 8560090972305744085012) (lf 10805780617) (lf 10805780617)) (lf 1728707) (lf 16712130743) (lf 136352529055816)) (node (node (lf 1400995) (lf 8117477209723059650596) (lf 1400995) (lf 1400995)) (lf 794697) (lf 2105593) (lf 1116971880479064080))) (node (node (node (lf 10000375941) (lf 6125057697579801018376) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 1062970465587003452) (lf 130303739125901) (lf 130303739125901)) (lf 794719) (lf 1008895936393117712)) (node (node (lf 26939175854093) (lf 765688906493804556) (lf 26939175854093) (lf 26939175854093)) (lf 1107986125593821334) (lf 15906726091) (lf 981891932693938220)) (node (node (lf 1286173) (lf 6272640672762163413028) (lf 1286173) (lf 1286173)) (lf 40136939708425) (lf 16712114361) (lf 1135024766928781398)) (node (node (lf 127005875364007) (lf 1098969576328626214) (lf 127005875364007) (lf 127005875364007)) (lf 14832804051) (lf 3408159) (lf 1008892084880998428))) (node (node (node (lf 1122313) (lf 74770817613832) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 8707854102468317904964) (lf 26941189365801) (lf 26941189365801)) (lf 1990885) (lf 954870333587488792)) (node (node (lf 12013756563) (lf 7453367388276404027404) (lf 12013756563) (lf 12013756563)) (lf 1116994424628641944) (lf 1135037413930598572) (lf 1008913530592428078)) (node (node (lf 270359) (lf 9002776810074652622884) (lf 270359) (lf 270359)) (lf 893003) (lf 114852675792889672658419772) (lf 1135043456478969976)) (node (node (lf 57727649128485) (lf 1044928579018129450) (lf 57727649128485) (lf 57727649128485)) (lf 15101255833) (lf 3408215) (lf 927833889731887144))) (node (node (node (lf 9597722763) (lf 7305793433487435923464) (lf 9597722763) (lf 9597722763)) (node (lf 837769598262853778) (lf 9003056064037875679324) (lf 837769598262853778) (lf 837769598262853778)) (lf 6778560549) (lf 819744752848519196)) (node (node (lf 14429659287) (lf 8560027921910960783380) (lf 14429659287) (lf 14429659287)) (lf 8389107741) (lf 16443662515) (lf 1135007172595253302)) (node (node (lf 6509830173) (lf 9002839860469435924516) (lf 6509830173) (lf 6509830173)) (lf 7315628045) (lf 2105591) (lf 783705504831881232)) (node (node (lf 1044936279962468488) (lf 1044942872669356080) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9224371956933029675210) (lf 3408249) (lf 95665028399150)))) (node (node (node (node (lf 1335443) (lf 138546787516488) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 1062950674377441336) (lf 33538393350181) (lf 33538393350181)) (lf 139103322218715) (lf 878287698908119056)) (node (node (lf 3154255887) (lf 7231862344203410636812) (lf 3154255887) (lf 3154255887)) (lf 7852236837) (lf 66528037642281) (lf 107213658587176)) (node (node (lf 6107144219) (lf 909808493555843092) (lf 6107144219) (lf 6107144219)) (lf 97926681115941660810297348) (lf 13872528070710259515496) (lf 113262784806990)) (node (node (lf 774711505958748292) (lf 8707908128071660404772) (lf 774711505958748292) (lf 774711505958748292)) (lf 794641) (lf 3178761) (lf 8264925054926368129048))) (node (node (node (lf 13221798021) (lf 8560027915313891016712) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 1099008059235991612) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1843423) (lf 1116982327450206224)) (node (node (lf 3288473609) (lf 8707628891700623392780) (lf 3288473609) (lf 3288473609)) (lf 66524279136281) (lf 16846250187) (lf 107213927350316)) (node (node (lf 85837127663780156267462668) (lf 747687702123823140) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7047028805) (lf 2056315) (lf 1117012567442522202)) (node (node (lf 8486322024707295297670) (lf 8560199068592405823526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 134705007206597) (lf 3424565) (lf 927827292662120476))) (node (node (node (lf 79791760605864921497911300) (lf 1062924286098276360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 9003074065242245660740) (lf 62125695688745) (lf 62125695688745)) (lf 1990887) (lf 1008895936929988632)) (node (node (lf 5704458261) (lf 8707745985290935238668) (lf 5704458261) (lf 5704458261)) (lf 102816283967642) (lf 7584210991) (lf 1135002774548742190)) (node (node (lf 1319067) (lf 1044925280483147812) (lf 1319067) (lf 1319067)) (lf 5033730061) (lf 139105067245805) (lf 684626315713904656)) (node (node (lf 101716168335525) (lf 9003001993354556440618) (lf 101716168335525) (lf 101716168335525)) (lf 16711852185) (lf 3490139) (lf 927836086473392172))) (node (node (node (lf 11476787339) (lf 9002893888271801679880) (lf 11476787339) (lf 11476787339)) (lf 4094107699) (lf 15638241445) (lf 927848736091652124)) (node (node (lf 1253401) (lf 747678906030800916) (lf 1253401) (lf 1253401)) (lf 516143) (lf 68727597867093) (lf 102265521045562)) (node (node (lf 10805813401) (lf 1044925280483246116) (lf 10805813401) (lf 10805813401)) (lf 999912930287337614) (lf 2056431) (lf 9297942718657935556624)) (node (node (lf 129205167038635) (lf 1062958370958917680) (lf 129205167038635) (lf 129205167038635)) (lf 1810525) (lf 3187075) (lf 1135002771931398190))))) (node (node (node (node (node (lf 1138821) (lf 1008908577555415098) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 1062977062656868400) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8389369947) (lf 3506557)) (node (node (lf 24740957921293) (lf 9003001974662858768392) (lf 24740957921293) (lf 24740957921293)) (lf 7852236851) (lf 15369543845) (lf 1008913529384468508)) (node (node (lf 10330428900450345598984) (lf 882786895388868628) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 17181376672) (lf 136905641205973) (lf 1135014320964337722)) (node (node (lf 1319065) (lf 8117450188125295378468) (lf 1319065) (lf 1319065)) (lf 794703) (lf 8658067569) (lf 1008885487811231760))) (node (node (node (lf 2483101701) (lf 6051162634893771505672) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 1098986069003108412) (lf 59926672416781) (lf 59926672416781)) (lf 139103322218709) (lf 878301992559493136)) (node (node (lf 11745239183) (lf 9002749775282748817420) (lf 11745239183) (lf 11745239183)) (lf 93696104730989123407855638) (lf 128108541542568) (lf 1116985077504344104)) (node (node (lf 14698127515) (lf 9002893894868871446548) (lf 14698127515) (lf 14698127515)) (lf 98531217785703672605851654) (lf 136905775554793) (lf 1008922877850550356)) (node (node (lf 1368103) (lf 1044926379994775590) (lf 1368103) (lf 1368103)) (lf 50033618231379) (lf 3490073) (lf 927825093638864920))) (node (node (node (lf 10134560903) (lf 6789149491433807593480) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 8117477227315245695044) (lf 96218744414351) (lf 96218744414351)) (lf 12987084341976450695200) (lf 774708756306296856)) (node (node (lf 87970662170760) (lf 828739301277106188) (lf 87970662170760) (lf 87970662170760)) (lf 12416639145) (lf 68727060930605) (lf 878301994572759086)) (node (node (lf 121506572181645) (lf 9002758795676143108132) (lf 121506572181645) (lf 121506572181645)) (lf 7181393995) (lf 16980599019) (lf 1117015865977405536)) (node (node (lf 57727112241189) (lf 93462515286058) (lf 57727112241189) (lf 57727112241189)) (lf 14430134471) (lf 3359035) (lf 8264925063722461151272))) (node (node (node (lf 6198790635083801870468) (lf 7305739390291907379208) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62125695639569) (lf 8707854105766852788298) (lf 62125695639569) (lf 62125695639569)) (lf 1925283) (lf 1116999920173121560)) (node (node (lf 954848892909928580) (lf 8707908114877520871436) (lf 954848892909928580) (lf 954848892909928580)) (lf 4094124077) (lf 62129722695729) (lf 981884785264377910)) (node (node (lf 1269903) (lf 7231925407792333471780) (lf 1269903) (lf 1269903)) (lf 892997) (lf 1139548161054703836) (lf 6420223621556246741008)) (node (node (lf 101716168319113) (lf 127550328635440) (lf 101716168319113) (lf 101716168319113)) (lf 136354475966616) (lf 3514795) (lf 963864885774172204)))) (node (node (node (node (lf 1138823) (lf 113257214492744) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 1044932977064640562) (lf 26941055131661) (lf 26941055131661)) (lf 8389402717) (lf 3408255)) (node (node (lf 95118293082253) (lf 666609714691473420) (lf 95118293082253) (lf 95118293082253)) (lf 4094107685) (lf 16040927463) (lf 1116999920441557020)) (node (node (lf 101715094446217) (lf 801722101559345172) (lf 101715094446217) (lf 101715094446217)) (lf 1614019) (lf 1135041812513980628) (lf 119859854393416)) (node (node (lf 319523) (lf 8560181053094384680996) (lf 319523) (lf 319523)) (lf 7583948873) (lf 8657969249) (lf 1008885488885170192))) (node (node (node (lf 10000343173) (lf 6051198663690790535176) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723149) (lf 1062960569982206012) (lf 59927477723149) (lf 59927477723149)) (lf 1135030266232520860) (lf 954870333050617872)) (node (node (lf 13892706439) (lf 8707610877302113878028) (lf 13892706439) (lf 13892706439)) (lf 1107986675685277862) (lf 7181262891) (lf 837764099630121004)) (node (node (lf 14698111115) (lf 9003001981259928535060) (lf 14698111115) (lf 14698111115)) (lf 1035945575395639430) (lf 141303956283625) (lf 981902379597906006)) (node (node (lf 88859811084653856798556166) (lf 8560118003799113007142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734814781461) (lf 3490077) (lf 8264925057125391384604))) (node (node (node (lf 13355835527) (lf 765686707470549000) (lf 13355835527) (lf 13355835527)) (node (lf 130853629149350) (lf 8707809066472044118084) (lf 130853629149350) (lf 130853629149350)) (lf 106994141370981130044981282) (lf 878304192119652376)) (node (node (lf 10403094675) (lf 909804095509331980) (lf 10403094675) (lf 10403094675)) (lf 12416524441) (lf 1135037413930598572) (lf 963865988708352046)) (node (node (lf 990878240020267148) (lf 7231889378995314442276) (lf 990878240020267148) (lf 990878240020267148)) (lf 1053962173196812426) (lf 16846119099) (lf 136352529055856)) (node (node (lf 57727112241161) (lf 882798990016872490) (lf 57727112241161) (lf 57727112241161)) (lf 16711868629) (lf 3178821) (lf 92366493515816))) (node (node (node (lf 756688309946753158) (lf 1044909887320457224) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7717969971) (lf 9003002015344788996178) (lf 7717969971) (lf 7717969971)) (lf 7047258181) (lf 878296495806578716)) (node (node (lf 10268893331) (lf 738671706776043540) (lf 10268893331) (lf 10268893331)) (lf 68723570860061) (lf 7718199347) (lf 100066497790006)) (node (node (lf 1318945) (lf 828752495416639524) (lf 1318945) (lf 1318945)) (lf 7315628101) (lf 1007735) (lf 774698305577123856)) (node (node (lf 828755251310133384) (lf 909834881834975280) (lf 828755251310133384) (lf 828755251310133384)) (lf 104576584825608357357961242) (lf 3309929) (lf 8264961095818015064110)))) (node (node (node (node (lf 1204363) (lf 1117015860944044104) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 9002902918560800620594) (lf 59926403964965) (lf 59926403964965)) (lf 6241820701) (lf 95668450910254)) (node (node (lf 774704907479523466) (lf 738667307924226060) (lf 774704907479523466) (lf 774704907479523466)) (lf 7852204069) (lf 16040911047) (lf 819747502097350696)) (node (node (lf 12416393353) (lf 9002812830075578630164) (lf 12416393353) (lf 12416393353)) (lf 5704851525) (lf 16577880279) (lf 138551552344136)) (node (node (lf 1466531) (lf 8560199067492894195748) (lf 1466531) (lf 1466531)) (lf 925769) (lf 2105569) (lf 1134986279256981520))) (node (node (node (lf 11074117765) (lf 738665108900970504) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1098999263142838332) (lf 130303739076749) (lf 130303739076749)) (lf 778331) (lf 1008913528579162128)) (node (node (lf 26939175854089) (lf 7231889365801174908940) (lf 26939175854089) (lf 26939175854089)) (lf 1515577) (lf 15906726059) (lf 1008900885470511148)) (node (node (lf 85835946946058649289785356) (lf 747687701318516772) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7047028807) (lf 17249018089) (lf 1008926176385433690)) (node (node (lf 8486322024707362447522) (lf 7748515307749944885286) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 14295916741) (lf 3440927) (lf 85769423749148))) (node (node (node (lf 22541666230281) (lf 882780298319101960) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189365777) (lf 9003002007648207601732) (lf 26941189365777) (lf 26941189365777)) (lf 1876163) (lf 963859940656201752)) (node (node (lf 1220629) (lf 7748515293456293724172) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 138554371768492) (lf 95668451278894)) (node (node (lf 778273) (lf 801730896981262372) (lf 778273) (lf 778273)) (lf 614413) (lf 114852675792889672658288700) (lf 1135043458626453624)) (node (node (lf 57727112224777) (lf 1062942977796046890) (lf 57727112224777) (lf 57727112224777)) (lf 16711868569) (lf 3490135) (lf 1008898683024703528))) (node (node (node (lf 10403029131) (lf 8117450172732132589576) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 9003074078436385194076) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15906709733) (lf 878301993364799516)) (node (node (lf 14429642899) (lf 8707601874500905631764) (lf 14429642899) (lf 14429642899)) (lf 68723570745373) (lf 16577880243) (lf 1135014320695902262)) (node (node (lf 2214797329) (lf 882795691481989156) (lf 2214797329) (lf 2214797329)) (lf 5302214727) (lf 2105583) (lf 8264925050528321617936)) (node (node (lf 1044936279962452104) (lf 1062957271447273520) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 8191345281055680184474) (lf 3424633) (lf 9150593962542034059310)))) (node (node (node (node (lf 1597587) (lf 1008919573745631310) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1098979471933276216) (lf 26941055082509) (lf 26941055082509)) (lf 123709890977949) (lf 756694357259911184)) (node (node (lf 5301739535) (lf 7305649320498383061004) (lf 5301739535) (lf 5301739535)) (lf 7852236821) (lf 66527500509225) (lf 963877533915988008)) (node (node (lf 6107389979) (lf 990873288056471572) (lf 6107389979) (lf 6107389979)) (lf 116561454579844) (lf 13872528070710259515448) (lf 1117005970372755534)) (node (node (lf 1026915284316102818) (lf 9003056033251550101540) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 925713) (lf 3293449) (lf 819738702581776408))) (node (node (node (lf 2617319431) (lf 8707601867903835865096) (lf 2617319431) (lf 2617319431)) (node (lf 129753983303820) (lf 8560181070686570725444) (lf 129753983303820) (lf 129753983303820)) (lf 1827035) (lf 1116999919636250640)) (node (node (lf 79724190736521) (lf 76969840869388) (lf 79724190736521) (lf 79724190736521)) (lf 3825541145) (lf 16846250155) (lf 1116987276527599660)) (node (node (lf 85837127663781805736230924) (lf 7231871364596804927524) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4899512329) (lf 8389615707) (lf 1135026965952036954)) (node (node (lf 1384489) (lf 9002956955159259398182) (lf 1384489) (lf 1384489)) (lf 9003002017000365523092) (lf 3359031) (lf 1008892085954936860))) (node (node (node (lf 79791760605869319544422404) (lf 801715504489578504) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62125695688721) (lf 9003002008747719229510) (lf 62125695688721) (lf 62125695688721)) (lf 1892547) (lf 1008913529116033048)) (node (node (lf 5704491029) (lf 7748542315054057996300) (lf 5704491029) (lf 5704491029)) (lf 137451504287914) (lf 7449731119) (lf 1135014320159031342)) (node (node (lf 1319063) (lf 1062939679261065252) (lf 1319063) (lf 1319063)) (lf 7315628107) (lf 139105067180253) (lf 9150269686876188377104)) (node (node (lf 92919941079177) (lf 8707908131370195288106) (lf 92919941079177) (lf 92919941079177)) (lf 16711950489) (lf 3318163) (lf 1008900880974020652))) (node (node (node (lf 11476885643) (lf 8560181037701221892104) (lf 11476885643) (lf 11476885643)) (lf 3825623077) (lf 16443613413) (lf 954870333855924252)) (node (node (lf 31337759285257) (lf 7231871355800711905300) (lf 31337759285257) (lf 31337759285257)) (lf 1507488) (lf 8389599349) (lf 107214866874426)) (node (node (lf 10805813393) (lf 1062939679261163556) (lf 10805813393) (lf 10805813393)) (lf 1071978770998050958) (lf 2023663) (lf 8264961079325340647440)) (node (node (lf 6862972516324592599178) (lf 990902974870536240) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 53332555817045) (lf 3375485) (lf 1008906378532159542))))) (node (node (node (node (node (lf 1204357) (lf 102262098165818) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1099008059235991600) (lf 1417261) (lf 1417261)) (lf 68725718605853) (lf 3539325)) (node (node (lf 1946296333) (lf 8707908112678497615880) (lf 1946296333) (lf 1946296333)) (lf 3422855189) (lf 7047274567) (lf 89620667564060)) (node (node (lf 10330428900450345582600) (lf 945837291111579668) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1597507) (lf 9298276040563618513108) (lf 113262784528456)) (node (node (lf 1319057) (lf 8560172045895129923620) (lf 1319057) (lf 1319057)) (lf 925775) (lf 8658067553) (lf 79172353982480))) (node (node (node (lf 4630585349) (lf 6272523563778688778248) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 1044943972181000252) (lf 33538124849165) (lf 33538124849165)) (lf 123709890928797) (lf 837759150552727568)) (node (node (lf 13892722831) (lf 6272640659568023879692) (lf 13892722831) (lf 13892722831)) (lf 93696104730989123407757334) (lf 1117020816129425576) (lf 1134999476013858856)) (node (node (lf 12550627475) (lf 7748524305053594992660) (lf 12550627475) (lf 12550627475)) (lf 98531217821732469624815622) (lf 136905775554745) (lf 116561319690324)) (node (node (lf 30239724216359) (lf 1062940778772693030) (lf 30239724216359) (lf 30239724216359)) (lf 120410953392339) (lf 3375389) (lf 1008889886931681304))) (node (node (node (lf 11208302727) (lf 747672308961034248) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 8707773037675025088580) (lf 131403384971431) (lf 131403384971431)) (lf 17248821469) (lf 878296495538143256)) (node (node (lf 87970662154376) (lf 8707691942095406694412) (lf 87970662154376) (lf 87970662154376)) (lf 12416639129) (lf 7584194605) (lf 837765199141748782)) (node (node (lf 720662262378037388) (lf 765702099828031524) (lf 720662262378037388) (lf 720662262378037388)) (lf 6107521035) (lf 16980599003) (lf 1135030262339436640)) (node (node (lf 31339370061863) (lf 1062942977795948586) (lf 31339370061863) (lf 31339370061863)) (lf 14430036119) (lf 3440955) (lf 783718701655769128))) (node (node (node (lf 684626317392527492) (lf 8560117987306438590472) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 9003002010946742485066) (lf 1466419) (lf 1466419)) (lf 1990851) (lf 1135014318682636312)) (node (node (lf 3691192343) (lf 6272631656766815633428) (lf 3691192343) (lf 3691192343)) (lf 4094124061) (lf 7584194609) (lf 981891933365026870)) (node (node (lf 1826971) (lf 7305712384087305895972) (lf 1826971) (lf 1826971)) (lf 565261) (lf 1153060609204256988) (lf 756683907067609104)) (node (node (lf 128105521160357) (lf 129749620326448) (lf 128105521160357) (lf 128105521160357)) (lf 51133398278219) (lf 3539297) (lf 1008900882047959084)))) (node (node (node (node (lf 1204359) (lf 1135020364117164104) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 1062947375842558002) (lf 59926672416811) (lf 59926672416811)) (lf 6510321693) (lf 3441023)) (node (node (lf 6346382602072256233604) (lf 9002677717688710758412) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4094107669) (lf 16577798375) (lf 1135014318951071772)) (node (node (lf 10268876937) (lf 7231925398996240449556) (lf 10268876937) (lf 10268876937)) (lf 1630403) (lf 8121147479) (lf 123158389325896)) (node (node (lf 1351843) (lf 8707755005684329529380) (lf 1351843) (lf 1351843)) (lf 5302198289) (lf 17249050849) (lf 9150593946049359642640))) (node (node (node (lf 11074084997) (lf 6567707497755597504520) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 1098989367538040892) (lf 95119232770189) (lf 95119232770189)) (lf 1135028616763703452) (lf 963877532305375248)) (node (node (lf 13892968591) (lf 765688905688498188) (lf 13892968591) (lf 13892968591)) (lf 1107986675685277846) (lf 16040960235) (lf 878304193461829676)) (node (node (lf 14698373275) (lf 9003056024455457079316) (lf 14698373275) (lf 14698373275)) (lf 4899528773) (lf 141303956283577) (lf 1008923977362178134)) (node (node (lf 100617059377319) (lf 1044926379994873894) (lf 100617059377319) (lf 100617059377319)) (lf 64327135158293) (lf 3522845) (lf 783712104586002460))) (node (node (node (lf 11208417415) (lf 8707628889501600137224) (lf 11208417415) (lf 11208417415)) (node (lf 130853629149326) (lf 9002956971651933814852) (lf 130853629149326) (lf 130853629149326)) (lf 1892581) (lf 107212584845336)) (node (node (lf 12013707411) (lf 1044912086343712780) (lf 12013707411) (lf 12013707411)) (lf 16711622825) (lf 130307833233580) (lf 981880387217866798)) (node (node (lf 990879889489035404) (lf 8560054952304818077732) (lf 990879889489035404) (lf 990879889489035404)) (lf 614469) (lf 2072701) (lf 138549404860528)) (node (node (lf 31339370061861) (lf 891806189405831210) (lf 31339370061861) (lf 31339370061861)) (lf 14430150809) (lf 3162439) (lf 1134999473396187176))) (node (node (node (lf 756688309946753156) (lf 1062924286098374664) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 102816619585683) (lf 9003056058540317540434) (lf 102816619585683) (lf 102816619585683)) (lf 7047258149) (lf 783715955829489692)) (node (node (lf 10268893319) (lf 7231862348601457147924) (lf 10268893319) (lf 10268893319)) (lf 4094009373) (lf 16577896691) (lf 107214598438966)) (node (node (lf 2214830105) (lf 8560118002699601379364) (lf 2214830105) (lf 2214830105)) (lf 6241689613) (lf 115457138689183988937637950) (lf 8264916043329066860560)) (node (node (lf 1044936279962468516) (lf 945863679390810160) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 104576584825608357357895706) (lf 3408241) (lf 954858784151896110)))) (node (node (node (node (lf 1335435) (lf 1135030259721961544) (lf 1335435) (lf 1335435)) (node (lf 59927477723179) (lf 9003001997752602951730) (lf 59927477723179) (lf 59927477723179)) (lf 8389369885) (lf 878285499884830736)) (node (node (lf 774704907278172292) (lf 6789140486433576091660) (lf 774704907278172292) (lf 774704907278172292)) (lf 7852204053) (lf 15503777959) (lf 878301994170105896)) (node (node (lf 1269787) (lf 9002839851673342902292) (lf 1269787) (lf 1269787)) (lf 6778691653) (lf 16577650871) (lf 954876383787122766)) (node (node (lf 1351717) (lf 8707773020082839044132) (lf 1351717) (lf 1351717)) (lf 598033) (lf 3187075) (lf 756688305114120216))) (node (node (node (lf 13221601413) (lf 6567779555349635563528) (lf 13221601413) (lf 13221601413)) (node (lf 95119165653132) (lf 1062977062656868412) (lf 95119165653132) (lf 95119165653132)) (lf 778327) (lf 89619862257680)) (node (node (lf 26939175837705) (lf 7305676342096147333132) (lf 26939175837705) (lf 26939175837705)) (lf 3825655833) (lf 16040943819) (lf 1008913530458210348)) (node (node (lf 85837127663781805736280084) (lf 6567788577942053109796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4899528713) (lf 141303956185273) (lf 119857707090010)) (node (node (lf 8486285992611741450374) (lf 8560172046994641551398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832804037) (lf 3162407) (lf 1116978477548503068))) (node (node (node (lf 40133852274697) (lf 891787497708060680) (lf 40133852274697) (lf 40133852274697)) (node (lf 62125695688749) (lf 8707908145663846449220) (lf 62125695688749) (lf 62125695688749)) (lf 1876131) (lf 963877532842246168)) (node (node (lf 1946361877) (lf 8117450174931155845132) (lf 1946361877) (lf 1946361877)) (lf 94905178124558541550665754) (lf 1957999) (lf 1116988376039227438)) (node (node (lf 221207) (lf 90163980402724) (lf 221207) (lf 221207)) (lf 6241738821) (lf 114852675792889672121417788) (lf 6715299469142098378768)) (node (node (lf 57728186064937) (lf 1098971775351881770) (lf 57728186064937) (lf 57728186064937)) (lf 16711950549) (lf 3359067) (lf 783720897994670124))) (node (node (node (lf 11476770955) (lf 8560172030501967134728) (lf 11476770955) (lf 11476770955)) (lf 1089973376418857106) (lf 16443580645) (lf 837759151358033948)) (node (node (lf 14429642887) (lf 9002749779680795328532) (lf 14429642887) (lf 14429642887)) (lf 516155) (lf 16846315699) (lf 1008908582051905594)) (node (node (lf 6509830169) (lf 891802890870947876) (lf 6509830169) (lf 6509830169)) (lf 131405532717255) (lf 2105567) (lf 783705507516235792)) (node (node (lf 1400875) (lf 1098986069003108400) (lf 1400875) (lf 1400875)) (lf 9224371956933029675162) (lf 3449251) (lf 9298167915131978907694)))) (node (node (node (node (lf 7158066364012550996100) (lf 1117015860944175200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 891820483057057852) (lf 59926672416805) (lf 59926672416805)) (lf 139103053766869) (lf 774708755769425936)) (node (node (lf 5301985295) (lf 7453223273088327909388) (lf 5301985295) (lf 5301985295)) (lf 7852040213) (lf 108807456308923179341512744) (lf 1008898686447255592)) (node (node (lf 10537361555) (lf 1062930883168141332) (lf 10537361555) (lf 10537361555)) (lf 125357547602052) (lf 13872496543863466164280) (lf 1135020368882270286)) (node (node (lf 8412490009117514285188) (lf 765703200144965670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7584096329) (lf 3375385) (lf 1008889885857742872))) (node (node (node (lf 4764803079) (lf 9002749773083725561864) (lf 4764803079) (lf 4764803079)) (node (lf 129753983254668) (lf 8707755023276515573828) (lf 129753983254668) (lf 129753983254668)) (lf 1827031) (lf 1134996725959720976)) (node (node (lf 88520417976457) (lf 882782497342357516) (lf 88520417976457) (lf 88520417976457)) (lf 8120639529) (lf 15772246187) (lf 1116999921515298860)) (node (node (lf 86322065875085) (lf 7453232293481722200100) (lf 86322065875085) (lf 86322065875085)) (lf 57729259970569) (lf 8389615675) (lf 123156241973344)) (node (node (lf 26940786663461) (lf 9003001991155533185062) (lf 26940786663461) (lf 26940786663461)) (lf 1761367) (lf 3424567) (lf 774711499716657192))) (node (node (node (lf 92918464454791) (lf 9002812823478508863496) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055115281) (lf 8707908146763358076998) (lf 26941055115281) (lf 26941055115281)) (lf 1892515) (lf 89620399128600)) (node (node (lf 702645114753925252) (lf 8117477196528920117260) (lf 702645114753925252) (lf 702645114753925252)) (lf 137451504287898) (lf 16040943823) (lf 107214598111286)) (node (node (lf 1319055) (lf 1098968476816900132) (lf 1319055) (lf 1319055)) (lf 6241738765) (lf 141304224719085) (lf 6420169578360718196752)) (node (node (lf 128104447402149) (lf 97860561813552) (lf 128104447402149) (lf 128104447402149)) (lf 136354475983060) (lf 3375457) (lf 94565516771372))) (node (node (node (lf 13624369291) (lf 8707754990291166740488) (lf 13624369291) (lf 13624369291)) (lf 7852204083) (lf 15906676933) (lf 963877533110681628)) (node (node (lf 84626873552489231146975240) (lf 7748380189865518874644) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 2097336) (lf 8121131093) (lf 1116994973108994106)) (node (node (lf 1319069) (lf 1098968476816998436) (lf 1319069) (lf 1319069)) (lf 1071978770998018190) (lf 1958111) (lf 819734304535265296)) (node (node (lf 8633913991695816810658) (lf 1062960569982206000) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 68725987057755) (lf 3391869) (lf 100063074910262))))))
set_option maxRecDepth 524288 in
private def p15061 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15d41584acb8b5a1722564c5a302b12b1e019808e856306bc128816905611836057860c958b180454b4ab982ca0312551c4bf06f906062c7818083f32a8c0fc830302b6057c55c4ac382be0c0a16cc11905b12b06093816a85b30bb416c4abf830e2a6a28ac5150b0113d627a8580807300e407b4abd8aea094255dc59101552a8e0fc85710aea0b840b28aa295732a8c2bd82e085b314fc16c448389062a021f7c03706390d0e2a0834307dd2ac62a683f8955706141668304954707e412746078b56168c08045b38a8a16ca2d7c5af0c0d2a7605380c492b703c41584429808e06da0c0c181085210ea0cec4810339241624b832c8c2702941274611805e0682307c365117d16862a285a08c1b1384127460b814a01a2300c5ff0bc117de0e6895a8bcb16c42ef444d808601140b54001800211322eec00d00c9066e017819a8ba7104454b43ab8756241209fc033027d172e55581b6888b143c2e943ed8b1611121b0c43507d90d7e1b0835e8637009c18d422d845208b2193c19115450c2e1858326854f0be415341ad831a06b2192c30b06490fbe21a83ee8b87172c2e145ad8bca16b22edc5e50bb516962f285a48003177400045bb8bee16ea2ffc6010bfd176630085d88b63182c2d845998c1616622ebc60b0bad174630585d08b8b182c2e245bd8c1616f22b7c6130add1826306856e8bd318442b745b58c1e15ba2d8c6090add11362f4844c82b316d40ac45998b620562000c59900010b5e17b82d685b30bdc16c43c1886e0f021e1c43707852a5e2198444951f07745584321861a0c8244ac191112911e623c8a968347063c0d14885831e2212544c18715390486188812094170c4454745fb832a17ea4dcc2f7151101be0c7806e80f30c4403c4947806e1342211c423141506860c781a08337063c0cd419d831e06721c0c441070107f60c981fc8403064c10041ff832607fa1f9c43d07e50c76186831c86930c441a4444b832a251a1bdc44106f50de6220837886ff11041bf41b9832206e20dac191036906ee0c881ba8407064c1014273832a09ca13ac19504e90cb6187832c879310fc1e44279832a09e213bc19504ed08160c9820486570c3c1954329861e0ca21a5c31106950d36188834c87f310f41fc43f7887a0fda1fac43d07e909f6188827c887710ec22549b582fe2a6a18fc037063d012e062804b036d168e2fb85a28b6716cc0ac45d58bca17522dfc5f70b7d051e091814691fb23f44dc40ab830a0c0a054c0ab0152007a47fc45d002606da47ec8fd11fe0ec44da48fd875e0eac47e4ab1831e00bc44a844f0131179e08c81368ba7162c21b83ed074a175c2ec860b0c02177c2e9844502a60f02205c58b08162ac40b985e7026e16be2e585ae87db04742a083a507d92ade2a482dc864300c41904ab581e20aaa559c5e30beb17dc2fa4ab1886605cc2058444937b124c2514883890a220a496c92d14aa0eb453649b9920226f41d689b8944b248451883ad1449280e4fb8909075a280a44ac047037108b6111822d11292abe2a482de8bdb17b42cec5dd0b3900b6016810f00d51246187849106552926520837514912ab62a482e09553048c0a54aa78b0613f42aa4a7982fa023406148bb82fe0bf210bc217117622cc10788d0917729e410588ba842f22bc45e8217118509fe110827e91c716541824357954e0d5c46b835911c50d5e5538aa906ae236a18dc33f08da0c6a555c18f03b60abc0dd4aa986ba2a9e47088df06da234a529c36906ce0d54522435f86be0d6c5294885806a066a0d1c0350345220e01d809890eb220c44283ab10e92a9606e8136954711d42498542950f16545434aa18b2a2a7e0c583028bdf17fc30085ee953b02940614a9b8b220c0a54cc18706052a5e23d8475131114ae29585370b010a9617c82a4952b11ec04c4a93806a0262090c12502420d2208fc01f023e05aa2d4c5e10a8b18042d445438a8a150c235419f830e02940624099831e067a04ac095000a02620dbc191036d01e603c834a9523164c16483048a6311dc29884a2818f061c0634a8f80f20d32546c18701892a2e01980cd003d2a262a0811d05ad2a1e0c58304950b02940a7c187018105360a6815b029d2a0e2e8860b0b3d04fe047813f028605aa2fdc4f70a9a09da292c5250a5a16022f5c5a50bca17e22e7c15f02ba09442be82b080df11ec0ce406d80de000c0364535894214a629485350b0116de18884bf01020d2a066c0cd019605aa2b3c5eb0b6d15962b285710acd0df6220837c8b2f165c2e745eb8bf617aa18fc30d08f20c7a540c30d064113562fd85b689a30c3418f40f7831e068a07ac0f501ee007a077c4d508a21342076c0ef01da007a505c547024a0fda4b9c17f0605251e06782748523017c030801e84570a34457822b138d0a3610f821d041222ea10cc89512ba08644a3427f844a08344ea427d824204941a642718322116c13881ba84f709ec505827f12fe09f4508427b92e60a4413d828d12d528762b8812305bd09fe13f829512c5282e50e897392e60a1414d896092e725cc1408a0a943b25b45048289143929fe53f84e709c6279253fc9e709d228da3c4c80b0f1229f6409839b0f0d1e261c9839707061e22405c39507320e1c4054a7b8096013c0b54a79845a088c10b88ae94ef085c1118229128d) (q (ReplayFast.packedGroup 6 0x9963ef87e707421dc2130c26504c21e4a3bcc0d702011dd6145829f12d11dce12b82630ef1181e09d8aa10c0d1dbe19789868c0f1dbc3b986068edf0e7c3b7877389c21e22303c60704ae098c3b9476f8ede098c12e87d88edf1dd412b876e960f14f45834b0b936a03ba3c2c3990f092b261338aae9323058c159492381ce2852488c0e701ae1682479c91311e5222648888888b4305bc2d0810081b30c5420a80d91245259e01f85ed161523c65648100916f034c0b543a7874e0f92451c827116e0ce445c438f8ee21f7c1c787e290bf003c033483195421e22417c88714ae0ccc52f482d93ba213c19f89d89007122c417415384ea0b7a0a8c575060504f60cb882d10620a1c42f413b8aea2a62083c13b02a204f2081c10702a6040a205c0dd08151fe60ab81368f53087c10e88d08f3b13f406b89208f271efc13187668f031d5c131879c87670f941f183b30791075e0938290838f075c0e389408ebb1fe412a87928eaf1d7416082b90ead1d763c082b70eb91e763d482c105721e723d4c803056e1ea241fc04f0371159e41f8566876f0edc18e4889932223c414589668ecb01141e4425f84be098c12b82610ec922060f2819a8fe706dc3e682530fe506de12b82610f85014602881b6907720cc0e5883a90f72ccc3e6456792a2083445141ad891206b42b3849e907f089410788928f8f20b441f477791022224198887a84bf097c3b582530eed097e12a825f0f8d2d363c382550fe52d2e15982d296931f3412f8786967f168c2df85f5142a0404145851c947f160c27e851c83d707ac5a1499389ce13a44cd43ef876e0fba3b6c005167d181e303876c84cb1efc132876c930b033406f498386720cfc51f45ed8bda016a3ebc187060917962a085e48c0f09743eb436d82de181a1aec36d130a0d744c1436d86b20db44c94b47809212425a2c0a504952d0e29c8170919b23341ac88c895e32bc45114b4180ee024a59fc00d00cd2cf60ad816501812bc6468835b14591356013833f007a06b426a805a95bb00ac0494a6180920caa50cca19044608844514a19913208944be413982e604e2247ca19091d195e0b98656868704741a143ed88660fb218dc2ed15e10c26184831a83d300bc0f4443d84662b72211c43d084528f60ad81650185260619a833b1301286612c82550d21123e30e82530c3d1236246848f0b01285628882a490fb01dc039824e83d307a454a487788ba1154250478d892a0caa1cbc393072e0e543c64873942a21cc43e833510ed21ce4398a15867a28f2439c87d10e524a6197833b14c124464888289050e24a2488c911053e2852489cb3d14320a7c4894b3d85120a1c4974a3d86820cdc51e487d86760cbc43e44418882029c0b5454383220c3c24b85428caf100454b46558caa195c23542a184d20a8259dc077040524162c98904967305cc09b4b178b162912279c4f3162d2cde0ee806880bb079403540238046017259ac1e1008e04540354b338faa0e2c3e9489583c2225226ac4d50b352cc603b8200965f0dd44064b2d819e037a0d6c489007a07340d64b2b896a080a594c04700d52c9e25a84cc960f17d42da4947889e2c1a3d2c47f128d15de1cc87a482c315dc0b08302964b120401c432980920ca22acc5870ab12b96206851d15672acc54b4905830a0b4418247bb80a224123d8c7bb15ca1ec2417c041035920b64178289051620b2417c82f053e20da591c54707e52c8625a84ce896712cc1a54b1f840211640db4b1d897e0d3258dc42b024a10c2243c12507f10c96243833906492c6615481b8962f0aa413a4a658a2e29920d5c015012506a60c681a90356000258ac007002a0242589c47509412c46024811500cd0c9601f8324961b121c5864b0f80b617b424f4b0d866a13a424f432586ea0c92585c487093d1e2e1ba878a961308fc11b84b504092c1e22c84d282b316fc0ac4b0588b2132a581c0e9148a17ae2f5810080f312cc03c40fd88c2142202ec03f01fa0172580c4bf0102081257fc49700a206ea57ec3c5065b01241964afb8966132a57cc481046a068a185c339090e00fc18544d18062134257bc2f70a7e16c227bc1930322093227ac4f709e9155e29f85568787143c07483c295eb061417e46018b0e1802579c0a10146007a578c1190a7e0b5a566c18b15992bbe0c38ae9859e2ba2576c25115d715d44b94139882204e24fcc0e90a1e0f024f9c9f9066627ca574c59306092b9e0018096951701dc0c98a8a8f770e7c1c587ba95cb0e443da42a78576039c28882a694cb03e41e4410582ee0412522c50f0a391fae1ab835f148a0dc453244c7898e130c3f543a7874e0f8a571c005001a01aa570c12305c12a8e10084df15452b7e27080af06fd22f64ab88bd0426271256ec0770f1f12d410044a9895216663c783990f2512ae0918aae89530e6c1ce881e82e312a422784aa816b00ac04740b382320bdc0b880b5026a02cc05b80ff82b2168c07f40b58b56169c2d18599016a03fa56dc47d0a110fde2bd83f695a313845684ad981ae05bc09b4ad78a7a155a2e0c1050b4a1702303c60702792b2e56581368bf715e42fd82ae937309a44dc4601952e18042aa4ad5815209421fac31306220fd2569c26913bd2b460578250959f003c06f45a18b4204d2566c59508750ac616283050ae6) (ReplayFast.packedGroup 6 0x208a479c45f08ae128a300c46508ae132a2e3c46308aa132a2dec45908a212821afc90502e1055e15c82690a2214fc54185bd0b8a055a18dc269063603741af85c68a0b10440b986008a070574182412d8a0a140c2354129825a04a2477c18705f9112622483028afb04bc2a682de825304a400f43c989a2031a0b4c37906f615f40b483c88a8f151c1fc48e3825e2ac2470c0a706fd216603f834c90af029c53c405d805e017242ac04900d5210605f84408617165c185483b814e20d60c380c2890b164417f423184621e3a01dc03b090a03da40ec611089e10a2408c02f008e2cda405c081163906ae00381aa8fdf29ec0dd47298e520a7c144890e8e5323bc14589648a03116422884a689e313c439584ff0ea913c628084fd0e5113be27884ef0b011fb60f189bc8fd7062447142cb8596256a3f0c5930fad123624684a08f9316544b947c789361dd23d6c4f7003e02a40238250839f06fc0e789ac8f3729a453983e714dd1e4626d85b08b1f1264290444580d2010c024837e87fb12c4266428d87fa11120e8c28d03a110ee2c7843a8eff0aec4914051892e01423b2c0490ec908ae3bf836506d60d4c4694219800e003c035421386c60d444f641d184320744115821311851e0e3988739074a1c9a3bfc77f06aa0d9c523477f91b60d3c470477d8f9a0e643e5477180120044035476180921e3226ac32f0676289a1d8c39507260e0c40e4377892a0ddc53043af947226cc0e2897e86df0ebc1b78a02842b204412d87ee813f027c478407180e20ec20e8c219042a08aa0c6c193031e08e2038c1d10fc220ea020c1cd09a90006020818d00e200022fbc95d06a625621d8c3b110b21d8441a43b1876217dc49a43b183aa070c4d243af94060ebc1d889ee8ec307540e288408eb71d6c4368839038a211a3adc75b12f6073449d475b838607544d74759954a2ae4062844100991d5e3ab885910ae0cc442a475793e60ce419f89ea8ba71f341c387c881e70f941ef80f30791170626f8a0b16a1167e1c2880c8877109421d457f832a15fa108c59f14ee271c108895c8b3f27144f3821512ad16661f288f307c515ae0048017012d10061cc88188757202c40943738236100459c436f8756241a1afc5bb054102ce2ba8aab0165055e50a815705ad0d5e1ab87eb06be0dcc1b78a468ac7064c0c78236816715d44b980b28aaf02ec2e040b38aea1dc405944a98b06174a133c2c10c11075e261855681672a842ba87c70952075c09d857504ce1e6c181817502b602ca133c39b03af04ec2ba875703ae158c3cd8761060605bc0ad82668ac7075c09d87570ac5075e09d859881671e6c059825d03ae1ef2059c7ad01662d6a0ebc1d70167021c05942678efa039c3b080d70eb204042cf85bd1246099c1348aaf0f0512a609d859909521e422b1c77f0eb50db65ae81f08167158c3de880101ae039c1b681010ad6167c05985bd10122b2449145638b1209743d687ed06db039c06b857b0aea2b1408084f90b3e158c2de83fb12460a141b64a838be228fa4b4c0d712d11d6e1cc875a8eff05dc2c583990ec61dfc2ec840f150515fe2bf801e895304ec22184a896bf2c540194b5d8056019a0ebc1d704ba2d6e3d687ed15961fda3c8c7f504ba207a3acc7910eb21df456587608f4f16b4083479b8f361e9c12e875896b3002400b8090896f12dc1c287a387261c1a2bbc5770f3e0e0c3d1496984d225a2424c411109122de23e84ca8aff15fc06888b683af1ef44108acb100104ae09581d696af06245aac0a701852d4e2618a7496a3029c1bd4b4f8582159a5a4c17d011a0302552c15d15492cfe16f820480eb0fe403a44b78e320e0c387442d896e0d2a03ac42d077901ce03a807302d509861308b48966726d404a404d809a0caa0a0c07502812b9625c82009573056c55c440d8b06103454b4acb81ae05bc2c184fd1589179621985e50cad16be29e8407023616ba2d4c4110b5204e2553c06b0056030a13fc20f1295085e13f82168bb3039c2888b3e887310e41a185410bb116be09b85af154d2b1607385110bd518262c380d70c112a960b480c4920323dc0df89009507178c54b40b385ce02ca52cc15b0605159e2c181730acd290608c82e7154918262088608806700cc06f47f989722cc22b3c2f30acd18260b78a970bc617842d185450ff204022b3c41109fa159a2ecc5d90c1125a618d82ed02322b2a4a0c2c50fad223e15a8a86823f002c00c809681db03b408f45cf89fe0374043888e85630b1415881af0b9d1afe322864708d51ade35e86bf08d515a635a86b708d505060a080968a4700ac035451f8a4615a428f49318a1e1482497c5e30bc217d42ff851d0ada2a9a494c07b0401203e1c98385101d04165418104922714044984577870a15da424cac50aad156627e85588fc3074c0df88488fb31f641c983830fc123ce1da83c88fb724a452c833514811f663ee83850fb5159e300856d15c915662c18558809710a40254559881a05dc2ac41d183b207240e88940851b0a342b345eb8bd614723e3c2b505fd03e607c82b28ab32b142ac43c18eea222419c813c81d703ac1e045a98b522a5a2d0c1190b411e4e2748775922623cc3ba899c827b04f43e3426595420992303c92f06762492132c607027609943c484e1072e2d323b8c2c505fd))) (q (ReplayFast.packedGroup 6 0xd7c17d853d0f21163618783130d3a299434b435f861e0c4c287851106bd1606187831316062b143968a650dcd15961bc865087230c3c188839116a21c1a2a3c0190016109c0484381814e0e02289c2fb00c61b4a273c73511c61be220dc4d909b60ca638c80af0da50c2e03186c485631c04471873a84cf144c156423d82460b6a0fcc25900c61b220fbc59305fd072e18585cc832f04e439a413b8dea2994399413986220c4c2a340f1840a08f2031c3290396139c057801d0016018c07880df154204e433d868907221a1209cc187060615d430981f708ce11542c98509154207e409d81390e921d143ce865c82770bcc1738704827307e409c87050e02099c3264139830e029405781390e3e0e443a8411f8d1e243c33a40f188ce007403181f904ee0294009845d01e217240dc813b04a1018e2b2819700c6047a0cbc1870aca2ba415880af032e1594052813b083609420cbc00b003a037c23384550a1209d407b8a870b02163443b81970eea126433c41978eea12640cb82b90dbd163638e83910e89159609d80a504a2061c009845d0372159416382fc8b031d4435d87410e9a198434482f504cd1596052813b04a2002c594811e832f0c34187819711121dd419886df0e261c54565864e89cf2afc194441b83c2047e08f8a8485f3106c1ab41cb8652115400584e7056206840e5808d05f1072e27382b102fa0294009801908c611745768aeb0c26080c0e58b1905f9139e233801d0032118c22e827509ce072c1018aeb0c25139e0528a99169222ec2ba889504a112764ad891485f326d42e3823e855f039c17c85b315b103c60c282c701e22694157445b858e03c42fd441d8cb2238c3264409861e0c4c07380e9078f1bac532872e878b1894532862e86530ca4057862b0c720e34314438987121d142c6874c871316242c5874086f70e143a0435f8cea299433f4329815e2a84194435786220c4c591432987360e2438c415984d20562191c59114b22aba14ec41d024902be270830f062202bc1c0410f853a0f9423384550a0e0c4c186810f09e224b2087c46708aa141c186830f0626043c43a84f114ba0ccc52a429d824a10242018734850b15e40794125824a0fd2141c41308061cf20a5c14b0cf9073e186831106ad052e0a5816515421c94187831106f60e1438b41cb943a25ca0a6c6e114ca1c820a5c46708aa052c286872b07ea1c8c00e800b02fe052420280e30b8e1c9c48284c309e229d20a5c46708aa118c0e7850b0aca052c2a48ae1029a08cc267414b88aa119c0e7850b0aca007413b81cb02f605240a58af9022209ea0e5c01d0016072a0e7c01d001624140e5c0e302fe05220a6c01d00162aa40a6817b01c5071e3dd8ad1065106de48f897d053e28ea082c10505362452082c10511ee0a14475410585060a744b5402d820a01b40248523151200b2082c11515e900b60828049005a01a4017806d00a2071c016835f00d904160168105154216043ea4105805a04143b3839f0ed504161d087cd04ba1f0a016c049078a148c0c38b55005a2afc02483c500d6148c195844f08b2132c017823e805b26ec1e2845b005a0124035802f0a4606dc08282270f522862082c39f0f8100b6016845b00920f14035802f15c6148c0e7805100a608540e589bb1286061c27383230fbe1fa43cc81050fca0f1c1c58a3d08821f8a0e5c21d041a08940e5894288b701241e28523030e2a8422d8b550f961f441c687d488b70f14550845b0092148c12d883b0762204a22dc049078a01ac0178523039e00b4028818715421f145aa87f10fea127455f832b08b6113c3fb87f50a1213f44ce81bf13850f561638ab4836f1f340db87be878b045447741c7822a071a0e7c02d02e1071e0e781c7107d072e3c789330396253a10ac215037e259210ac8ab03a62242016c049005a029c4828187154d00b6024802d00a22d1c194832b07aa0f141e6844f08b601ac190802f0b260f5410c83cd07a2061c3eb8a910a6609d4394893d0eea072c19d88fd04291ca63c9887a832f1ca40cb45818ed209743e244b1895e12c42c049bb957e03ba4aec95d060526de2278b04935b09145608b2a934b15cc182442d95a210b44d240fd88a203f24d2c5b7049926560af824e9013243c404498b95a216da4c3c51705a5236610081fd097a0b7a117c22f0401208e41188e510460d9446c4943930e072c0e98942930f266c0df89c092df0994128493d92de24f40e5898692df074c0df89b6927f24fc0e981bf137524fe4ca81cb127d25960e588a092bb057c1284939814e02841a5483f839e24e40e5896e839f074c0e743c3845e2cc2082c2c301d204141e145ef814a0942275c4b504662cea25dc5ef09d508b6078883e844f089c10d8a18844f08b44ae8227118503e628b80f8832f065c4c543f189760fc41a6495b85120a6c14f890c922b2454143829914212456490828112290b2e28982ca8b1f143c2c7415981ce05643bf45c9859a2bd228ac45108c2143221fc47509950b6621f851482730b6408c85c90b5a030c041813892b31054520448388a6132a1ddc3bb090515b62b682d683af16140eb49358b262a62492c5930605248e27e89e8921f0ba40ab4907861a171c115482386ce0dac52b44c994420cd450f4197832e1ca450982871249131e26387e90992) (q (ReplayFast.packedGroup 6 0x2741878313029906265508188839700640058abf0121065e26c843881d70e94075414d8a1e14440a64189957e04ee04f809d061e0c4418981890276065c39387410e720a340b48730832f0e641ce863483130e1c1bd413b8f461c6208dc28502030c4418983f916360fca078c30f06220c4c4958375124d027e3a6830f0622027c5a883870e39027e3a6839d0c79027604f809d01e21d142128acc81e3027408d839b0c79027604e80f1020204ec1e7870b073e1cc209dc30f062606240788101062205a409d878883130f8c078c09d013e0f641e5870b10ee10ec009830d00160c3c0c480f08203027404f830f06260f1c3978a65079e1bac32e82bb07121d0420d81010d0a065c2d285f90a4212643874197879e19740b7830f0626299437580e70ef1040637581010e6a10d428983c708ce007413a84ab0df21504134856f0b861dfa04ec09d1576027a0aac39b0c5104ee1c983910e21046e55f809e82230c3c18883808207162c32b4101883e0d5a04ec09d136a027a04ec09d013e040400e830d00160c4c06f8641077a13e40818aa10cb9040e1ab86590b16195c2f185f5162e164415f82b90c86192c4a0839b0c2d04061df809f084a0f8a078c06710e5027604f89b5013e164455f809d01ae186c08180d707461a2204ecabf01e2002c00e80df01d20b0421b830d062604042d185a50bc617e4550809d07da2c5c1fd84f90779027655f80f10222144c31a809d11e2045c08d819682231644081ca9f0d0903c60b781750c35027e23384550a1203c43aa81110cce04ec16080630dba0bec0818733086e072c0e881550e92109c20c868f0e7a035c1f3811b013e1c7a0e8c0f10222040c2fd41cb8cce040c3998063003a0c340058313077a037c0bf81ca82070f2c08141cb8ea21624326873d0582072c2f8858f0e29072e36e875109b6162421a817705f60064231830d062217442d889f90a7615041f583e90e0a299c5158aa915c20a6c2e3822f06ba26620bbc30f0626143c2e6415582ee05bc3a484270d1d044607883d902071d2438a839f0ea103c620680f1079e0f64081846708aa142408884fd028e0e6c186830f098e18a20a3c30f06222d4425b4111881a03c41e783d902061c4c187831107420e2c31e8b510e39040e17d87450e5e0f1c387858309fa10dc08881030be2146c24c87408223106c3a0410386220c4c2d88af70a7a139a078c40d05f6119c22a846308ba0ac4078866503a2160c51f85f1020619741e58655086e04442d88af70839044626d86608207074451f85f10b060bec18783110866159c320864d0cb214f42d884d709ba1592078c1110562103423384550a120ea4186830f06260a8c1b9858309fa05540bb84090c9a03c41de80d50b022c0c1ff8a9714ba29542f185a30bea040c28f81cb061103c60bb84fd0b060904187831307f60ee454b85c70bc617d42ec8b1701e20f143128a6507461bba078c17f0032118c046814701e110262c1801d061a002c18980df06be0ef451f83fb1565055620682a306e6160c158824108ce1154284801d061a002c189815501be0d7c34283bd147e0f2c20c85f10c5616ca0aac40d05460dcc27e858305620bec23384550a12193428284db09a610240aa81750a8e0f1c39a8b07147d151e32683110626165454c88770c5218c424c879a8a0b004c186800b061e1d042ca8a9910ee1c44033863900ae1dda204c2a306e613f42c182b108ce1154284840909a7109c3174409861a0c4c1de80d5159a0f1c20485ea86e71a343a683990f921d12151c46708aa1424005801d0266037c15880d7081a09041b988ff0a0a13f448b800b003a04cc06f80d708aa06840b782d30546134a282c01308aa0c3422e800b061e1c4c253806b10e5134e2c184fd12122c0c480858c86e70bcc30480d702de0dcc16284d30b0613f45658b030dd60f2c37144d395421d121b9c917150e13f43a242b186220c4c15a84d30cca2a1c45d87450d1a161c0bb82f30822035c54b85e10a8a0dcc2f382b089a70ad427e82c1150e197445d864105e6141429f841d8a7a1072206c46708aa1424186830f081a13f403186c9098f21dc3ed440d80c61b621f3c30f06222d442a3832883a3119c22a846308ba0c3c189850f0a221954532864a82231944088846708aa142400e8463061a1174005831307ce037c1de81d10c8e1adc3368b4f02de035c2b485af08321aca0e8c45500160f9c07b801908c6018c10084550016134c04b81d0857f0af415f866487cf05fc17e82b507ce115400580f70ca2118c32684670a12103427e873b09a6131c20281b7077228ca206c01908c6018c10089d712fe08244f443e78c9a1944088846708aa1424231845d06220c4c32386b70d66160c27e8a31145e0f9c51a892f084e15a40bb840c8ca30064231806304020bcc17882e90cda1abc57083c18ae225ca088c11100c6115400580f708ce142400e801308ba0c3c1dc8af5058e0b3408a81bb04ea129c03883c10d35044623384550a122bd4186831302220ef2326c42102490f1e18783130a1e14441e3462f8e820e54387462b886e10d439643298622241a04ec09d01360ca220ec311062610722f3c2ed0bcd0f161878313078918961d187308bf7110c1f1413b861e0c4c07480e702751736288813a8b671a3433886810d12) (ReplayFast.packedGroup 6 0xfc428483bb04da09ac48d82cf12320d141a38693005211cc0d440638cde0bcc0ca801b031e002427e86d705a2192406f80d712b623b200cc12f0031016616882cf00d9015e16f82db097a2cc200ec21313fa0d3c4f84019832a064c2a682e280272d642b1400b801621a419c8a2080170ccc198886c8003004c000805900160f7400c400b80b2004c005839d0c51002e02c8147061e0c445a88001003a002c1e883d70e16193c383870901c6015c06d809f0e1901661ca801280af004c02b801980321c3a02bc0130002119c00e845500160f741eb82f901c6193c38487150a1a171c06d84c3122500661c881548027016407d87110026002c00c80670c72015c04e401980322bbc00040598032000457481850cc1006600c86a300b2004c22e81b90c7200042c980010026115400589050fae01ac057405981621a8c02c801300320004186800b061e01a403186df0182024429c87568123024442840c184b20c2a031c00b002602c403486a300b2006404880c103f221440058013016201a422e81b90002119c00e84550a66018c36481a704ea068442588330512210a060c00b002602c403486a3003211740dc80c901820002064c0590016004c058806908ba024422a830d061e218c4328331094a219a04ec09100020c3418788730a72218c197886480b3027402c40c188aa002c057c539034201c202cc7110cc20164351401980020b2400c409f874a03c204ec9050001024615a801983ee0006000809d06220c4c06086fd11c600643a080910f060c3c188831302d20e1438d4091813e02bc06080010dfa0c4c18888e30e72100c00c84ff013a0c340488a4b1486293c215856106a62932048c09f015e13fc04e846708aa142c1888313069e298a00cc01906260c4400080c10dfa238c057809f013a119c22a830d01221e0c0c085070ea2171c27d8a7106ca293a048c0c10122032438d40918182024200cc0c100321c6c048c3830e21006606083130622000437e88e3013a0064188830f16a100663448019061a002c1888313012218e404380c90f0623541a788dc81930c3c188831302d10306060845508c6036406484cb061a02bc189836f013a007400589b501c9036604e846708aa142a064c0af013e13fc18683111402281c1ac89f681832a84060839900c61b4c55f825d0c690306550809f015e0274233845506220c4c28385c70182238c141842b01920e643a440c989f62d4a060c46708aa0274283809f015e000418683110e0a13ec2618a6b069e296a057c09d015e02741cc8726815f2a843924001813a02bc00080c109861c9a060c0af0002027406c867d01920a743918405029a027c2c1853f018213c42a886030bea147415a82c115ea194a064c001013a0364060867d029610ac1e08100800302bc2338455013a030428382d5013e0074009801908c60c1c186845d061e0c4418984fb0826037413c8063040a06ec000809d0192030421581010ae225cc21840c9813e030406c80dd0f92047a000ca6714da295452e8a1713b626fc27680c9062e0c6424584ad0001037607580e1061e0c4c53280af013e13ec2c1853f01b2119c22a809d0182141c17b80f3053a19fc21b80dd0b62135c186830f06220de433d81d1149103ce187831314ca02741ef40eb81c20c3c1898a65013e036404e801d06220d7c14e848708b60f82070c0af0826027c27d846708aa0274060850708c60c3418880e114ce29541ac84cb14e9038618980af013e13ec2338455013a0304283830d085e0ca40a282e91449037627d85830be2223c52240af81820c3c18980af14ca1ccc21b80d90d1e037404f8177013a1cac17b831101d603cc39e83610bb61d442c480e10bd21c7c26b837881e7030406c868f053a03ca075c3fb024a0a0a057c0d901821a3c04e872b02061d2414e82830182036434781030e920a7439e809f05ee027439580dd0dea02bc38f81770ea2038617b8589032d02be21a8177061e0c4418980af0dba1d4407085890bd2175407581690e65040e06080d90d1e02743958443020610ac08787148207110c06080f381b21a3c04e830f06220c4c142848681c3136c3a840dd86220c4c29d8541090e1cf206cc0d905da14fc0608133013a041c217811b08ce1154283809f0032002c07080f302060ca404880dd0b5a1c9c30281d68207020c19440f381b20bb404f8583023202743928173109216a4260808301e503862c1830d06220c4c27d8a6714da29542aa835b075a1e9c30240d9818204cc04e8107085e046c17b809f02ee1cf406c87490b16040c2f285df09ae175c1a1871f022204ea06cc09d0e5604cc00e830d001604e4070866701b21c5209cc09d0e560f4c11787148237105c20a872a820f046c0838311062615c422383f2820f046c52c844907e9037604f85830182027408387eb09e20ad42aa86030bea147406e814c8237030404e830f0626046a079c09d018204cc21881ce81830624189842303960a340c4813902ca056c17c809d061e0c4c06083e501e604544d2428d83120c4c21182f9051a1a141cd861a851b0a3400c818900160c4c21180910272045c17c809f013a119c00e84550a1603942e7863505ce102a146c18905f20274392839b0c5908be04f809d061a0c4c18a8a4b0f0621dc24c8a5083a30c5433c414d813e)))) (q (q (ReplayFast.packedGroup 6 0x6540c9805515de2a842e483030ae20b74072806300ca115c2328011018213343a780530d8101960c7819300ca084402980e10cbe1d2c39f821f0ab1019635e890f0d59014e014818f0326014a031c029031e064c37686ab00a7095c108401180a6004402a86ed0c462a841d186e880a7014c2348195031e115c13d81f70a11014e00882cd059e115c2348509032a006c0c781930012014c08280df047a027c07240538022014c16682cf08ae11a428480630052019412e81950326024411e8923032a2b4c37f4091832a006c0c7800901be024427e895b0d16198c06b88ec80cb065400d8193001203cc31d815709fa189c048823d01bd018e31b8029013606540c9865f0e9605d448786fb003208f416d87370d0e045c21a840705e60aba029c63f00a61d3a02ac19503220b1406c405395420e8c3a340119542014c008863f07461d3a008c06500222a84029818f0322041c31b80630e6e006437d8101032a241432f8055057a0ba442e80f104d21bb2031c1790052026c219819508ae064422f80e30946241432f8055057a018c4228267034e1bb2031c65f08be115c251802905f6065400d818f001214c4164813d0dda035406f80e701fe018c08e86fa821b12ec56b410795420e64029410191e601c2032caa100a618741d186a0802311a40ca8011031e115c0048065120a043c4798509020e1a9c35284fd020209ec0868090820f115c2348509032a063c13d8107021a1d4c3e3874e820f00a40ca818f032209ec0868105075e13f44ad81070de104461648266821f06540c883d4820f069c49d4103805211a40ca818f08ae11940c8845f0d821afc0c2890506021af428482c709fa1aac0d389ab13660a044a240858cee02143134101832a064c17482f30d3208f433440f3832a064c17482f30c4e08f430c40538e8e014c0ca819305d20bcc37b823d0d05014e34f863300220644004873f00a603cc4238065120a1d0c479849b135d03ce31980530d3e00a40ca8011031e064400481a702021ba4079883880a71a7c22b845f00a60154071865b120a128a080c69f0052065400881910012069c0e081c30dd203c4079c3d500c903c622b845f01c6218416484a281d700440c78191001202ac4ab89a300ca070c42940e981d21ab4177867681d30b94173866a81cb039417482f10d59039636082e50e05038e0c7819100e100a60148191032613dc1258575158503860c7819301b709fc4be4069831e064c03480af01932264106894a815f082410e88b280d3063c0c988bc80c706540c9823c805300a436d8abf0c42018c0c5839b0da1018e0148a9b0db500a606480db0d8601a403180290d8e11a40ca84570a9e14fc057866f02fe1b542c284c30aa6180c2fe85bb0b8a09a415089b914220b5c06a86cf0a1a045c2108148815f02bc064c0db0d86032415b8648815f0324324816f01b61b0c034806300521b1c487896906361b5c05786ca81bb063c0c980c116b208da06dc06900c600a43638469032a063c22b8191032603e436680db056a0b2416286d70d26143c06e86db0a1214fc2c18a3f0be617fc2a980e10d5206644a9820f12bd038603480db05921b5c06e86db0b06018c01486c70a7e0ad40ca819101f21b342878a3f0be617fc2a984c103190376064819101b60b24162869300d200440c7845708be002406e86a901820194253875a81bb03243248195032203e436680db058a1a4c15a80e900d200a4363801b031e064c0048199136a19bc06f80d711ce23a410685a081b706540c880d9855a0aac2b98502819306540c880c907aa1b0a064c90500d200a436381950dae032413482b91411032616686d500521b1c36b82690d2601a40ca849b11e62832031c06300d300a436382e705d201a436d40c1831e064c55f809f8c0208e2031c0290d8e0654008800900c61b6c27e86d7126a188404f82c905a20b3c361864900ca1a4c134805510b9027e27c8195031e09ea031c06300d326d4337406380c61924099801b031e002406b80df11da06544ad406380c61b6c2c88185060a027c03480290d8e06540c78191058e0b34361869304d203044ad88f3021a1d6a060c195031e0644475893712aa04340e48836813f06540c7829f013b0a2c4b14069832a063c034829f0516035c14b896105a21922034c13300521b1c0ca801b031e0644004809d01ca01a416882cb0d8609a44758295121501a604e86cb00521b1c324806902de256204ec3d70da2103c1eb86d102e600a43638119026e0f6c034c5a70b8a16ac2df80290d8e0464099801b0012192406f809d056a0b2436180e704d215b415240638266006c004806300d2192406f809e815f10441eb86d0813f00a43638195031e064404e82c9059e1b0c349826901ae23ac47c81bf120502760ca819104ce1b0c15b826901ae242a034c90500c713f436b4029832a064c11e866f08d2115c55b82db05ba1b6c0ad816502ce15c4179830100c601a4048850900520b4406b8648812306540c7891512fd00a60ca8193047a2adc16d815b02ca059c16e8571060201a436d80630322058c2bc82b30d8619bc17980190d9e101c01440698db6018c33782f308d2063c22b8191001226140868905059a142434989b312fe070c43840298c2a11a40ca818f08ae005c0c88009123a248448688ed11f6) (q (ReplayFast.packedGroup 6 0x252a057c01f015e10f43d28149067625ec105894e829325d4105894c815f007c09f80af028e08841a08824828f0d0441c413f92f6088445040af803e003410380af0277082c1108893025704ec3c740af803e003419d833512ea25dc0188b10804f00f424481d9004e11b4095401f801a081c10d8209043e087400f813f015e007c0068207028b11d40c38abf0606251c29b84a0815f007c10e821f0412086c0068207015e04fe4ea88d101f71fe4598845908a212f407984a0815f007c0068207026611d410d80af01c7081c25a81ff0f1e005412f80fb164d02b610389ba80f3081c099401f843e082410d8207027e02b40c38abf00f210f45988a3708b2074c237801f10de1d64012834101c628a200fc21b043e04fc10480ad157e01e421e81870606081c5988593003e02f402f809f01fa06da056caa1027e0034103825f058a17241328145010201dc3c48aa306f202b457f836c828b04fc10f8209043627544e987a509d2273419d8b4c827f087410f821b040e02bc46880810f1e01ec550883504ca0df43c4413b822a1db207dc2c504ca03ea099cb0b012903ee2c880fb064504ae0d6849f04aa17b203cc20701de275200fc21f0436081c016825f017e02f4181857506fe01e4040843d003e28b4514894306ea29fc3e94079843e082410d89d513a6273c03c84e903a627441ba87d282070aa457f40ed807a1224587407382061402006c8ef001901a60c180c2801b01cc034820704be03b40fa81ed09260034099812b143104ce103800d0926087c10e88d102572cc4228810985fe164c250400d892600243c784b508ea003403e81ff010a09c42a582de81db081c0398113040e042403980ed1431042610380730212044e0158b40803f00ac023801e8213081c0348073043e087446880ed8f1e01ec03e876d0212044c076401f966201dc22c801f03f901ce477807300d2252c107897d026604ac09f81f4825701cc034894b041a04ac44c407391de01a4104821f13aa01cc099813b027f07b424982ff027b164c589413b80d202bc095c20700562bd445d812a80e701a409981f503de011c47780af0056081c039406991de01a2039c06702260424039809280d30884105821b00d2224c09bc20711760252034c8ef00d104b610380ee80d304dc25a843d0442086c096820705fe12142c984cd00d204e623a847d11421464452413791de04da00fc009003e06ec093826f00ad04de103822700ee088c10d812d11762b1c14788f4826723bc12f412d825a086c1058223044225244b8843d112d04b64b68209043e08744e58a1b087a2312095c76d011d04a63f08170824b034407640fb81f609d2090c38d0f71047e45f835513d904763d2847f0791046e0c180a501d9027624e809d11d9045e470844482230594090827d09be0dfa06ac97d050e283c15480d503c2045408881b70a660b4a088c1e1112a113c308409b88ea026c1fe410f80220caa070c16101c101960b08064821b05844d6410782c212c2081c1610a5104060b0848c80e7058403940ff82c21fba07dc16109e9027e0b0809e81f3058422640f582c204fa079c1610a5503c60b08534819b058406640ed82c205aa075c003159d03a619a8b2e81cb11fc2674081810212fc100409d813a25fa071c03f017617b458640e18926064423b852d0a4a13bc25e80848003000456a40df800204b206ec0010251036600087ac818300042bf40ab800204aa054c00115e5027e0008a8a813700041934091800203d2043c0010521007e000801e810b000423540698ee61d72032c00110fa03b405a406383ba2072014c001048200a40544055856e2442029c3b10755006e2e088e08033081c130401785e61822009c16f09510046053837c801300444da8aa101ba06540c98011156e002400986ad002e006413486ab0b222afc02a80eb0d21005e0ca819300222adc0744013832a064c0088ab701d215ac03440098012004c10582090035004e0088013157e187a009c02904ba1ae2004c1950326004455b802905f6005c00480530b222afc18180ab05fe004c30f808f02da1914356866b0d6a026c08c843300c6123c02a82cf0d56056435e40638cd6064c04388ae80a7014c10381950326004455b8029002e0024031808f0c4e021412a88ae80a7064c0c7805305d6252c10380650ad602ba032c19300a60bac4e24063957e0042029c207032a064c0088ab701d200a434382570326271200dc029031e06440c989571296090c49d4019805206540c881931392277c12189a8802300a40ca801b0322064c00480110182019400c80530d221b040d38063047a0b743358571020603ec17980d701be23ea031c0110182014c014801900ca1a440d3819503221ab4072826913510066014809f09b6019422b8465002203042668195031e06440c98063003208f404886e50ce61a5437986ab080e0bd412d8585098a26c44be81c50219018e22b84650022030426680630052027c26d80650022030417d8195032203e408780530d221b0432286ad0d62161429f843701b21af428785b50bea126c161893081b306540c8811080a7027c22b8465002203042668052813f019422b8465002203042668029031e064c35086b904a60842048c1950322064c16e82db0af22642032c45708ca004406084cd030e) (ReplayFast.packedGroup 6 0x121405740418442088c01a8207001a00ec0f381db03ca025446d88e500820cfc4154095801a081c24080f7000607940ed81e70442082c01a809501362b443c688a3049225ba04dc00d040e12040ed8b2104990256103800d007600d40f381db03ca032404d8094806b00d409b88ef006b081c00681a308a200d4598847b15f200ec0ed81e50126039406d80c101ce009c07040938416088c41680e2806b081c0068265006a21f4049800d040e09942f781db11dd04ce5148225119504b65118225119104ae4a3813c8247232410689cc81eb233c10689d281cf038406d80f5067e039a089c4d509910436417898310f20cc443f40fb81ea0894467833f119103d651b833f144503c607a80f110d903d60788337144d03c619a834110d502be17e80951329002e00580af143d03a617e82ff02be2af2073c20f13a5034602080d5017203441128a37004e288a072c9d3041e28da027c04f01ca09543fd82f50f5d03963b182f50f29038e105822313422774427802713b10386437820f1099036e4e6820f144503564378225105103464678027119103261058221114e22e441380271169010611182211056239445688db004f010412b80268183267c10789b0817322a411289b0816f267c10688a8816b21341068828813f15c416f409589022c9a047c2ff010b164c3c04067844a02dc437406584ee172a023c04704460884463401f803e082c11088b0809f098c12b875f05ea1dea023c8c5044a286a01bcaf1044a233200fc8c5041a272a006c0670172021403b8207003e00ac049800d006e007c03380a5017e0544128403780ce007c01580b9010a01dc0068009040e09141238047006e019405a4037803e019c0158b3511dd007e00f8095013d007e05c8067009e0254060808f006e088c41c833d003d023e2498207001a019c05c808500ee00640d781e305fa0bfc45d815b0ae2164c04784a1000e114422981531675030604a80b9009e264c06081a5001a00643c381af03ea2a8416785c90ffe0ad440988190f42039c0bc8557054d00de249883d067a0cdc4c48479131e00dc54084a1079a1eea060c0c10446051c4bd40c1907a0d044cd40b980ce003410380b9017604ca05cc0b900ce0034103826510fa2b7443e802b01b2081c05f861309d6043409380d1155e03ba05cc067040e03bc5998095833e0032042c04f0256036a033c04f00ce02b450c4067809e2864071804f012a08844508a19001a021419d83350682226c44e882508fe00c4190804900ce071a042c04f012a088445084e9010a04ec4124085809e02541108a19017212d410380e51136013c05c800d012a08840428adf069e0302042c00d00f2003402780950442071c01688a109d2078404a8221009e225c24b80b9001a091c50c84b50012081c24282ff010a22ec40d859302720bd43db40c18b6e227a04fc0790019019e1e78066812b013c05c8899143212d4103836701ca25d2027c00d040e013c052809512dd015e2bd8009005602fc02f80ab01820b7a027c09f043e086c104805713aa0874468800d040e013c0648077069e10b4516404f848a091c03b80e9009e247c0db829301c211dc3f68a1a81930324511409f801a081c04a809f017702944b7409f801a0254568821b00ae087c10e88d1013e28dc19a83410f1228a443781c700920f4c5ae4041804e098c020409f843e086c02b800d048202544d8821b043e28dc23781d30412275410e88d1040e13a40d6811310dd025604a821f0436082402b89d5001a0874468819f048a011c05f809f123e03541498a1a80cb2d740bd8064812b087c10d8057040e0874468820913aa00341228095035602ec027c07701ea050c027809e81d3023c56380070177247c0db8293050e286c2798a0e815f289c19f886a80af02b4103813300ad026e2c8826512b9015e006805700f32b44418405780ae087410d800d040e091c03c88cf08ea026c24980f080f3015c25a821d0436081c03c800d043a086c05781af0362172405d4085899a150c042859105b102ee19d84e90f0e1ffc3d080bb1052225415b88c4815f087410d801906620cfc465802d105101e607288c880af00341038057001a1834418405784ca184a00fc31f12e9003602b800d040e02bc0a2801f040e003402b80af08ea01e2057c057003e00341038a19015e082c11180fb12a1038e23a8207164202e2064c037168101e607180b9166604b202bc01f00f22864103813f0416088c4a88b3108b2266c064883d03b201dc0fe800d1326052455c834100ae1f340a581f08193007c03c8a19040e0324105822312a2266c04087f9166201dc0fe899708b2048c008899314c203a44c740c9803e01e450c820712f625f4272820f129602043fc8b3100ee07f422c8123002229844bb80c9066a2032091c02b040e097c05a85c902fe048c07c806682970aa407f81bb02fa2b9a0a4c01f00f2264c006820704be07c4162826515fe04fc105822312a220f44c780810176265c1bc878a827f01e4057c01f040e25f4107894b06a602ba095c20b0446254203cc207137601e2064c97906ea25da05cc0c90416088444940af810225e203cc0790256007c09f80af0172088441284e9027702ec3c340b9803e04fc44c80b909d21e1a095c01f001a081c09d801f001a081c44c820d0256))) (q (ReplayFast.packedGroup 6 0x45424a8afd06ee15ec2ba8033007602fc181403b96ae28f403a83e480670454002883b0033022400c401f801e012408a8b5d00621d842708377022a001400f8059016500c60078017022a010401d800f000a018402489b70c020cac019801108a2011c018883a80832a841cb8044807726dc1964033936e2bec0874031811202444204017957e2a841cb8016805f2a8402240179542005a00ec1150009005e55f8044801f005c007801d10e600bc4db81870eb1005e00b802f957e00765508397001f00740078017887e14e42de400f803a003c29c81710a721644181815b04662ab455f89b5162a08d455d82c516be09cc0188016801f00745a18591003a11d416781e303ce08dc01981010a9200bc00740338b2211d42ae8100806311d42ad855f020100be4c58b00803b2a8400e40298052092a00ec045157e2a644db8575003a0b1c2e4802f046a08cc30981b5006100be0638044803b011454c8575157e01f44db8009056a031c11a8233011a184c019802f003a07c40388040803b00741548016803b061c07f8165003a005a019ca990aea08cc309808d011608d42b98187126a00cc01d8b2d0196012c5a5403b953215d416281f108960144119808d0c2600ea028ca85153215c411b814f167a12d403d8b3e808b29f41ce878480870b14032403b81d606ea01cc0530732167a018c1f100e21df2017c07d136e026c01d8ada805b0a6c14c8606803b008413a401b814a24a200bc105013900160368005017e2494002801700360fbc566401b800a148c022804900da02fc2cc89a5000a148c02280490059005e550806d11de01b400e8005011a02fc29180f900560f8c4c3806900da00142918049025e006c15a8abf011a15dc029807f002e203a00ec01d000a148c024802b04ca045c00087d8803b2a840368005005e02342918049017e03e4022802b153215cc2ba83b300d2045c00e812f00c500be0028523009201b405f80f900562b8c0a0809702220072016c05105a500860698124800b00b400280390062134418e83b7076a01ac0368ae308a2010c0108099069900160558005107601b2002c02d0b6e00145448835014224e4259845908a201bc41184290c220004274809304761f02002c02d0b6e00141a584b308a201bc4118611000213a411d838e805b1dc40368219010a00bc01880ab015200b45a8822b016a019c04ac0950ba502d65448429157e26da057c53301fa22da055c06d02e214e409440a98ee201b410c80850062007a04dc515116d00ee297803a813328f41fb837e812b0e541c187d28127250c49e83710429023e405857d16010216054883480ff1ec43d981210f7901f623084828077149c08380de806b0ce401a4005800a1772007c03b001d01be037860f118501be1b5836713e9008649c8021069501a6571821900d60f8c07c8765074e04c2033c93f069e24f2027c0ab009d000e001881680cb2bfc0f8404f80fa0812007c04f14a6003a031c07f069101461f185170b31013e52988d6808f037442c40418f561e5c3e780170f9500ee1b4835106c6234a01cc03110a900d62378025006900de0e680ec806b07544b34027804e297c1a0887e804f0cd419b888680470004108402180d22b8a00fc11f06ce0d3c4604019817e02f40668086801f0d3c46f400d93021dbc4c64003900a000c3fe400b903e20244004003921e2052000c207001a000c00f8001001611ec54a8a93000a085c5728201097a01ca005c00d040e000c0cd80010042007c00682070006220c00580e7001e00da005c00b0002008400f800d040e000c4418093004e003e1e184511525002e0018001004200340288063003e003410380031106002c111810c80030034103800300de081c004800d000600640008023003e003a00cc00d040e000c00c802f10222a3c5948099014a06cc116811b08a20994127807d0406049c06c40198046007c00682070006003e4418019110a00da000c02f04ca0004128800f0c15008e001800d040e066c0118019800600341038019110a066c5424023803e0034103800311062214013402180061fca00fc00d0006081c0ce4003840e00d400182170042003400f847b01ee0014100845903ce042200fc207004200d40018217001a008c00f8003006a081c006803b004e00de07d80d4804f088c11088db10560cfc472401f840e008401a8003042e003400f8023805e079407b845104021724477876c803f000c01a800d003e076c01182070042085c040803b006d008e01088bb090a23bc027401f800600d4103800d00760342001c00d0006079c103848502560bfa001c00d003e00d40108207090203dc00282310076048c07a802f016a0cfc01380b703b6001c001848505fa0bfc1fe84cd128e056c0ae857305c21184032401f80420034103848101ee0014118802f164a00d401d820b0442209c45a88b911160cfc06481db051e007a010c035040e003401d81bd0482010404a812d010a11ec0f481df03ce03dc01c80d515a202e402380030042124401e81330666200c2dc859d0046016c033888c810b0034042808f03ba03a2047c095006a021402381f3035e2a142e4808e812b081c0068095010b00340ed8ad1040e02ec4184041808203a402080350136011c0d785c905fe23bc042409b80820034103809584ca) (q (ReplayFast.packedGroup 5 0x74002805f00b9000600080490002001c0c38015002e00740448013151a00ec00f8ad100122a8418182390036000c2b881fb009e0b7a001c187002a005c16782c5001e2afc00183950016004200bc039014e025200ac187037a00e4009c0a7003d004655f800f15422082007c3930002003c2218049011a0062007c013088600040c3801d002e022400a8007014e2a3401c803b15a20084004800f0472006c047801080430e6440340138886061c173811900260b1400b8083004201540114013926a2afc00e800502320b9c0b980c70106008c06b81350a8a178400983991035004e00984008047110c0194001804a061c0008aa1153a1f62000c207000200940634001804600b41038187000200940624023815a008a012caa10056007401d801515a2029c44089bb107600c401140218ffe0e643fe401b810e02f40104017802e030a006c0bd0051000610380bd014a0284011800d003600bc0008073004a07b402285bc804b02941038023001a006c050802f000201cc0f1815f05f900061038023014a020400085f7040e008c00d8459017a029c012804d004e08a40784025800200d405e802510b608a4429403588e211bc5024025840e008c00d8459000202f4052815f00a600d4012803f007a27ec4d38043008d00960118053004a028405280bd0146081c02880b100b6012c2cd4035817a08a401282070036116400080a50142057c0b280b109c600dc01a88d913c2268c023810303e9014e0008a0504522792028c1bd163e01c2025c597040e008c00d8459014a020400080a7009627fc192804d13f5012e10380a501020004114835313c5011e023804a8087010c0fa404f8326013a024c23f046e00b655f80ef11de2afc25a802d0995011e0528038808b01ec006802f01e500ee0f080048073007400280c4805f12f41004029954a2ae45508187005100ae015802e806700743d083990f3d00c603b8aa2805f1f7c1cc87dc800f0474003402d88fe001a015c393072a1f9a00ec01d11dd00a62208014803b042c00e81830882007e5508014803b045455c40198f6a0e643d94017814e00561d88038801b12e4006400f817a015a006c2491251001e00781eb001e007400b80af001e079400f8015000e00340168112802b00ac00f8aa1153215d44708038800f003c015800703ca061c0308009003200a40428015019e00c2015c00f03ca007c0178113001a0a6c3ed4029801208dc25a804e800f003c0f08033005608cc0148b45022a001a019c00f1512078403c4007800e217a018c303013e2c2200fc017006212bc45b8031003e005c0078115000a1804167876110ae) (ReplayFast.packedGroup 0 0x2088ef0002000c002800d1519001600080c70007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15061 : (runProg 6 (evenMask 217) (s15061,get4 s15061 0) p15061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h88 h90 h94 h96 h100 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s15061 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5647 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1072,(R Z7545 u88 88),Z1072,Z1072⟩,Z2352,Z3875⟩,⟨⟨(R u65 Z239 65),Z6855,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u26 Z1293 26),(R u113 Z2574 113),Z4172⟩,⟨⟨(R Z588 u44 44),Z7067,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u26 Z2984 26),Z4508⟩,⟨⟨(R u79 Z788 79),Z7248,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2029,(R u127 (R Z3263 u95 95) 127),Z4836⟩⟩,⟨⟨⟨Z35,(R Z5870 u120 120),Z35,Z35⟩,⟨Z1090,(R Z7694 u94 94),Z1090,Z1090⟩,Z2381,Z3990⟩,⟨⟨(R u79 Z328 79),Z6914,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u26 Z1311 26),(R (R Z2694 u100 100) u120 120),(R Z4242 u120 120)⟩,⟨⟨(R u79 Z646 79),(R Z7127 u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1762 u100 100),(R Z3096 u44 44),Z4652⟩,⟨⟨(R Z914 u90 90),Z7305,(R Z914 u90 90),(R Z914 u90 90)⟩,(R u40 Z2048 40),Z3433,(R (R Z5018 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6765 u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,Z7740,Z1129,Z1129⟩,(R u127 (R u79 Z2447 79) 127),Z4052⟩,⟨⟨(R Z400 u88 88),(R Z6951 u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u26 Z1410 26),Z2753,Z4310⟩,⟨⟨Z706,Z7185,Z706,Z706⟩,(R u40 Z1837 40),(R u63 Z3140 63),(R Z4712 u120 120)⟩,⟨⟨Z972,Z7395,Z972,Z972⟩,(R Z2212 u44 44),Z3578,(R Z5205 u120 120)⟩⟩,⟨⟨⟨Z179,(R Z6818 u94 94),Z179,Z179⟩,⟨Z1195,Z7795,Z1195,Z1195⟩,(R u113 Z2534 113),(R Z4112 u120 120)⟩,⟨⟨Z507,Z7014,Z507,Z507⟩,(R (R Z1497 u94 94) u95 95),(R u127 Z2852 127),Z4444⟩,⟨⟨(R u79 Z746 79),Z7215,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u38 Z1934 38),Z3220,Z4764⟩,⟨⟨Z1004,(R (R Z7513 u88 88) u94 94),Z1004,Z1004⟩,(R u108 Z2291 108),Z3759,Z5393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5702 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R Z7567 u94 94),Z1077,Z1077⟩,(R u38 Z2359 38),Z3880⟩,⟨⟨Z276,Z6882,Z276,Z276⟩,(R u26 Z1297 26),(R u49 Z2598 49),(R Z4180 u120 120)⟩,⟨⟨(R u108 Z600 108),(R Z7094 u88 88),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u49 (R u1 Z1669 1) 49),(R Z3013 u90 90),(R Z4564 u100 100)⟩,⟨⟨(R u79 Z793 79),Z7255,(R u79 Z793 79),(R u79 Z793 79)⟩,(R u40 (R u38 Z2034 38) 40),(R u63 Z3269 63),Z4879⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6720 u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1094,(R Z7703 u94 94),Z1094,Z1094⟩,Z2390,(R Z4012 u100 100)⟩,⟨⟨(R u79 Z340 79),(R Z6921 u94 94),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1369,(R (R Z2698 u100 100) u120 120),Z4254⟩,⟨⟨(R u79 Z657 79),Z7144,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1813 u100 100),(R u108 Z3105 108),Z4668⟩,⟨⟨Z925,(R Z7321 u94 94),Z925,Z925⟩,Z2136,Z3452,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6776,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,Z7747,Z1171,Z1171⟩,(R u108 Z2493 108),Z4062⟩,⟨⟨(R u1 Z426 1),(R Z6982 u94 94),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1427 96),(R u38 Z2773 38),(R Z4332 u100 100)⟩,⟨⟨(R Z720 u94 94),Z7190,(R Z720 u94 94),(R Z720 u94 94)⟩,(R Z1919 u102 102),(R u127 Z3154 127),Z4720⟩,⟨⟨Z976,(R Z7412 u94 94),Z976,Z976⟩,Z2241,Z3595,(R Z5269 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6829 u94 94),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u26 Z1236 26),Z7816,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2538 113),Z4122⟩,⟨⟨(R u15 Z519 15),(R Z7039 u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u26 Z1507 26),(R u40 Z2878 40),Z4454⟩,⟨⟨(R u79 Z751 79),Z7224,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u40 (R u38 Z1939 38) 40),(R u63 Z3233 63),Z4780⟩,⟨⟨Z1012,(R (R Z7521 u88 88) u94 94),Z1012,Z1012⟩,Z2301,Z3773,(R Z5415 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5771 u100 100) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1081,(R Z7587 u94 94),Z1081,Z1081⟩,Z2364,Z3885⟩,⟨⟨(R Z295 u102 102),Z6901,(R Z295 u102 102),(R Z295 u102 102)⟩,(R u26 Z1301 26),(R u113 Z2623 113),Z4190⟩,⟨⟨(R u108 Z607 108),Z7098,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3025 63),(R (R Z4580 u100 100) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7264,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u40 Z2038 40),(R u127 (R u96 Z3294 96) 127),Z4900⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6747,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,(R Z7722 u94 94),Z1109,Z1109⟩,(R Z2400 u102 102),Z4032⟩,⟨⟨Z353,Z6934,Z353,Z353⟩,(R Z1392 u95 95),(R u113 Z2731 113),Z4290⟩,⟨⟨Z669,Z7172,Z669,Z669⟩,Z1821,Z3112,(R Z4684 u120 120)⟩,⟨⟨Z950,(R Z7351 u94 94),Z950,Z950⟩,Z2156,Z3460,(R Z5149 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6794 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z7763,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u113 Z2526 113),Z4092⟩,⟨⟨(R u65 Z446 65),(R Z6990 u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1439 96),(R (R Z2803 u102 102) u120 120),Z4354⟩,⟨⟨(R u15 Z726 15),Z7200,(R u15 Z726 15),(R u15 Z726 15)⟩,(R u40 (R u38 Z1926 38) 40),Z3198,(R Z4728 u120 120)⟩,⟨⟨Z982,(R Z7436 u94 94),Z982,Z982⟩,(R u108 Z2274 108),Z3716,Z5288⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6838 u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,Z7842,Z1274,Z1274⟩,(R u49 Z2548 49),Z4132⟩,⟨⟨(R u79 Z544 79),Z7044,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u26 Z1518 26),(R u113 Z2943 113),Z4462⟩,⟨⟨(R u15 Z760 15),Z7236,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u38 Z1943 38),(R u127 Z3248 127),(R Z4796 u120 120)⟩,⟨⟨(R Z1019 u88 88),(R Z7527 u88 88),(R Z1019 u88 88),(R Z1019 u88 88)⟩,Z2329,Z3858,(R Z5469 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5786 u100 100) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,Z7631,Z1086,Z1086⟩,Z2375,Z3978⟩,⟨⟨(R Z299 u102 102),(R Z6906 u94 94),(R Z299 u102 102),(R Z299 u102 102)⟩,(R u26 Z1305 26),Z2664,Z4206⟩,⟨⟨(R u15 Z621 15),(R Z7118 u94 94),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u38 Z1730 38),Z3086,Z4636⟩,⟨⟨(R u26 Z875 26),Z7288,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u40 (R u38 Z2044 38) 40),Z3325,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6753 u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z7731 u94 94),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R u63 (R u15 Z2421 15) 63),(R Z4040 u120 120)⟩,⟨⟨(R u40 Z369 40),Z6943,(R u40 Z369 40),(R u40 Z369 40)⟩,(R u26 Z1398 26),(R u113 Z2739 113),(R Z4302 u120 120)⟩,⟨⟨Z695,Z7176,Z695,Z695⟩,Z1828,(R u108 Z3117 108),(R Z4700 u120 120)⟩,⟨⟨Z967,Z7361,Z967,Z967⟩,(R u108 Z2175 108),Z3505,Z5168⟩⟩,⟨⟨⟨Z161,(R Z6803 u88 88),Z161,Z161⟩,⟨Z1188,Z7767,Z1188,Z1188⟩,(R u113 Z2530 113),Z4104⟩,⟨⟨Z472,Z6998,Z472,Z472⟩,Z1471,(R u63 Z2814 63),Z4364⟩,⟨⟨(R u15 Z741 15),(R Z7207 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u38 Z1930 38),Z3203,Z4747⟩,⟨⟨Z989,Z7451,Z989,Z989⟩,(R u108 Z2281 108),Z3735,Z5323⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6846,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1287,(R u113 Z2570 113),(R Z4152 u100 100)⟩,⟨⟨(R u79 Z557 79),Z7055,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u63 (R u15 Z1572 15) 63),Z2965,Z4500⟩,⟨⟨(R u15 Z767 15),(R Z7240 u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2024 u104 104),(R u127 Z3253 127),Z4811⟩,⟨⟨Z1051,(R Z7536 u88 88),Z1051,Z1051⟩,Z2347,Z3863,(R Z5506 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5650 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1074,(R Z7556 u88 88),Z1074,Z1074⟩,(R u38 Z2353 38),Z3876⟩,⟨⟨Z247,Z6870,Z247,Z247⟩,(R u26 Z1294 26),(R u113 Z2575 113),Z4174⟩,⟨⟨(R Z589 u44 44),(R Z7082 u88 88),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z2994,Z4510⟩,⟨⟨(R u79 Z789 79),Z7249,(R u79 Z789 79),(R u79 Z789 79)⟩,(R u40 (R u38 Z2031 38) 40),(R u63 Z3265 63),Z4845⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5872 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,(R Z7695 u94 94),Z1091,Z1091⟩,Z2384,Z3998⟩,⟨⟨(R u79 Z331 79),Z6915,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1341,(R Z2695 u120 120),(R Z4244 u120 120)⟩,⟨⟨(R u79 Z647 79),Z7133,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1765,(R Z3097 u44 44),Z4656⟩,⟨⟨(R Z915 u90 90),(R (R Z7309 u88 88) u94 94),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u40 Z2050 40),Z3434,Z5032⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6766,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,Z7742,Z1130,Z1130⟩,Z2454,Z4056⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z6957 u88 88),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1414,(R u38 Z2767 38),Z4318⟩,⟨⟨Z708,Z7186,Z708,Z708⟩,(R u38 Z1873 38),(R u127 Z3151 127),Z4714⟩,⟨⟨Z973,Z7396,Z973,Z973⟩,(R Z2214 u44 44),Z3579,(R Z5212 u100 100)⟩⟩,⟨⟨⟨Z184,Z6819,Z184,Z184⟩,⟨Z1198,Z7807,Z1198,Z1198⟩,(R u113 Z2535 113),Z4114⟩,⟨⟨(R Z509 u90 90),Z7032,(R Z509 u90 90),(R Z509 u90 90)⟩,(R Z1499 u95 95),(R u40 Z2871 40),Z4448⟩,⟨⟨(R u79 Z747 79),(R Z7216 u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u40 (R u38 Z1935 38) 40),(R Z3226 u94 94),(R Z4765 u120 120)⟩,⟨⟨Z1005,(R (R Z7514 u88 88) u94 94),Z1005,Z1005⟩,(R u108 (R Z2293 u100 100) 108),Z3760,(R Z5394 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5764 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1078,Z7577,Z1078,Z1078⟩,Z2361,Z3881⟩,⟨⟨Z285,Z6886,Z285,Z285⟩,(R u26 Z1298 26),(R u49 Z2610 49),Z4182⟩,⟨⟨(R u108 Z601 108),Z7095,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u49 (R u1 Z1675 1) 49),(R Z3015 u90 90),(R Z4568 u100 100)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z7256,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,(R u40 Z2035 40),(R u63 Z3270 63),(R Z4880 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6729,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z7708 u94 94),Z1095,Z1095⟩,(R Z2395 u102 102),Z4020⟩,⟨⟨(R u79 Z343 79),Z6929,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1388 u95 95),(R (R Z2699 u100 100) u120 120),Z4262⟩,⟨⟨(R u79 Z658 79),Z7146,(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z1814 u100 100),Z3106,Z4672⟩,⟨⟨Z926,Z7331,Z926,Z926⟩,Z2144,Z3454,(R Z5063 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6778,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z7755,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R Z2504 u104 104),Z4072⟩,⟨⟨(R u65 Z434 65),(R Z6983 u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1430,(R (R Z2800 u102 102) u120 120),Z4342⟩,⟨⟨(R Z721 u94 94),(R Z7191 u94 94),(R Z721 u94 94),(R Z721 u94 94)⟩,(R Z1920 u102 102),(R u127 Z3163 127),(R Z4722 u120 120)⟩,⟨⟨Z977,(R Z7423 u94 94),Z977,Z977⟩,(R u108 Z2269 108),Z3620,(R Z5273 u100 100)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z6830 u94 94),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u26 Z1238 26),Z7817,(R u26 Z1238 26),(R u26 Z1238 26)⟩,(R u113 Z2540 113),Z4126⟩,⟨⟨(R u15 Z531 15),Z7040,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1508,Z2881,Z4456⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z7226,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R u40 (R u38 Z1940 38) 40),(R u63 Z3235 63),(R Z4781 u120 120)⟩,⟨⟨Z1016,(R Z7522 u88 88),Z1016,Z1016⟩,Z2312,Z3793,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5783 u100 100) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z7596,Z1082,Z1082⟩,(R u38 Z2365 38),Z3886⟩,⟨⟨(R Z296 u102 102),Z6902,(R Z296 u102 102),(R Z296 u102 102)⟩,(R u26 Z1302 26),(R u113 Z2624 113),Z4194⟩,⟨⟨(R u108 Z609 108),Z7104,(R u108 Z609 108),(R u108 Z609 108)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3051 127),(R Z4584 u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7268,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u40 (R u38 Z2041 38) 40),(R u127 (R u96 Z3297 96) 127),(R Z4901 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6748,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R Z7728 u94 94),Z1112,Z1112⟩,(R u63 (R u15 Z2411 15) 63),Z4034⟩,⟨⟨Z356,(R Z6935 u94 94),Z356,Z356⟩,(R Z1393 u95 95),(R u113 Z2732 113),Z4296⟩,⟨⟨Z671,Z7173,Z671,Z671⟩,Z1822,(R u108 Z3113 108),Z4692⟩,⟨⟨Z961,(R Z7352 u94 94),Z961,Z961⟩,(R u108 Z2163 108),Z3462,(R Z5153 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z6795 u88 88) u94 94),Z141,Z141⟩,⟨Z1183,Z7764,Z1183,Z1183⟩,(R u113 Z2527 113),Z4096⟩,⟨⟨(R u65 Z449 65),Z6993,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1444 u90 90),(R Z2804 u102 102),Z4356⟩,⟨⟨(R u15 Z727 15),Z7201,(R u15 Z727 15),(R u15 Z727 15)⟩,(R u40 (R u38 Z1927 38) 40),Z3199,Z4730⟩,⟨⟨Z983,(R Z7441 u94 94),Z983,Z983⟩,(R u108 Z2275 108),Z3718,(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6839,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),Z7850,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2551 49),Z4138⟩,⟨⟨(R u79 Z545 79),Z7050,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u26 Z1519 26),(R u113 Z2947 113),Z4466⟩,⟨⟨(R u15 Z762 15),Z7237,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u38 Z1944 38),(R u127 Z3249 127),(R Z4803 u100 100)⟩,⟨⟨(R Z1021 u88 88),(R Z7528 u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2342,Z3859,(R (R Z5470 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5787 u100 100) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R Z7641 u94 94),Z1087,Z1087⟩,Z2377,Z3980⟩,⟨⟨(R u15 Z308 15),Z6907,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u26 Z1306 26),Z2665,(R Z4216 u100 100)⟩,⟨⟨(R u15 Z622 15),(R Z7120 u94 94),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1736,(R Z3092 u44 44),(R Z4640 u120 120)⟩,⟨⟨(R Z911 u90 90),Z7290,(R Z911 u90 90),(R Z911 u90 90)⟩,(R u40 (R u38 Z2045 38) 40),Z3351,Z4962⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1125 u88 88),(R Z7732 u94 94),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R u127 (R u79 Z2437 79) 127),Z4042⟩,⟨⟨(R u40 Z372 40),Z6944,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1404,(R u113 Z2743 113),(R Z4304 u120 120)⟩,⟨⟨Z696,(R Z7177 u94 94),Z696,Z696⟩,(R u40 Z1830 40),Z3124,Z4704⟩,⟨⟨Z969,Z7374,Z969,Z969⟩,Z2179,Z3566,(R Z5169 u120 120)⟩⟩,⟨⟨⟨Z164,(R Z6804 u88 88),Z164,Z164⟩,⟨Z1189,Z7768,Z1189,Z1189⟩,(R u113 Z2531 113),Z4106⟩,⟨⟨(R u26 Z475 26),Z6999,(R u26 Z475 26),(R u26 Z475 26)⟩,(R (R Z1494 u94 94) u95 95),(R u63 Z2815 63),Z4366⟩,⟨⟨(R u79 Z742 79),(R Z7212 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u38 Z1931 38),Z3208,(R Z4748 u120 120)⟩,⟨⟨Z998,Z7485,Z998,Z998⟩,(R u108 Z2284 108),Z3739,(R Z5374 u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6847,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u26 Z1289 26),(R u113 Z2571 113),Z4160⟩,⟨⟨Z565,(R Z7057 u94 94),Z565,Z565⟩,(R u63 (R u15 Z1573 15) 63),Z2977,(R Z4502 u120 120)⟩,⟨⟨(R u79 Z785 79),(R Z7245 u94 94),(R u79 Z785 79),(R u79 Z785 79)⟩,(R Z2025 u104 104),(R u127 Z3254 127),Z4812⟩,⟨⟨Z1058,(R Z7537 u88 88),Z1058,Z1058⟩,Z2348,Z3866,(R Z5507 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5668 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,(R Z7564 u88 88),Z1075,Z1075⟩,(R u38 Z2356 38),Z3878⟩,⟨⟨Z261,Z6880,Z261,Z261⟩,(R u26 Z1295 26),(R u113 Z2577 113),Z4176⟩,⟨⟨(R Z590 u44 44),(R Z7085 u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u96 (R (R Z1657 u88 88) u95 95) 96),Z3005,Z4512⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z7253,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R u40 (R u38 Z2032 38) 40),(R u63 Z3266 63),(R Z4864 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6714,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1092,(R Z7696 u94 94),Z1092,Z1092⟩,Z2386,Z4000⟩,⟨⟨(R u79 Z334 79),Z6916,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1364,(R (R Z2696 u100 100) u120 120),Z4246⟩,⟨⟨(R u79 Z648 79),Z7136,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1788,Z3099,Z4660⟩,⟨⟨Z917,(R Z7317 u88 88),Z917,Z917⟩,Z2084,Z3437,(R Z5033 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z7744,Z1167,Z1167⟩,(R Z2477 u44 44),Z4058⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z6971 u94 94),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R u96 Z1425 96),Z2768,Z4320⟩,⟨⟨Z715,Z7187,Z715,Z715⟩,(R u38 Z1879 38),(R u127 Z3152 127),Z4716⟩,⟨⟨Z974,(R (R Z7400 u88 88) u94 94),Z974,Z974⟩,(R u108 Z2217 108),Z3589,Z5218⟩⟩,⟨⟨⟨Z188,Z6820,Z188,Z188⟩,⟨Z1201,Z7813,Z1201,Z1201⟩,(R u113 Z2536 113),Z4116⟩,⟨⟨(R Z510 u90 90),Z7034,(R Z510 u90 90),(R Z510 u90 90)⟩,(R u26 Z1505 26),Z2872,Z4450⟩,⟨⟨(R u79 Z748 79),Z7217,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u40 (R u38 Z1936 38) 40),(R Z3228 u94 94),Z4769⟩,⟨⟨Z1010,(R (R Z7519 u88 88) u94 94),Z1010,Z1010⟩,(R u108 (R Z2294 u100 100) 108),Z3763,(R Z5405 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5765 u100 100) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,(R Z7585 u94 94),Z1079,Z1079⟩,(R u38 Z2362 38),Z3882⟩,⟨⟨Z287,(R Z6890 u94 94),Z287,Z287⟩,(R u26 Z1299 26),(R u113 Z2621 113),Z4184⟩,⟨⟨Z605,(R Z7096 u94 94),Z605,Z605⟩,(R u113 (R u65 Z1695 65) 113),(R Z3016 u90 90),(R Z4572 u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7262,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u40 Z2036 40),(R u63 Z3272 63),(R Z4898 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6731,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R Z7710 u94 94),Z1096,Z1096⟩,(R Z2398 u102 102),Z4024⟩,⟨⟨(R u79 Z344 79),Z6930,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1389 u95 95),(R u49 Z2719 49),Z4266⟩,⟨⟨(R u79 Z659 79),Z7169,(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z1815 u100 100),Z3108,Z4676⟩,⟨⟨Z940,Z7340,Z940,Z940⟩,Z2145,Z3456,Z5098⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6782 u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z7757,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u49 Z2524 49),Z4076⟩,⟨⟨(R u65 Z437 65),(R Z6984 u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1437 96),(R Z2801 u120 120),Z4346⟩,⟨⟨(R Z722 u94 94),Z7192,(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z1922 u102 102),(R u127 Z3166 127),(R Z4724 u120 120)⟩,⟨⟨Z980,(R Z7434 u94 94),Z980,Z980⟩,(R u108 Z2271 108),Z3632,(R (R Z5274 u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z6836 u94 94),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u26 Z1239 26),Z7839,(R u26 Z1239 26),(R u26 Z1239 26)⟩,(R u49 Z2544 49),Z4128⟩,⟨⟨(R u79 Z539 79),(R Z7042 u94 94),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1510,(R u49 Z2932 49),(R Z4458 u120 120)⟩,⟨⟨Z758,(R Z7227 u94 94),Z758,Z758⟩,(R u38 Z1941 38),(R u63 Z3237 63),(R Z4789 u100 100)⟩,⟨⟨(R Z1017 u88 88),(R Z7523 u88 88),(R Z1017 u88 88),(R Z1017 u88 88)⟩,Z2318,Z3799,Z5439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5784 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1083,Z7604,Z1083,Z1083⟩,(R u38 Z2366 38),Z3915⟩,⟨⟨(R Z297 u102 102),(R Z6903 u88 88),(R Z297 u102 102),(R Z297 u102 102)⟩,(R u26 Z1303 26),(R u113 Z2632 113),Z4202⟩,⟨⟨(R u108 Z611 108),Z7106,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u38 Z1723 38),(R u127 Z3056 127),(R Z4588 u100 100)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7269,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u40 (R u38 Z2042 38) 40),(R u127 (R u96 Z3300 96) 127),(R Z4902 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6750 u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R Z7729 u94 94),Z1121,Z1121⟩,(R u63 (R u15 Z2417 15) 63),Z4036⟩,⟨⟨Z359,Z6936,Z359,Z359⟩,Z1394,(R u113 Z2733 113),Z4298⟩,⟨⟨Z692,(R Z7174 u88 88),Z692,Z692⟩,(R u40 Z1824 40),(R u108 Z3114 108),Z4696⟩,⟨⟨Z965,Z7356,Z965,Z965⟩,(R u108 Z2164 108),Z3463,(R (R Z5154 u100 100) u120 120)⟩⟩,⟨⟨⟨Z158,(R Z6796 u88 88),Z158,Z158⟩,⟨Z1185,Z7765,Z1185,Z1185⟩,(R u113 Z2528 113),Z4098⟩,⟨⟨Z459,Z6995,Z459,Z459⟩,Z1447,(R (R Z2805 u102 102) u120 120),(R Z4358 u120 120)⟩,⟨⟨(R u15 Z730 15),(R Z7202 u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u40 (R u38 Z1928 38) 40),Z3200,Z4732⟩,⟨⟨Z986,(R Z7442 u94 94),Z986,Z986⟩,(R u108 Z2278 108),Z3722,(R Z5307 u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6844,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1285 u90 90),Z7851,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2568 113),Z4140⟩,⟨⟨(R u79 Z551 79),Z7051,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1520,(R u113 Z2953 113),Z4468⟩,⟨⟨(R u15 Z763 15),(R Z7238 u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u40 Z1978 40),(R u127 Z3250 127),Z4809⟩,⟨⟨(R Z1022 u88 88),(R Z7529 u88 88),(R Z1022 u88 88),(R Z1022 u88 88)⟩,Z2343,Z3860,Z5504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5832 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z7642 u94 94),Z1088,Z1088⟩,Z2378,Z3982⟩,⟨⟨(R u15 Z309 15),Z6908,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u26 Z1307 26),Z2667,Z4232⟩,⟨⟨(R u15 Z634 15),(R Z7124 u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1760 u100 100) u102 102),(R Z3094 u44 44),Z4644⟩,⟨⟨(R Z912 u90 90),Z7291,(R Z912 u90 90),(R Z912 u90 90)⟩,(R u40 (R u38 Z2046 38) 40),Z3357,(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z7738,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u127 (R u79 Z2443 79) 127),Z4044⟩,⟨⟨Z380,(R (R Z6948 u88 88) u94 94),Z380,Z380⟩,(R u26 Z1408 26),(R u113 Z2744 113),Z4306⟩,⟨⟨Z697,Z7178,Z697,Z697⟩,(R u40 Z1831 40),(R u63 Z3127 63),Z4708⟩,⟨⟨Z970,Z7387,Z970,Z970⟩,Z2187,Z3572,(R Z5187 u120 120)⟩⟩,⟨⟨⟨Z165,(R Z6807 u94 94),Z165,Z165⟩,⟨Z1192,Z7793,Z1192,Z1192⟩,(R u113 Z2532 113),Z4108⟩,⟨⟨(R u26 Z478 26),Z7010,(R u26 Z478 26),(R u26 Z478 26)⟩,(R (R Z1495 u94 94) u95 95),(R u63 Z2826 63),Z4368⟩,⟨⟨(R u79 Z743 79),(R Z7213 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u38 Z1932 38),Z3211,Z4749⟩,⟨⟨Z999,Z7486,Z999,Z999⟩,(R u108 Z2287 108),Z3756,(R Z5378 u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6853,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u26 Z1290 26),(R u113 Z2572 113),Z4164⟩,⟨⟨Z579,Z7058,Z579,Z579⟩,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u26 Z2978 26),(R Z4504 u120 120)⟩,⟨⟨(R u79 Z786 79),(R Z7246 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2027 u104 104),(R u127 Z3257 127),Z4834⟩,⟨⟨Z1070,(R Z7542 u88 88),Z1070,Z1070⟩,Z2349,Z3873,(R Z5613 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5669 u100 100) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z7566 u88 88),Z1076,Z1076⟩,Z2358,Z3879⟩,⟨⟨(R u38 Z262 38),Z6881,(R u38 Z262 38),(R u38 Z262 38)⟩,(R u26 Z1296 26),(R u49 Z2597 49),(R Z4178 u120 120)⟩,⟨⟨(R Z591 u44 44),(R Z7089 u88 88),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1659,Z3012,(R Z4560 u100 100)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z7254,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,(R u40 (R u38 Z2033 38) 40),(R u63 Z3267 63),(R (R Z4865 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R Z7702 u94 94),Z1093,Z1093⟩,Z2387,Z4002⟩,⟨⟨(R u79 Z335 79),Z6917,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1366,(R Z2697 u100 100),Z4250⟩,⟨⟨(R u79 Z656 79),Z7139,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1789,Z3101,(R Z4664 u120 120)⟩,⟨⟨Z922,(R Z7318 u88 88),Z922,Z922⟩,Z2110,Z3451,(R Z5051 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6768 u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,Z7746,Z1168,Z1168⟩,(R u108 Z2492 108),Z4060⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z6980,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R u96 Z1426 96),(R u38 Z2769 38),Z4322⟩,⟨⟨(R Z718 u94 94),(R Z7188 u88 88),(R Z718 u94 94),(R Z718 u94 94)⟩,(R u38 Z1880 38),(R u127 Z3153 127),Z4718⟩,⟨⟨Z975,(R Z7409 u88 88),Z975,Z975⟩,(R u108 Z2224 108),Z3593,(R Z5219 u120 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6826,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1235,Z7814,Z1235,Z1235⟩,(R u113 Z2537 113),Z4120⟩,⟨⟨(R u15 Z518 15),Z7038,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u26 Z1506 26),(R u40 Z2875 40),Z4452⟩,⟨⟨(R u79 Z750 79),Z7218,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u40 (R u38 Z1937 38) 40),(R Z3229 u94 94),(R Z4774 u100 100)⟩,⟨⟨Z1011,(R (R Z7520 u88 88) u94 94),Z1011,Z1011⟩,Z2300,Z3764,(R Z5412 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5767 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1080,(R Z7586 u94 94),Z1080,Z1080⟩,(R u38 Z2363 38),Z3883⟩,⟨⟨Z294,Z6900,Z294,Z294⟩,(R u26 Z1300 26),(R u113 Z2622 113),Z4188⟩,⟨⟨(R u108 Z606 108),Z7097,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3024 63),(R Z4576 u100 100)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7263,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u40 Z2037 40),(R u127 Z3293 127),Z4899⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z7711 u94 94),Z1108,Z1108⟩,(R Z2399 u102 102),Z4028⟩,⟨⟨(R u79 Z346 79),(R Z6932 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1390 u95 95),(R u113 Z2727 113),Z4268⟩,⟨⟨(R u79 Z660 79),Z7171,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u40 Z1819 40),Z3110,Z4680⟩,⟨⟨Z948,(R Z7350 u94 94),Z948,Z948⟩,Z2146,Z3458,(R Z5099 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6791,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z7758,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u113 Z2525 113),(R Z4084 u100 100)⟩,⟨⟨(R u65 Z440 65),(R Z6989 u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1438 96),(R (R Z2802 u102 102) u120 120),Z4350⟩,⟨⟨(R Z723 u94 94),Z7199,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u40 (R u38 Z1925 38) 40),Z3177,(R Z4726 u120 120)⟩,⟨⟨Z981,(R Z7435 u94 94),Z981,Z981⟩,(R u108 Z2272 108),Z3642,(R Z5276 u100 100)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z6837 u94 94),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1273,Z7841,Z1273,Z1273⟩,(R u49 Z2545 49),Z4130⟩,⟨⟨(R u79 Z543 79),Z7043,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u26 Z1517 26),(R u113 Z2940 113),(R Z4460 u120 120)⟩,⟨⟨(R u15 Z759 15),Z7235,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u38 Z1942 38),(R u63 Z3247 63),Z4795⟩,⟨⟨(R Z1018 u88 88),(R Z7525 u88 88),(R Z1018 u88 88),(R Z1018 u88 88)⟩,Z2319,Z3827,(R Z5466 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5785 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1085,Z7629,Z1085,Z1085⟩,(R u38 Z2368 38),Z3976⟩,⟨⟨(R Z298 u102 102),Z6905,(R Z298 u102 102),(R Z298 u102 102)⟩,(R u26 Z1304 26),(R u113 Z2636 113),Z4204⟩,⟨⟨Z618,Z7117,Z618,Z618⟩,(R u38 Z1729 38),(R u127 Z3063 127),Z4624⟩,⟨⟨Z864,Z7270,Z864,Z864⟩,(R u40 (R u38 Z2043 38) 40),Z3318,(R Z4927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6751,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z7730 u94 94),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R u63 (R u15 Z2420 15) 63),(R Z4038 u120 120)⟩,⟨⟨Z365,Z6937,Z365,Z365⟩,(R u26 Z1397 26),(R u113 Z2738 113),Z4300⟩,⟨⟨Z694,Z7175,Z694,Z694⟩,(R u40 Z1825 40),Z3115,(R Z4698 u120 120)⟩,⟨⟨Z966,Z7359,Z966,Z966⟩,(R u108 Z2173 108),Z3498,(R Z5155 u100 100)⟩⟩,⟨⟨⟨Z159,(R Z6797 u88 88),Z159,Z159⟩,⟨Z1186,Z7766,Z1186,Z1186⟩,(R u113 Z2529 113),Z4100⟩,⟨⟨(R u26 Z471 26),Z6997,(R u26 Z471 26),(R u26 Z471 26)⟩,Z1470,Z2806,Z4362⟩,⟨⟨(R u15 Z731 15),(R (R Z7204 u88 88) u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u38 Z1929 38),Z3201,Z4738⟩,⟨⟨Z988,(R Z7443 u94 94),Z988,Z988⟩,(R u108 Z2280 108),Z3733,(R Z5317 u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6845,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1286 u90 90),(R u113 Z2569 113),Z4142⟩,⟨⟨(R u79 Z556 79),Z7052,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2956 113),Z4498⟩,⟨⟨(R u15 Z765 15),(R Z7239 u94 94),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2015,(R u127 Z3251 127),(R Z4810 u120 120)⟩,⟨⟨Z1023,(R Z7530 u88 88),Z1023,Z1023⟩,Z2344,Z3861,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5869 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1089,(R Z7688 u94 94),Z1089,Z1089⟩,Z2380,Z3986⟩,⟨⟨(R u15 Z320 15),Z6909,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u26 Z1308 26),Z2670,Z4238⟩,⟨⟨(R u79 Z645 79),(R Z7126 u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1761 u100 100) u102 102),(R Z3095 u44 44),Z4648⟩,⟨⟨Z913,(R Z7296 u94 94),Z913,Z913⟩,(R u40 Z2047 40),Z3432,(R Z5017 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1128 u88 88) u94 94),Z7739,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u127 (R u79 Z2446 79) 127),Z4046⟩,⟨⟨Z390,(R Z6949 u88 88),Z390,Z390⟩,(R u26 Z1409 26),(R u113 Z2745 113),Z4308⟩,⟨⟨Z702,Z7180,Z702,Z702⟩,Z1834,(R u63 Z3128 63),(R Z4710 u120 120)⟩,⟨⟨Z971,Z7394,Z971,Z971⟩,Z2189,Z3575,(R Z5198 u100 100)⟩⟩,⟨⟨⟨Z173,Z6817,Z173,Z173⟩,⟨Z1194,Z7794,Z1194,Z1194⟩,(R u113 Z2533 113),(R Z4110 u120 120)⟩,⟨⟨(R Z506 u90 90),Z7012,(R Z506 u90 90),(R Z506 u90 90)⟩,(R (R Z1496 u94 94) u95 95),(R u127 Z2846 127),(R Z4432 u100 100)⟩,⟨⟨(R u79 Z744 79),(R Z7214 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u38 Z1933 38),Z3214,Z4753⟩,⟨⟨Z1000,(R (R Z7490 u88 88) u94 94),Z1000,Z1000⟩,(R u108 (R Z2289 u100 100) 108),Z3758,(R (R Z5379 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6854,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u26 Z1292 26),(R u113 Z2573 113),Z4168⟩,⟨⟨Z586,Z7062,Z586,Z586⟩,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u26 Z2981 26),Z4506⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z7247 u94 94),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,(R Z2028 u104 104),(R u127 Z3260 127),(R Z4835 u120 120)⟩,⟨⟨Z1071,(R Z7544 u88 88),Z1071,Z1071⟩,Z2351,Z3874,(R (R Z5614 u100 100) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15061 ok15061)

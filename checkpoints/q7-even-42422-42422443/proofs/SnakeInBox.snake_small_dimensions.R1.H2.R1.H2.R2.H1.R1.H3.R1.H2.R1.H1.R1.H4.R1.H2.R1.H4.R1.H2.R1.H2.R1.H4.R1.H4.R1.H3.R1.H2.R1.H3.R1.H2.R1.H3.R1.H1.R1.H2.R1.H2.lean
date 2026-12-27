import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s31848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 7305712375291212873748) (lf 57349)) (node (lf 2214797329) (lf 85764859985944) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 1080977167783411764) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 891817740988891178) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740061028098951421956) (lf 3162439) (lf 7231952432688632627242) (lf 9740061028098951421956)) (node (lf 7315234829) (lf 16643981336) (lf 7315234829) (lf 7315234829)) (node (lf 133605092909203) (lf 15033172052) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 1062957277017636932) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187981) (lf 3457393) (lf 9002983993249698086980) (lf 1187981)) (node (lf 7010591510958326464662) (lf 360488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569931) (lf 1004396184519131144) (lf 14698569931) (lf 14698569931)) (node (lf 136905775554793) (lf 6272523563778688778248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 11678277678) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 102260219002924) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1099000914021089292) (lf 1990819) (lf 1990819)) (node (lf 1007711) (lf 6567707499954620760076) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335435) (lf 3473695) (lf 7969876226739257507860) (lf 1335435)) (node (lf 6778429481) (lf 117653515862040) (lf 6778429481) (lf 6778429481)) (node (lf 1941709) (lf 8265006136212335362102) (lf 1941709) (lf 1941709)) (node (lf 68726792233005) (lf 882810542271004722) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 3490127) (lf 7453367409167124955186) (lf 13624254603)) (node (lf 12953444497) (lf 138546787287064) (lf 12953444497) (lf 12953444497)) (node (lf 12544308436063486623812) (lf 138554572243056) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 1062958376529264710) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 3375485) (lf 9003056054142271029322) (lf 14161191059)) (node (lf 35737953542185) (lf 864791188308672552) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980385997) (lf 945830694914506760) (lf 16980385997) (lf 16980385997)) (node (lf 9445854497302812360920) (lf 7969660047360073564168) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1279038238836817932) (lf 1335380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 680003) (lf 963883575726948396) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 891794096455729172) (lf 15638241477) (lf 15638241477)) (node (lf 1958079) (lf 7231889365801174908940) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 8707809040083765051412) (lf 10000343173)) (node (lf 819750800901554310) (lf 100059182432280) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714383) (lf 119859653066816) (lf 16040714383) (lf 16040714383)) (node (lf 7449960495) (lf 1099000916571226162) (lf 7449960495) (lf 7449960495))) (node (node (lf 112710479126669) (lf 3342681) (lf 9003056040948131495986) (lf 112710479126669)) (node (lf 63225878470707) (lf 837755296490618908) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191327264458147414166) (lf 8265123242996786741326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136355885498596) (lf 1098989372571549770) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 83418980840616371454885892) (lf 10939924496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16644571321) (lf 16643981352) (lf 16644571321) (lf 16644571321)) (node (lf 1827031) (lf 666609717040283660) (lf 1827031) (lf 1827031)) (node (lf 16846315739) (lf 7453286321284087955464) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286293) (lf 7084252365015470014480) (lf 1286293) (lf 1286293)) (node (lf 1026932878448541828) (lf 136351119769646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 1062930883168428052) (lf 16040911015) (lf 16040911015)) (node (lf 17249050817) (lf 8707745985290935238668) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 8707691956389057855526) (lf 10134560903)) (node (lf 32438747504683) (lf 1116992771199516696) (lf 32438747504683) (lf 32438747504683)) (node (lf 131956429406352) (lf 13690896460) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132323242088) (lf 1099000916973879352) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3260771) (lf 8707809059874974351416) (lf 7600842263877932630150)) (node (lf 7852204085) (lf 113260167282716) (lf 7852204085) (lf 7852204085)) (node (lf 12691792317210438565912) (lf 9298276037806919712880) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577781943) (lf 1062968272133914712) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 95662008287276) (lf 14429642887) (lf 14429642887)) (node (lf 12953542813) (lf 95661001654316) (lf 12953542813) (lf 12953542813)) (node (lf 942183) (lf 909832137485139980) (lf 942183) (lf 942183)) (node (lf 2072827) (lf 7453376393276635529224) (lf 2072827) (lf 2072827))) (node (node (lf 1564833) (lf 981863889644191760) (lf 1564833) (lf 1564833)) (node (lf 58829979623499) (lf 105558753935412) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 1004421475300212774) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 9003056020057410568204) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 8560090972305744085012) (lf 155655)) (node (lf 6509830161) (lf 918820090991050776) (lf 6509830161) (lf 6509830161)) (node (lf 13758980293) (lf 131948912214068) (lf 13758980293) (lf 13758980293)) (node (lf 16846250187) (lf 972870984376451114) (lf 16846250187) (lf 16846250187))) (node (node (lf 9195012228) (lf 3293511) (lf 8707746001783609655338) (lf 9195012228)) (node (lf 61026049810471) (lf 981896874993221656) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 119861129461846) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332435) (lf 1098986069003329604) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 3178869) (lf 8560199086184591867974) (lf 1204243)) (node (lf 9076653868811560468630) (lf 123151745122344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698504347) (lf 828737104602660872) (lf 14698504347) (lf 14698504347)) (node (lf 136905775456441) (lf 7453115184498247565320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 123156241842228) (lf 12550643867) (lf 12550643867)) (node (lf 1441187619047669792) (lf 13690830892) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315726437) (lf 860280997248581652) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 7453151215494289850380) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3195173) (lf 7453376399873705295892) (lf 1089541)) (node (lf 1315106070263562244) (lf 138546786926616) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 13758931085) (lf 123157516910646) (lf 13758931085) (lf 13758931085)) (node (lf 110016824881924623630434348) (lf 1004411580500721714) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624369291) (lf 3227987) (lf 9002893911361545863218) (lf 13624369291)) (node (lf 12886327440) (lf 1135024762163740696) (lf 12886327440) (lf 12886327440)) (node (lf 103366625961301253300994070) (lf 981896874993287244) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867061) (lf 1098987173548294214) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 3473789) (lf 9003074072938827055186) (lf 14161240211)) (node (lf 66524279119913) (lf 102260219002920) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553499271372) (lf 1004421473286946824) (lf 138553499271372) (lf 138553499271372)) (node (lf 9445854497302006923448) (lf 6272640657369000624136) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361557) (lf 1117005968225271886) (lf 10537361557) (lf 10537361557)) (node (lf 1728707) (lf 136347495596076) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 1004413777510744084) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067569) (lf 9002776796880513089548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 9002983966861419020308) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 5637570584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214353) (lf 138551351017536) (lf 13893214353) (lf 13893214353)) (node (lf 16175194319) (lf 891813887665029176) (lf 16175194319) (lf 16175194319))) (node (node (lf 918820095555379338) (lf 3490139) (lf 7969876246530466807864) (lf 918820095555379338)) (node (lf 102816619585683) (lf 85767544537116) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 1117012562409111636) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 1004421478253002834) (lf 8121147507) (lf 8121147507))) (node (node (lf 10000416900) (lf 123156241842200) (lf 10000416900) (lf 10000416900)) (node (lf 11585104751532957843482) (lf 1117004865827602472) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457315872) (lf 860280996711710732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2072701) (lf 7305739390291907379208) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 79168327188496) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 864791188308672564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 860280998456541222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952545) (lf 9002902897670079692812) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 9002893904764476096550) (lf 13355835527)) (node (lf 10994736874783114616842) (lf 963875879145439256) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 63227757764691) (lf 131955086458956) (lf 63227757764691) (lf 63227757764691)) (node (lf 1657395039200706664) (lf 909834889686761540) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 3211625) (lf 9002983986652628320312) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 123155772080156) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930391) (lf 107764958093380) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440295481) (lf 1099000919121363032) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 48929945346069) (lf 102265520603180) (lf 48929945346069) (lf 48929945346069)) (node (lf 12886425756) (lf 963865983540641836) (lf 12886425756) (lf 12886425756)) (node (lf 1892581) (lf 1004418175020449804) (lf 1892581) (lf 1892581)) (node (lf 17249050861) (lf 7969903241739952013320) (lf 17249050861) (lf 17249050861))) (node (node (lf 1564827) (lf 105562780467216) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385855918146) (lf 13690830900) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355549880550) (lf 1062954526560845862) (lf 136355549880550) (lf 136355549880550)) (node (lf 3211529) (lf 7453232284685629177876) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 7453313349478921994260) (lf 1138821)) (node (lf 15100813469) (lf 1116978477548142616) (lf 15100813469) (lf 15100813469)) (node (lf 13758980293) (lf 1135026961187029044) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 1062954526829281322) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3260747) (lf 9003056036550084984874) (lf 1812045835)) (node (lf 11745452199) (lf 113255335444504) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 138552827412566) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 1004413780866187334) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 3277175) (lf 8707908146763358076998) (lf 5570207763)) (node (lf 31339772813337) (lf 11677319208) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407790235) (lf 1004410478170505224) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283577) (lf 9002641686692668473352) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8043618171440365453450) (lf 864793393975787578) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581241) (lf 14630469676) (lf 1581241) (lf 1581241)) (node (lf 7852630117) (lf 1004400583371014164) (lf 7852630117) (lf 7852630117)) (node (lf 2105535) (lf 8707529812508821061644) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 9002902902068126203924) (lf 4630585349)) (node (lf 56628003282983) (lf 360472) (lf 56628003282983) (lf 56628003282983)) (node (lf 43435743043599) (lf 112162668904506) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416036) (lf 1004421476105519154) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957921293) (lf 3490133) (lf 7748542335944778924082) (lf 24740957921293)) (node (lf 131954281660560) (lf 1135039055815114776) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415315) (lf 8265105227498765598796) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187077582389300) (lf 972888583004946506) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801122323) (lf 3383707) (lf 9003074085033454960744) (lf 46732801122323)) (node (lf 66524816023577) (lf 1135012667535654952) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553499156636) (lf 1062954524547579912) (lf 138553499156636) (lf 138553499156636)) (node (lf 8389615707) (lf 8560036922513145774088) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 79168327057424) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 1117015860944044076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 972882532805312532) (lf 7047274567) (lf 7047274567)) (node (lf 8658034785) (lf 7453313345080875483148) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1543577607) (lf 3326259) (lf 6789167522324991524902) (lf 1543577607)) (node (lf 31338833174537) (lf 136347495333912) (lf 31338833174537) (lf 31338833174537)) (node (lf 16175079629) (lf 9298077853035035983936) (lf 16175079629) (lf 16175079629)) (node (lf 16040911055) (lf 972882535221231672) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3408225) (lf 7969885253729721565240) (lf 3154255887)) (node (lf 1089973376418857106) (lf 1134992876326256668) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769431) (lf 8265123247394833252438) (lf 66526963769431) (lf 66526963769431)) (node (lf 113038991888536552793096246) (lf 1062964973599031378) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3691192343) (lf 10939105320) (lf 3691192343) (lf 3691192343)) (node (lf 12550758555) (lf 136347495596072) (lf 12550758555) (lf 12550758555)) (node (lf 1843417) (lf 860288693293219852) (lf 1843417) (lf 1843417)) (node (lf 1711438235534573676) (lf 8560117987306438590472) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 778267) (lf 9664036880) (lf 778267) (lf 778267)) (node (lf 1035945575865442498) (lf 1080963973643681844) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500754985) (lf 1004403883113906214) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162371) (lf 7969939272735994298380) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3522881) (lf 8560262118987189125158) (lf 1122313)) (node (lf 837765199679471754) (lf 1135012667535654936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63227757748243) (lf 117661569302606) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175177961) (lf 945863680263340100) (lf 16175177961) (lf 16175177961))) (node (node (lf 79724190736521) (lf 3178861) (lf 7969903274725300846660) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 8043708243428550230044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16644776150) (lf 1004379691844468744) (lf 16644776150) (lf 16644776150)) (node (lf 66528305946681) (lf 1099005865245966440) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48930482233353) (lf 1597484) (lf 48930482233353) (lf 48930482233353)) (node (lf 16912957596) (lf 105557411659820) (lf 16912957596) (lf 16912957596)) (node (lf 1876131) (lf 1044912086343737356) (lf 1876131) (lf 1876131)) (node (lf 2072821) (lf 8560262102494514708488) (lf 2072821) (lf 2072821))) (node (node (lf 1826967) (lf 9664364560) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 15033172020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 1098969576328912934) (lf 7315742795) (lf 7315742795)) (node (lf 3178765) (lf 9002758786880050085908) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 8707691946493453205524) (lf 1204359)) (node (lf 1400995) (lf 105557411561496) (lf 1400995) (lf 1400995)) (node (lf 130305886871693) (lf 105565330604086) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662957) (lf 1099000916034355242) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5033287691) (lf 3457357) (lf 8560118010396182773810) (lf 5033287691)) (node (lf 16040452263) (lf 119852807913496) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610181) (lf 131956428636256) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 972886377539240006) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 8560262138778398425162) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 5637570600) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101288605) (lf 909832137216704520) (lf 15101288605) (lf 15101288605)) (node (lf 141303956185305) (lf 6789068426640514777096) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10477894764999764770828) (lf 12886237248) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953526433) (lf 16912449580) (lf 12953526433) (lf 12953526433)) (node (lf 958565) (lf 882810540257738772) (lf 958565) (lf 958565)) (node (lf 2023663) (lf 8560036924712169029644) (lf 2023663) (lf 2023663)))) (node (node (node (lf 172037) (lf 3326247) (lf 8707773011286746021908) (lf 172037)) (node (lf 10847144912193109426215) (lf 123151745122328) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16040714443) (lf 112163071557696) (lf 16040714443) (lf 16040714443)) (node (lf 1135039063399366860) (lf 1062972119552196658) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 80999653353768227677749252) (lf 3178841) (lf 7969939293626715226162) (lf 80999653353768227677749252)) (node (lf 63225610018867) (lf 85765396987932) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164807) (lf 9150593979034708475980) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 1044946171204460618) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 14362001448) (lf 136352328261814) (lf 136352328261814)) (node (lf 778327) (lf 1098983321566609416) (lf 778327) (lf 778327)) (node (lf 16980599027) (lf 8707628889501600137224) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805813389) (lf 963849490866044944) (lf 10805813389) (lf 10805813389)) (node (lf 125358017388738) (lf 112161863598126) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577798375) (lf 1044916484390510612) (lf 16577798375) (lf 16577798375)) (node (lf 8657838145) (lf 9002839847275296391180) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 9002812839971183280166) (lf 4764852231)) (node (lf 7046897705) (lf 100061195714584) (lf 7046897705) (lf 7046897705)) (node (lf 131956429406412) (lf 9150593972437638709312) (lf 131956429406412) (lf 131956429406412)) (node (lf 1974385) (lf 1044957721445335096) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 3514795) (lf 8560199078488010473528) (lf 11745239183)) (node (lf 3557187605) (lf 8265006121918684200988) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 9150593986731289870426) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130743) (lf 1099000918718709842) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 1597480) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 1117015860944044072) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 1004410478438940684) (lf 843877) (lf 843877)) (node (lf 16980599029) (lf 7969876220142187741192) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572614215221262) (lf 9664102416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1080966172666970164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 909818390569893926) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3252619) (lf 8560262104693537964044) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 9003056034351061729318) (lf 79790579942186610048679940)) (node (lf 8633913991695749628042) (lf 14362001432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 136353267253326) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952553) (lf 1004421477313478724) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 3285391) (lf 8707809066472044118084) (lf 9731940489)) (node (lf 101717107859607) (lf 3490021416) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 860278797419986952) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 1099008059235991647) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252196339615170568) (lf 119857706909740) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516155) (lf 864791188308672556) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1062954524816015372) (lf 1892515) (lf 1892515)) (node (lf 1056879) (lf 9003056017858387312648) (lf 1056879) (lf 1056879))) (node (node (lf 2214830105) (lf 136349106503696) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 112155823800372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266859) (lf 1004403883382341674) (lf 8255266859) (lf 8255266859)) (node (lf 3375377) (lf 8707628896098669903892) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 7453286327881157722132) (lf 90117)) (node (lf 4362346521) (lf 85765396856856) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710733) (lf 1135020364117164084) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 1004411579963850794) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174032212100) (lf 3211591) (lf 7969822195638356869162) (lf 79174032212100)) (node (lf 1351139264859291660) (lf 16912449560) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1089990970954113218) (lf 16107044948) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 1062957271447494724) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715081) (lf 3482023) (lf 8707908145663846449220) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 112155286667304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16846119123) (lf 860285394489851912) (lf 16846119123) (lf 16846119123)) (node (lf 136905775554777) (lf 6789032397843495747592) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3959644179) (lf 105564055535668) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 12885426220) (lf 1564855) (lf 1564855)) (node (lf 1597603) (lf 860278798225293332) (lf 1597603) (lf 1597603)) (node (lf 974959) (lf 6789068428839538032652) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3490079) (lf 8560172037099036901396) (lf 1597579)) (node (lf 6778429485) (lf 123151745089560) (lf 6778429485) (lf 6778429485)) (node (lf 1679501) (lf 8855301946572114755638) (lf 1679501) (lf 1679501)) (node (lf 110016824881924623630630988) (lf 882803389875388466) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 3539279) (lf 7748515314347014651954) (lf 11476787339)) (node (lf 16174817455) (lf 981902372551442456) (lf 16174817455) (lf 16174817455)) (node (lf 1761367) (lf 138555109113976) (lf 1761367) (lf 1761367)) (node (lf 66528306159701) (lf 1062958370959122502) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013723795) (lf 3391869) (lf 9003074068540780544074) (lf 12013723795)) (node (lf 35737953542169) (lf 12214255656) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101173917) (lf 1004418174752014344) (lf 15101173917) (lf 15101173917)) (node (lf 9445854497302812360888) (lf 8559955857719852957704) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1279039888305586188) (lf 16107462768) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1614019) (lf 981897974504865836) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1004411578487455764) (lf 16443613413) (lf 16443613413)) (node (lf 9445859000902036996286) (lf 7305676342096147333132) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 9002956945263654748180) (lf 13221568645)) (node (lf 1035927981531652258) (lf 105557411659800) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092016033906830) (lf 123158187999296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 882810542673657912) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 3359067) (lf 9003074055346641010738) (lf 702640716170477700)) (node (lf 11289668611578937106450) (lf 864776894657495068) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 9076798002144061571222) (lf 9298167932724164952142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138554908754148) (lf 1098989367538212938) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 927831143100301328) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 16912449576) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1004384090159480844) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 7748434226463977652232) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286285) (lf 85771570872336) (lf 1286285) (lf 1286285)) (node (lf 1630279) (lf 138550143057966) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1062972117538930708) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 9002893890470824935436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 9002839861568947552294) (lf 11208302727)) (node (lf 58827026571307) (lf 12885426200) (lf 58827026571307) (lf 58827026571307)) (node (lf 131956429389968) (lf 117661435084876) (lf 131956429389968) (lf 131956429389968)) (node (lf 1657386792662171752) (lf 891820491177246788) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 3309923) (lf 9002956965054864048184) (lf 1187857)) (node (lf 7852171285) (lf 10469670940) (lf 7852171285) (lf 7852171285)) (node (lf 103972048137830297584173080) (lf 105012488036360) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16577650871) (lf 1062968266563772504) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 10939170860) (lf 14429905047) (lf 14429905047)) (node (lf 16980123835) (lf 819750793317302316) (lf 16980123835) (lf 16980123835)) (node (lf 942187) (lf 909804096918732812) (lf 942187) (lf 942187)) (node (lf 141304224719085) (lf 8560181037701221892104) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826977) (lf 1080943082922737680) (lf 1826977) (lf 1826977)) (node (lf 50032947060747) (lf 1008911876090232884) (lf 50032947060747) (lf 50032947060747)) (node (lf 1117024664621465828) (lf 1044940128051331110) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326211) (lf 9003074034455920082956) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 8707664924895688933396) (lf 155659)) (node (lf 6510092321) (lf 85767544340504) (lf 6510092321) (lf 6510092321)) (node (lf 1679563) (lf 1008923970718318644) (lf 1679563) (lf 1679563)) (node (lf 16846250155) (lf 1004421475568648234) (lf 16846250155) (lf 16846250155))) (node (node (lf 9664798854) (lf 3342663) (lf 8707755008982864412714) (lf 9664798854)) (node (lf 11142328850567594852390) (lf 1008918473160097816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 123159664394326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 1099000917779185732) (lf 8255332403) (lf 8255332403))) (node (node (lf 1543675923) (lf 3277173) (lf 9002920943954426413126) (lf 1543675923)) (node (lf 1515577) (lf 131948911886376) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 1004403881100640264) (lf 16846119067) (lf 16846119067)) (node (lf 136905775325369) (lf 7969624018563054534664) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698127515) (lf 138546787147828) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253865320504) (lf 13825065004) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852597349) (lf 1004396185324437524) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 7748299120674179547148) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3227941) (lf 7969885233938512265236) (lf 872488965)) (node (lf 1315106070263595012) (lf 3490021400) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 130305886822541) (lf 136351656640566) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824868412175078228012) (lf 909832140035276850) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624500363) (lf 3277139) (lf 7453376416366379712562) (lf 13624500363)) (node (lf 16107700398) (lf 1008926169741606936) (lf 16107700398) (lf 16107700398)) (node (lf 103367511432038939215151126) (lf 1008918473160163404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305913909) (lf 1098987168514957382) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 3506557) (lf 8707908156658962727000) (lf 14161436819)) (node (lf 66524279119897) (lf 12885426216) (lf 66524279119897) (lf 66524279119897)) (node (lf 123159933714588) (lf 1044940126038065160) (lf 123159933714588) (lf 123159933714588)) (node (lf 9445854496202495295672) (lf 6789149491433807593480) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537361549) (lf 1135020366734786638) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 138546787287084) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 945860935041040404) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 8560090967907697573900) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 882786900221427845) (lf 3162419) (lf 8707908119275567382548) (lf 882786900221427845)) (node (lf 3825541159) (lf 117653515960344) (lf 3825541159) (lf 3825541159)) (node (lf 16175079631) (lf 8265060184905422045248) (lf 16175079631) (lf 16175079631)) (node (lf 16175194287) (lf 1004411580903374904) (lf 16175194287) (lf 16175194287))) (node (node (lf 918820095354028164) (lf 3539291) (lf 8560172056890246201400) (lf 918820095354028164)) (node (lf 837769598262853778) (lf 981870486713958428) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 1080987063388209236) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 1044950575089516626) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 89620667007004) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824107) (lf 1135019264605519912) (lf 12550824107) (lf 12550824107)) (node (lf 12987084341976450662432) (lf 765688908842614796) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025499227619436) (lf 7453313342881852227592) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 778273) (lf 819734300642836496) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 12214255668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 860285396503117862) (lf 1908841) (lf 1908841)) (node (lf 17248952513) (lf 7969903243938975268876) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 7969885243834116915238) (lf 11208417415)) (node (lf 10994736881380184383498) (lf 1008911876090232856) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 63228026200147) (lf 136353133035596) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194349) (lf 909834883244310596) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784716) (lf 3260777) (lf 8707908139066776682552) (lf 1224996691971784716)) (node (lf 31339772796951) (lf 131951865233436) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354476007638) (lf 127558314950719) (lf 136354476007638) (lf 136354476007638)) (node (lf 70926621122665) (lf 1062977068226936936) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31337759285257) (lf 105564055535660) (lf 31337759285257) (lf 31337759285257)) (node (lf 16913006778) (lf 1008901980485435436) (lf 16913006778) (lf 16913006778)) (node (lf 1925349) (lf 972882532268441612) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 8560199052099731406856) (lf 2105597) (lf 2105597))) (node (node (lf 1826971) (lf 8265006115321614434320) (lf 1826971) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 13825065012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880548) (lf 1062940778773078054) (lf 136355549880548) (lf 136355549880548)) (node (lf 3227913) (lf 7969741118750436147220) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 7748461254658811691028) (lf 1204357)) (node (lf 12953329809) (lf 2953117720) (lf 12953329809) (lf 12953329809)) (node (lf 112713566560397) (lf 1135030259721961524) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 1062942977796333610) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2885787659) (lf 3293515) (lf 9003074050948594499626) (lf 2885787659)) (node (lf 11745452175) (lf 963883575726948376) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158341) (lf 123159932829786) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 945864779774967878) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422773267) (lf 3375481) (lf 9003056051943247773766) (lf 3422773267)) (node (lf 66524279136309) (lf 105557411659816) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 891817738707189768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238745) (lf 6124985639985762959368) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1286173) (lf 927843788759089210) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 15033172012) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 860288693830090772) (lf 7315693637) (lf 7315693637)) (node (lf 2056439) (lf 9002677717688710758412) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 7748542319452104507412) (lf 1409392645)) (node (lf 56628540153895) (lf 112155286667288) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322920488879339945998) (lf 123157785346106) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1080994218402152652) (lf 1044940128856637490) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 42333143965709) (lf 3359063) (lf 7969903264829696196658) (lf 42333143965709)) (node (lf 16107700368) (lf 85765396955164) (lf 16107700368) (lf 16107700368)) (node (lf 119311441748119) (lf 9150548943038434689100) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434528969722038816768052) (lf 972888576562495562) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279021593) (lf 13690830888) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 1062924286098661384) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 8707610875103090622472) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805813397) (lf 864770297587499024) (lf 10805813397) (lf 10805813397)) (node (lf 11953940565910645915652) (lf 1135030259721961516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 972858889748545556) (lf 7047274535) (lf 7047274535)) (node (lf 8658034753) (lf 7969822179145682452492) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 8707628905994274553894) (lf 2617319431)) (node (lf 57728185999399) (lf 864791188308672536) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101173905) (lf 8855401031261475225664) (lf 15101173905) (lf 15101173905)) (node (lf 16040911023) (lf 972878680957845560) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3440993) (lf 8707755016679445807160) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 7084369465202851627036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348761) (lf 9150566962934502342742) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130803) (lf 1062964968028889170) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 105564055535656) (lf 5838675991) (lf 5838675991)) (node (lf 16845856939) (lf 1008923970718318632) (lf 16845856939) (lf 16845856939)) (node (lf 2105569) (lf 1004403881369075724) (lf 2105569) (lf 2105569)) (node (lf 1711436586065756268) (lf 8707691939896383438856) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 188431) (lf 79170474704912) (lf 188431) (lf 188431)) (node (lf 963883583311200390) (lf 1116992771199516724) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 882796792805621798) (lf 66528037642281) (lf 66528037642281)) (node (lf 3187075) (lf 8560235083095773691916) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 8707836071577133973542) (lf 13745036271623)) (node (lf 1053944579064422562) (lf 13690830872) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63228026183699) (lf 119860592590926) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175177961) (lf 1004418178778546244) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956877) (lf 3244397) (lf 8560199085085080240196) (lf 9731956877)) (node (lf 101717107957927) (lf 1080949679992766492) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007638) (lf 860268901815189512) (lf 136354476007638) (lf 136354476007638)) (node (lf 70926621024345) (lf 1099005860212703327) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 48932092846089) (lf 113260637044780) (lf 48932092846089) (lf 48932092846089)) (node (lf 16913006748) (lf 426028) (lf 16913006748) (lf 16913006748)) (node (lf 1925351) (lf 1044940126306500620) (lf 1925351) (lf 1925351)) (node (lf 2072813) (lf 8707836055084459556872) (lf 2072813) (lf 2072813))) (node (node (lf 1564815) (lf 117657408552976) (lf 1564815) (lf 1564815)) (node (lf 8634058124478226456770) (lf 16107044916) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742763) (lf 1099000915765919782) (lf 7315742763) (lf 7315742763)) (node (lf 3244301) (lf 6567806583544469602324) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 9002839851673342902292) (lf 1335431)) (node (lf 1466531) (lf 327704) (lf 1466531) (lf 1466531)) (node (lf 1679557) (lf 7527136373262611120182) (lf 1679557) (lf 1679557)) (node (lf 68727060930637) (lf 860288695843356722) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885902347) (lf 3539277) (lf 8707691962986127622194) (lf 2885902347)) (node (lf 131403384971431) (lf 123151745450008) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 136354475212896) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315731) (lf 1004421477447696454) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 3539321) (lf 8707836091368343273546) (lf 10134659219)) (node (lf 31339772715033) (lf 123151745187880) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980336845) (lf 909801897895477256) (lf 16980336845) (lf 16980336845)) (node (lf 141303956185273) (lf 7231790284410349322248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10477894764999764770828) (lf 927847087293972544) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 565315) (lf 112155823800364) (lf 565315) (lf 565315)) (node (lf 827461) (lf 882786897200971796) (lf 827461) (lf 827461)) (node (lf 2023647) (lf 8707610877302113878028) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 9002920916466635718676) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 136347495268376) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893197967) (lf 113262583201856) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 1098976173398417458) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 3211609) (lf 8560235103986494619698) (lf 81000833945388945089052676)) (node (lf 32439150206995) (lf 10469343260) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116164759) (lf 9298167931624653324364) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 1044957722653294666) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83417800140907063963435012) (lf 10939293740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 14630469672) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 1098953083654496264) (lf 778319) (lf 778319)) (node (lf 16980599019) (lf 9002776794681489833992) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319069) (lf 1008885487810838544) (lf 1319069) (lf 1319069)) (node (lf 112163408068740) (lf 113261375242286) (lf 112163408068740) (lf 112163408068740)) (node (lf 15638257863) (lf 1044957719029415956) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 7748515293456293724172) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 7231952430489609371686) (lf 4764917767)) (node (lf 7046766601) (lf 963870381587218456) (lf 7046766601) (lf 7046766601)) (node (lf 123159128408208) (lf 9150666030031676768320) (lf 123159128408208) (lf 123159128408208)) (node (lf 62129856946281) (lf 1062954527768805432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 3539297) (lf 8707773031077955321912) (lf 13892722831)) (node (lf 7852171315) (lf 8855301932278463594524) (lf 7852171315) (lf 7852171315)) (node (lf 66526426865689) (lf 9150666047623862812768) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577880279) (lf 1044953873624399960) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 119857706909736) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 1135030259721961512) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 891817738975625228) (lf 876645) (lf 876645)) (node (lf 16980599029) (lf 8560172030501967134728) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319067) (lf 918813493921480720) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1135009369000722484) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 1004413778718703654) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260675) (lf 8707836057283482812428) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9739988966106397196292) (lf 3260741) (lf 9003074048749571244070) (lf 9739988966106397196292)) (node (lf 3020251149) (lf 14630469656) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020455122562727954) (lf 138552290541646) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974505) (lf 1044942878508122180) (lf 1974505) (lf 1974505))) (node (node (lf 9731940489) (lf 3375473) (lf 9002956971651933814852) (lf 9731940489)) (node (lf 135802102669479) (lf 100059182366760) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 747672311309844488) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643491687329514818043960) (lf 1099008066416705644) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252200188107210760) (lf 123156241842220) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516151) (lf 12214255660) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1062926485121916940) (lf 1990891) (lf 1990891)) (node (lf 1056863) (lf 9003074032256896827400) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 138548129792016) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 1008918473160097844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 882810541734133802) (lf 7181262891) (lf 7181262891)) (node (lf 3408145) (lf 9002776801278559600660) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3391763) (lf 7748434233061047418900) (lf 155653)) (node (lf 6509830169) (lf 864776894657298456) (lf 6509830169) (lf 6509830169)) (node (lf 59928551661581) (lf 117653516222516) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 945860936517435434) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174032212100) (lf 3227975) (lf 8560118005998136262698) (lf 79174032212100)) (node (lf 1433647) (lf 112155823800344) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 16643981396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896979) (lf 1062972120760156228) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187977) (lf 3506545) (lf 9003056050843736145988) (lf 1187977)) (node (lf 9076653869361651925142) (lf 5637505064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569883) (lf 1004400582565707784) (lf 14698569883) (lf 14698569883)) (node (lf 136905775554745) (lf 7231754255613330292744) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107389979) (lf 1597492) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 918839882200645676) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 747678908379611156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 909407) (lf 7231790286609372577804) (lf 909407) (lf 909407)))) (node (node (node (lf 1335443) (lf 3522847) (lf 8707745989688981749780) (lf 1335443)) (node (lf 1315079681447624708) (lf 131948911853592) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 15906480269) (lf 9150449851752004452406) (lf 15906480269) (lf 15906480269)) (node (lf 110016824881924623630630956) (lf 1004410480989077554) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3162451) (lf 7969876243231931924530) (lf 13624270987)) (node (lf 16174669969) (lf 1008923970718318616) (lf 16174669969) (lf 16174669969)) (node (lf 48934106587207) (lf 927853679062138956) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329415221) (lf 1062972120894373958) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161207443) (lf 3416479) (lf 8707836095766389784658) (lf 14161207443)) (node (lf 66524816023605) (lf 918834384642424872) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980385949) (lf 972882532000006152) (lf 16980385949) (lf 16980385949)) (node (lf 9445854497302812229816) (lf 8707529810309797806088) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86322065875085) (lf 981897979403911246) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 117653516222508) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 909832138022010900) (lf 15906676933) (lf 15906676933)) (node (lf 2105473) (lf 7969759128750899150860) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 8560262109091584475156) (lf 10000375941)) (node (lf 1035923583015338118) (lf 426008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101190349) (lf 131954281152576) (lf 15101190349) (lf 15101190349)) (node (lf 16175194347) (lf 882806688410271800) (lf 16175194347) (lf 16175194347))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 7453367412465659838520) (lf 7526974222789667537028)) (node (lf 11289920813158069854226) (lf 10469408796) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9076798002144061472918) (lf 981902372551442516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138555110105316) (lf 1099000918181838922) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 85771907383428) (lf 10939105304) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 1008918473160097832) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 860278797688422412) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 9002812823478508863496) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 702640712344371216) (lf 270363) (lf 270363)) (node (lf 12027736550504854511682) (lf 9150512897748741242926) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 1098983322371915796) (lf 16577781927) (lf 16577781927)) (node (lf 17249018081) (lf 8560181039900245147660) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 7969876236634862157862) (lf 13355786375)) (node (lf 32438747488267) (lf 918839882200645656) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 119860458373196) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723052) (lf 891820484734795844) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9346855575561) (lf 3342691) (lf 8560262128882793775160) (lf 9346855575561)) (node (lf 11363716797751741530132) (lf 117658213859356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691900403601495457816) (lf 105012756471820) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2039929) (lf 1062972122102333528) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 4496719916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980074653) (lf 837765192095219756) (lf 16980074653) (lf 16980074653)) (node (lf 942147) (lf 945860934504169484) (lf 942147) (lf 942147)) (node (lf 17249050869) (lf 8707754990291166740488) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269911) (lf 1134986279256490000) (lf 1269911) (lf 1269911)) (node (lf 50033081278475) (lf 1080969471201902644) (lf 50033081278475) (lf 50033081278475)) (node (lf 131957033582820) (lf 1044926379995160614) (lf 131957033582820) (lf 131957033582820)) (node (lf 3350935) (lf 6789149498030877360148) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518817189505810874372) (lf 3375385) (lf 9002812830075578630164) (lf 9518817189505810874372)) (node (lf 10805813393) (lf 1008892084880637976) (lf 10805813393) (lf 10805813393)) (node (lf 15906480331) (lf 1008926169741606964) (lf 15906480331) (lf 15906480331)) (node (lf 15772246187) (lf 1044940128319766570) (lf 15772246187) (lf 15772246187))) (node (node (lf 9664798852) (lf 3162443) (lf 8707836073776157229098) (lf 9664798852)) (node (lf 11142328850567594852366) (lf 1117004865827602456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369477) (lf 131955757547606) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 909835989198389318) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 3309941) (lf 8560262136579375169606) (lf 1812111379)) (node (lf 35737953558581) (lf 136347495268392) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 882810539452432392) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 8559919828922833928200) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 837769597188259894) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 688172) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 801722101760671764) (lf 7047258181) (lf 7047258181)) (node (lf 2105583) (lf 7969660049559096819724) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 8560181044298291658772) (lf 1409359877)) (node (lf 1368103) (lf 100059182366744) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 8265060179407863906358) (lf 15906480269) (lf 15906480269)) (node (lf 110016824881924623227781164) (lf 1004418177570586674) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 7748524321546269409330) (lf 7453250302387237781643)) (node (lf 16107552912) (lf 1135026961187029016) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215052822) (lf 1080976068271833164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329169461) (lf 1099000917913403462) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 3539325) (lf 9003056061838852423768) (lf 1220629)) (node (lf 35737953443865) (lf 918839882200645672) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553499271324) (lf 1044909887320743944) (lf 138553499271324) (lf 138553499271324)) (node (lf 2056315) (lf 7231871349203642138632) (lf 2056315) (lf 2056315))) (node (node (lf 10537361549) (lf 702640708586242064) (lf 10537361549) (lf 10537361549)) (node (lf 11953940565911115702338) (lf 1008923970718318636) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449944167) (lf 945837291984273428) (lf 7449944167) (lf 7449944167)) (node (lf 8658067521) (lf 9002812825677532119052) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3277107) (lf 9003056024455457079316) (lf 1105927)) (node (lf 2751782921) (lf 123151745187864) (lf 2751782921) (lf 2751782921)) (node (lf 15101190289) (lf 8855355995265201438784) (lf 15101190289) (lf 15101190289)) (node (lf 16040943823) (lf 1004413779926663224) (lf 16040943823) (lf 16040943823))) (node (node (lf 918820095555379332) (lf 3318163) (lf 8707746009480191049784) (lf 918820095555379332)) (node (lf 1089973376620322978) (lf 1008892084880834588) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882133) (lf 1135030259721961556) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 1044950569250971730) (lf 8121147447) (lf 8121147447))) (node (node (lf 10470203524) (lf 85766403620892) (lf 10470203524) (lf 10470203524)) (node (lf 12550824091) (lf 117653516222504) (lf 12550824091) (lf 12550824091)) (node (lf 1585337444088922144) (lf 860285394758287372) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 14020102025499227619436) (lf 7748461248061741924360) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 221207) (lf 864770297587630096) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 100061195714612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 1004400584578973734) (lf 66528037642343) (lf 66528037642343)) (node (lf 17248821441) (lf 8560199054298754662412) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 8560199068592405823526) (lf 13355901063)) (node (lf 102816082649227) (lf 1080969471201902616) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033483997203) (lf 138552156323916) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194345) (lf 1004413780731969604) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971784712) (lf 3309929) (lf 9003056044246666379320) (lf 1224996691971784712)) (node (lf 65424633258007) (lf 136349911810076) (lf 65424633258007) (lf 65424633258007)) (node (lf 15034163414) (lf 860264503768612872) (lf 15034163414) (lf 15034163414)) (node (lf 66528306077785) (lf 1062977062656868447) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945329673) (lf 105557613084716) (lf 48929945329673) (lf 48929945329673)) (node (lf 138551351525532) (lf 100059182432300) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990885) (lf 972854491702034444) (lf 1990885) (lf 1990885)) (node (lf 16980549869) (lf 8707773004689676255240) (lf 16980549869) (lf 16980549869))) (node (node (lf 1237135) (lf 112159850332176) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 688180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 1062972118746890278) (lf 1925227) (lf 1925227)) (node (lf 3293449) (lf 8560036929110215540756) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 7969822183543728963604) (lf 1335429)) (node (lf 15100813457) (lf 3489988632) (lf 15100813457) (lf 15100813457)) (node (lf 15906480331) (lf 1135039055815114804) (lf 15906480331) (lf 15906480331)) (node (lf 62129722712109) (lf 1062972119015325738) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5033271307) (lf 3342667) (lf 7231952437086679138354) (lf 5033271307)) (node (lf 16040452267) (lf 1135020364117164056) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 131956025983066) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 1004418178912763974) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 3424633) (lf 9003074066341757288518) (lf 5570256915)) (node (lf 35737953558569) (lf 426024) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101288653) (lf 891787499385962504) (lf 15101288653) (lf 15101288653)) (node (lf 136905641238713) (lf 6272559592575707807752) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 963872585778118714) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581217) (lf 16107044908) (lf 1581217) (lf 1581217)) (node (lf 893029) (lf 828743701672427540) (lf 893029) (lf 893029)) (node (lf 2056431) (lf 6272640659568023879692) (lf 2056431) (lf 2056431)))) (node (node (node (lf 106501) (lf 3211559) (lf 7969903248337021779988) (lf 106501)) (node (lf 30239724199943) (lf 5637505048) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339913230) (lf 131953878499386) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135039063399416012) (lf 1044957721042681906) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 42334217707533) (lf 3490135) (lf 8560199075189475590194) (lf 42334217707533)) (node (lf 1466419) (lf 10469310492) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8265123241897275113548) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676543674628493180980) (lf 1004421477716131914) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46731190542357) (lf 3473791) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184567) (lf 13825065000) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 1062972116733624328) (lf 794719) (lf 794719)) (node (lf 8255332443) (lf 9002758780282980319240) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805813397) (lf 9663873040) (lf 10805813397) (lf 10805813397)) (node (lf 97926681115943859833552900) (lf 819750793317351470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1004421474092253204) (lf 6912794663) (lf 6912794663)) (node (lf 8657969249) (lf 8560117989505461846028) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 6789203551122010554406) (lf 4764803079)) (node (lf 57727112241161) (lf 12214255640) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174915729) (lf 8855419045659984740416) (lf 16174915729) (lf 16174915729)) (node (lf 16040714415) (lf 1004421476508172344) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3473761) (lf 9002902921859335503928) (lf 5301723143)) (node (lf 3825639475) (lf 105563585773596) (lf 3825639475) (lf 3825639475)) (node (lf 66526426882073) (lf 9150593984532266614870) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 1062972121699680338) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 1335336) (lf 3691175955) (lf 3691175955)) (node (lf 16845856923) (lf 1117010363385823272) (lf 16845856923) (lf 16845856923)) (node (lf 1843361) (lf 882810539720867852) (lf 1843361) (lf 1843361)) (node (lf 1711438235534524524) (lf 9002839845076273135624) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 516119) (lf 783705503489703952) (lf 516119) (lf 516119)) (node (lf 1035941177349128326) (lf 12482723892) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044900) (lf 1004410480183771174) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195139) (lf 8707809035685718540300) (lf 3195139) (lf 3195139)))) (node (node (node (lf 22541666164743) (lf 3178821) (lf 9002983976757023670310) (lf 22541666164743)) (node (lf 1053937981793255562) (lf 13825064984) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222141603906) (lf 123159127523406) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952557) (lf 972885284470063172) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187983) (lf 3309933) (lf 9002920942854914785348) (lf 1187983)) (node (lf 101717107957911) (lf 8265123215508996046876) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644833497) (lf 666607518017028104) (lf 16644833497) (lf 16644833497)) (node (lf 66527500640313) (lf 1099005867393450088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84626873552489231146975240) (lf 10939433004) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564735) (lf 5637570604) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1044912086343999500) (lf 1990887) (lf 1990887)) (node (lf 1056891) (lf 9002983960264349253640) (lf 1056891) (lf 1056891))) (node (node (lf 1826959) (lf 119856431841296) (lf 1826959) (lf 1826959)) (node (lf 8043708269824413548682) (lf 16643981364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960491) (lf 860285396771553322) (lf 7449960491) (lf 7449960491)) (node (lf 3293453) (lf 6789167512429386874900) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 7453367392674450538516) (lf 1597575)) (node (lf 3557138473) (lf 112155286634520) (lf 3557138473) (lf 3557138473)) (node (lf 15906480325) (lf 864791189650931766) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 1004403883919212594) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3359055) (lf 9002839868166017318962) (lf 5033517067)) (node (lf 131403384938639) (lf 131948912214040) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 138553498501216) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315699) (lf 1044943978019749958) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 3187075) (lf 9002983996548232970314) (lf 10403094675)) (node (lf 66524279136297) (lf 131948911951912) (lf 66524279136297) (lf 66524279136297)) (node (lf 14698520733) (lf 1004413776705437704) (lf 14698520733) (lf 14698520733)) (node (lf 141303956054201) (lf 7305577260705321746440) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1279039888305635348) (lf 1008911880586788928) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 581699) (lf 1008918473160097836) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1004410478975811604) (lf 15906709733) (lf 15906709733)) (node (lf 2023615) (lf 9002758782482003574796) (lf 2023615) (lf 2023615)))) (node (node (node (lf 565253) (lf 3309867) (lf 7969939277134040809492) (lf 565253)) (node (lf 10847144912192706764806) (lf 11677319192) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16040714439) (lf 12885590080) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 1098983324385181746) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 9002956961756329164850) (lf 81000834017446539126980612)) (node (lf 63225878454323) (lf 85767544471580) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116066455) (lf 981897974504915022) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 1062960575552520266) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980732527781374738436) (lf 89619861667856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 15033172008) (lf 16644513974) (lf 16644513974)) (node (lf 1843423) (lf 1099000913752653832) (lf 1843423) (lf 1843423)) (node (lf 16980599003) (lf 6789203534629336137736) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312397) (lf 702640709391581200) (lf 10537312397) (lf 10537312397)) (node (lf 1026932878448541828) (lf 123156980039726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 1062930883168165908) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 7969876222341210996748) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 7969822193439333613606) (lf 4765048839)) (node (lf 57728185999369) (lf 1008906378532012056) (lf 57728185999369) (lf 57728185999369)) (node (lf 131955221430416) (lf 9298239982621621616704) (lf 131955221430416) (lf 131955221430416)) (node (lf 70926084186217) (lf 1062972119954849848) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222795) (lf 3162467) (lf 9002920936257845018680) (lf 11745222795)) (node (lf 64324987412501) (lf 9150449837458353291292) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769369) (lf 9298240000213807661152) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577880247) (lf 1044953867785855064) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 123156241842216) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 1117024657037197352) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 891789698409218060) (lf 942181) (lf 942181)) (node (lf 16980599021) (lf 8707745983091911983112) (lf 16980599021) (lf 16980599021))) (node (node (lf 1319063) (lf 927820693310439440) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 12885426228) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044840) (lf 1004418176765280294) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3285391) (lf 9002983962463372509196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 3293509) (lf 7231925411090868355114) (lf 9740061023700435124228)) (node (lf 7315234859) (lf 15033171992) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222074355730) (lf 14362001492) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2105585) (lf 1044942872669577284) (lf 2105585) (lf 2105585))) (node (node (lf 10805715085) (lf 3408241) (lf 8560262135479863541828) (lf 10805715085)) (node (lf 135802102669463) (lf 102258474057768) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844703002650) (lf 1004393985495842824) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 113643749955258445145505848) (lf 5460866824533992112136) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107194376) (lf 131952334995500) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516143) (lf 963870381587218476) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1098983321835044876) (lf 1925283) (lf 1925283)) (node (lf 1007735) (lf 6124985642184786214924) (lf 1007735) (lf 1007735))) (node (node (lf 4362346525) (lf 918813494458548240) (lf 4362346525) (lf 4362346525)) (node (lf 1679437) (lf 1080976068271767604) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 882798991828877354) (lf 16040960235) (lf 16040960235)) (node (lf 3440913) (lf 6789203541226405904404) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 7969795161945964691476) (lf 90119)) (node (lf 4362346513) (lf 10469212184) (lf 4362346513) (lf 4362346513)) (node (lf 1495254455082893380) (lf 123151745450036) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040943787) (lf 972882534281707562) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174032212100) (lf 3260743) (lf 8707691958588081111082) (lf 79174032212100)) (node (lf 25841409253391) (lf 963882476215304216) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 16912449620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896947) (lf 1098986074036666436) (lf 7986896947) (lf 7986896947))) (node (node (lf 1319057) (lf 3539313) (lf 9003074065242245660740) (lf 1319057)) (node (lf 9076653869361651826838) (lf 119852807585832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16846119115) (lf 860288693024784392) (lf 16846119115) (lf 16846119115)) (node (lf 136905775456473) (lf 7305541231908302716936) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537361555) (lf 113260637044788) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 1116998268757737516) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1004393986301149204) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 7305577262904345001996) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 9002893894868871446548) (lf 7158066364012550996100)) (node (lf 1315106069726691332) (lf 136347495235608) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 15906480325) (lf 117659958689846) (lf 15906480325) (lf 15906480325)) (node (lf 110016382146554406048989228) (lf 891817741525762098) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476885643) (lf 3195219) (lf 8560172053591711318066) (lf 11476885643)) (node (lf 16174817425) (lf 1117010363385823256) (lf 16174817425) (lf 16174817425)) (node (lf 65426915254343) (lf 963882476215369804) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727597867093) (lf 1098987168514752575) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 3441021) (lf 9002984000946279481426) (lf 12013756563)) (node (lf 31339638497305) (lf 12482723880) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980222109) (lf 972852292678778888) (lf 16980222109) (lf 16980222109)) (node (lf 9187586568371679461560) (lf 9002677715489687502856) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361557) (lf 1008919577168183374) (lf 10537361557) (lf 10537361557)) (node (lf 1663171) (lf 123151745450028) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 909808494965243924) (lf 16443547845) (lf 16443547845)) (node (lf 8658067577) (lf 8560054939110678544396) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 8707836061681529323540) (lf 13221601413)) (node (lf 1035927981061849222) (lf 112155286732824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174932173) (lf 136352327729216) (lf 16174932173) (lf 16174932173)) (node (lf 16175194343) (lf 1004410481391730744) (lf 16175194343) (lf 16175194343))) (node (node (lf 918813498284261508) (lf 3440987) (lf 7748515317645549535288) (lf 918813498284261508)) (node (lf 11289920815357093109778) (lf 927827290380206108) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 9076798001593970114710) (lf 1008926169741606996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 972892974609006674) (lf 2023543) (lf 2023543))) (node (node (lf 10470203538) (lf 102265520603160) (lf 10470203538) (lf 10470203538)) (node (lf 11585104751532957909018) (lf 1080976068271767592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585337444088922200) (lf 1004393985764278284) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 9298289549712696230074) (lf 7231952413996934955016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 8264843985735028801552) (lf 270359) (lf 270359)) (node (lf 12027664488512300269574) (lf 837769590141796404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 1099000914557960212) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 8707754992490189996044) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 8707745999584586399782) (lf 11208351879)) (node (lf 58827831894059) (lf 105558753935384) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 123158993305676) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723048) (lf 1004411581708681284) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 18143082815497) (lf 3178857) (lf 8707836081472738623544) (lf 18143082815497)) (node (lf 1499191) (lf 119857237147676) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498008) (lf 122605479125012) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 66528440295513) (lf 1098997069152944216) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13745439023113) (lf 100066497314860) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123805) (lf 11677319212) (lf 16980123805) (lf 16980123805)) (node (lf 13060808272824844976194) (lf 945832893937762316) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050861) (lf 9002902895471056437256) (lf 17249050861) (lf 17249050861))) (node (node (lf 1269903) (lf 102264245534736) (lf 1269903) (lf 1269903)) (node (lf 58829174300683) (lf 1116998268757737524) (lf 58829174300683) (lf 58829174300683)) (node (lf 136355080093924) (lf 1044957720237375526) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178761) (lf 7231871355800711905300) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 7231952420594004721684) (lf 1106053)) (node (lf 12953329821) (lf 1080949679992307736) (lf 12953329821) (lf 12953329821)) (node (lf 13758980237) (lf 1080983764853276724) (lf 13758980237) (lf 13758980237)) (node (lf 9224444023324234301610) (lf 1044957720505810986) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3244363) (lf 8707908131370195288106) (lf 1138699)) (node (lf 11142328850567594819598) (lf 1135019264605519896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610195) (lf 136353804124246) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 909835982755938374) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 3252619) (lf 9002983994349209714758) (lf 3422724115)) (node (lf 31339772813353) (lf 138546786959400) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855771) (lf 882780300131205128) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283609) (lf 8707493781512778776584) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698373275) (lf 927841589735833654) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253865320480) (lf 14362001452) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 860261) (lf 801722103908155412) (lf 860261) (lf 860261)) (node (lf 2105567) (lf 8559955859918876213260) (lf 2105567) (lf 2105567)))) (node (node (node (lf 73733) (lf 3309861) (lf 8707754996888236507156) (lf 73733)) (node (lf 30239724216359) (lf 105557411594264) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 105565599039546) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 972882534818578482) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 3342675) (lf 9002902918560800620594) (lf 1155085)) (node (lf 131954281660560) (lf 1117015860944044056) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748167) (lf 1135019264605585484) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582389332) (lf 945866978798223434) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46730922074131) (lf 3359103) (lf 9003074076237361938520) (lf 46730922074131)) (node (lf 66524816023593) (lf 1008911876090232872) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553096503452) (lf 1044957718224109576) (lf 138553096503452) (lf 138553096503452)) (node (lf 8389615731) (lf 7969741112153366380552) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286299) (lf 79167521751056) (lf 1286299) (lf 1286299)) (node (lf 11953868503918561476612) (lf 1080987063388209196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986815079) (lf 1004418175557320724) (lf 7986815079) (lf 7986815079)) (node (lf 8658034801) (lf 7231952416195958210572) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1006706695) (lf 3309875) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 7046766631) (lf 131948911951896) (lf 7046766631) (lf 7046766631)) (node (lf 16174932113) (lf 9150503900445091135552) (lf 16174932113) (lf 16174932113)) (node (lf 16040943791) (lf 1004418177973239864) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3375457) (lf 9002893914660080746552) (lf 1171471)) (node (lf 1089971177395601554) (lf 1080949679992504348) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106603545) (lf 1135039055815114836) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 1044957723190165586) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 10940022812) (lf 1237015) (lf 1237015)) (node (lf 16845856947) (lf 123151745450024) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450662432) (lf 1004400582834143244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1711438235534573684) (lf 7969822176946659196936) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 221199) (lf 9664004112) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 1008906378532012084) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 860288695038050342) (lf 62129454243881) (lf 62129454243881)) (node (lf 9482761497348356702400) (lf 9002920912068589207564) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 8707773021182350671910) (lf 13356032135)) (node (lf 129204361715851) (lf 1116998268757737496) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026216531) (lf 13825114190) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974511) (lf 945863686705791044) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971768328) (lf 3342697) (lf 9003074058645175894072) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 918820091528314908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354476007638) (lf 630578720997998600) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306077753) (lf 1062977070374420584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846101) (lf 1335340) (lf 48932092846101) (lf 48932092846101)) (node (lf 138551351525532) (lf 102258474123308) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876163) (lf 1004421473555382284) (lf 1876163) (lf 1876163)) (node (lf 16980549869) (lf 9002920909869565952008) (lf 16980549869) (lf 16980549869))) (node (node (lf 1564823) (lf 113259361976336) (lf 1564823) (lf 1564823)) (node (lf 99740291233316286277107722) (lf 14362001460) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255283307) (lf 1098983323579875366) (lf 8255283307) (lf 8255283307)) (node (lf 3326217) (lf 8707610881700160389140) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 8560117993903508357140) (lf 1138823)) (node (lf 1368227) (lf 100059182333976) (lf 1368227) (lf 1368227)) (node (lf 13758980237) (lf 7527109351664846848054) (lf 13758980237) (lf 13758980237)) (node (lf 68726792478765) (lf 1098983323848310826) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885804043) (lf 3391821) (lf 7969822200036403380274) (lf 2885804043)) (node (lf 11745419407) (lf 117653516222488) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 136354072559706) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 972886383981690950) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 3449251) (lf 8560235117180634153034) (lf 5570453523)) (node (lf 35737953558553) (lf 112155286732840) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386011) (lf 1004411577682149384) (lf 16980386011) (lf 16980386011)) (node (lf 136905641107641) (lf 6567707497755597504520) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18143888187405) (lf 1008908582051905594) (lf 18143888187405) (lf 18143888187405)) (node (lf 2105537) (lf 16643981356) (lf 2105537) (lf 2105537)) (node (lf 7852564549) (lf 1004403881905946644) (lf 7852564549) (lf 7852564549)) (node (lf 2056383) (lf 6789149493632830849036) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 8560199058696801173524) (lf 4630618117)) (node (lf 56628540203047) (lf 117653515894808) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 8265060181606887161914) (lf 13893198023) (lf 13893198023)) (node (lf 1135037413930598604) (lf 1062954527366152242) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 42334217805837) (lf 3539287) (lf 9002920932959310135346) (lf 42334217805837)) (node (lf 32439284441139) (lf 85767544438812) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441649815) (lf 8855446073854818779212) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028083) (lf 1044946177043005514) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417590) (lf 688168) (lf 12886417590) (lf 12886417590)) (node (lf 778331) (lf 1098953083654234120) (lf 778331) (lf 778331)) (node (lf 8255135803) (lf 6789167505832317108232) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813389) (lf 79170474541072) (lf 10805813389) (lf 10805813389)) (node (lf 125907840311429) (lf 95663149187118) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1044940126843371540) (lf 16040927463) (lf 16040927463)) (node (lf 8657969217) (lf 8707691942095406694412) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 7231925408891845099558) (lf 2617368583)) (node (lf 3825541129) (lf 918834384642424856) (lf 3825541129) (lf 3825541129)) (node (lf 16175079569) (lf 8855446067257749012544) (lf 16175079569) (lf 16175079569)) (node (lf 8855513644349823500462) (lf 1044940129259290680) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3490145) (lf 7969903268128231079992) (lf 5301985295)) (node (lf 31339638579221) (lf 864776895999770652) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 8855446081551400173658) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 1098993770618060882) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 548904) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 1080987063388209192) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821409) (lf 882782499154460684) (lf 17248821409) (lf 17248821409)) (node (lf 139105067245805) (lf 7453367386077380771848) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778255) (lf 837748699420852240) (lf 778255) (lf 778255)) (node (lf 1035945575395639430) (lf 102260219002932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 1004411579695415334) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3219847) (lf 9002956940865608237068) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 8707908129171172032550) (lf 22541666230281)) (node (lf 1053944578863022218) (lf 688152) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102157552558725185994768402) (lf 131955220676686) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974509) (lf 972885278027612228) (lf 1974509) (lf 1974509))) (node (node (lf 88520417976457) (lf 3342701) (lf 7969939303522319876164) (lf 88520417976457)) (node (lf 135802102669491) (lf 95660598984744) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 1004384089891045384) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 1099008064269221996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210772) (lf 117658683621420) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 532543) (lf 837769590141796396) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1044957718492545036) (lf 1892547) (lf 1892547)) (node (lf 1056887) (lf 8707908112678497615880) (lf 1056887) (lf 1056887))) (node (node (lf 8191210140627507527822) (lf 123154966773776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634004080183119200394) (lf 16912449588) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255266891) (lf 1004400584847409194) (lf 8255266891) (lf 8255266891)) (node (lf 3326221) (lf 8560054943508725055508) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 7748515297854340235284) (lf 1204363)) (node (lf 3557105669) (lf 5637472280) (lf 3557105669) (lf 3557105669)) (node (lf 13758931085) (lf 8043645207327418089526) (lf 13758931085) (lf 13758931085)) (node (lf 62129722466349) (lf 882803388063408178) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 3457359) (lf 7305793456577180106802) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 136347495596056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 136355548954736) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1044943972181205062) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 3219847) (lf 8707908148962381332554) (lf 12013707411)) (node (lf 66524279136281) (lf 138546787024936) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980336797) (lf 945860934235734024) (lf 16980336797) (lf 16980336797)) (node (lf 136904835801273) (lf 7453151213295266594824) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279039888305635340) (lf 13691543628) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 614467) (lf 1117004865827602476) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 891817739512496148) (lf 16443580645) (lf 16443580645)) (node (lf 1958111) (lf 6789167508031340363788) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 8560235087493820203028) (lf 9463472261)) (node (lf 127005875364007) (lf 963865983540641816) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893165199) (lf 117660629778496) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 1098976173398679602) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136196747268) (lf 3293529) (lf 9002983983354093436978) (lf 81000834017453136196747268)) (node (lf 32439284424723) (lf 95667980976156) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571270) (lf 1008919572671791182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138555110105330) (lf 1062960569982378058) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 83418980840614172431630340) (lf 89619861700624) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136352328261814) (lf 16107044904) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827035) (lf 860268902083624972) (lf 1827035) (lf 1827035)) (node (lf 16980598971) (lf 7231925392399170682888) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312397) (lf 702640710196887568) (lf 10537312397) (lf 10537312397)) (node (lf 125357547602052) (lf 131953073193006) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 1062954525352886292) (lf 16040911047) (lf 16040911047)) (node (lf 17249050849) (lf 8560172032700990390284) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 8560118003799113007142) (lf 9597689991)) (node (lf 1400875) (lf 1080963973643681816) (lf 1400875) (lf 1400875)) (node (lf 1080987069697327248) (lf 113263388508236) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 13577380161132323242088) (lf 1098983324787834936) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 3195235) (lf 7969939296925250109496) (lf 13892968591)) (node (lf 3825639445) (lf 112160655638556) (lf 3825639445) (lf 3825639445)) (node (lf 12691900407449987498068) (lf 9298276029010826690656) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577781975) (lf 1044957723592818776) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 138549404860456) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1135039055815114792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1004411577950584844) (lf 876647) (lf 876647)) (node (lf 16980599021) (lf 9002893888271801679880) (lf 16980599021) (lf 16980599021))) (node (node (lf 1319055) (lf 79170474770448) (lf 1319055) (lf 1319055)) (node (lf 58829174317131) (lf 918839882200645684) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860028456) (lf 972868785353195558) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293443) (lf 8707908114877520871436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098481635332) (lf 3342661) (lf 9002812842170206535722) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 16107044888) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 14630469716) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 1044957722250641476) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 3441009) (lf 8707836088069808390212) (lf 10805715085)) (node (lf 100617327796375) (lf 105557411594280) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844702937114) (lf 860280996443275272) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 113643749955257345633878072) (lf 6124949611188743929864) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 136350381572140) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 12482723884) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 1098955282677751820) (lf 1990851) (lf 1990851)) (node (lf 1007727) (lf 6272559594774731063308) (lf 1007727) (lf 1007727))) (node (node (lf 6509830173) (lf 8265123208911926280208) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710789) (lf 981897974504865844) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 1004410480452206634) (lf 16846266603) (lf 16846266603)) (node (lf 3457297) (lf 7231925398996240449556) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p31848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15bc07890c900860eea07bc5710ad609f407b517f806a0a0411547dd883614ba013c5710ade0b8c16d9015212e010408f802681e303c41fe810321d215bc2b587dd104e1f4c45291bb007e01047d990150802127c86b917f07f146ee3ee882f0fc221f401e839b0356040c87485870ae215bc0138807202a127c1d94807905e1f8443e839b020643a42c3812121be124c1d947dd81e20ff401e81ab0b0e08a41159195210609ec7d981b3807e46ea078c03d073606ac08190e90b0e03c401f80411f664054171914710fa1f844179183045209ec8ca908281e300f40d5810321d2161c2b8856f004e06cc43d887d0fba1f84403882f01e2420c8ca822905c64702078c03d238604247288e5504f63ecc07880f9202a030c171849f032605028e1c22b2306470616d9015023e425a0d9c39b228e0ed480a84930242437a07bc277210503c607b81bd023a03c406141ab836600d40d58fb2a37f169401e90c8a37b030c0d281b103ed46ae030805f001e03dc1a881f6836746ac031905d236e06cc86451a38b0e0ec443a87d311ba159c34191a3212d46ee07d80c6a37321e48b8c90f11e506de14280e30cb20ab20d5c06100be003c7288e55035503de0db80f7018506ae07c80c3036e06ac0fb41b380c64174030805f0032003c08190e90b0e15c42b68e511caa093c11482e305b6405484b82d106960d3484181f7231a06cc8b88fb2a36f040c87485870ae215ac2d290e7049e089c114827d235b0b6c8db9082a3570064026806521a246b486485a521ce209c3e988dd1066018c82e85b1073a040c87485870ae215b4127823d05ce46ac84185f30ace1a0c8dac2cf212d46b641787e110fa209c3e988810b620e7408190e90b0e15bc2b683cb0766128c249848721bd46ae2b5857100ca43442d8806320ba209c3e98833009a093c11d828504e9040e2d190e7236a46ac8da85a7219200f42d190e70b0e15c42b785691ca239548dc822b044e093c12d905d1e9e018c8ca8247048a420c14b91ad202a0b6484b82ff2376009c093810303ed46ee2f9839b0b0e15c42b68013007e0b447d98343080a024c13583b1232f465c41d51ad8ae215bc02091aca37346d42d390c9007a168c87385870ae215ac7288e55050209f47d9908304ea09dc14882930696417484b824f04520b6480a8045037a45c28dbc2770696425a8cac5710ad2093c8ca51b58b4e432401e839b0b46439c2c391b30762168c8739191011e005c2d390c9007a161c2b8856910ea21f43e987e1107620bc113824f20ba0914148828522b2420a8d9c3ff080a435c0508fb2a35720bc3f0887d104e1f4c44085a7219200f41cd859f21ca161c2b7856b235640541d883fd07fe101486b8fb3037e011406280fb1e9e46c61fb91af885e10dc86885b100aa0f228d6c027023a040e0818084a35720bc3f0887d0b4e432401e839b0b0e46ac86b83ff076146ae2d390c90ade15ac8d691ab08160fe28d6c5a7219200f41cd8587076546ae24a91a98a02437a8d3c2810c2200d487485870ae215b41cd83ab080a16a48d491a7230608ac84b9015023e0b441a1834b2106024c2f9826b10761f4c43a88f1076a1ab431551a9880a0e6c2c3856f0ada209c41787d30fc2223443e83b5228e124c80a90df0242122427b850121ae02542f883eea34f161c2cf90e905020b6c11551a58dc6058c18251a38ae215b48d0c34b05a1467e0828086a33b437c8cdc501091146664469197923a21d28cad05d052209128c9d0d1086e0f528c8c27d0502420c04f8fb28047008c008841b0775463e00b8011010d463601b827b2317166c11351898736451c80a801f00220ec401b8fb3230f06fc0a251478b2e00ec24f83b48aff15fc2b69146a30b125c0888140a3071664171822aa3031b8c0b184c2a2ff13dc28090df07421a04088847aa2fb20b48bdc8f9100d45e6380870d0f4505360a986cb02f61bf40a3c81111b22462046c14d0026051a045c08d001e022a8bbc7070e321e8a316c3a722ed18a62de82f900d6091a2adc62d0ab618a28bbc60d01560fda8bac09f22e70a4413a51718286007c08e80fd0185047608e811b03ed45be425891d1211458e2ed91631065457e1d1915e9973150c32a84429073086c65c47e58fca20e28b6c83711132334444516b8f0e199c4979169926223ea8b3c91d11190f061d183c0a2cb1f4c4405163923a239a44cc903113145261d19148a2c3247441d515f883a16941e0515d87460eea8adc391068145662f9826891571f7445551578b620f228aac7d711d121363ee884c91071f5c4415153911e243c4545151883e0eea8a7c62b111a24744784835923e20d28a6c5a122970e8c8a351498b4e0f028a3c41f0779451633d85e491271f84449514387460efa8a0c91d106544fe2d985daa27b03bc89dc8d50fff240c3ff463982ba058401346358c7215ac31a50db82be056c0134c2580de091a1c7c377071d1b1608f82ce8d7f1b142b686be94c32984612832b0626294a612ca61184a0c445374a61864a0c341918a60954f136426b84cb154d32e608f8695059d32ce5468cb909a632ca862d13b21b61014862513b88061004866513985e60cea66cc7910f1e334e033806b03ed334666984d7099a3342669ccd90996334a89bc045029544d60178039006a3bf2899c20b0719) (ReplayFast.packedGroup 6 0x10142c985f30736024c01b826b232e0ed243ec8cd10f94766088803905c6125c8c191d7a2fa04fa404c8cd101147562d1876f0d79474e3b886bea3a321fc405c8651015473e2b985750e8d30962e38c24a39b04e40ce40cd8b3a16f406651cb9246249447e51c98c7e187433251c78f5a0e328e2c5350f6a15328e0c5950be6024c8bf8269237f458441351bb819a1eec3d151b7874a150c2a083d8a36b1c2438d87a2a36705b424e813ea3630a7c05280df07ed46be04e8268a2df1a0c24e810f0d6a45bc163484b923a212a5d9cbb30c3a187c65d4bb3973a186c5d951ad84ae093482d51ab8256122a177c37b05dd46a60138876a34f132c2698a84a2670ddc89951a380620ec2122c21700de0a6412251a185e630928cec0a107e9466e43391939262210a8c8c5350a9a066c8c4c8d11027249440948338d9a20ca39dc7b50a6a18f421a86670e7345a444e40cd8e761ce42c240c9819200440665173842e0912612c2171849454631f822f051d23ce05083f891d314d410591330a9a235e437888d91b2235a419c37b045e18fc14781d305e1201e39b8185068d1fa632287a28fc314fc1c087450f450ef602483bc8fbb159c8dd862a8fb30b7424f810f02811f5e196831b18351f4e2c782288d8b16d402e83ca8adf09340d5c227020701f407bc829004f247c3f440238b0e008c87285a1219200f40d58027020608aa013c02321ca1674873859f0b4243240d58027234e3ecc7288e5504fa46448b980f7210641741268f4f007e46ac1ddc0f9010506ae01190e50b4243242ce90e7105e1f8443e81ab0046439441787e110fa1684864839b007a161c1d841ab87fe435c8d981aa836f03ec06241ab804643942d090c9073600f42cf918921d1040e01190e50b4243242cf859d21ce469c7d990e905c60b6c80a909701e3047c8684027804643942d090c9007a167c874859d21ce161c2b8856b044e08a413e91912359008e2c385710ada040c87480271e9e00bc1dd90d7073e096c011905d0b66014c07890c90d561f4c419823d05ce06ac11482e305b640543629096835720a43eb87e911d206da078c5a521ce03c42d290e7004e3d3c011905d00a616cc12d802f0ae215ac13e9191210646dc13a8827050a1f4c419823a81e3009c7a7802320ba014c2d9825b020600bc1dd90d721d2161c2b8856d044e209c3e9883311ba08f40d582e70d0603c48da4023804e3d3c12d802f0b0e201c2d290e722e6089c41587d911e61fcc41387d3111a0eec86b85f1073e15bc0119083013a464c3a491511f66100c1f780bf09ee064c3ee5151808e45428c9c5f10c560ff42018fb30202011c8d051878202031a011c8070ae215ac148802304e945ce2b8856b04fa46448b99082900f009c7a7825b005e040c87485870ae215b4864880704520b8c16d9015212e047c168834b210646347d990d1808a461a403c0271e9e4324081802f0776435c1cf90e90b0e20bc3f0887d07620ecc200849f1f66405402281bf100e0512355c82710ea239c11483b30d56176a0dbc5b304aa014c11d807d036e1762440c28501c60ab2395c73f0f451c9e395878b0e4d0eee1dd856f0ad622041cd839d21924344204843707ed22061dd80271e9e040c87485870ade15ac8c990c90b4a439c12d840907ee466c7d98047110208a417180cb037a40528cdc25b0502089c440c8270fa622048d75195a2e220aa406c8b3126220328c9c10321d20eec0138f4f231221d43e988810756172c2b7856b236210542d451898b0e15bc2b583b107660ff424991a907f10eee0138f4f020643a42c3801f01423ecc01583bb21920e6c8c4919d076546260138f4f01423ecc01580ab210609ec2c3887d0fc220bc2b2c25b044d0eee0138f4f01423ecc01580ab210609ec00f8017020643a42c3856f0ad21694873825b0be6089c41387d311ba0eec86f83a10d02159c2d89192877715bc2b6919a804f009c1dd802321910eee08190e9232a1a0486f8027003e15bc2b683bb21ae02848ce85011f66122c01b84a3020643a434090df0a0215942b085870ade15ac20583f3085e10dc86883b3078a20ee8b288748777009c00883bb1f6620ec1fe91be9077009c08190e9232a1a0486f85650ac6023c00f85870ade15b48c488750fa622341f784f709110eee08190e9232a1a0c84b85650ac61584013808f003e161c2b8856d08020eec8c490e710ea1f4c41d91a3210609fc135834305a1468e01b91a2a32b46548e091c521cd46762b7856d092646728e2c3fd0cee1dcc31a51bf81f246860e180cca32b470487385a521920e6c013808f003e005c08190e90b0e15bc2b48e55231221d43e9888d11ba0eec7d980a1013e435c84185fb0ace0fbc1f685b309ee10bc82e85b121a20f642b8856f0ada15a4123848923010eee2c3810321d2009c2d290c9231221f43f0882f10f21f643f991bf003e005c2b8856d238a435c1dd9083232a08a416d91a1212d0eee43e87e1105e21d43e9883b0b4a432404780170ae215a48c6827b0bf6093c13483bb20b94716047801f002202ac841827b017e460c0c981452029470e2b7856907a9470630880270206172c01185a8a37723c448e88dc87770a1412241ab873e17c42b340f18d021a0c86f812b212d009e08190e90356009c07890c90836040c87481ab004e)) (q (ReplayFast.packedGroup 6 0x54c0bb51af80ee02c4077513d841202d489e854ca347017c03081f6a3231f7c4104841908224b28c1c59d0bc545d689e9222a2af03ac33288039006241a87dc597121943de06980ec954f04ac34f82d08fd3085c3f446ab8b2e1aaa14ec3850539294602291bc92734834553493783fe464249ac3a7236120ce18e88328adf00bc2b7414d89aa0532499cfeb21f524c601691b2925f1ea48e448e986ee23a2492c40523bd248e0188a50923f085c90440cd842e033248ec377238d245e1cd91da92230a048e0490f8736468a481c5fb235d23661ce9156919b00e48c147d980761f62464c03f077521ce10c9174851b0df414643f1873e0fc22a6c5350a990f161ce83c487970e741e542f186f60bc2147c37d051d0fb61cf83ec85170df4145438d86ee0e321c5c37707150e261bb838887630e6c1d843ad87360eb21dac39b076911e61d08478878f0e741e343c9873a0f221e6c39d079911d61d0847488fb0e8423e4477874211da27fc53709fd10ce29d8432903721cc40d487190e621c2431c87310c521664398858908321cc420480390e6200a0ecc8d903b122c646c88b0902f236440b48a191b22282432c8d91191200646c880090232364408400d90ca0032418c86510611fde43287f68fdf21943f7485190ca21423efc8cd0fbd22fe46688be8feb23343fa48ad919a22b2480c9031201227e481889e908f240c4234853922e214a08cc925023123e64928922918b24944624897924a225a42ec92510b9237e49888de8fc724c43f148c39262230a459c93111652276498889c90b724c442d46d191f21b42485c8f9121522f647c88bc911f243c44747f3921e1fca45dc91f1175209648e88248fa324743e848a5923a22923c3c9350f0d239649c878691c724cc3c348e1926e1e1a46fc92f0f0d1b4648886d08acf23842b348dd91be159a412c8dd0acd208e47285669043238c2b341d99046076240fc82103b1206e41281d8900b207c0ec47e39036076208cc805023100363f1800c8fbf1f7c00647db8fb600323eac7d500191f463e8800c868f0de41a3434986f20d2227ec53709f912ae29c84aa895314e425444ad8a7212b221ac53b08690fae1cf83ea87df0e7c1f743e9873e0fa223dc3a108f5151e29a85468a9314d42a4454b843243da1dfc20b0a950e8e1d183bea3f7085c8fd5201875248028d0c5c72341488e10491c4a2671ee489951dd8bf647728cec3a7233946ae34f91aa91e70e9c47951478736451a8bfc59522fd201e1bc88068d8b0e74362457f808e15fa1dec3a30779452e023914aa3f301248ae429f870a0a7a221c543088509c610c827084eb086413a4273843209ca1dcc3a307710fee1d383fa87eb0e9c1fa43f3874e0fca181c38306050c1e1c1830686130e0c18444838752120a1afc38106bd091e10b82468487085c1214249842e092213bc21904ed0b2e10d82ca859f086c167448b8752122a242c3a90909090610b824087af0e941eb44c78a82131a262c5410989130e2a084c286030e0c180430587060c12169c21b05a50b3610d82cc85a3086c1684279843209e21eac3a507a90f461d283d087a70e941e943f7874e0fda1fcc3a707f112261d48488897f150425f44c18a821302289c53f0a250f661d283d8a3d30ea48fc4583843247a200ec583003946062a09180a34b0e0c8d2514d808e4532314c2170c5148860249148a43f167c35e521d8382023290dc17720eb234c407c917101d09162e38244903b20740ec4fe79fce3fc483a849b20d1486601d83b2a3e3215c45ac8d91169215648b8854921b1acc1d9887d121943de14980a304e94196404890ca03f17142de8722853b1e8c14e81f687b301bc2e383d887670e6c1d9454b8a6a1ee42a54feb9fd6123c24e8499203d3fae7f58497092640827f5d03d093e43da60ccc191fd6286c18b8b229fd70cb48f84c1994c6306418d8b2a890f0ea42434fe79fce419424f8fea9fcf127424c8fe6a42f16742f352158f62135c52988db83fe236c0ce881990e62062909c20b0aed153e29a854ea423135c2668b52877f010c1df520f8b7a179a906c4db09ae13345524b218c8e19142c24915922e2452529c53503fe152a50bca531642286418c8a1696430cc418f8b2094a70ccc18e832f14a5482e0318041010548261488272a40f0a6433682aaa2030ffc2028fcea1f7409c880849121f548167eb8f9309223f72243c69f090d480e6e38ed9092a3a2a243c12b090d3356540807713f11fa63de87e923ee16122bbc5350f72152c46b838e803b15dc00e824699a317cc049856704d2239441fc865107d2a9e5538cd108ce3352900c121091147fe00c8082a3fb150429e84eea3f7018c12351f98a7e150424151f78b8a17043d151f58752048424347e98f7a1fa28f9c3a9090d47c652a831514c547be2d880550bb601fc8f6c8ed0fdb23343f651eb874a16ec1ea5169842e16f41214843a2d2210a8f4c60d015609da8f3c58d0bb54796329864f0b09139625284e4875f0e6c1d751e3812609aa8cbc9ed15be02c45c44be784fe465a5e9c4d509a6326a5e4cbc902e605b47c14bc99f6605ac7c64a518b1a0eca520ca61148229445e4833117a5294618b831f17cd29065308a5114820c6452151e18f261e2439451df806e476a8eec09d04d5476e2c983b4a32f) (ReplayFast.packedGroup 6 0x4e6608082aea72f05cc03f51458b3e451295bc03d0b364ada9cac67b08b14e4e2d083bca72310dc31652b7a56e08aa9c7c5b107894e3628088f2a717169c9bb5389812a02fa9c3c55109d94e163398634a707011c214915ca7030e742d88824a6ff1dc41b7537d8dda1274359537b880a0ec29bcc5a722954dde20d83b8a6eb167c38986bb0aea179a9b9c5a107714dc61c0838326df04ac34f82d2a6db010c1e0536b81f6108c062535587020e149aa5369870a0dfc9b3c10105514d961c0838525214d8e0de8368a6c31a54166535f812602fa9aec7f310554d6e1c1837f26b31c5c19d51f1a3e205629abc6930eda1b0a9aac09f04e14d4e09f917d0fa54d46372833aa69f157c2eb534d8b4a109c1dc533b8b6201541e54de98072372e09f917d045137262d891e69b07108c0644d458d1a045c23c4c2f824205225dacc2f1b96360c5da4c2f87060dfc5da82d526752ed61c18385185e2ed41c08bc716da09846e4827304e2180c04f8de9050235129a5c38106fe18ac05f874903260db26f7cdef06714d262d383a2a68f041415453458ede0daa9a1c67b05554d062d092b988360ef2617c38306fe0cdc6174de381c64ae26e7d1f1095933e62d083a2985f373c617825904ae378c67c838506fe041499fc67b056130be6178b14a67b0e0c1bf83369bdf1e441c1879d06fe0cdc3914c2f9bde0e041c1837f185e0c3499dc3371b9d360e1c083831b0537be1c08383056e372c6c1c2cd25ca1a546c182e31bdd4ce61c1838500c6090298cc4d5263149c61039270a66f00f41d69335a4fa089a240c57507aa120426346998d3a1a62999c55108b54cc606b92a0a0431014810532f8e621eac0ff932da3924a52995c02f04ae1664170932980fe03dc11443af80a600c403f91a9075d4c9e0bb880f11a6153a970c7ab25c14c963e28724a647492c1c6532182fe4c7e3998346a63b082495d531b8412153a0acc6cf02b20bc298cc1530d9612aa98bc4250c69238e42e88e2a62b166c1d9531391a6235448a89010dfa1e0c32f530d8c7a199240ac90110292ece7a9816d20312ebe9868bb3175d4c463bf865ea61f0c7c0a886cd05e14c365d98cdd0c4232da378d30d21d61bc4898530d8dda1bd4877530b89aa322a984ca7d17a72f4c64552f9a5f22a0291bc5d3246d4c1e30e8754a60b058c26353038e62498a980d301191e137453c530189a24bfe2698a8096fb1b2c37c412982a2054c5be4125825204940fb511ba2363f6c20090fea5fb010c04452fb89b2321297cc4d714ed4a063d8820509ba4a0296ec381031207da96ac15925b94abe42e8868a4934b541d8428da3360a328e6c20b24910d2642d83488d831a5436048df830247322f5c8df255d17a62f485690bd54bde94a92f5a27603aa40fc81f01d51f8e104853501da1fe43ff87e311aa05a42a75229a4520662979c5a30d794bc6029823ca5df182c13b52ed826607e40ce52eb83fe4a523a8c7310ea14ba615b8806a5cf241433252e5823e0b2a971c16309894b862a791c9a3921d3a472c2ef10b3216447252b584024ad2931c7ab24c54b7e34a91d4a5bb1b3c17752db8032050a451c81b1145489e0769227033948ee30e923aa5b30114061489391260fba96bc7f710fd4b562ed92d3a2aa21da968c04722bd4b3e8e4854ea59b010c8ae52cb8ad615ec36052c98c7a034c94cd29908654b1e2cf86c0833704d40cd52c5918a2342961c11723214b06100807701d94afe1c7819f257b205c43752bb81a603aa95cc65905614ade93e83b2a56b18f40699156a56722cc467854e8fb721343ed51518c7e45444218664a56307dc17f829e903f1ffc40f52af91f6199283ac54f20ea05f2956c0bf0c564aae3fb88f6a5531eb494352a7913a10ca952c6db0f454a8e1ee92a18c8610ca34cc6990f454a7e321828ca53b176c94dd1551051224e4498820a53348c4075529781a203aa94ac7ab0a994a4e0bf873306914a463018272a51f169c8a1528d8f5a4a2e1c78751251323e44345287840e02d4938528584c20d22941c8a111c148fe91f8664a503153c83a817aa4ff073c938527d906221fa93dd13b0a9d49e68c987f8a4ef0e3491e817aa4eb035c21a4803900603aa923c13502ed488e0ff80b12446491c46a81cf0ffe03aa939c045018949c61c7924b01d549be4838664a4a7186c3d481810e620f743a8925309fd49b6409881c90332064496526b830a1cdc1a44fa59f4a0a0484652698b7a499e0319172a4cb1eac3109263a3b61532930c1c50691497e2de9172a4bb16941dc525b8f5a0e3a92cc5c707ad495e0c092558e6213fa929c865125549462ca828122fe49368ca862aa48f07fc923523b8f52493491146698e6624bc31f826111f6464c42d923b0519198e33487790cc5493646888d511f22404926524f8f6e0e3a926c7510efe1992925c80110dd470610591c0a4931ee41c75247a44646240cf51c18f724702922c7ff01d9490e4808666a48305fc0cf490790e2241a91fd2330a9d48f6408886ea477073c1a45239a346021a91bc63d0ccd48d62a69233911a2412918c89d0ff148be082808aa45b190c147522b8b7a47ea914c0ef244f1ffc40a5225915621ea904d1cb0ea1477e2a791db8ea2472647c88d0a38f44ec07651c1871e21bc8dec88d0a9946ce41f8822a363))) (q (q (ReplayFast.packedGroup 6 0x3b2e9dd83df083a4d1275bd3bb1c663bac695802f176a3adc351822a9d6f4eec1ef882f10fa3a7420e8e7a9d3b00bc1ef83fd076138ce9dd8d731a5600bc1ef83fd0b2a4fcc75b80951c6620bc43e841b076239ea719d3bb27e20a042ca8bb5274e3a7402a802f073a07bc1c1879d070a089c8bf825704864f5c72b85750b5638cc16d82d91de236dc9ad84c523ea3b2c34692c2a7e7102c1ef53f18be617c470693c91d6d4fbe2d885d8a7db343402a8e62a7d7090c2b4824127d3003c8a153e78d2647ca9d2d3cf04510f7e5da93a507bd4f960de80caa7c71c4c2f053e182220e041c1937105a61a5476b53df812602546fd93c91cd14f761708228a7b300c41d991a900f94eae12e803110fe21dc3f7915500fe0c7c8f353a187020e0c1c2939f84e64e7c13843dfa7560f7c9a2c58f0b3639ea1efd3ab176a3b441ef480590aa2012994c38506fe0aa2768c38506fe19dc1554ebd8ae618ba750c5a30d7615ec3174e9782a62df40a3c14702ed3a3632c85d89cbf064c2984e5b8a02120a70dc03d1cb608a26f7c05500fd378e3778bf49b1300e40b58257265134662bd86bc8d57024c9d446a38d56346416a88d90d46397a68cd3d711b238f260bd3391a0523661c0837f26891aae9eb86a105b60b8470d86a387060dfc6f743df982e0f7c9eb86a30d560b6c71946aba7ae4e9c1c1838505b64f62351c2db1c410f7e9d3838506fe0f7c7318e7b0b624ce4686805504b600bc114882f10521fb46f1460fa536175a1efcc17274e1aac3418d8907be3a84307825b1d2e4f04746882f07fe21f4487460fa74e3a8430788d91a3217cc9e48e0087bf362435183df2799396e41491551b910f7e01e85b10d060e6c02a825b1cb638448b2882507660ec41e48493085e0f7c7688ebd0a024e82351cd890d060e041c183850d46096c12082432672236400b85730be609e467f4d899dd64ce469593691ae610148bf927d121d1aae35593d71c651aae9eb93da8d4700f42d8839b04521aac417882910fa45541d983b11b92176435186131049305e1c08383070a305c6c493db27ba0064169857504854f761c1838504814f6e9d38383070a38849ecce271c6e09049ec8573007a0e041c2801700c609e46818df504b64f0c13e8226a7b30e0c1c28242a7af0e041c18385059a0b2c2ba801904914f561c083831d0e4d847104d8987020e0c77893611c65305e1c08383070a362473d8eeb07364ce469593691ae61014487887510fe20c48bf8c170482090c00b85730b5609e441285f31c194f4e04980bca78b15442314d899b124f149e8d3391a194f169e293cda67234c29e2c60f1a324f249e285f327314f163078d1911b21a349e24d19a67234629e2c383070a09041219339002e15cc68f8d138a020fe246cc60f07364f1446e8883274e0e0c1c2824104864ce402680170ae6344c68c83f7085e2362307c03d07364f141ed83ff0be2183c9e88c17279a20829e2d3a707060e142d585b10492018c689460f8f2e0e043d08383070a4f142b9860f0492005c13853d187fe00f411593cf905e4f3643e83b0982f0e041c182bd0572305a9e2c381070a09f41399399a67233fa6c4c25b274e0e041bf8d891cc63a8401e8e971d1a0ffc1d8887f10621f4c11382d90502367c9b18d5a9d2f00f49d3838506fe4f24700827d044e20bc41588290fda21f48b891550766243c2028d5b1d2e19649cc4e97a74e4f2470085f303de0e0c3ce83850bb2177c31285ab0dca1d24124804d00fe136c74b855109de14a428084c6a78700c4417887d121e10141ff92989b1316c402a839d274e1e840f98375005e36246748e81278a4f0c413882f105237ec8b287ed22aa4f241e5807f00fa17642ed844309aa038c32c8e750aa2117a9e2c38106fe1f4c11382d91b320da414081bd1aa936267088d89121d384601785b100aa0e141bf887f10ee1fbc6f1d15500fa378c2ec4d89805e16c402a839d1b12248c43a887f10ee45943f7883122aa236403f807d044e17642ed820101a602d43d7861f0c7a455a6c4c02f07020dfc9e28e11080a0ffc94c87d3044e0b6413e8d8926c6352294cc5b100aa209c417882922ca1fb48aa88d900fe01f42ec820101a6196c94c4e11805e16c402a8e111cb645941e584a31b7e20bc41487ed22aa01fc2ed84db0dca3b849e5c55109dd36fe1c0837f0fa6463416c8d7926c636fa72dc02f0b6201541c1837f0fce209c473807f0fa6176c19586e50676396a9e2d3c527923af420093551af14f261c08385278f18340558278a78b10141ff93c5013e02ac6b053c587020e1413853c38b6201542f9827d044e209c417882922ca20943f6915511b20f2c346868b0d0e01fc2ec85db0c7a4c643d788b511c14eae5da8383070a4eac2b48242a78300bc16d87d2a77f003c8ae53bd8be620929ddd3a517694ee600783c0a76f1f4441382289967128c65984d109aa2a2a9dac57307ed4eae9d58bb4a6fb162c16e937ca76722ac443529d8b1e4a743e953b181ee089a9a9c10f05b24d4a9d7c42f01c6196422e537d8d064df29d6c8ad105d4eae1c183850782003c12053a98fbe20ba9d3c383070a171c0378248a74b0e0c1c29168a74700e416f816b26a54e861c1838507e60fd49cfc573002e0922479c60111e54e762d2841d07794e6e1c2837f0cee) (ReplayFast.packedGroup 6 0x8e411e8265009a01746ad84af07a6120c21784f70a020fc46b04e0587020dfc1b44df583fa4afa6d5c1010191364e0fe87b7257d34c61328d309af309845ba4d318b3600f41cd822f046a4eda692c1171a4934ae0e1937e9a4b1a3423d4d1f8eda168c361482387fe17c4315423782260e041c28237046a208c3e885ed011e09e2681c16d00fd33fe2d19356923721c448d4cf3882e4e32428c2c710a2208a676c91b10e20e32674c7b307192d965b2822f15f9339621b80a10a020fd202bc09700ae0032671c56b1a3130760e182d2976b064c8c24099856a02642cd859927a9026604c9328942f17cc31346a3802e031a1bac5750ada179a169c013003e03120dbc3b52372189a0a6c3b3244a11e204cc2d30132040469f40998226026412580e3029a00f40db937105be08a4417882d10121fb448586a3142e2ed41ba849501f2347a1bacc1d022600f4071824b05be08a441787ed0d4620241ba813e983b04249f0437581f205bc1c1837f1a5634e41ba8d24976b4dc424f80f91a3e0444340813f0d660e0c1bf831f0662307250bc113007a092c16f8229105e20b4485880926e20e0c1bf8d731aca044424a813f02de35ac5da8d7d0d02285c3594bb587060dfc1bac713148102660a6803d05a606dc9b88375020233946b28d3f01322ed46be409985c6026411448f387060dfc38f833e86eb044c12683751a7e03e46794375807a4dc41ba8d7319ca35944798bb51afa0b8c04c88cc976b0e041c1936091e70e041c1838506fe0aac3398d7904fa3524138801f05950dd6089824d11e60b8c1ba48f381f20e0c1bf8d071a7234ac432c71506710dd6089824d007a4dc41ba822b01f2338c04c8d1e86eb4d54089824d070a0dfc07c82ab1a5633fc339827d1a61053616981b726e20ad40898ce91aaa39bc6cc803908564ca46768bb5013208a412688f281331a0424b81110742044c1ba8827105e20b44528809121611e423d9185027e1acc35a84d50d96054c398818103f21e9c37e814d1232014c43281d90fa2026427f4bb581c600e46aa8bb5022533b615a93d4976b092c114882f0fda1a8c479c0f91a191a8e029816b00f110ae17193d486270e141bf8673055d0b4e1c0838325c906de1c0838325ca1a8c9b88381070606dc6d58d3f05a6124c9b08dc485a700f41cd81130b66093c1c1837f05a633cc029892310ea21fc43b91411062455411e87d323ce0c4c372833b1b250b4e01e81130b66093c1d9887722aa10ac2ec41b78d4600f4089824f176a1f4c417887d036e127c1d941b7807a044c12787d3105e21f41cd937107020e0c0db8d651afa125434a892305a633b40098019233d06de01e8113049e1f4c417887d101223cc9aa839b26e20e041c18e051c2e044424a869502820ed449182d303260ff467f8013003e06da479c03d0226093c3e9937107020e0c47993611dad23ce417887d1012044c2d983810706044424a8141076a064c1fe88f305a6305e009801f02020312479c67f0d2a23ca5dac6a3007a044c2d9824f26e20e041c1838505c60b2c1668109003e19fc2bd869504f235f470b8ed7092a23cc113827d27363bda479c39b104e20bc452882510fa11ec2f985fb076a13dc77b8ec107fa23ca351c2b507020e0c35192e527aa0b8c6cc46a3a6e239bc1d08d55022616cc12782b507020e0c1c282cb25ca0b349ea8109003e366433f857b0072125c13c87d31bf6209c452882508f617cc2fd84f71d0239a420c88f2885719641c2837f01f20aba1efd39b1d01044e5da93d70d463adc089842b0b1e0f7c5da8d4d084a4f6a351ceb7182e340c089842b0b1e0f7c5da93a70d4638ac9e4840d1c66389c71b8e211bea4f0c8c64e2b82262ed49eb8e2a8d473adc60b802f1a06044c215858f176a4e9c3518e331c4e38dc71093c31d3b0a0411346a3812a0e7c75b8c17005e01c468181130856163c9dd8bb5274e0dd430886a30fa6209c417882922ca1fb443e91551d3a38847318ce927da4dc42d883cb079237bc3e8807d0bb2176c73781570c7a10c410081150f5e07649734eb788360f7a681c11308562ed412d933927ae340a60bcbb50226305c719d3d7176938468ca862682272ed40898383070a4faa706c07d23da17626dfd1650791044e5da8e11022636fc7068bb5274209ec9cc4dbf9c22044c5da93a11c0210ac2c78dbf1d3938066aa827b1bf5044e7088e330856163c5da93a706ea3804038825b044e209c417882922ca1fb443e91551d3a33a47318d5527da0e742d88def27be0f2c03e85db0402054c3e880e50226045c40d88b7263138067088e330856163c1ef83fd176a0e041c183851d6e380412082432672383400b85731a1a09e41d88cff10fe21e42f980930fee45c49a54eb79c6610ac2c783df07fa20bc43e83b127a22ed2708c42307bd3806215858f27762ed411586a3279936fe43f8831176a4e84719842b0b1e4eec9d3825b1c221f4c70086a304fa36fa719cbb5267200bc01a803d07be343420f8cec9c1b4ce4676442b976a4ce49dd83df1c6610ac2128eea88574eec5da842b04fa3832215d3bb1a5638cc2158eb71cf63a7443c917127e20f7c1fe838506fe189c32c82aa9d6f38cc20f83de88574eec1ef93450b2a10ac7754e33a77638cc7758ecb277635cc75b93bb176a09ec706d3a11c19)) (q (ReplayFast.packedGroup 6 0x10dc7c44237885e22948b38681074217c4412823709ee0fc4005847c846f350c21f85510a5214ac3a486250cb2173423186b1041a0b6c96e82d11f0101d60148013002201d411b896d07c535e612d827d1efe09d414282911efa16cc029823a9a4b096c2b685872782089c7c0827d176a3dfa686c55111e52ede113827b1ff22ed61a582d091e714a4295836505a1185e44183c88ba302542f888f287c715b42b5858707423c947938efd05021a041f0917f104e20bc4169161114a1fd448586b50e920f8c78b8d2509ee0fe42978f1f0326025420180be87c70b441a1834b1ab63c521f0c56d0b0e0b6c1708f171e320b3c16882f306860d2c7898f150b6617cc8d98d5a846f15ac2c3856900520044007823712da1a0408883a105c60f8478783e308f211ec25184f707ae0fe47838f090b6217c42b3890b22f634321f1c2e3115e22ac452883112121f4c46686b50d66174430b856687c30b8c5db83e305c61a0408883a108f211ec25184f707ae0fe47b28f6d0b6212947b98c6107c2159c2a8917b176a14aa1f1c2e30d0204448bf8827105e20b44528809121611ec8c286b509ee0f8a6b2c5b100aa0f226adc5f304fe478a6a8c2f3048d34fe2d992f0846f04442b685870ad200a4009800f1a7e3c4412d82371f5a1a3416c9353045205b441388291fba22948aa847909460f5c2788fc90dca35362d885da846f044412d93a31f7208dc7f14d49820e07da11bc25b059e0b4417382f306963e747d485b300a609f411e8237044d34fe69f896d1ef534fe008896d1a7d2f3614082d91e8a35241688f3506860d2c1278bcd1e7534fe088856b18c2100c7b783f907ee0d1427b842f1ece16c469f84a3094a4e1c7ba4d4985be0b3c1798f549a7f0f14698d3b308ed34ae25184ec92db096c59b48f388060fb2260c61b190501d62b6856b0b0e15a401480130022003c1d088f30222130403a9131225a3f847bc82810d5645fc9d68d2a8d5700a400982d905be25b486090ed05e60b4483c834b049a014c84886ab044d34ae0888011270e128c23b84f707f244842018bf880eb04442c380290d0201d48958fd905020b8c69588cd08f620bc41684f71012242c686d1850d6a0f8e0c987490a5d01d62b585870ad200a4008800f00ea3ddc7ef82e307c62ede457880b1062461446680b718c10f8e340811100520044007847908f6128c27b83d707f2444488f8055012a2eda03ac681022215ac2c385691a1a3c341718075176e34ac23d84f707f23f341f18c609a570b8c45788a51062242446686b50c42318203ac11100aa3f141eb84a308f222bc4058831027e01d41144bb785c61a0408883a10fa2003448488af176d3436340811105020b8c4668827105a22944858bb788f21acc25186e509e123ce825904d1e463e3c340896122fe20b448586b311e61b9425183d7205a12949e5904491e72edc4798c7c92c30a0416d82e112c2402480b82d105e60d0c1a58fed1fee09345e6c5f3044e46fc8f14bb78d0245fc413882d114a242c23a86b509ee1d242a8852891e71a04232918112c245fc41388a508f2045c479496185b623ce16790088983132423284c107ae128c8c08bb711e63ddc4b09130976f3f84786896182da2582479c111176e05b44798f78976f04444b0896d14b3475c8bf496d85b20b3c860496182221a0423c88af10160b8c09f44c189823f1488891131ec60a040b691d891e71a041408479275a2332260c4a5099211946308c7d14ee05b47bb8f791e1a100c14084c1105e2332260c4a5097e13043cc81ed11e60fdc53b903702da3daa4a6c491091e4132479c8ad111210bc22183c7078a0fe4004856109ee11f241ac6e326090d162b58569086e0f5400b83f6862700f411542c3812a17c4201914f07d90b0601a802f1e090abe1618228846f20d441442338a024802060c09907020dfc11b8e211aaa366401c82d9021e0b0473a823304ca0ba474382af104e08a42ca93451d021c4c3b7867306260dbc0608ea0855f044c1c2837f2282212c16285610cfe1a3411e8e6f009a014c02e8d0d1cc600fc07c84af055e47cc1e98447003e031a174c5990d0608a416282c39096209a132c1130496093c72188f31cf508ce73a8d5501323884089838306fe0ba4721826504664d647434233a6aa37ec34181c30b32044c1c0838506fe0dbc3b98e8104fa17cc4668961104e20941198af684cb0264710811305d2390c6aa93551bf6043c16c803907020dfc117823526b63a1c2cc86830452209c41581c3109645c41b782c70e921dcc1a2826504c2099c74087d10c4a25346c9896c8583355404c8e211b320b641c282c1176e4d546fd83811af22f5a160cd9907020dfc24e8d2b1d0d08de04c8113070600f42cd93691a9a34fc16c810f0586352411b8d5105d2092c11488272282212c16285610cfe1a3411e8d65009a01746ad82c11ad6126c0b78a5885830e041c284af07ae47cc2b9801f04f108de11b849b093e35ac6b08d7c846f02646a682c31a92043c16c859b007a0e6c089838107060e145e68bd7176e0b041178229104e20c411b42c3821e0b64161811307020e0c1c28bcd17ae34c45db42c3821e0b642cd803d092a126c24f8d651ad635f434982c31aa2358638b91d28587044c174824b0452209c8a0884b22ce0b1416185630ac2) (q (ReplayFast.packedGroup 6 0xfe2039d29b044d016e0238043009200a40098011001e161c2b5856d0b4e16941db85a100ea04542488497046e013c7bd8d3b1a7a3c4469b8f751a722f34140917f104e20bc415916522ce1fd48b880730ac6158434284690d12154403c8f6f07f20fdc2838437087210bc7b383cd000e016c02c82790326065c0ca853103b21d2427c427990b202e2039d17f105645c441787f5104e22948b382810222154403c8f6f07f213dc695847c809f003c00880130052045424b8237009e3f8c2328497240a161c12d856b00e6089c4139165105e1fb44b68fc90ad20f548b3856d04f2158c235868d1f5a10bc2b583451f9e0fc404e8fa904ee0d641ab8513160d09e612d8073044e209c8b2882f0fda25b47e483d709462294088847d09ee09e46868fac84f3044416c88a5109645841d082c7058a0d0c17382771f5217cc41285b10b663f247ce83d70492128c142847d120613dc1fc8fce80e7044413e8fa904ee0d0c1a580731f5901462a88458809f003c00880130052045424b82370ad6161c2b4825b009e014489183f7085e09e4113882722ca359421b911484f30444014801104f6424c13b83430696430c039c68d05b20abc16340518222125c014801107420254028827b212609dc13a834306960a44861907b0d1a0b6402987db058d014604a8497092244bc12d81110052003c1d08227104e20bc41491670fa21fb43fa915500aa44541ea83d7096a014421780951dee3bec12d808101c6154421e84630cb219f42ec87a30abe0fc427b87610a51014609a80730171013e0078011002600a408a8491092e08dc12d81110b0e15a41d08281044e209c414916522aa013c02885b100aa35341e587d10dca128c04a84f12239014612d80290502089c4159171105e1fd44139167001e01e47628ec1223a442c1ea83d7087e12dc02881af17690146007805080f317c420185d107c60f82028cec51d824474885855107aa0f5c21e852b0a6212d43b5873d0f45013e12d80290b0e0a04113882b22e220bc3fa87ed1012209c45291650222125c248856d0ad6004c00883f907ee14fc2178d65009e038c13c83450872443c75485510a0e118c32c867d0f46014409d8193016614c43a4855a80a30b6416f90af21aa0bdc167404f8ad600441fb83f90222125c248802908da09e409d80790326065c0ca805300a2013c089853f09ee161c1a284391d56443c753881b03b2154428388b70a621d243b587a30d8e12b423e85630d1213e6312865d0cb6238213cc53f02d60d1421c910f1d5243542a8850709ea16b413c446d826e04e403c8007017108de088856d0ad6161c2b483a122623f847bc82810d5608da1f0c095080602f213cc71d0f4508de007827922fe209c4529141022200a400883a1046e41e402987d101260254848912107f213dc1f08285047615842da847d2226128c1eb43e1802209d211bc00f046d09e61269079046f45cc14282911222424208ac56d0ad6161c11b894d209641347918f8f208a2584140917f104e20bc8b387f504f240dc1fc83f70a0e13dc7c7904522ce09e481b88a50d0236dc6dd855108721ac41f040918742045404887d087c336dc6dd855108c610e407184ed0b5a128c27c4279812a100c2e888f3017908de2b483a1046e3c947938efd05021a0424783e11e4245fc413882f105620a48b387f522e245542e682790cb2154422c842f0ba2142c78f42798b0e09e4201846d1e3d17361278f1322e60a1414889111e29142e8b285870cb20d142a884631e3a038c2d888250c2602f400383c888db161c1a285511e3a16c469242798ab6189c353934e846f15b42b585870ad208dc13c846d0a1640ec12d828107ee089c217882722ca359421b90308a1715ac2c3856904b60a041138827105e20ac41487ed0fea45c48aa85cd091e40d46d28da9114a4594340855112da40a41ea83d7087a10fc25184b7096a2edc285865908c6041c0fb8d791b2614ac0c980b9000e01f26c9c4f70e7a13e623e87a3001613e26bcc529031614c2285c4650a1635e431287491afb14a4298818b0a25142e28586251af3157c692c5d70dca13d25dbc48f206a15446d28da901c6118c32c867d0f46142c312855f0bb1142e6d28da90e9214a4298850b176b06ec0fb496d80aa359403e88f3885e038c99945cd87f20fdc12d8281044e209c8b2842f1aca13dc452848f0d02173423e84a307ae4e1c81545cd84b60a04113882722ca10bc6b2853f105e1fd4247800b086e40ac6cf85070872154447984f90b9923ce81585511b3e216607184630d6319f42e6c7a30b5b13d436b84ec89f302e40c985310f7613d2236d04f207225b41fb8827085e45946b28437205d09e61d080950b9a413c340896d104e212c23685fb1ff22ed480582db022e0b1c3e8834300a609e41488fee88db25b4416890b104e459c425848f208e1a046e08dbd012a0e8441285af0b5a16c42d9902f07aa10bc1f884f708da13e43e880510aa214a43a486b111e6402a358c2db058a1ac437786eb10b20bc24b6c25b176e4f0480545cd880617c404a825b0502089c413882f1056459c3fa91710ba202f41f1d3af0c4d08de2b6856b0b0e15a41d08f911f26096c340848f1a4a3e34413882d1056242c8b882371f0e16c441285f1253108de8a08d7907aa0f5c25184b7046e) (ReplayFast.packedGroup 6 0x15d48db42c79dea14f42a0868b1b761274163468b9dea14f42a08d391d9e123c163c4ed1dbd015e77a8a89007a3bd42cb83b510f6242c02b8681058e1a2c17186b28d17119c77a80570d02165c1da8875114a0b1c0888ecb08f113f626e930a858f48746dd40578d5e3bd42cb83b510f6242c43a884b10fe119c67585410a6614fc76783a9235638d478b86831016165c1cd82dd0fb2043c35a86b303f2060434582c7058a13f40a888c711962154431881b261e015c94946af9dea165c1da8fa91d9e3bd443d890b10fe202c2cb86af0e92150429f83a9235638d429e8d390a5a36ec0c987d88d5f3bd42a0853f075246ac71a86830a7a1abc3728cc509de33227d4cef50b2e0ed443d890b10ea2294233868108ea11ec0888fc91f521abc765c6e509aa3b2a7e4c4670f1e1e6c18587231f92134c7654fc98a7a14fc6634fa988ce14f429f8cc702a6081426987ab264d3e7603291b69513127c2498a891b7510a629e853f0852070c2954f878e2e47f27c0c5a7257123ce2a0854311e53c7e16e853d0a7e10b49688f1f0a5214ac73f87490326165c35a90650fb13df6216894c9ecf10842944f6388020ed279dc72323f9332629e853f198e1e3c3cd8edf0e4213446644f39884e253278fc5410a7e127c24b8e7f1d9e457c00984849e3b0ed493e83129e2f34e46dd4f158a8214fc2a183f507e6007c2bd848a9cc7103c8ce4e0f8a7e150c055860d07f532ce08f8aab8d2a0b424b0c40d12c12a662048aac951f14f429f840b0a55282e3a4852c88cf119c49ccedf121b14f4379c54109d9119e5478e0f1416243454c8a8f0d4214f4264878f0f3624e4394830b08ce2a6c379839114cd2a6629e853f1556132c54c4a8f89921e3c3cd8f170e4236ec49c8a899a723b3a505ca0b151e24342a0853f19662a2454284671d9e47a42438d390d2638d46dd8ef505ba291a659c53d0a7e14ac7778a911cfe2ab475d8403038635da556c53f0a860fd41f98aa1802215ac1e04a919c560ffc75d4a0b9542149c5568dbb07fa2a3c777853d0a86102c211841b1d7635dc73f85f1006602542c98e27076a2a6c5058a9110fe21e43fb91711046188c911863d1cc52a865568dbb1542389c20d8e7e955b243429f8d391d9e32cc5568467154132ce293808c9273243429e85410a7e13bc76f89391e292a563c7853d0f3632ca547c53f0a8610844b08ebb0ee62ab454a83dd151d3c5e77a890d0f1e14f43cd8edf0e42127478aca9f09a22a6a659cedf0e4232ca77bc34b06d53bc62a0853f12d93bae1a583689daf419435a4ecba3fa3b7a760c6950d8539a606b929e921b243420d8e7f1cd2389c6dd8d391d9e124c77a8eb78a7a14fc754c1c11d4f1dc4296490d8a82243451b4e698a822a5a731c7b5017638de0ff8dbd0a9938ce8e8813c9177138445d8876851b035c321828c9c5714fc2a1919d12c235dc2028eee9c4f127c24a8ef51c1f364c7674937830224da5e9cbd3071936f691986669b0304045dac391056524362a18541152614fc5518a87176a24341ee8d771dde3aec13f862d1c1d2f4e921886c921b150c2a08a930a7e2a8c4b0890c976b150c2a08a930a7e2a8c8ce890d950e0f7475d48e581c61182379c20b0f721cc448e92890e9d02069d8808082831b9429e854109ba2f4a044c5410a8618446bb858d121a35bc0a08d811b7a385c47286e50dea1bcc6a9803d076621d48a0808919e22ed46af83d91a8e34fc173833c976b21fc3f78bb4811307c43cd8041067a4b7c184806301112ed65da8dee91cb24346b781411c2e36f46bb858d11c9385e2468d391ad136f66bb824f04b6351c6788db780c6367e020919e9b0324346b78d770f1e1e6c6c0872109321bb42c68bf51b3e239647288ed10fa00f41d94d9f84b2354c12782db1a8e353c605c391227105064868d6f1aee1e3c3cd8d430282360439086ed05c62fd20a0cd431aee24346b7849b0f1e1e6c60586e50e5200ec2c683b310ee4554472887f1016367c3b7824f1a8e0e441b9819302820b646a78da585e60cda605cd43181636945fa4c0b9a8600ec2c68d6f09360ecc43f880b1ade350c6cf8c0b1b4b475434a82d91a9d302e29e8541027e137426a8c0a921b24346bb4d9f8a8214fc0848111021e35a46a7869f091534e62a0853f1a71364e34991e89a7304842424d378dca13ba695c71709dd25b61d491aa921b163429e853f007a25b412c8d53049e351c1c8833706820bcc37287171a9e360416d8683121a127c6a18d0d8ee60704296496d92da3432692c2e30451343601e858d076221dc8aa88e5179b1b948fe4bb787220cea5dac87722aa21fc3f7887522ca16c46b280550bb24ad403e4b079abe0f646a3496d87fa25324b0c53f0a86180630083f2929b14f429f87730a5123ce03283d291cb16342a085431b92357c1ec913f1a8d22de3d58754915b02cc0fd87a924fe4afa42cc55907651f6e3d6873125151cae2f881b78b2606da345c68b0e660b1a355c06f24b119063e187288c4b1ef439546138b1a116c23083fd0cb20eb42e6d2d30bb1158640488ad027e135423c455b80ba08ea285c5bd1aa113e611d823d0c821b34472446d850223321f1c27b1e710f8616d82e31e2d0ede20d835980b60ee2157c47900120f2a13cc6030c6508de30083f6832b15cc8b941158c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x10746ac42e59b2636ba05dd2d323cd016605d80571d522a3c02c8dc308de0b9469c8ed488df15042a185b30b621a2a172c53f0a86163c7078e1508de0b942f683fb0adf007c008814888df024c7078e15006a163c29f85430fe2209c1138565049e34d46f680412416038c9e980b907fa064c1fa83a7803e050a172c3a122c220948f1868d0d020d0c71c8cb31df5016654780bb1c1e3aa470a805705ca0e9c2a1854107b6339c7158daf08de361c1ec8da3012600d429e853300b2096c67b81050816116a02cc3a10be6163c1138827105245848b2882522aa09a434486850bb2196c32e8787108e227c147933100b20f22237c3a10be6024c01a858f0a8214cc29f8543049e089c413882922c220948aa82690d121a142ec8287051219743c3889f25422e8c2378ba0877b014c2b743a785ca2a3c05d8057074e150429f91ab1e2a36441fe83bd081236721dece2b006a163c1cd83b10be621d443f9161104a20c46ad82bd22fd0b9654785f30176383c7548e15006a015c2c7853d0a7e150c1728f1507ea0fcc0088017003e15cc2b591b70d4a214c74e8565049e173c1de8d0d0c4e196422f83b101c621fc3fb93d290a717cc29e8543105e20ac3fa917127a62a5431346a5880a0ef401a858f1cce35dc739839d0d4a209c74e8565049e3432352c5f322c220946ad868d0d020d0c7128cb31d15173e47a87f526be064c0a142e587fa2a3c05d8e0f1d52385401a80570b1e0b949af87f70fea21fc4178e9d0aca093c1d884091a190b9605d8ea9151e0ff42f98e0f1c2a00d402b858f0a7a150c20488f70c4e18ac32c82e5105e1fd447293d285cb17cc01a858f1d3a45fc2b28259049e173c686839b076221d48b088251ab61cbc15e86a502fe0d1c172885310bd23de01a858f11ea23dc43e88311d3a159412783b11a192a3e05d8e0f1b1607045474ebb8cb2118270ac28104f63852754c96101753a6e08f81429cff064c29543b5876a4b5c05f4e6383f6489a72cd1670ba138d62528e4a8177487405d4a0b8a7a14fc417882b0fea282a686cd111b6e3752505d171017e18ac46bc1931415224e2d9805304aa08ea411c41b259915962c785648e6b163c11346eb8382052a364c5410a860154029868b9d4a0f646f646238a7a14fc68645f78a7a14fc3b68528886310041d843bf841605563dc80d5871a235c1df40bb9b5203540aa8d9d006e015c2c68401076221d48b385f70842370c2e88431012a17c41f7887922e221fc3f791651c56339c29e85330a7e02ec0c981810a5a1d24411862301621964345810519ee015403d83cb03f2054c936819c817710846e18d9d006e015c2c683b110f245c443b915510fe1fdc715853d0a8202ec071868b0cb2175431186e50e9213ac6da86ed0d7e371a345c53d0a8611822fbc1551b3a00dc02b858d08020ec443c917110fe1fdc04a853d0a7e150c2958529129a064c3a48dc3017617c454a862282ab106c0aa8403129a370a239c53d0a7e11ae3b8852882ab14f42a1845908b6319c15391c1187103566d480571b46055406a8d9d08d6370c2d284270a82150c9dc83d288d7150c2a083d91b0e23cc67b805304aa00ac3458daf012a0e7c71585890be211ac4138e9c88d71f44239882481ab36a40aa839f00ae38ac2c6803708020ec443e84f91b8617c4410867f23d236bc23580d489f314f429f87731ecd03566d4815500ae38ac20080370b1a0ed443e839f10421cd47158401006e16341da887d073e208443a9167012a0fb406a82810e5503562a185411b460f646c38e2b19ce14cc32d865d049e21dc8aa88752282176c36488e1114210d406a80d7047505566d188931b3a015c0aa88f319ed055620080370b1a150c2a08da307b2361c04a839f1c56339c299825500a61bac1d88dc710ea21dc6c9914122ce1f448aa8daf047a0fbc0aa81170bb617649d585f70f5e13e2449c095073e015c715853d0a7e1a2c20d8daf0a5225343b88dc31b8e16242f884030d02224a375c58b00a609540158095076221d443b914122ce455411e823b07de0fac2ed85d90d9a035c31f85f70dd64a0c21a4e2b8a82150c2d985b11b0e0f646d148a3914610ca157c5630abe0aba713c58d04b6176a6ddc0d3041249ec0764d778a82150c2d985b11baa0f64733461380aa16c42c6853d0a86184c07193d89a5f15042a18de107b23a6a675c25b1bdd33262a085431be60f647564aad820a118254ac0e30cb2117a548c76f0c612a262a08c7c9273459c43a83b09197180c31848c7a4661992431c58f006a08aa3ecc11f05a10c4e2cd83128d5f4d7c96b891688cf14fc2a18e6280af015c3578e7f0b4e119c95c8dba88cf015c3578e7f0b4e119c3ec8edf02da0e8c697481b8a7a14fc3b8841b0a511f663578e7f00ae119c29e8541269213bc697871702d63962357c0570a7a14fc3578e271d5236ea357c4670a7a15042768c7d1902134c76f40578a7a150429f8ef500ae0ff43578e7f1c56165c5488ebb1dde10046bb8a890a5614a40c981bf0e9236ec01d82e30fb23b3c1d491ab23d238d433f8f1e8fb31a0476b91848d5f015c35784291aed1abe1fe84670d5e3aec2018eef273a16946dd936d1a5e05b449c46af87fa2ab2163c10108b5015e02b8e7f058e14f42a0841b194e13b454a468b8a8214fc24291e90032) (ReplayFast.packedGroup 6 0x14f42a0849b092a3b24695813087cf0b146c9858f003a14f42a083e7093612547648f871c9e096469b8e1a87cf0b146c980390b1e04bc73984911cf23e1c723825904522f3441491550b1e227c29e85430bae196455642c58072163c097801d073a227c2a0853f0a8611a46ea8e8b05c6125c73983a9235612148f48e250212007c00c85750cfe15ec1fd8e6d07ce34448fd82e722e60b144268567052217ec6ff44698072163c097812d003a0e7444f85410a7e150c24f92031be60ea48d5848523d23904084801f003215d433f857b05b20fec7628469058a0b9c12343e78b1e0e7402a8d17104e45943e8882507ce3592234c84f109a21f42b383b10be20ff44a68efa8263393c0988d22885310a42c484f91d0910a6688802d1c8e04c68fe825d02d61b948f7412f803a04c42b691e90852208c097442788364572098c3a3003a150429f914b025e12140099142825f04bc6918491121a34a2097c12d226a2a641d58055073a227c2c7825b025e37bc8f787e70fde009c372916511de20a46b283cb0bb2345c26686cb0f5e0b8c16f81310df21f4448c88b1094211a441283e723a63b12097c25b0b1e227c0b68137025e08a441388290fa245542ed86e523fa3ad404a8d6e874b222441742e98722369200ec01d0b96343200ec48b10be00bc12d858f0a82150c00e82e911ca125c24a8cc9074a0f646ea85a727d20f4a1d2ce6708e64de454c83fd084e1bac7488ea505023a7404a85f114150ba654a85410a7e0ea48d58d93090a47a447b8cc9002600642ba82db05d2127c8db82e71cce375c2bf824922be1bac14282911d4a2444701401d952a1cac697848b10be00bc12d858f143e08a4413882d1096229448593a31b960e944238167003a23dc35988e50d9e12a41748d9319911b3e2a08b4c895347c425446b38d1a0b1423c81590d9e373a00ec2f3003a3e1c6648853179a1aca54ac111021e2a54472869f11ed0e966eb83a50916217c12d802f0b1e08a4416890b0a7a15049d1884709e61b9438b8cc910a61aca50fc72b1a5e0b8c16f8cc91f0e211a395c48b10be05b412d853d0a82158e5118a210996287a245c10511e6375c03185630aea15cc29e85410a7e150c2e5846108b619641fe8677010e3a940088013005200fc020804307f6122c37582391cce3a444728281092a1caa54ac5410a7e0424088848b11c9238e0de92d890a7150429f86810d0623948d588f68ac7158c47b8f9d1bae172c4718a9f10a5238e2b188f71746211c7ce878f0f36172c54a8e6711c633243918de291c71e3c3cd88e30b4e1ca43604a958ac623dc5d1884704b2163c77888e507423e742e5803d045220bc43e8d430dd6016424a8a95124a3a444b08ea49a8700f42c7853d0a860ec41fe80fb08b5339e24b86b2952b12547b145639f3a375c03181f10f360ad42b18305048d158e7ce8dd723f6499c54a858f05b20a146eb80630522380c2b188c90dd5158e01c827b012608ac4139161109609a42b18ce6952b375c2e5805904720b94375489f8b9616ac2d985b1113e217c7ce8a951a1b016411c86eb196706f40464ba39f3a32ca54ac5b30b62227c42f8a950b56375c54fc2d905be23dc5d18846913f096c44f493782da29da44fc5b30b62227c47b8a950b960b6416d82391d6e332244fcd0d126e13242d885b30f1e1e6c2e5889f108e1ca40b986f5153d227e68684c90b6216cc3c7879b0b96350c0b6889f19921c843768a26913f1a542d985b10b56227c6eb82f3059e00646a84d438b9616cc2d8885291ef15042a188f69a1b16c42d98d0c9a2f096c1144a958b6216cc54a8d0d921a34ba673c2e705e638a408782c49967375c5d1c0631aa12e8620f9220960f00e409f4a9597da24de2d885b3126e33246c98a9511ca12346bb49378b6216cc2e5848f093a24dc4724a958b6216cc2e58d9311ca124402c93790dd52a3e0df852a926f34e411c48f79c520f646e648e58a82150c6ee83d91d29238e3c7879b26923cea44fc5410a860f4242fc5410a86345c1ec8cfc90a708e408f805921a21baa423c5410a86392c1ec8dd08f0f34e46ee46eb8a82150c5834685a2821f9a32ec24f04b633f2313c09f04e911be3f7888a811308e402c80891efa35642379220811301647be808888cf02246ac43ed80c64bf2172c0f9241508e602c8d4304723df46e1423980b2350c23383ed0472371c37580571c56163c1cf882110fa0b946ce803d07fe0ec2172c0590852350a11cc3ed00ae163c71580591a860b942b4856b0b4e36741cd803d0a6636a41ff83b110ea21fc8b09141104a20c43138d8b10e6361c1278229013e09dc13a82850696364415c82388c4f163c13e8903044e1594142824f19ee499c6c345338a7e150c05083fa87db17c42f98da91c1e362a172c2e500b2350c02b83ed22963672209c53f0a86104c8ce43ed87da119e2338da887db00f41d0858f1c56339c29983ff076221d443f887922c2459c412883122e219fc34486850d1a36443c38423108e362c04e827d23ba240c1f683ef0c4e06141a386430cba238a423c09f230d1e1e009803f05a233dc2b2827d0696362a375c5410a7e1a043418daf12da3642163c53d0a86108c16346a580b214f42a0853f191e2b946448c8b0f6224da345c11f0dd5196e10491748b9f16249de446f8112)) (q (ReplayFast.packedGroup 6 0x5068c481409a7f174c69f446f80aa4cec237807c9f9f1d343be86f89f930d8c168455b9b9e156a7d8c7ab0a9d3ebe64f84db190534fe1028d3e9f5305742444f87816e3e1a07fc15101fd009e01387d49f0f07fc920472ba47a1caa256c6cb09593df63da854e9ecf1ed42a342f190aa0bc23a8c91d25121d427b1c13303413cee08e81649e3f13746234d3f8f6a34fc2a74ba989b213745d44081805e020278ec12703ed3c5e3168f15a18a3edc7d783ff1f613bd67bb8f6b08063c32778c5b507993bbe1ff89169dbf063c0c684889daf00bc2b2805502053b3e0b183069d9713a43944eb5807a08a21f0c03d07c1156e2da855a9d53447c7ef840122053a768338f9b080241ba74bc88d0a8d3a560938dec918b23144344e91824a12221f0d3351299071e01a93d326ba089a0e2c71f0bd1068e1f08f2705b23d120d0c1a1038a068a0bec039044d05e60be81c702f1392e0e6819c8a670b8c24f85329c5700041d84e1b943604cc55a4e17995a18746574c518c3a314270ac61d0c3e31b2707c18f06bd380e03791729b9b01ac6e64b4b8c3a187c5a54d4380a6350a48dc203071a246c37e4dff80da12dc1eb4ded869a0b426f3ca6725f1377610284dd0d9a05443d8854f11a6203c42a891501fe05dc16e86f89bb71ec410284dd0a9d375e1918afe9bab0cac57c4dd187fe243a6a3c0451a8d373e41b88890d89373617c82469b9721d48b283ca9b870d4413b4155840605526dbc13702ed055626e81549b4b070c0644d89a3da01f26bbc6ef225d35462a884609a8f06f40a1801f01852af609b8abc9a8700c46a14d4580ca47aa6a1c07d2352243a69fc8d50cbf240432f4d3790fa24da14dc29b0cad34be04f80c696bf441c89184011fc51a16018805311261a1403e4b4796162d1c3108b5e9a5701941ea45cd8b9a0ec268bc01704e934362c6924894b300d452c4cfd89aa3a5a675c20520e933460fd91ae999309fc6684431806e10c25f0c03726f52f3616f8d8897471ea49834ad785ba45ba49ac385126914ce2cd8532955b163c68b412f89a204ba54fc0351d390fb601c83ec952b00dc7b14a918b1a4862312c3810c49299e26e92fa943f035c951494d8b36253248cc27f1231159601785649417095469f42c1807a0b02492c1fd24b50e6e1cd892492470e6c49142af855e379a4a6c03d076106261b5837303120d7a49bc58d121d246604991589227126c1d948f78b2e0eca477c11d029523a6020814891cb1b8c97148b38b3e1c4c90742ef8b6e16e43d140ff8d9a0bba062c423003e004c07f81b9018922c603683d2890300640ae848090bf16fc1ea48538f421e642a08161098a01a603481f6909f327464384d91505213642690c105c64022426c2db05b24132425c113049e092c72b48478d320b423c3c54301b607da395c20302ed1bae0fe8207040626b2098c4d102611b3e36786eb17c204cc53346eb827204d452146cf940a2b0c09b8ad68d67183405585270a3e0fe2326c64d0b091a963dc88e88c2718743d486648bab034c31e84348aff102c054850907f114ce01e8f1c8943027c13b448b8f761c821d4c491093a126c2508e8a829b082494a414183fe067a098c7b116f904be3d8820525664c62044c81b121a00741ce889f0a7e150c2e581310b1a04bc02c8239011234e424581411ade3b947648e31007a1a340a6882510ea0ec41fe83ff233a3ad20a6c5ed0be214cc75a41418916172c09782391a720164098858d003a05046a78d691c2e1a3408b84a5007a05320a0c48b0b9604bc11c8d390262172c11c8141003a0abc6db85cb0472163401e83a910ea21fc43b88a50fde45542bf85d519d6348c68284a51a8917563728239099a06fc35243a98a7a14fc1d441418b1a14f42a081410afe23b443e803d076613642678c8a8aff163444f85d50cb212a629e854302021182245c5cb025e08e44868059055e20e4179879b0b961e3c394848b058e35ba245c48b0dea0b1c6a9448b8a7a150464792ff193504be9178131025e14f42a0848b095213e663e84d3190112a6097890d003a34a412d8612891704bc53b4131921a39e4245812f026224dc6884131826212866c98e728263122c097890d1cf200742a084a502623012245c90d1cf200742e580590472356469c8e73094a163c73c801d055e14f42a083bb1a22096c0178c8b18fa136426b91ee88e71a5435e446985be2be2214c5a30c062a42209c8b312250fb616f8228877700fc03183ba87530ec41fe8a8e858b0d2c1b842af855e24346f042af803a172c1578dd5075204bc162893719f90ea62a0853f0a86016411c8d471a72104c6ee8ddb094a31c464483dd083e318a157c01d113e172c2c6803d0752016411c8d470f0e0e74252848d076621d48b288a5055e209434680f11b990ea601e858d003a150409783b310f6242c1d48ddd094a31f21d4c5410a7e0ea21f3c00107650ea61d491ab1b2637349be8df2858b010c09784c90f1e1e6c2e5928f0e4232146f986ed1bc104c617181311d160fb46f9413185b20b7c9a48dd51c8e38941798695059e004c03182f3010609041508336825f04bc1628d9302620b7c1f38e731c8e12447c38e7887cf364c24d84951d9235847274131858a364c097801d0a7a15041f381311ce6124473c8d2b085104c66c980390b1e) (q (ReplayFast.packedGroup 6 0x1b5c26246af880a1aba983c5c30f454c1610b829ea603005400d8086a5ff160c14f526f840e0e3a421c63f0cca210c147517d8c864cc4937828e84534c8c075413b807208a48be813a9a33168c68c8630871718f41c552fd8ad215cc31852fb80ca021a97cc60907e54b9e2ff8630a4df2284424428d851a4732044c08900ad0e2e3db926f07154b8e2cd8495022237a296fc5bb0bc946d62ce85730bfe46d42f152d7a752089271bc7b51c6d4b4e088810f21454b3e2db93e2a56f10e431652758f6a1eac62e519d893e4ada489c02d122510c62c6843097c3164c5f0429b8c0e0a6a8a8c1bf2339270610089c098af1ebc62b40ff863e03fa36dc64324e9120636d8480955b00bc5564a9f8b2a2a7a767c6e31d9d380e2e38e02914714ec4514561822215821bec37d22a14ac61c292b0a587195432482aaa57f058c2764dbd9b7a3df242fc43d10bd49ee93d92c3257e313a961c32f0666299295fc32d15192e962db85a10bc928d651a8ba709a62e9251bc4cb09b228da7d0c28104fa3e82847c60507e53f7e8478fde8caf16dc32b52b592663fac24d848d208542362d283a28833166c01e93a48197028420c80ca9f4b3e9484652b3a42a3dda7b3c7af19f9231e3da88c71ecd17062e08242a46b1ed491a866486332cac5a0831916454a8e5958b410662286a5a9c4cf16a50a6e2e0829aa54309f48425215a42a3c0294fcb830d4a2e4a94ccb2b0d4a2cf2949c58f00aa040a77fcf0d04a63bfa592ca1d165a0c5c5924f33a526095c1258f32a5273d4c1269060a10f3edc13d9086a42b0a0490a524f9ee2093c7974b7583fe04d45ba4f0185023c0290ac24d24294236846827b1fb53dde9279077049a3dda927c25b049e3cca8fdd1fb249d4a3e8fd8388a517082c0ff8ad4a3f7241c8fd5289893a3c6a941c24d1f3149fe12b824d20c5464602e9190a4fb3bfc1278f0ca4f728745a48331165949b6807901b0926404a92cc31324fa253287dc49321f548fe017807b01ee08aa798d24d247e09641258f30a47f48fc7a8524d84ae096c126905ea49317048b952438b820a648b9524182da2a6a91fc24f1e551a1612a8684a47b48f424f849521c548f68678497218d4146830827d20a14836126920ca4671a0c35a519d808a4672913c59d0bc948867a7824d20b9486e26c8c3ca433322c2678a7ca423484459b520596560efc59e4de796822cf426e8a1a90a70f4442f8de7240a14144294f0184fa3c0290ac27d1f29423e13d908e87c70f8c787520d80a6040a7d2c27d1f49040e01781030451482e89490ff220e123c87c5129a416123424c9128a41744bc2499124a40b217c6f380190911480e140924ca3671a7c8d9518584fa3cda840c27d2101457e6308a7309b631aa6dec7b51b7905060ff8140828f0c7c0a34c8f8f6a323a3d0c7b5040a48fa3cfc7a10f3e41960928484991f187c91f44cd899a461464284cf191d379e3cc85bf20ca457a533cde714ce29f21f0c59b07c147ee3db86648517098414551f194ce379c53551e98f6a48fa0cdc1f90335479e3db866109fb241c92744d189fa48342688a9a838f09ec0e351e38b4611ca8ecc60508720fca88ecfdd080644728ebcaa71069474602e823c9383080c0fc89c0a37f17f431751b791f21d2a8d9c12b09113bc602e8ef0810b00fc04251afa76201fa533cde714ce136c640414182fe05026f6c7a10f3e1e6418481f71bda1e843cf81231e39432e8758fb5080a432a8d5c7b7071946760908144a04b100481251958d2a0b3a62bc7b10f66315a0d5c02f0355246e3d9891aa30f311464f833114fd461626d84d518f9133653b8a79099a2a028bdc6a917e145d64729158a2df1ed4848515f8b7e0f428a7c569229d45669809308984f054c0a88c26a0d716cc835514f8ad6195a8a1c60507ed44fe007814aa273181c13a4a97814e07da268c4d1152d283650681391499299e5338c9a9c970cc426d8e4aa247005c1ea4b7589b22dd288ac60704e52df65be81cd026a4852889c4d9146125be4b8896f0b09443e3d5910ea22316dc2f2510b8aea15ec32b46cd826607e4366838c9c9704d4101891d0d9b21ac437880f102e392a0a3c1510d9a051a810c32317e91fa63d087950f3e1e6459087e90432086c5d44bb1860a0c0c0af91729753442c18447778eee28ec5d48bb08eef1ddc8108ba6a21f081426c8137264d442e0f2835ea18b17f431850938c0e189a848c1f90a9e234c468880f1026392e7258176a0f717f43195075805e040c2b2464d8ca21932837d041091a4092833cb971462136c5c65065898612fc0b083d4a0431ddc5d48a3496fb136410281352436294a097c4d902a604bc5be8497264d280655c8a2b146a04e4500477789b6135c51c46ffa08e40847c646fb8dfe1ddc37d502f8f56151a0a0c1410a913ea62628fa9097d20668f98512833b1d3c40c819ca05b1ab45fa4b198d521a9c58c502b922a23e47e750298d5a1d520aac33102a93f3e3548fce9fef3fdc198832514553fde517832b16e13d8e2a887208df302dc7b14147828e1be27f7c34b04e53fb63d8854e981302cc55d40e1803e00640704b75a4361522579c163061122de96788b6957b2bcc55e8ace95e704cc09a8c08957b04dc5794ab996ea2af455c4b75826604d45ba48db91b615327f1c3350e45) (ReplayFast.packedGroup 6 0x16e2b583fd068a4574008805b07ee42ec2178e80809f01c485883b927c2013c8ae4eb187fa47cc76884af1d6236c49b990b49da336c48594eb1a3e6128c6d885891d613a4674383fd080612742488e911b624f8485b4eb1a156096c9b8933a9d230ff49f090bc9d0f0ff42b683b89d031624856825b26e2359273dd1651ac902062c480330502159412d882f010220243f680b300fe002409e4e0787fa100c6b54e058d2636c628084889ad70ee4966915d0ad63d04008805b1a263d0a432c59f0b4242a2402d24b01d103fe0a8880501fd175e8eb91a483e715ac2bd86c283df096c76b41e183c24da46b541e19b623b447708e7b1c0e024c1408e05006a219441787f50172038c41491550b2a044c0f781f303c207a41c1838506fe0ac432c867b1db616cc2eb86e5067229047284db19da23b8473d8e0701260a04702803510ca20bc3fa80b901c60e141bf933f261521967688ee1022607bc0f981e103d20e0c1bf8db1153e3b9c125930b10ca394273dced11dc20a0401a85951cf638141c0838506fe4f1c758836b012a100c3a492ac9b6336c48bf4e7b87020e142f985f11c0e4f1c7584e75883647e26d8c381070636c2717d3cf22fd38160c98e049b630b8c16d8db125ca38ba0e4c5412549065614b917281df0a440ca887281d303a40e480ee9beb1eb40c08df489ff153496284fe96ef09c4139801f16ed39be9ac84ed0e4d390e2b485750d85345e12182410ae6345a710c6770c692a5e06f86971d21028e13880a3152d380693c80ec9bf70cd46ccc6d90e51355680c849521992f1e91e926c96ef15cc2bd82d117612c5e5bb8bf506662c5a5bbc32706562d225b7d1b310692da679d81f68c6f15f42b8863696cb1e4c2634b63a6a642a416c902696c3164c2c6859722612bde24684991fad296686490df092a40524b2c61f0c42333a46cc5790ae2178a215c5730ad617821efc21926090afe4728e031d9d09961c1815b1e3a08d636c830481833e84844827b1f8102661c1842b04ca03049ef8035057e366411a8e2127aa0b8c04c8b6c846b044c1c182d907be08d45b642bf818200d49ef82650856044c1c0838325ca38841ef823516da0b5499e8e42846b0afc15b822f046a259496b43df87060e145b082b716c503061c0837f1aaa4d8c0604265978e35549aa8dfb04fa0f7a04cc38307024dbc73781110132044c0f7879d070a0dfc46c8265049e08bc15482ab1cea115c2618e7b0ce612445b58b691d02134c52c48d987060e049b78e6f0742044c04c803527be04441c28225104e1f4411a8af6885723640608bc71b320e045b782d90855236646c811307020e145b2838106fe2f1c9b18d5491b30e041c18b77178e026406088d91c412f1e05782811c024d9474048d987060e045bb837f178e0da416d81bd1d0e355446c82811d0143e62d985d8a0df41bc82390ff092a4492837d06f0936124487c49bb8406081c4dd54078be618aaa02c0a103654aae955935ea7eb15042a193f4a807129499d54018cf6118296cc09f037a040496c53ff8b3a19cc318502b8f5a0c9448e886b205621a245bc7ab116d4ff6088847b892e1a0423d53fb854611722add09f0ab6428a94dc58f04b6159494d8d4ca6234c443a653f98dae12fa9fbc67b0e51194e1c286530f454fd62dd83d0a7e702941fb53f195d229f40998bf0a7db168c317492d925a21c41c753eb9da6125474153e98116343a9f1c07716754f862d383b88983321c2608c60a7bb3b7424e8db88e871d0c24c848f0a0239c23a1ce770926140476347418e821d0c2c253b3a7660f1a9dcc59727710e9e00883a6a7b70a4470140038a7614dc00148c1906223029ebcd27093a33d29e8c03712724e922fdc51f1969027629d8537013a17ec1f853cd8ae618ca9e5c7c327931b5c39053c38a6e14d428e852319254f0612c93dca77b240c14282aca7770b0c356917e8197011406543eb85c62ab2001c88522ca223c43a83eb00060ec29d2c53b0a6e4e929dcc4932771489691283b2a7730ecc91293b78a6e14e43408474a76314dc29c84930d02245c9128474a75f0ff41dc53ad8a7214d40b6849109c24e8445288b8a75722f444343e98a7614dc2f883e8a71f14ec29c938ea75322f427053a784b20fb29d2c09507d54e8e91293a18a6e14e40888476a737459499d539980aa0f1a065c1bd01954e368b0809b04d6060c3e8537f8be20fba9bec02b00f94db6413936ca6e3222c8b2883126db239c2b2861f27dd4d862d9805310ea4eac8a092f0a2fb035c8be535d8d6e1ae4326535b87061b643d14115815604529a5c06f26954d6636b8722a6af005401080c699a7334c124535385c60b6c7ff4c09816a30229a7ca4500ee27629a5c5c707a9131636f84c4a5df0d4c97753498d320b322adc4a50ab540b655a8077140d1a6e353902c8d2f1a6c34b87a2a68b16f4123533994e627b403b8b328d1f1a4434787a2a6531c548e953278b424dda0cfc1fb0162067a916c73f06bd47263d586ad0e6647242a34e5581ae48b2728ce551ca207da406c135099e05dc40684aaa647204c434838881ab1edc10580d4a6371b543698584a61f081c98746fd8d96135437e5319840e01dc987d32301d912b60a984d5095933b63da931a82631ec41928ced0261122e35b848aa617044c1278edaa613)))) (q (q (ReplayFast.packedGroup 6 0x490c3d147678db20c0c80f8bb08ebb1d9c3ae87a296bb2fc426e8a44846f10dc11b48db83fe236a5aac1ff24c52c1e3dd84ed0e5102062048080949f17f42ff87a2944b166c58348b78d5a136445b4a0fa0920b6c80348dd957a283c09c8a4e9147237451247f38fe6228c18b831117c92c763cc878d0e511ade35b86b90b092c1e01e933507652bce6bb912a94bf1f1c6fd48dd96ba0cac58e48a3949e0c3453644d789ae132c5aa433d8dae1b8c19e4865a18e123c86747f397a2297c1918c228fd73f6c2468fd48fbf2bdc7e884931fb91f5609088e88e97408c24e91048cc3025405e416980760ec2085c16902162c1a2b0c4910ac10d661ac915c8c2f07fc2a6457f8c3e48d22adc83b1299128630184a0897b08247f6447b8e96472c330446f9602274403b8a3085131b8c57940bb817624da0c1c5012365013e029804e81ff049428090651b6212cc2bd87de814b0a440cb404f84a24e5a019c405009e100c85083fd0066060c055907d04fe02942aa80ff213e041c22d842f05123cfc6b2888b10621592144c0a5020e463c0c142879812274207fc555086e041c22d40a5809e101420190a1030602940548017013238941fe81f701fe427c21b885f0ab60f5425e857307e6141c3d185530cfa116207fc04f080a11ec82b857f1e7e100c85081830152029404c8e2503ee053c23790a5015641f400f80331c3e0f0c14386ed2152381485184a501fd0a1e1ce825500a600ac2f9827f0b1247bc6a6817111ce45848b2938d123235941438289114511ee0278405006615fc79f8403214208b402d909f0b12096c9b8936d1aca458423d457f809e101420190a1030602a404c8e250022041491c455b886e22c2237c405009e100c85080330ab6060c00b801108de467c79f455b8b6616c482b805b213d11be2a884ed080a013c0198589080642840c180ab20fa17cc0158551003e005c1fe84a30ab6427c1ce933b08de222c4418255107e237482b867f0c2e36c42bf455b880a013c2a884032142060c05280a9013238941fe8437096e352422d446fa67611bc8b280e311ce3a342314471a3da176a0c1c04f080a48bc79f803308e2415c12a840321421f5483e827f160103fe202804f21460e8412a80530056024c2c48e1f1c46427c2ad933b08de0a1c445916501ce20fc3f287ef001a239c6ad8a0b1bde060c07f8d4c8fab0ff43169391085e427c0cb82850fd635948b688928aff20d41204471809e101420190a100b6427c11683fd00f600cc04c8e250faa15cc8fb857f07ee154c33e842f0876118c0718107020a07dc66c8f3f00aa3594238888b107a1fbc30b937d0482097417c90948fab00cc02784050806428402d909f045a1f5441e84710fd748bc79f47df8afe07da238c8890b620e742c48405009e100c85083fd005601546b2933b085e45f431683f520fa14040498cc9214611c43ef47d5845a100c202804f2142185c9338f3f08f61f540cb907c8fab013c20284032142016c84f80331aca222c418827f0ac911ee2018405009e42841fe842f22fa18b423d4617809e1014142829108f7246483e4033880a013c20190a107fa429c90e8fff0066415c2de867b0bca15ac4328281119a209c8b088a50c2e0fe468984f725a611ec85146178806101402790a1002e02ac8b9907d050a246203dc6090a0e0fe202dc437269500ce0278405080642841fe803308763a1c07a845c8067013c202921d1ffe429c20190a107fa35ac84f85b500ba01ec2178439006641f430680ab022a344c27b850725a6428c33d805b08c6154485284a5092234c41e6405ba1463ffc96980991c4a041479f85e922ee45e4852893300b5065e055860d04e900ce202804f214e19ec1fe8405009e48747ff80331ad6427c03d842f0126100c850861704fe065a30bc05d0b6a0e7430b87d4832f10e4969850125a6042404c8e25032e118c2a987d18d2e12221e4d3a9110d065e217805d0b6a00cc071844d1cfe02e46df87f080f7013c2028d6b213e01742da839d243a3ffc0198e1f080642841fe862d20fa09fc04985f31d0215448528e8708ba038c0828f3f02da01ec3f387eb22c245949c687d10fe624641e4810b01720a1c144819711453a1e02784050cf6429a740c04f080a0ff49ca90a69ad7013c20290a70132389420190a107fa10dc8f5801700da0fd428481f70aaa35aa703c0a508760fd26c6c24d153d35ae1fe9394903b15d42b685e0868b141c97c41198cf617a2027c3fd23f20ff4027811926e6402208cc40307fa35ac2c483fd0806013c1a28e07103a0464140825b200a07bc9b880e328063594803842f266520761fe91f882af0a0494d41199c0e01540158589009e363c6c6839d07fa119428081151fe60a0412d80930be607bc9b693710fa2039c072938d2676055c08c881c9c0f013c20183fd068a02048fc9000868b47e48014081868a10dc1e0800f00224ed41ea4075886e0f5202dc055094a4ecc23b404f87fa013c009915c809f3a1c703807107fa04b42018611015e013c04084c926e63ac41dc93e122ba01d402d90b08103013c7408e0700e20ff40968611015e4dcc1dc93e122ba01d485c90bb02da0202740c04f1d0e381c1fe84031da236c40b69373010242d2027ce871c0e100c7488eb11c0e0ff409684030c2202bc9b9804f0772) (ReplayFast.packedGroup 6 0x3ac44bf8945051225dc49d8231043225f446c85d30f5e421484c8fb50826099c049821e82870d7c4a28fa112fe258c012801502860da44a582a7026625f446c85d3202d030e40b83df12e90086067822f06be0a144b3802107224d9a010c35f12c6085c10d828912ee033c1428581003615c40108579002a3ac45d8894512fe1b1c26a82bb010624fc15680c31a8e01dc11086bd03450aee1af897f0ae2085c2bc80f91e62172c2f188450575262613e82811f290d7e4c787e906be033c142801b002a020c15686731311263e1af80cf050a4d0c153857106be26362bc85e490a3043c34188508603033c142821b042e15e410c83009313085c10c8f3304fa2624126825720a1262610b82191e6e092c7944987a0a609ec7cd47e9819e0a141c882a9019e0a141c887e905e20aaa3f4c959019e0a141c882ab0b02086c2b88217130e0d041b483730db21fa418481f10c490d7e067828506be0e44154810106be033c14283910556085c10c8989242a19dc7bb4989819e0a141c89346930f0e4419b435f842e006c00a8ffe86030c045d881e50f260d7a4c1c1e91db5260631f8f3e92f700fc748415f8f8e057a4b9c40127a125be128936092bb163c9e042c98b3e4b3a0c6c18d0591252601e918a928f163c9d34943841626ea49ec42d1b49122e369848a92371ee493a48df813e4bba429c5bf10a521763d38fce825f081409748458662246a366c7b116f9190e19186cc8c6f096c83a457784b64a4a1efc1fd11bd0e3e1958ddc85e304041788221042e086422a86370cf6041495942f185e20a9c8e0896a85e3115c4bd42bd85e221aa15dc2a712d5088606782210576098443642bb8576113c22b821b06ca0d9c06782171322265c4c9820b0c86035c49e822f131a0a244ca857709a6251a15dc36707bd08861b380cf050a0aa41b3836508ae113c11082bb019e265c4ce89a7064239a4422919310ba219c1c783890eea498215dc36723822662110c0cf1312260c1468986843f088410f82bd057646421efc3df019d250605a861f22ad24f68e6919b051d15f60ff91c487bf0a14154438f871e47341ef4347868e0fda175c03726bd033e17580cf12f6257410e898887bf080c4a440cf8b0215c42be857912de033c4c082a113322604067820b12aa03641ef8101020a0a9431d8217043248548fd89a2819f033c4cc8981054624f2067c0cf12e524f685582eb08c1033e8e6886f1002082c4c082170432192c33b867b053e033c4a0893d01da263c4aa493d8036005449e893f131e021c4a14941842e08644c0864b053e033c3dc80af24e225024c7c071216925ce1758981215611824afd22d06d1256e069930e92a718f4947494fa0c2093c87542eb85d6114c4a7495184060cb45e9494f85d6148c175930108a215c42bc85e5002a008406185810ae215f42bc8941129e25544b780b12179250e10c83e290db16042b8857d0af225ba219c20723550dde19785d317a50d1e28a83fa85d7260485582170432267c85c90b10546192c14f80cf03ce25041759357003600541a3896b12a602d433d808721790d1e103834712a202d495480eb12be1fe43ff8517113a21b44ad83dd24de1de42194347a6ae006c00a80870b0215c42be82170af2086433b867b21650bae10d82170432250c4b9899b040e02d4780837725521fe43ff89ab10b621b428b922d134a264c29b81850e6e49bc40f83470f660e2417589a906163ac44c750bd842e34fe69f927ca16342e485850bb81a64aa285cc2a5020215f42b886330af204142f28955216b16042b8857d042e15e410c90b39eee48544b750b1a1561172856c32d263142ae06f865507bd429e31e820b23f54296099807702f1428e3d4861d0e994016100807702e9063e0c790048eab081426c854e8ea71d543ba875285930b241af4627895e1aaa256c60b0c4d104e37e84130959428614882aaa13f1c0c38787a2a12b06fc0509272a11319ac33a868ea0fb16cc2c7824f0bb53fae3cc878d0e4138ce36a85c89b6300ec0888e33076524ce7f589331ad636c282bcbf10d4a2f72804c043010d401e3a2836c93d707fc0fe81fb13d5401610d82190e8a0d7a289c5130e7a14c2801c4f511c94006375838897a71edc5e9462f8b3a18ba7ffd19f1e613fce87b8fed8ffe21b41c44fd7a30a3d4a780c0b501d50f8e78083e29fab1b641834b5f96be440487a84031f853f4610081469f97034c9434fc1840646aa7dec1ed088504c610581309f430c9c1998bf49e8746dc468486590ca126424690e29e831eb49874f3f8f6e199a79dc18111b53c7639887ad0e9d3b9e2cd8a949dc34abc9904edb83d61e8a76bc7df1f793b461408fb29d6b166c75a4eb18db20c0a604cc0919d93a460e1936a88fb14e429b847c9d0f166c99b4971a23625c487884031f793a0684b82db21d125c61ff8970930b00bc2ca8e11044d25c62028fca92b326144ac821d12e139fe3b886c29ba3164c6e84e1f90760eca6fdc7930f121c926dfc5b523a136c68248495224d35de31f8c8e9ad7132495a4d4d84124bd42a644c789da16b42634d4985f6091a69fc25b250534c63da81810266236a3f5c7eb1f81336631e8d3e999318f48f44cb984121524604c8d50ffe4c720cec1390d5a06725e8c0df1971057e19a86d907060c1418181f102be)) (q (ReplayFast.packedGroup 6 0xe840888095004e0fea1d7c4d1029a35846c983af093619fa1d7c7dd0e2a135c6c9814d1ac23adc268805701120e941d4824f0b1e227c01c8771076621dc8aa907d0bb21b9432c8d188753093c2c783a9075e33c46b7816d122646a41fd43af849e163c3a7897f1a6a41bc77286c902da4f646d880b3075d1d3e140840507c10ea66888d591cf23a140b68a9f01ef03dc1fd43a58fba022402b824f0e2a05346b08d93075223cc6ac8e731cf21d3c2b485a31f3a3a147338a9f074a264a3a7c3a909ae23cc3a78e2491e705346b087dd00ae0224127858f113e1dc475b8d9309ae474c2d388f30dca1b0c2ed869511ce38b4718899722ca264a1d4c7dd0112015c127871509a21dc40a68d611b26135c1d48e311d9235bc24a8a2504f60e4477b8e0a87530eac3ee808900ae093c2c7889f0e2a134401c87711b260ea41d98a2510ea21fc43b91651062455483e85d90dca196448f91e308e615a47ce8995050235a44c98d5e923f1f740448057049e1c5426b8d4f153e09ec71c84291bed1f76994814c8e2b14fc3b8853d038614b2268c7711d6e053426b82390e2a3642238c057003a227c29e85410472104c26884708fb31234512446580c6142a1fdc02f00a6093403f425388ca364c69c898e829b05341fd8e6105c6365c3cd84d71c3a07c43ec830704a64b923ecc14d0fba0fec73082e31b2e135c70e87d904a70d0c0a6891f1bf2135c70e83fb1cc20b8c6cb811f0fba14fc2a0896d1c9e4d0431190d11c8e39741298d528fb3047c0e085bd12421f641b4856d05461792490d13f22e5247e0a683fb1cc20b8c6cb84d71c3a07c43cd834b25ca1f64183857b123d1f761fd879b0f1e1c8c0a6854103ea07c429e81e303d645642778e5087f7053426b8e1d03e21e6c29f85430d2a1f7402b8089045a0c1c16682cf003e1dc41a5824f1bf23b042b585a70b460fec7238e5d1c9a0ffc13e83e08fbb053426b8e1d0b3e1d3e34a8e7e89af0b6426b467f892a3b2226bc2b5029a48746cb8239265225121ecc00f25b50c1629e854112ea484426b8b5884a7124c5f3414d860a19fc0a6805704a602220a6c67f0fba258c4cd867f1d6e19fc6c9814d060a092c16f85410a8626a41ec8daf094a368a0a6c305061e0c9c18581f10a821e6c0a6822d060e296a0a6c67f0d420c1419083270a7a150429f85430ee22a945518a9314d22aa439887ab0e9e24ac490888d2326053472a89b9054228fa3eeceb70cfd0c16182867fa43a1f72182c67f0112258c185879b03e226ac18286950ee2269a4d5c67f0112364c2a085431d6e26a41ec922b05be36d46d78da319ee12940b98a2093530b7c6c3467f8cfe1f743b882df05aa08e46c8859f1d81269e3c7879b0d7e18e439446af84fe1aba3eec2df05c2371a33fc30b0f3607c411683070f1e14f429f8d391d6e0b544d3872327ea4d041708ed91c823ab474583a1023e4b942da859b0382188c167834b0a5a14ac77d867f1c321d241fe85f304fa1f724d3d1fd06161e6c75b878f134e1c9429e854122b1269e1708ee8934b4564728431fa2b234a218ec31f063a37ba4d1c27d280d267e1888c20933b2674193832114c5267650d8323165525e60fa81f103c607ac4bc499b85be36d24ccc3670565265e6d182d91c51265676a8ea51327129436249919cf23784694824d07c1263e29f8541128a25b44a58dae8d4714f42a086a2931b166416d923292ff150429f8e3912da3b524bec101055925e67288d2902d636d24bbc16d02de342a4bac53d0a8248445a8496b80ae02244b4c96f126d259e392915892c71c4c8fe46a38e3e13ba043c03f0d46021a4acd1a7150e1364653494b85c63b624a2c93f1b8e0b6c6c8493f85c60b64720401d80a6015400e493ba2ba0ee400791c291b319542a18385152d211612c82571de91fa670188e48e2b167c38a84728ea302c497b474185c63ff2395c6d70e491ade8aa8a0b05ce1ada00dc01b12a91af630d928e8d6f4d442ed458182a2054c2c0419f9026067a326c5511e1518e62cf86c28c032fbc5f884cb17d901b651a8a371472133c5d6406980da01a2075c0eb0ef24a9c3fc45e78896113415945e38c7a187c8fd45df884a34ba27fc1d302f506063d686210ea104fe0c081ff09fd00060008009027d17762eb934b1d9d15fe0ff857e8b7f1e643c687228b0b04dc19184cf02a61cac1c445819b9e36fa2bcc5bd0bc915c6018933b00aa222c8b287ef11ce01fc26d8dc8882b177c2ac85dc882700b468143018b7e4c1a178c9590d6d0aee4ac8740856f256498d426792b24d72118c9590c9908864ac91e48437256459040cd92b203320c7c9592375050e4ac90da8187256431c408392b21612012c4d91b6d008620a8600802b009400a81488037006c1af80cf050a258c187802105560aa44b582f106d2252c0c781fd12f20e24061886e8043006c1af8963061e00842c0821b0ae2085c1c89055056e0b6c4b4906306c61b0a00dc02106be086c00d8217002a259c4b187e906023ac44a283270442050c49f808300ee3caa110c35f12fe00840678285042e25f415588d90ba60e4482f421f8cf615c44c640218042033c117835f0436006c2b882170af200544b389630fd23ac418089451f42087c0a180830bce3cc20a1c2f10285087e067822f12ce0c044b482170436) (q (ReplayFast.packedGroup 6 0x4eac26f4653858e0b3a312c6251f8e09ec845462584fa0a047d146238cda4442287c50f1305064639e81908c030d540a545f7941e0b8c16c90be8b9f0da418283728aeb0b6416f9096851718fc1454563841a0aba2a1c59d25bd15061a58aa68a7f12e428185050a7b0534006885e875b166c1d6450b80d6019c0a544eb80aa09740b5802d00fd0d5e1ab814a834b06940a544e589b6491a26bc6d91fc5134e2158b951712186c5cc44d185c64672215ce1518d2188465040cd8b3a033497340698b461dbc33993ff25ce43140fa842a801b00340344301801a0c02265c00d211112a6006909e894b00349a44479801a293a238c00d0fa111ae006875c88cf00345b44465801a45da051c00d014503fe00680fe883300343294265801a09921f2c00d20c90f7e006884687bb003434b43c1801a1a3a1d7c00d19a50ea600691b4874b00349ad431f801a23ba177c00d05dd0c16006862485d3003435842c7801a1a62157c00d25b904960068124853b00349584263801a468a129c00d053908ee0068a5083ef00348fb418f801a063a0fac00d22f10476006811c829b00343d1414b801a07da09ec1fd26460f7a088c56302222d3c2698b4c822313645a940578ee6015a081c00d034a23ba07bc00d00d20f52044c7c509d24f2202ccbf1077e2f72006d22f0019015e2108634803b15d42b685e4801b003402b801d1a21015e006890d1a5203dc185878f0a7a15043cd8967001a24346948d931a461234088401d9036003407b830b0f1e14f42a0879b121a1c9418f400d8a7a1bcc07b8257001a00741fe813d0832106c73c401d8f3603dc185878f003a1c9412b800d0a7a150429f91590a563ba40c985990382052c6da932b001204ea00ec0f704ae003429e853f027a022440d801d1cf210641fe852b0bee06fc772874f1add0076044881b025a0534081896300ae016400e8d58829b108c1fe80f70112206c096896312d601646ac4089903603dc12b800d0a7a14fc044841907fa11aa044c13d01ee39e46ce896302d6022209ec13d01ef053407b81f523fa00bc00686e50e3e08ea0fac2c7029a03dc0068cf1006a07d468886a300ae2a642c78d1d1e7234d48bf8281104e20bc41591670fea45c411cc41b00f107d612982c719e203dc00681f5047221fc418917f1d6a0c4c69a827b1a02180c1c8877327fe015c32e86772141094e1638cf1029a03dc351805884733b9c1cd8d1d12c234d20fac49f092a34f46c98d22820714f429f8a8e803b166c006801d04b6040c0718238829b07d40a642398b36003429e8543113e096c556841910520ff48aa8e8d08bd078e414915527dd0536694802f001a14f42a1823900ae053473c859b04a6038c9068de10b7a19ec0f185e508b235bc2ce83fd1c5e3b92129c23900ae14f42a194008473003429e8543113e007412d8aad0b1e040c41480e322aa3aec2ec4111801a14f42a08c07180a134c08841f5801a14f42a0860083e3486426584d914f107ae61f84d314c5078e33d84a8829b14f42a1841b272903de0f181f101ee342c0fa854103d62434728814d12ee364c0448a791c9e4fd471a40f79a1607d40f8853d0a82078c0f58d970472394412984ea8113003402b808901ee2ab2129cd971a72393c017800d0dca094c38993411cc2391c34090fa84a700bc006823b80ae227c12d929c84731e3c29e85410f3613248ac8eb70e4905360fa81f10f1e14f42a081e303d61e6c39289a4829705cc4bc413d82e60446006853d0a82292452684cb1495017634085ce804f1b948ad402188360d62006c90d243a003401393f500420e946d14027829a0172006c021001a48744c7400d804e0174006813d029a129401085410a7e264c0a581c1128a08e4088823b00aa0f1c20d8c6307ba322211dc0211a7a0b8c67b414d80421e3c29e85410f361c848ac414ba43a003402e8993027a12940108945029608e2088c14d0a7e150c08882e31b0e36a411d850a8223008429f854302223b1411dc01708220fd211cc0211d160b8c6ce414b883616840a6854114f22b941e08133001e142c6c3413d894a15042468c7c822300840a684d71c8234f46f994030a16015a006d21d110e22f4455888b10160174252839d004e008429e85410a8625140a58dc71a7a0444248816d005a04f402a800d08f211dc5528a9309ca0f9434487b1027d052e0a682e30b321a0467b814b05d2361a0a5c055005e222c41887e511120e742da824d104208ec11385ed050a098c7f78d8a80bb009c0a684d70a7a14fc71882af1b6a070408f86230a5643440a58ee507fa35bc0078049050201642858990804f135c013805d1c6236d408f88e880bb094c0138021029a150c90e8945131e371c11c848f1a8a11946d18d8700ba16d41828d9d007a372c98a430599f208e2129d21d004e36d40108543131e08e42528d451b45009e12980210a86252c15780271a8a0c1425283a585c63ab2182c02104a6252c2488a88804f0abc010878f0f361c840138304855f00841718ee8804f1e3c010879b0e4224fc0a6802718160aba013c24f00ad008601083a50fba022402b824f0b1e1dc475b814d1ac2135c2d386c30d2a38c42388d0480430e943ee808900ae1c5426880391d6e05346b08d9309ae14fc2a183a90042119c1d78d111ce639e4736816d003a) (ReplayFast.packedGroup 6 0x1792348c69116f20c6c5174aa5a1fa411424f912c94671e4c3c4872082ab2e7c5198b8502aa2e7218ac31516491e8631f87a08ec72ccc63585d318d11b7e36f92a28c67168c3b184790c652a8e2b493cc9543004c8ff4a9d8f5a256a012c205004920360fc880c934716544d146af806e1aba1a3c60d068d28e634e8a388f4f1ebc3d34a99807a4c5220bc4172129104628084110ad60fe400f856d091107de11681f68b8b17140a6447b8f5211ea54bc7af262520360a9880c825f1ec409745fd8f5e48da1d4c5fd07511f5e3eb900f0922431a3ebc48d0936404a1a3c0ab068d0c563eb8314952705fc9764a6594ca29ac5f18327165d29c6190832714e1299653283230642288a532ca4d065a2c6a52ec32d1489295e00b9172862f267458a430da23a44ba0e4c1c9062e29341868a5c862f0c5c1918bce824f049c0a5431594ca0c5452b44819e8e10147a942cd859612041664a8fa57a0682544c20514c92a1e5438f0907fe3c3a543c40508023db2117cbc1045e30aa537d32f188129a6092847094b71eac8ed902e8a9b1eac7a1854c94a33fdc51d9021170d020e041814c949f080c8154a4b808a4f9251cc34f0599285605483f49357142c8b9456386e6158c1b5484b8a0614a2348c32d062a28b2272cb8d22262e4a22bc3c30db50d561e092c6865f0c841978bf4854f1cf40a642a583f21392146d24f04b6093483841878cf619f4083866f01ea041422b8a15054e0a941468b01030e28e43bb89de830f292c1aa86d9074a1c8c3ad869106e60dac3f0818686ab212c79889ab1296090c0dc875b06aa473c0c5836e949719048f086d91355257e4af83728d2b044c1258a4a84371a5410d4a4b822609346834a41a35a3d1a51fd0e504b63d3a51cca39170e0cb451d4a39865e0ccc5174a3795fe284c18b8afa946b095c1258f2e94432e0c9098b92943308b412181f7822607da0c3c38309da058c0a581871d2a11c41448e031069285622b828d054e283e185929e93bf2e4c1df8b829397141c29447e98fd20a222c2c2030b0926ee82d82551e8d26de50d8b4316462c5459e8b3702a2443a4d6c7ab23bd26a63f0852c8d770f0435d428d8cee0a3236fcfa10dbe0c841948a6e8dbf26a45fa45c98dbe17224d4c333065e290a4bbc27d05023e9a34bc2550d2d23a62cd824d1a850d7e1af895484e7182c139444f9362095c1f1435d90420a0438a42fd9e060a047a9428d82020d7433d82fd051a115c08280f5054e19bc083844e88ab2fc49098bdc889f1f0c1d283e30706113c26489bb2566095c4d882f902960d540d78368889f1b64394872106161d6c94c836b06e64acc17c82ae86bb0a3417e87c3054a19bc4b583a4851b04041468105054e0f8c1ae833713610d7612b8b1506732cac1868b22851b0bf43e18457089e097c082867b054a0a9c083828d066e0d72146cb2b167a2cd41468b10863309c43d180a285fb041c33e866f054e19ec07a8105054a040422b8455089e0c6417e833909ea3e9219cc92b1bce4d2c95942fd86720bf41c1896b06a225da1abc2892696239217ec38304e6028c30582fc867318b419c89ad06ae13cc8ac89af24f62114474435787060d5a474c9af23f226a438a89b711d126a64d48a14936f0a045e449a994320c9451348e985023c2a19cc62d07060ce4474835782c60d5c8d248e989e645644b8927b135d0ce6316838311d209cc13880a3125615cc00b816322e613cc798897113510c661538319067226da4ddcb2b24262cf24dccb4524262cb24dbc101148226c6843828104fa3e7a18cc1070cfa0a9c33d8105054a040422b833906ba0c6419c8de709ea26be76890e686bb3cc442589ab273e0d744a549ad84e62a8413849ab9e62212c0fb8242935328745a28b4902aa2cb2474c27304e215cc89141658dae05921d3c3a711c520864748820814f029c6e149a785de17924d2c59d12fd267e2ce86328f4f1ec43d38cdc933724cc53b499782d64b8a4cac61d2605264e3cc878d0e491e6e3cd80a293230adc390498f8ede168c4bfc4790c6125ae305896a92f31d1470747a3802e1e8a4bbc14b05fb0bf40a64975a34a1aaa4b5c35304e5259e1ee91f291bb2af446e8a9c92c73f643778fdc89af1f1c26b4961801a0f5a4a5c50b04810ebe0fb83ae908f1d8442347e58fca40624a2c7bb074924fe4d78317139524ae2649174924307dc123491f85f605320e4cbe3133e29aa041c1c90dbe020a486c4f526b213b245bc205116d23ce17885be8e2b1c54792816f1ee523be3788af291d32f2477e816f1e15227e1ee8889824a47ca423c76b029920865e48f029037409481c46e19f0a3e441ff8f8887ab0c041ea46dd8dc21b74041480b8c1205323f2c2d921351f763d787b119311f46382871102991e8e00f81648f370d440a541eb83d6310a38ec70b0e3a05323c7c0b7016a270a3aec5c51a911ac635886308e2b05cc0b590468a27144c29541b98f261e2439141ad837206b40a546f38cb24fba364c047083e34ba2e6c5b10b991ac615b818e8d47169420e86328d330f0404145cd8b1a173234bc0530b663832347c68f0d2e26c409c89ac8d2f04d409b89be8d1f26dc4ef8133138916e655582cd02b616e2344cb5d17e916e67ea83070b72178233fc59900723492336c6031fdd198601a86608cbb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b44d791f927c21b0236ec45308a20ab414282910a42106c36e8a27967e18745a146c186ba1b0451349bd92e22cca15fc2bf13772cdc50d84db1681228e30f88a2857f046479882bf099926ae5a19253167525be0fb89aa897712ec4444307a6960c1a167c123059d258e7988291089d255e30e92348d8326bc36088ee92ab1dc429848b1872e25ac0a648579326167c888426f84de0a7a41cc65517a2037c97f48378eae4392408d0cb04a226ec240840504aa41823c8c50f029516e62dc900f093a433a29ec7c7072a14f436b896087a3070c27243079d9e0f4445885c3060d1cb605b80b513791c564498685106e02d469b470d85664c5c1b384728dbb44ac7b990ff1fb641cc2c686dd016a1a1236ec96f121d1b061408962894b1954252466d947e05de12c8176894b037c14f4251894a3bfc12e82511f310afe14882bf0c450786410828103c1031e20780c68c470a4468b43038dba0c0a07bc449020e03da2f6c1010d9116e624c849b203515d653f85d3150113960808d82894b3ed478182551f2d11ce2128daa874f29fc30e8a8286bf31446264145837a047602283a7028a03ce07980fd02390ae615982b904410c3e30e8c9c858f127454d42b981ea0a7a111c1011b49086e08082b283c31c545d9417784ae3dc20acc5b30175051e14a9138826349fc7aa406980d20ae40348b0100d22dcc0348131028e061c23786951e9d051e0988069172628c419383bf1e9e008c5c1846f194e15e4910413189ca01a6034881b00d205643368159162a01a40ac8de70d42206c5a08a1b167a008c3d8820502622ce4360814682b301a440d8b4700d3056418b87c70222297c36c80690e4904465a88b6d16e101a60888159062e0dfc350806912aa2c5450d8b3d06220814591817704361d64610417786fe302a034c6a10222056418b837f146a01a400d8a4516a22fc410d82050e5a1d649708bf68223056418b87c702ee37ec4c98725074a1b5c0888b5082ef301c5e5806982b201a400d86a1062e0dfc187832714aa29f44da85b90412086c396875915061eac996415988e6008c0f086e506be129458a895714362cf41118205077e2cac3e382c70e4e2c74872815914be1ca483e85b316460adc47385ed02ee2092163c02303c2188c3868dfb21d23a041d282e3058e0b3c08f9014894b008c7a79221147e08742de8a450bca01dc0c389d888e7334c5e542b98eee28ac51d8b00828f46942ba8147164504c650d820516821ec458a80230d4204c467e8b2b1c3615d41b3847282ef0ae484b8839094a40541b08e1a82b3417458a879123c22c7439483a50dae2c8c59c8c2702b22d3442b8019102246542ba817699a7087460348df8dae1902386c7010e1a167c0f0862303ea237c87386730c61237e140827d1f66237c841438586fe0e141104c418f863cc48f08a5f05462862516cb730d2b0c9c51845b98b3e1a54888801d0bca310453f81f50b7a18747588a830e7e16e2034c695030e0c5c3e38ca70b3e1c048888069029a28b45b94ca79e62478461f4069862e0a843e381870d2a167c380911100d205344b58101089d28d651a825704b23dc42cf857898831a542cf870d0e0244442f2814d0b7a18c47994c3f8f8e297c1508a18984330845a1421b8b3e07d410d815e98431cb49704c0b8b3e172c3509111003a179459f81f50b7a1cb47588c0b0b721cfc5a14c0b8c3a428c8e58662945b167c0c385e50b7a00745168eb1069e16e25a3ca671475131615f82411c06090c0b084c49477008c51f920f244119b66f390e9160228ec8738677004643a40f08b4705c63a0480a811f01e23ecc13d9083119619b41a58769052a0f7a51dcde716020a047d981011a8e40541718b14903728ec40d4b0d8c7e47a251dcfa118162912515cb0d1f4228ec1948a2a98173e841948a809037206c5a04b4b8f8e2d2a603cbf1148a13645f64bcb94362cf426c8b3696e3286c1888b22822304445b6c327061e295218dc3210f8e0e9418d8a2d96da0c9c1878a2c96db284c1888afa863728ac57c831b16d92d465e58a4506362c525a5c7c305652d1e2f4868916fa4392168c12305a10c865b8832116a10aae5a58b46855346ac1c68c5719b5088615481870555063e36c8221031d301662385d318892f3e64086a5187908fe1a9836a831f08fc0c74a09827204dc5044bc985ea0d340a54bad891e3eea3cec1bb035e052a093c2d122160f7a091c123024d18ce31986348f231e743c88728973f1f146cc4b9d86820cdc3e28b878db21c825c2cb171439206e58a832b14351d5e5808b970ba62e52370c6e11036100c202901c8c63168c23c87570c6108fe11f8e32963718141f94b1396260efc58d450f8a1e29a25b8cb7114560cb457c4b7d97ea2c542e98bf296f318141fc4321864e0c84517426784ce3faa586cb0d1baa284a5b4c7bb0e451f0653b8bed02662b8a153c7c1054d202e88583c08c0b181440544f989f229da5aec13302f12d6630286090e392d4e48a88f910b92d466eb8a1280e741f42c78072862f0c5c4ce8a5d17b92d3e4a28336969b0e94490495992b2319a5a4c80f2009182e30586070fa12c961d2833696430c9c53b4aff8ad23af2579cb8f146213545cb4abd8efe4a3251bc7c51ec526463dd8990933f0ea44cf46918d2228da554c5730ad6) (ReplayFast.packedGroup 6 0x15142e4436f8cf60712153c7c506dd09be1bf82a681bb03741374237881a08da428c111136d040e0ed810285bb0b7442848ef861623ba4d6c0d3103d02b60f281ed015925fe0a3814c92c702cc4e942d1a366120c2448289052e049206fc65501be0b42249cf551e8e124c7a6417782ee435a198cac30662280a49fc85525a9217e3db838d215a21ac0e98b488f4f018c8044791984a2f443d34381896612c43c842cb87020b2a3e7c06510bd0e4e1c987ce920f443c53148f38efe26b2451c48312650c6e3d786648293154c4bf40f3a26e03cc18d414383ca0d34184411f8ade05240a1811f06110b461688983029521b67bc824d20f11e9e70182410b82019c22145c98f4e1eac3da8ce0879f0f3c2e4435ba16e10047d641b589d20d020d4c1b50352052a061c2011ecd02b605680c285a3052c1ad82d085631294158486587ba47d2394c7292355215e53b8b3700ee27c23a8c78b0ea120de2e986629023081466447cd8ba62a5a3d1cf5f049a41a23a8c7930f32020a398c0b301d11ca64838662832312946128bd082271004202911e802f090c0fb873f045a044c1218241129607dc00b801903211c065c68c3d18c227c464390bb18dd1ad61048750898b188435a415982b2465a1b7c6d71d950a1e2a8802282b31e3c14340998046154404c867b00d21f0c0ac4099822219ec03487c3013205667588fd50db2056c3918aab069e19bc1d241518c8a0c1204cc6770cf601a401180990c8a0e1438080bb8eb612a204cc0990cf63cc41ae9205054602ec78a819713622c2457d8a1315f22c3c0a8910f160902ee1fe818701920d843948b00813319ec798835d240a01a433d80230f86243415180690dca19ec04c80231e621c0c33788b1160213141b78fd7017616cc828409982b20262322c01b0c8a191c47941598226341c72b825502b11cb63ce85308e532d0c59e8467164d1c063e18e6e8d2324fc4e6463984123ec2115c5f30455179e21280c88a973c8424f8f748a7b0ffc7a544f9837e49ca240c4811e0506de2f981b6898b4a84875406989ea01a225dc4c509f212ec53544f986560c8c62c4329962e2e145238329151913165fa8be30662293225dc325155d119e310873314b50f066aa90e086df4204866435d8992008a1a3c01700f50c6e169913684571654708822a857b3d541718f18853f0f7424141f18782487a094c2e105aa3d12053c1f109f1008e36081290046029c9c58726814f029c5808023014e419c3364177a1b21bb486e4129853e008c053806902ee0acc18d83470f8a2e7c39481010d221b1c36b8b8906ba432c5808b9514622e0c5bd825502520af47e0431b88a601a20bbc29f0046029c1e8817706360a84233872723c230fc3b8836e88cf029c58080a714560a7c01180a7106e2bcc262881117110c6e011829f02ee0f4405382ad08de11741ae8655068e478418d434780460a7c1a3417780d21f340538453171a11bc1a387290dae119c7a781771601119e51884cf171d0d1e0539067145620da14fc0690046061c053846f068e0a7c5cf86410d221b5c7a78a31171e133c5c6429f814e061c14f4347814e061c034802308de0f44228835d068e31045804347814e28aa011c02326e6106c011c0690232029c01184670cf62aa41598857089a04041a383211e2a2e221a3c7c5070a0d1c1fb83f30572005c2838b4c88cf008c233436f9602134c79942bf96160afc5874023814e0464011867b10ae0dbc6fd831a857f186c581402380d2046433d82bf0a7a00745548395014e21b41c2837b264a1b5c15b888900450dee33d836f8ee218e2011c02317190d76781848117110afe034867b014e172c29084450a2a18e499286c70db22e645c88b9517162dec29b87310f5218f41bd916a80472194011429f88de29448338f4e84371db431a41e18cee086a053c6c1057e029c393938b057e029c39383d1053e0d741108963243a1dc40f0435d853e0f4415f80a70e4e48743b8836f03c3286c513835d03c2439a1b7c0a7057e258c65382ac853f0f4415f8069014e2e7c228844b053e088460c896313623c5c599429f830e310490e8a1b1666273c05a882082371dc41b940a7a64e0e1403482bf0236088433d83d10566215c554801d0bce114c07a829f00d20afc99286d918320e1403482bf264a0acc10a89af1362029c316814b1e2a12ec90e893303c22a1214fc59f03ea1dc42f285bd053e0d4c8e7851906dd119e034867b08a60aca08dc0690cf62aa41e88395070a0afc23387010236228c29ec0f5055a037c9fd411ba64a1b6436b86d51bf60f441ca89b10a96029c29e814b0f4609d413b82a106c24fec5e88d1302351c0615f867b10ae0f441c287010b3e07d490e85e50b761cb44d8844f06ba286a396c3531162160c1508bd127f5119e034867b003a2aa415f83d1072a0e1429185210a2a18e499286d70db2120c396811b935e26c4432854b014e29dc0a581e1023644fc2334639803a18e24cdc99b016e02d44e2499b95de02c44fe48a3a64a1b5c36988890e5b48741ae899a8dbb061c6d242bf857e1b0633b8056857f0f4415f844f13763e9215fc3d1057e26bc36f83d102320afc03489af0cda1b7436089bd143a25c44518115032e3f6c28c82a10e59287633689af143a48741ae49bd8cda112c31689bd0d83)) (q (ReplayFast.packedGroup 6 0x1192047d09d04ae00bc2ca827d0be6089c4139161120609a485b808f081e292c234900c817b026c1dd8fac813742740a2829120fe0a1404d8f4500c602f407290c2817b0104860922b020a16f43399217056603340af409b808243040a282991c7a01c4011811908ca025c86186730199025e02090c1006602f2020c097213a01047a2858f028a0a4483f8285013609f42f98565104e458449e82691f5a001c08e8bcd2019026e0a2829120fe01047a28097213a430c04d827b1f5a0474806816b05be04ec0c98472813701047a2825b15f201047a28145052241fc1428565104e458448190b7105245548618097213a096c2c78e3f1c760b7c80680cb1f5a2d44134855f0bf217d42ed80e70bb1025e0a2829120fe054c7d6809704fa430c1c881e0812f054c0208f45028a0a4483f82850aca209c8b091651206025c85781e303de1bcc6b282012591025e0208f4504b60514148907f050a15944139161120642dc0a98fad0142163c14b8e3d1c7e38ec2e38dcd0362430c2f98269000e026c04b8a590c6e038c100823b201a059c40f41b1814208da0a9c0411e8a096c2c78145052241fc14c82851c7a38fc71d8b5104f6297c413882f1052458443e9155127a09a4861855f0bb21964048899f215e309417d846a80830514148907f050a018c02083bb1f5a2464019883d233e21f4021894d215101060318145052241fc86181b1213a0964020919e81cf1ebc37485ea8083427401f80411f5a403413d846881cb467c01f80411f5a403416f891081231594413916504b600bc2c7839d0b6201540f7929b0de6359499d80e701ca1ebc31e86cb09aa054c048890511c24c342f78033104a1cbc3ef4091916a076404884aa83c7163c12d81e30ac91bce2c7825b00aa29620a2c145046b48bc7a24145846a430470190af028a15940f7882901c61bca0a2c221028a3eb471e827b12fa41fc1a88353072a0e5c4b746f3a2aa1bca4cfc63507fa24dc20e90a892fb0a0413d90c3252241fa379c2352182096c2c78e03215e1bcc15647f18db22da209dc0390b1e096c556813b0a8b1514417414592ee427411a90c107763d142c78e3d1c0642bc02a8bcd028a403208ec1bd1c7a047211ac2351f5a19ec4be4235a4be01ac9348f450b7a090c71e80bd07fa00cc8618673242e267c11a40bd8b7a1fc4121925f017a01ac11a81188fe32d24861893d107a21f433d894d161642a205ec0bd07224cfa05ecb49218600bc071828116a202f43f8916112ee24f6142829112792d4604a8093216e029483f4b498b7a19cc913493d923241fa216c93d085a1dcc1ecc1870c69098e07184188363041420c410387b2017c00781030362098a166caa7106a0b32329c3b1121e194a402cb79003e11c2219c80508652d1e7678e030bad2c8e9178098963b18fc6de4b1b92860e32451cfa911452c5e029824d14b12c2e2d08578934f16744d348899112052a4b1c96317351a6634c8ed6960707ec058922895f718f431f8bc495ef04140114af38722008a577c63f125e0c6c66f43a1a02a412482287271bc501761d0805c82cb0e940b24ac38a0629a2557c1870115116e90e906e88b3116c22c47e38ee21c9a35ec8d503a649120ead28119d6074c0e681d50fc51ac631e86bc87530ea4358497fa5de25fa135c5f304d507c60fa81f095533dfc13e8f9093033b8449244fd89fa2602544ca891896080c5454a8984162a2239cc73926612a5e1c8901a951b44ec07446798116008a03ac5bb00e917a638d86790bd12a1e0928e0494bf00d41134a59805e46ba515c9f901622bb2028c55100a2116e0c3845a875f28ac835910c83bf2f4422181e703be07b45b283ae879f0f3c15d4a4385f6090a34ccaf70d323f0a1afc35f0c42290a15fcc7501ae2ef2155c2ab057d180617c8601123d0a6e17d829a949b096c3284a3f947e29341018be292cb259470b4a438c3e317251fc2050416290a51dc551126522262598888946b25c4328816d0dc128ae2d885b520e128766c485da942b0d9c110484d97ee2fcc30d8be88efb1df437b47d78fae29623efc59524062a7a34cc7df1759182e2d387110c161a620d1c1a304b621324fec4d31eed1946543865087271dac1c94983992e174c64a4511887202a605485111305273604a937e90832ad457685d315d51d4e5b791a487eb2ad459a8b3f16562c041fa8b3285071d4c4208282938b1d943ac8982937b453c88849bb85420d8c94849b7988a484c64c43f781520fda4d7c7130bd1144628883f8935731845c6861f19050e2e30f838a923f0a6448f42cb82460b2a14dc29b02990b3e5b082cf220a164488142cf8b12162c88342cb859e442c165481990322cf22bfcb11156a2cfc59e857f160114262848a148227044c20190f28c631e4c3c4863092ef0e4411048199936174c64c45a58b4a09e2387c9771fbd15fe31f857e8bc72cd459f8ab513562cca1fac1fd0bc50fce5ab8b450c362d6a06ec38316360fd41f982fb01b91bae82584051f1d194e01b8efc8ca33d747ab84031e090b2e16586528b8b14a46bc8d7d095e206220cc67717690bde4bc82f70fc10bc63758a04856f0bc415b84188b83090c2e091cf0b8917265ef86a517f50cc61988bf48a8b1fb4004807e88f33a849f6870f0e0611e2081c1e902050f3e32883ce881b) (ReplayFast.packedGroup 6 0x31c827802b204e07bc05c41c5810e095c12d901b038a41320f7c08703c7108c9e241e189ee4dfa0d6c0fb011506ae21b8d2a834b18d4231852502b1031e04380568057106c9b9802b27063e4a015c02b1e4e031c81d84092599031e0158f27211a413c0638a9f105645c441787f5104e459c1408035209a163c11c40c780563c9c082802b1e4e413412787a71fe100ae015934d209d00ae82680c71f261624015808705021594413882f1056459c3fa917103c240c494d86e50ead030e2c480c2818f413402380870202031c36492d120763fec827827d0aca209c8b093bc81731d3c7c940878cee413c0d28ffb0be602e4813859303562abc793865904fa26144a483fd080a20a433d8f9322aa41349f78087009d069605c9027035619dc8278aaf1e4e196433d904d009e1d3c9ed8f93206201ac0f140b9817219dc82781ad1f2606947fd8281155e3c9c32c804f03c64f6c81841ad830e06943648ffa834b19dc8278aaf1e4e196433d904d034a3e4c20f804f04fa078c043d031010e380a0d2c677209e19ec82685f3035609fc33b904f155e3c9c32c898503c6100c0d29030835702e4557825b1e4d00fe01f92fa834b020481d40878172061c0648087052e37140d68f27035601ac0d241ab84b619640f19031184a098c57c41a58cee413a05cc67b2099026e4bb867b01360d0c314830b052e2a5c05c40fd82023e4a05ccdc50f3a0da204dc09b209e16742bc409b81360c2c54b822081373714148829701363fec05c8f9307222ed407e8341066e1c6c30040b9815e48bc6ad883d0cf621f458590270b261014329409b85223fec14b82990c5216f414281a51f260e44049922f1e4e00ac0678dc50136413c13e8d5b107a19ec3fa83690566064c07180b8834b37141c881ad06d1030e185804f01860a040358f928187096c02a802f14b2089c0d5929b03c6080441387af19fa4e6a035cdc504fa01ac7fd404f9fe206940278f9301864e0c81340c3805e095439a882922aa163c2d98a251c4e0bfc26d8b16809f3fc40d280c3005e095439a882b22e220bc3fa882722ce163c027904f03c21d3c81341e1810208e481d40c384aa16cc029802f0e6a209c8a0823d105e1fb48b280712062078494d81e3079607bc18e80c2809f3fc40d2858f009e0ac417fc2550b66014c0178735104e450411e882922aa20bc3f6858f1c4e01f487c8b170f5e3f42158d34d204d06967f882b1034a3e4c140827b209e3fec33b86030d46409c38a888111d106961588ff1034a10b482741a58202163c12a85b304fa3fec3649027126e25a443a887720362a5c0d242b19fe20ac417f83d11f250bfe2c7802f016a1a5a158c6590c3e015c827426385f20bfc80d82d50065013e017824d044e20bc3f6804f077a098c80d42798c920ba2134c403206908ee1e78082846f10249b940c78142031a0d2d1410d6d06660bf8198810b09548b18a0a80c300dc1da405f9542021427a913700c2017c10881a4838f167497e81c70bc108d66518c9f0c3a2e5a112c187074e28c210bc2151585078679386f3206107662258700838f1c6438389a48363390c80f417d852a195a0b5c1e503d21e6a0b3cf5505b63cf20a9c03504f64f4a0a2c1f903fa28ba039c035049e01ca09dc6d916ee0d4c1a5815e823b135c36c82651c862aac5d841038ee22da2077c6e50231039e3cc87930f16003c009816481cb1e4c3c581f7148503363408ce680d70a44077822100ce01ac1ca879a817f45fc41787f5104e459c01a85f1012a0fbc92880bf09ee235a065c29110e6188c256909303e6251496540978ea212fa048c25705be265a047c10525f5010612583ec8067010482c8033049a08d2019c0cb105e21f404890a900660ff44a64033812242a436090c30b2a032c41787f50fda0334071810502023d147d68097050200cc857808f038e4e4483f40cd812242a436090c31b4a1d3c7d6409181224e0c7d64091883602449668f4481230394065882722ce00d441787f5105645c436090c30b2a01e485b8081215e38fc71d809126e64302048c09103c5032e02080cd218219ec0658fad153e430c2ce80e70206427408e907f0432180c46583030d4626ec85483391d690476081909d01963eb454f90c3006a463413d90a9044a4e7416f900c82070334860830b0082416407381051e8a014c07180cb1f5a2a7c861859d0cf617942a185ab215e4df459f87e70cc645948a088ff0d8a24fc97840e7819a43040658fad153e430c2ce867b0082039c4a490a9083a117413c84a50559039e06690c101963eb454f90c30b3a19ec71e827b20fe232c3b4875f134d032e06690c10cf60104080914d2152166c4a480cb218609f483f809f11c640341f68bb52139032e080867b084a11cc9c280cb0a4a0d9c158845e819b03341e88fac819b033414086c1218503960728fad04f60a0483f90c3083a19dc2d240e582021b2483f827d25a2430a066c58f1c7a159439a8a5f02fa3d140148fad201a040c8cf40cb8942179c1b29316817b00fc2ef407580de01d204bc05526f9023e7d690b706b61982020c235028a38f410b8299008243042de808f0136430c04b8fad1b02010433d90c0813719cc2ce83a9242d023e02090c10b7a0514148907f05320a1471e809b1f5a02f47a28023011e430c3399217019a))) (q (q (ReplayFast.packedGroup 6 0x2e54634815d15d6149431a84d302bf0e447a9415d816e3ebc326414782260a8410c814702be05745e08c7919362a0457d80d70f6a0814332837d161a24141398c2a82bf2cd450d8de710222cf20aec1870fba051c10c82a1022620dc47f890511f6215448a88a1232605742e98c7514fa2ef419986fd10661b6c6458c290786400a0aec219028e20dc482888d030e1f74150815d0226057c6ed8a5306ce281a0a3c2a1028e0574089818714fe31dc64c8bbf193e376c46791931cd209841b18c3484330a840a3811902260404082818704322cfc53f8c7719322efc64f8ddb119e08968c982a8828f1ddc0a3421982ba044c08c8101020a0a8411287b505162f0463c8b4115022bec06b8219051e21244468755190908665408205178208b411782511cd2212444688a104323df2145c28b166a2c4450d8ddb119e464c734826106c62c9a145c5d305162eec53a863f040a13746de428b8f6a17f447f890511f6215444688a12326376c51e88330db629541e1892b1d2d089608982a1030e31d440c8b3d193629f45de85fd06661f7447f88fb10aa24548c988330dfa39546148c8b045a0e44767415d830e05741128b93046b0c3c64c4225830e057411a82250232044c08081050542376c26e88cf11aa051c8c98901144e0a2c63b8bbf05533954734822d04a309fc1c88250851718742fe8c7a82bb044c150818702ba327c64d8a8115f6081491a415d82260a840c387dd02ba379c3bb815f18ea32645de82bf15de0df44828c2904e7228410cc4571255057e0c387dd09ba28f453a8a7f0aea035c39d837d078624ac52a415d8226061c0ae8b4318f6328464e8cd915050576150815d0432206c0af816511fe241447e8915111a23e442e8ddb1489057e0c38b3f14fe057c6ed4219854205740c38819167a29f464c8bbd15de0ccc47f891522f61bea0b2c837125e2c420afc8d311a21f3448a88f9194221745f94147830e2e4c5188b9516ce1d5c1028b1c8227044c224844d020a0a840c3839115e613240af8a150afe051c55192270ede3cc412187f109e9051e22684490226041457984c902be051c27a415f8542061c269815d02be29f451e8a7f0c7e231a0afc15f19423264233902f186a23441b0881315d61be45f9415f82be2ef464e892f0cd22414619881706c22ba437c8bf082bf08146bb91e911e62f0a0aec187172628c45ca87a116cd051e089844d0542061c50a83630afe051c5c98b7f14622dcc5ca8abb02fe04cc3da88da828f0a841b183910426028c0808105089d044e2248be9020a2bcc2648113054211342248b89030e319c5398c6917720814193863f1b7a2c347be84d311a6233c50a8363101e464c56f8c31051609545ae411388922cca087c15f0eb61d9a051c7c706fe09cc051813b222a0c640ae816102ca098a086c63f051d042e3ba877c819b108c2a881c312a9002e2089376800318441fe8113073e17c41ff840301863efc00086210e1e39d47c792cd1e1a35cc2ca800b1f6a0b7c12b8b1f0ed60d648ae83b91fa60044009856d23e625fc2588022801708646b9800b1fc245243b891d30022390c0a3860a801739d47c78d7305c60d648ae83b917ee3f4c00880130ad615b43b5854123e609dc13a897f1f560d0c14884b909620b7456b83ae8003044c1ff840301863efc2ca85f1000239d47c7400187fa0aa47ec800127163f82000cd711aea0b8c466849d019a209c4178fd322ce202445f810b259a3c340b689310002002c086810f1f56121c8d984a309ee0fc4270923f041226b2154d377259a4e2c8ae835900a215a42b68f0d1fc2003c0098fd3085e47cc46684a3095e209c7e28bd122ca01541e685b522e63e62079c1bf01e500e601c867f0a8a37a2089d21d206e0f447e6861102260ff414082a9222e4b347b582b1223215449bb938b00a245742768569224210bc00784a3095e23348848bd1104e01548b283cd0b6a45cc83642b18c220f447e6811307fa40dc9668f6b02da4e2c890849d05c62922154c3fd06b107a62a987650a61076e29885ad108d065617185910d02125c9fe88af114a20c448484c511990336416890b105e00e417186810ac203320bec1e903b505ae0f3816a81fb181c0be40fb881603f205ec0fb0179019e0338194852f44cc154418f8706063a08fc38305a1005600a811e84c70dfc45841db83b6143a11ec327214908e69b480f283df13648e441c58d7a4a02035c06b16e504963d787a9194503e60fc81fb03fa26ca063c337004503165f48b89043a2cca05cc1870f8e263c391409b899249da043c0870f621ecc621408799361ee4623406b93b202c4562404f99e614042bd8e0709120314092402b818e413c0159027009e3e4c3a7806b209a48bc04d8f2680d7031c827802b204e013c7c9874f04b648bc793404f8172031c827802b204e021c027922f1e4e026c06183e100d6008c7f88bb501c623a2061c3fd0445013e8268101009e0ff46d2404f81724124027901b0dea09640159027038a031c8278d0d07c216cc0358ff0809f021c0278f2701f22ed2027c0b92092031c827802b204e096c02780c300d640c43ec83e120860ff41ff8ce520750716015803d204d026e12682571fe2026c80d40fd886e014205cc0b901fa48bc79381c50056409c063874f209d02e69178f27038a) (ReplayFast.packedGroup 6 0x13a43e2872a88ff040433b80af0c2211cc98b846b8f0a14dc0e581d70ef614d4292851f19ae455c4ff407580ea1b0477c42378b264dea03ac46b046e3a241e88d7f080a01d4755855b08f101d61e88d7f046e3a2423585950e9e25cc126825b1d8637c403a8ef288f314ec29c939888e30ffc1f44237846e4e0c6bf423788e23bcc2d08479046e3b0a23cc46b0a76174444a867b0af220c46c68df088e30a04235853b0aca209c8b291671aca174475580811d8511ae9178d3a83bf20d40ef4469983a032428c82dc88cb012c18b43e195060cb462442cd87c23d1a070c2cd053e110422e864b0f3e038424244578dde183c4ae4229840e08a21e9c00d07a510b631e895084172cdc0c38c83082210b4105845708c9082e105820315351196208842d190246ac437888d238910b6208842d08af0cb453b442d889a10b422b820314ed115e637863d030e114c4d5928e885b061c641441f8a4a149c22c441d86020c7a208c04b187910361408aa887db0fb401582d900650fb616d8740870b092c12c907682270e1408940f3870a03ca087c385021d076e1c281da809f0e140274217870a085a11dc385047509e61c2827880bf0e1402f41c7870a071a1f2c3851585025e1c2809683e30e140f843df870a25fa1eec38517910f561c28a8683bf0e140ef429b870a0a6a1e7c385123d0c661c28318879b0e1423c40df870a037a1e5c3850b810e061c28380877b0e144324149870a05221dac3850e5906a61c281a881770e1405d429f870a0a7a1d7c38512dd0ea61c2896681ef0e1407b43a7870a2de2091c38502450e7e1c2879c873b0e145ac4383870a18c21bfc3850c090df61c28b4c86eb0e14319435b870a29a2041c38501050d561c286ba86a70e144234339870a2582199c38507a90c7e1c28920863b0e143e8431b870a1c72187c38512950c0e1c2853e86030e14285400d870a003217fc38506010bc61c284ca85df0e1425442e9870a0c7a16ec38508e10b461c2846481ff0e1407f42cd870a0f92165c38507bd0afe1c283dc85630e143c342ad870a0bba154c38505d107d61c281f4829b0e140a6414b870a052a152c385113d0a3e1c2888880cb0194464428b86ea487a0b2c81916862cfc5a08165139e08248e288d51602240451386130efe2c642a641659032286c1028de705162d0459f8b43081a1d5c513854f11aa2404150816485172cac8e0881885130e1488583dc84e70b840154265980a2caa00ac39106820e141c8816b0e121c6c4bf8011002a0cda130c19304c22a145048a4684c304cc09a8bf8811f0e3c60d40438086023a117c499093600aa112c49f1e45087e038802284330e141aa42139cb2209a0f9c29924bd05ae1c2829112d608841ca839702d625ba0cdc22100960ab20aec193064604cc54790008217042c3a641479336258c55d40858b66021201cc2e3007103e607c89c105e1014e02980310b1a16cc50e41278aa213b4028843f087a03ec2a884af096e12d409385130f3a1e5c3b88d7c824f27146bc41258a02045208ed02d1385044e280840b23b22012087c2f91295035e0e688d11026066a062ca4d000102e688a82628147184c30e87a92411012e0628391020a008c3e3837f0096028c05d80b90e0e211a05cc023015b154448640a385420e44062821300960d8c05187c7142a03d408981050046035c00b8101030e0dfc3cc89bd01723cc458081111361012e1c880c502260a840c3810f009626f42df404b809602b40d78370815b03143e38391020a02b4011404b818a0e4408280230f8e012c056c3610aa216b44d4404b81ea0dfc109814b021e48740628391020a008c3e3811302020a84051855100a213b4486841b0816087c02580ac821f03141c8810500461f1c08982a1030e0dfc40586c303e6453c254810f06e21d1c28e8050821f0e440c38105004626bc06280f50226035c1508e4304863cc41bf87c710161b0c8a7870304c6084c165836112f2214422985e281af1f1c1508213030e0dfc36c8265021e202c4d780d7023a1b0c721914f17620d3c1d2410f8f8e0dfc26b86d90ece26f40a6834f024d035e3e38fc9021d03160ae814708a6044c1508187024a03143ab876304c2187c31e881b04322c4450d8b4101ae1ebc18d884311fe241440788a10db616041528b368433057406281870eae174c10e8bf4818b05740a38101020a114c08c81130542086440d80c48433086462f8b8916662ee463585fd044a23ea10cc0010c3e0f6c5cb8b8b16022d9c39c85fc818b04940ae810101ea051c229811902260a84109837f0cc623fc48288fb10aa24544509193018a08645cb8b8b14622c045b387af0dfa20cc50f86db1caa2e3c5bd8b91078608b40b1883508fe0a240a58edf059904960a38453018a05740a38113054204942928ae115762bb455f8ab50c3e20dc48288a1143e145c5734125828e114c08c81870c6a134c0928aed1082281c55a833304a104960ae8125030e051c22984d30c6a046408982a110360944130863d0cca2414450822f1782174c588422f943e1464117426198f2174c59a422f93062cea0aec101028e114c08c818718d22cfc53f8c9f066605741178aeb0a4a18d42698251872243aa117c187172a086605b83911f6905760828101028e114c0c38a7f167e096c64f8b3f0666)) (q (ReplayFast.packedGroup 6 0xa2c6bd876d01f60fac6ba40fb8b4619c48df80fa87d71284548428b835614ec29b853518de31fc640844b0a2e13020d5c421081635ec0ed8d62832b355c3e7853b0a6a06546bd81db1ac606ac21b85c3197e0d142a9814c832b010c3b68e2081f719c4145862f0bfe07d2050c0751aae00ec29c85350142357407d8d6d02da060e27088bd10f62a6207dc04301f6049c6b1842103b635ea050c535079212dc6b64075a716010e29d853700ea010c0c184090142350420d9327259a35d467783eb104e20bc8b288a5117e35946ae915d0772003c2b483d727fa359c2578d6d093a0652050c18308360282204d38303050f2629c853502da0f2423c40a1a3f2060a04fc0a1013e13121d1c101082d060e0c181c309ca060a16dccf51b82369c23c83ff0005084e018803b19e9077e0278eb28307060c02186c100ea35ec6ab921d1a8200ec24f81db1ac6077c0928d4b04fa13420efc04300ea355c6a0803b2772359a0edc47123323bba0cac5390a6a12aa0c1c0430d8201d41fe8423081635ec6ab8d6308e2459c43a914701ff48746a0408188163182021c0ff0102010c20281578a7614d46308c81088a31ba040c183083602040c1815701fe010c03a853b0a7214d48fc800b1b4e4dcc1dc92cd22ba11b475c856d1a36004c413882f23e6459445f8d650a1612bc25581da8103060c0ab80ff008601d40408eaf276e22bc418841b23f211b46d34081830603fc0218075081202040ca853926e64b341ac8ecd0a1e34820cac88b110e20c445593b708da47e46d6418382ae39ac07f804300ea084c0ca8e710a02060c8d98e22830701d402180ff02ae39ac10981951ce20ff40928dfd0306209c8b08d5b0686077c416890b0a02263430d853b0a6e14d46068bff0896303a0efc2db03bd060e8bf82db0306388a0cac537032a48746cd4213850200d42c882131ce24edc45788a9107e1fdc4189171081611b48bf8d9b05b60b847118e4503820e4461c8eeb1bfa501c6ad898126bd08ce2a08e22842714dc205850118c9055e07f8043080614dc29a8157099632a46558519089a051a0abc0ff008614ec29b81570a2a06a62228cbc82af14ec29b8535197e331c223851b1996333430e8ba681ff03fc021807502ae06a41098e75074639ac20582330af615bc68943a38a760b0e2e888951062164414093ba842706a40ed849d0a76366c20d932700164b349ee8da705024f5c109856483b714ec73b841b23f2002c6d98eb3042611b20d4c591093206a420589731d6506a624c849f1b6604841408405006e0eac2c8853b0352154c0ed82c31d6614048ec82dc83b714ec3a486ad038214bc3a1917f04263aca0d4c5910a7614dc29a8cb50e863acc2e888950fee0b0c9c487491cbd055e0d48157006e12647638405276106a620d91f906b20e8c24e8ec682af39dc2478e7081ff01d402185910a76055c28985510a7e06a407f8e71092e366c21d84410aa214fc29b8535081610e465d8cb50a3e076a21dc0430aa214fc1fe823b087207040ed40ff8aa212cc1fe823b0a0210ec29581bb01fd12ce29d84d5088339ac14082c28353144c03a80430b2200dc20293b1093e110426a81a912e6369a220c4050aa214fc22085430a4e12ca2a1c53518cd12ce29d85370a6a102c224851b1d5e27fc57a80b1058511062a88440877b14ec29c8ef08353144c2a8853f270e0ef425981a9011914fe29d85370a6a1164661851b1981110629a8c9c877b154427a853508820ef43dd8c9c8a2701d42a886ad0a6a2fc2254c5390a6a322a11dc403080a39aa0abc04300ea08ec3a486a70d5a106c9bb8551264e457496683590ada004c0ab84a9104e45fa254d2cd0a7614e48b291670ba2346c7578eb92676212c2e2850a82af010c040800b1d263b340ab84a8847701d402185130b2239d429d841b26ee4c9c005915d259a15b400991f3095e0a0411d85910a760a0423682c3104e3ae47478e7b1a35144e02180750b2239d429d85390746125c20d9327050211b48ae92cd1d9a0b0c41384a91d5e4594040850fa6763a4a1d1c0211b5908ee1618da680871b0411d8e8300863b8c36080750a76106c9bb91f9264e457496683590ada370477680131a663b4c8f983eb095e209c73d8ea280871b0411d8e8300ea144c0218ea30a1e34cc29f8eed0b420e8a29fc5390a6a1bb432e938e8a1f1b0411d8e830a26010c75180750a7614e429a80550a1e0f1c75f8887081222f426f84e10dda05b477693931b81144e3608075093a39d46e040438d8208ec74180811d7e143c0218d3287471b0411d83a31d05143e360823b1d06025436080750a7614dc29c85350a1e161c2d08eed0dda096c26f88b9117a459c47583f10abe176a287c6c10a7214d495c8dc102da138445c9167275e4e9211dc6c100ea165c01b850f1dc6126411d8ebf0a7e144c751453f8d8201d424c88f710ea459423c922f1a65144e29d843718dd143e360803700ea165c4b993b91d7e3b4c29b85350aa21404649450b80163a3a26bc2810ac9135629b85350a0215442058cb4899714ec652428f8a0a0a3a262cdfd013a39aa1dec2bf077a48042588503029912de2a88c80895b19ac83d44ab8dda137a254c3b71a4108ee20093a523322a520efcaa71c45020e041823b0a0e0aec28185c703bd128641d938e890f) (q (ReplayFast.packedGroup 6 0x654489819d801a013c8a882da832b077c006402f8086167c0418075001a14e429a8e771a1e11e44438885117a223c04f802f032a13e46cd816d09ce1b9490741958086167c0c38578805f01d40068d0f0cf6040400d80751ba611e444588310086001473886930b3e0034231845d04621654017842b0f7e11a2017c02f049a089a057c00d015e1e1429d81cb03ae1dec29a8c6718be112c2268c6913da200c33340038a7614e42c983ff08e2000c8b383c710ea38aa0abc00d020202bc769842508e619dc235863481e30ffc23891991299017e00683fd084a103c74183e91cd50136207804e800b00340ca804d000a020c73b404d800a003402181570922017c0268117174203c47114157800a00340ab88a711060ef402680751b36374c1e483bb1a1d06569bc8042809b229c4418005001a010c5d0804c82af001429b8539274211dc084815682d3282c6c24157801a434402fc00d008600269bc8d9a800b14ec29b853900be12340ab847708ea001400441578a7614e445388ab110621ec1e283c70ab20f9a02fc00d00be12540418149996636ca041c00d019a010a02fc08310ea45944528479077a4e8402f40838a6e14e404183a6812f15741d94083914e220c23c83bd012e017e041938f077a0034021814902ae1c4c459810500be36120abc00d1b720b946f24149877a11e467d80ff1166010a04bc8a711060ef423c804307d6020c04b8d2d116633ea04bc03b07d6229c44183bd001a025c050c3bb1bc9025e1de800d0776025c6f581db122e37641fe9404812f010c389800d0ce2485c212876f15fd020e0068d270776377a006c0a102ae48740418551001a05a404b81491b6612549d083eb114e22ac76e888310f60ef41cd8ddf16923b8a0a4c097001a05a40508157006e14ec29b8539091a052423b8475001300242ae8e1f078d05260ab800d02d2025c24680a1006e14ec29c88a71156220c43d88590789025e0068169008605240418555033a154490e81571b5a3b1c24d83eb012e3b32006c149010615542058553086e14241a2800c82d3010c0a480830aaa06742a8921d0142055c01b8da11d3205a4749849b032a3a7a0cec40b0a02381c1ea416982ae48746d0849b0086025e2cf853718fe020c2a88149008614e428b85011342025c63e4149810648740ab80a10aa205240ce8db31d6610049d28891115605a47638495274105a6050815708024e948b388750106154428a85170aa6140c0b48edd0cf606920b4c0830aa248746d981570b1a05a20d2c0a102ae10049d2916710ea00dc021859f03e246fc11b8ee2833b020c0a485170a2a154c2a8921d02ae0284021819d08024e948b38875086206a424d848d034a36b42cf867b0a0607c48df82f0835302840ab8401010600dc02186a10f0a1e0429d81db194a32bc23d844b1959067604181490a2e14542a88157014214ec10d819d1d7e1014652844b098106760418551043614ec63780830292145c28a844b0c690526041855102ae0284021853b0a6e14e40ce81a903a210042028ebf0b461db46628cbd06aa3a8436b814883a306a429b8ca88353020c29d85370351067604185510142055c29b819d03a2086c2008c64843748740ab84211b4d0746041853b0a6e11142918af0833b020c021853b0a6e064c3b8852f088a31ca041c4090436020c1e685351902086c28d878103a2072c3bd8535193a06745f842f1a43a055c0508da71b82164c4b941e98a0612e40f4814c8437020c4aa804281074f0c04141a5a43a055c6dc849b1db9020e02184410eda14a402184410b4610ec254821b0cea0bc4324867306aa006c04185ff03490d563b685a3030e19d4324867306aa106446f44418a6a1024633921d02ae0eac05085350802101475f8dc10a024fac640443b8a6e14d429d8cc10853147422c442189363aca20bd153022d102629b853519250cce28483450aaa154c006c00d066508ee3ad831c834b1db417792f282af028429d85370a7214d40ab8c89191631c4222844d18c627cc059851915c9055e20481a500ea366c050853b0a6e105c2a885550aa639dc210823b02ae10a4222851518e510a66cd8adf02722fa2210c44d18de2b8409a8a74847714ec29b801b084202cc5708ae704762b8a210c01b0a7614dc4fa89f113de08ee248823b060639c220bc4090a6a01d40d293f11b3510260d280751b3614d42048c810a6a29f409b8bf08477010c26484911ce21a4c280823b1d06168c8ea82311f7a4c22204c53b0a6e154428c8e7718e629ec226816d27d1025e04b93f919c50f3629d853515c2111457441a58142010c7c0853b0a6e14d40d28e8305022e445c98b8b0a2a145c22584d2834b010c7c0853b0a6a0f345c98b8b089a111422581a4879b010c13d8dfd0cee10a2026c53b0a7211e41e38d0f009a367a07fd38f08f234b2050c0a101fd0e9e23a84770aba00141d9428b8b76451402141178d1a045c23e41ab8b1a0eca0cac58d244a4e82050c04301424e2c6ab40a18142010c24a803b0936359c6b681951aea1dc49ba41958b1a06541fe8421081635ec6b1893908e106562a880430d26049c6ae938f110a223c07d8d7b08e2358c70285011cb6007c29484b10eca0e9a07dc5510d261db41e691d5109619ac17740a1808601d46ab803b014233bc0d581951aba) (ReplayFast.packedGroup 6 0x2a2a050c04b01420dbc0c384c90202112407e83171362277a050c5b7030e489a04fc3fd08b21954264804b0c76172c04f8dbd1886172c8f384fd0c3e2daa04fc1870992012c4db409d9b7a484c626404388b2027410581870f2a1e340218ba5003a041c02887990a32214c90e88a2813b061c3ca878d00860464025863b0b96027404f8abb028a01444c9830b17a62e0a04fc09d030e16dc91380fd0096040431d8105013e0c2c22783f4813f040408283e30096172c0c389b106de3e941fa809f14e6298c1c58a74813f25440b68ad5187202dc30f81a1102a198a04ec1870b6e489c07e804b0202041404e83e301420c2c04f8a7e81430144011409f93620dbc7d2816d02e22bac6348c45016e2a3c1c4409d830e2e5204bcb7317ee18745f94091951a12f2041c4230db901fe39181b90db2286203ac66f0299019616f827280831014743401f807e0b2c00f80410245017e8dc89a2808b284450283251405010e2cf82ad0bc901061498270801b0ae40068220807f0a5488a40038006207a01dc00311c100be0fa8218805b094c1d740278602091a006c3cf067d00260dc837c800f13cc33c4005888e2b82001c00305160012001c003001a010c00380cd1d310016001800d0086002401680030012009c0028da0804f000c0048e9f007e009c74980070006002474c80430d2600bc38b800d084647540278ea301e23a3a017c00300123a7c0038e99007e00340218e491966108c6d08027128e3a4c41380fb009e459c01d4009808200fc003800d001201140178e531d8e02440a44045808600fc0048007001a01142118195015e33fc7714045800e00fc038804100be14e4022405f8cda189c7984045895e2ce2020c041001300bc0044041807e001c006802f1dba0104763802702910106003800d0086108c0ca80af1dc61db41ec8418807f001c001803f035a003201fcd27005e345201dce8f08e23a8a004c007008639dc2d38008805f00340218423024d009e24a93a312450026003800d229639da003c027008a00fc00480070936010c29c85350b3600bc696859f007634240b7867b0af2027467d86e500822304271403b805e009c0228043265234b2013c0450012001c24d803b0a7214d40d5805f10f605b40b788bd1a12009c26f405f8012001c24d803b0a7214d445d81aa808b00fc032800c807f000c017922f1a2900be0048007093605b404b4007800600340218007005b4de4732400780ea003400380651a1d001e03a8007051639f2003c07500124eb4738800d04b6001c017847f1d05001e021807500124eb4738869302da00b429d85370a7214d4413882f22ce1fb445f83fb00fe139c6e980070dca016c73591d507e217c4741402f805e2ab46fe82d9046500be13e856480130034021802f001200bc021803f1f0200340228c2f1d3608e47388e23082e017a01fc1bd001900be01780a1001a04040418a67007e33d404f80031b4200bc29d8537017a31cc2aa8553060502f60018da1001a10dc2258da70e1a3704057cdd1233211c204fc7850a76072c0eb877b0a7214d46458c7113e6112c2228c8d18c625045c74083807e020c04f80af00063684021853b0a6e14d463a8c93087a02f418e40af8086000c6d0802f001a14ec29b8539015e03bc6448c710a32111416993e681df00fc041809f00861c440018da1005e14ec29b80ef18e6155418140ef807e33d4041809f000636840218537087a0c7405e93e313e902f6281802e815f010c29d85370a7229ec53c8a750a3210f422281e8813f36e467a85390a6a36540b986f514f229f41538a80810700fc67a801b00063684021853b0a6e14d42cf85bb010636540b98a7b14fa29d415d843d089607d404e4083a652010a01fc0031b4200fc006402f800600340028da1035200fc0028dad091a14e429a8213010636e401780ef09bd020e0028cf5042636b42468083013e05cc6ca409f808614dc29c892310ea45044528477022e04246c7919505ce0bcc0b4409d8b3e16ec2f040978a7214d40c140838a7214d424684e1005f14dc29c88b9117a229443d809708e90016659800c800714e40028083005e027c04e80ff22ca21d40018ec71a423b34491825b0ae1000e02186930106027c0578d1f01e602f40ca80031dc503ce05080430d26347c017809d015e027c6dc858d033902f604e809f005e126c1e483eb1a59028609090d10019027604e8005001a02846598dac81430284057c423001902860218693013e02743ea80af1a3e000c00691511b81027604f802f0106001400680a11d8e3b749c78885111e108c0ca8003013a3b8c05e8e088143027c24d83eb005e003454c887522ca0ef4050409f805e01d40068e7d271e2214447809f01e625ec68740f380ea00340418e77005e39f49c780051ce245446cd888b0fde015412d8412805f00342118043005e19cc2cf84ad15460e0c0fa9182805f055c01781a9034a03cc69941a9820200320d2c0751d0611e48b28875110a223c0418ee3001a30740d28ebf013a384c69780451b82166c48941a59c0a010a0abc02f000a055a017c02f01e704148c781b3001902be006804f1b4d00be30885cb0106001400680af005e0ffc2c981a908f2459443a81a51d8e244c0798dac834b00140d281a9801a34840278d1a834b11e48b288750106))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c2168a30804f061c10a8101020a114c0258b951712154401186c1061611349a58183050a033c2d48b0117062e2c51882030c7a08ac1bb84d3018a2e5c4c8848b031e14242b98026830711342298117020a012c2a8802304720c740c38b9500460c2c3ac8b83171628c45cc8b8904061ac208bc10502020a14229818701c61e640218299052a08dc1ba8183022e1c3c1f180c10d0a015a0c1c45327c1045e02587950c9e08dc1298285019e14940c18341022d094e0828453046e010c58081870f320dd414c89fc846f154411b423980960d0211bc1050086012c5ce80228467133408542139562333c26c8cdc838f080c0e341f99f2e4184202905a83330a043f282df05aa402a0c4cb63045e17da0afc32306222b4a022c331008a0cac0c44135941a04d409b8acc8267040478a40eda65203b2079c63d0f5e199a076c67b01e503260648c87026611146378c8314ee27c45c6861d04021ea4069930d120a200442b80ec8267320c06486350426022c42b8bed166e2c840af40c98a423184292808d190603240a381330d1e274c30f86c11f2104ce2908c6114ee14941b18147046607e442b87310ff6204c0998ab903322e02099c13317ae0874594413382fe2c0c0998bec84672b2455d821d156d08c604688dd006101c63e286d709d201c410b814c84572e2c4a98b8283df2c045998b2b139e2d0c85d8b3483972d9c5c98a3113a22e640688205238e3ec2006c2b906fa00320ddcd6b041506d64cc81af835e19bc36a8352835f149429384590cde0d4c3dd83650f261b6436b8a15035e06ec20e8339107104ee0e990ac82230bbc8e940b9967e19dc0fa8b3f0172020c59f40b981720e441b083670276061c0e5867909da05a4088413b9612284c57c8b05161e07bc57e40b986c2083c15180b902761b5c18c4061836a018210fc7c726b107a60f487271681086e0c38a6d15b604cc5f2421984b2095c786403387da0b84019421392ca2eac30d8b9a83ef012c33c41f5a45e154457941f1924a231492b41e98de223bc08541838f76060a0f3c32d03d1014e12a8052821f079408741d78f12075a054c37f015105f60f3817c82770cd409d40bf880602fa06ed08f01b907a6101885e83bf0e1c14b41db870a253a0ebc79507c907461bf8510839f0e041524033805600cc16b83ec83970e444d841c7957a47ea0cfc6b525d6073c0cf88d0837b48c498e41b99f0e46242be41b38412499206bcb7501ae15220d6d34f162906ae0ff861d12ae1dfc5aa41a595be02340d241a996664b3492e93731e6245741dc9383001e15a48b98291089e2e220d2c261006106869b981a127c206942648c67121a1f1c9098c38834b15440d0d373033b4f843934195886e0ccc22c418b8216126c018418994220c8c56e41838d720ada0bbc5b9021505ce32586470c92295c8a14171851212220b7c6c1136105b608382b082d30a8c1b08b4682c3061c0cd415b860e1d4a0abc7ad125a3c7201cc16d093a00e2020c281008105261c88188828b023401880a181421f02093c4f514ce042a091c08d0d9e00c2090d28b13d62b6208bc08d14022944018410b843e3d3c0828678821348bc01140eb840e034c075927081ff1034554827b1ff103f649d83b90ad2457400783d7096a37fc21f843d0aa20d4c1da40fb84fa08aa078cb4f06810336187818b079501c626184bf02c247aa030c8e523020c0c8d987e911b20d5a02bc989130d013e9558a168043106c01092cd1ea900869a690ef264e43b420d802121d24e0c8ae93771f720d64009856d09ae438c8f98827094612bc8b2933b21a9008620d9327269a43bc01884c902da1c9c5398a810042438c005938302ee100c7dc40318062403c027934d2031013e0278031201e106c02b82231f05015e80b85890062403c20d92cd006a0a0478c8565104e20bc41591670fea45c403c901100160d64809404f80624c9c80740318062406402b80310cee4062018c0cd0062405c202804f126e21fc41884d6809f48bc78c4031a45e3c641d580f11fea03ec807803100e24064027827d10fe20c41898061019901c633d807100461dcc0e340f182d63f9412680f10d824062078c0f1201d03ee33d807101e726bc01140f18e9e03361e88f8281270a140cd404f8b260ec41d9809307fa00ac078900f080a0ffc7c19011009e03343eb40f180560ff49f0409387fa1a8404983592026002c808840327063e0a049c3fd201e2f1c20283ff1f06013c8084061a01e00ac2cc83ed050210140498ff5069615042c18bc720220e6c04a85f110f201848b881930c561d241624093a01e1014140802b0b320fb42f9809301e218ac47888f522c221f4135839b06862a9c5e340f18e921ab43578be7032602be1a1837080cb019415e40a1814202bc50340ef86ce0c5a05ec7a9017a245408586f712521e0c32f40bd8f5223fc4939310816f184c8e58ba2815f04d409c8a44814304d409b8ac4813f12144b6829f0032056c92483088073162c12d8038813b07dc6e640438096010c961809c8087010c57b409d830e03f4025920701ea041c3ca8337003a37b417a81e50312107c4af4043813a010c22980a0813b1124080844d08720dbc0c382c90992012c2db863b0b96489c5d2809d013e2d7c78a82e1147d02760c38a89137202746258cb712a2) (ReplayFast.packedGroup 6 0x1eec36c81130375023e90e8053007e1b04053800d020a040426486e116be28d4163408586d21d8404283dd079e2ea2029c6a50049010e8e08024803b0d040b786b30265005600a802502560054012810500a5005622480270096003400a801d0f762bdc27685ad007e010c0a6873f0bba07242938045811a4fc4018403f8ee2009a00ec4bb024d00560258341004e1dc401387bb0892012c053800d030e0cdc28d86d9008a00fc0f281dd02c60f4c27680d50e42007415c820b002a228a01fc04500960cdc36c80270f76146c00683092366149c01f80f101aa0da4263814305fe03da022c04b066e009c3dd851b089200340c382f92696149c01f80f1053603541b4818d098e0f3c0b8403f8ec2009a012c04b001a310c012804b14c50096012804b17b900961028027011e00fc07780f5238a234c407820b013a009201fc0b7011e1ed401f80450db2036410280270096031c39e89450d9e18ec6478dbd0b96146c0818adf06164242063c0b7040a023c01f80450db2009c025800d1d4e0d4c31d8dbd0b962da418586cf22de2b5205bc4d9082102760a7839e811f061c0258c44808b009c0258187008a461c62d808f18aa147c56d86cd1905023e0258187008a316c6ed88d3122a461c01f80d9011e314c0978c82811f009c006804b030e316c62b808f01ea08348c386c102c602741578449189a0d0408b409d80960d941a085dc811f012c0c38adb04363cea022c04b001a47c41028f7d11aa24040258187008a11246238c3b04ca03ca022c2051efa234440980d9004e012c022804b18720d04063404581de49ec37c8044807f0364102804b030e00fc19d8a61013a02dc063808f089230ec31e82651b79031e7be88d512021b04053810501c6187c6bb8f53219a198c3428101026607e4052816e816f316c1c78c22811f023c627409d80963c7a01fc04b020a00fc26480c6807f012c19b80d9004e012c3608187007e042c07787f3013a023436790470c3e146c18a403f81b2012c60c80270f76012c0538123041a1dc41b2810101ea05bc01f81cf03822f1c105409d8096061c077831102be1fcc6988c1e804f1194013405386ba484a013c09d01ea012c2b18027029e014c025800d0d4a2f3c4838c4880a700340c3823500a5009e0c38097016e009c025800d0b9102de025800d030e11245f88bdd17e6429c5f5402780960034013846520ad009e01383fd00961b040538149016e0584310810102660dcc0b781c1024a0f0410541618096312405b800d030e058466e8213077d05860a480b7004e012c360861f02020dcc7db816f03823bdc0cc40b7809602dc5388161064628a20b0c04b14e22cc205bc04b001a299405b81490c4222dc10540b782921884013804b001a04140c3816114d629b405b877f06ba296a05bc0b70d5a29da0b0c04b001a4704532414980960c8404ec04b0139009e013804b06160276006929e810b09b41ef4027830e0ff40068027175e014e025800d030e29f46218c9d038e3262013c12b030e0ff4025835f02c205b402581871236151c4688897020200341fe8d79041a08e4372804b0d82029c08280f50296014c4b886510e2e1c7c19b8027059e0b9c17c80851d39014e00683fd1af2083407a814b0a5208e437286c1020a038c1ed85010a0e101c0a487110e2e0dec04e8f7320e6014c895414980961b040c3833703360bd4105912906360a540a4416d809604ac00681eb02c20ff40068d79041a012c07a814b02c60cda0b0c04b06e504ae18586a4822f029c08081330b0605ba073cbe1121e3c0a06dc6ef168103660258b828087010c2df40d580863faa053c41b014d033e26c8c60814f4f84006845901b6033c02580d9066e4dcc08b8a331fd603c407380a701a9039e0b1856281ab033c025937301b2045c5198feb01e21b04185800d030e04ac59f8b1301aa039c89782e323f2411a095c0cf00964dcc06c8105066e0c2c006845901b60a3417c82f3020e0ac402c85f70092069c17440d5968a035459641178472033a073cb3f0c360fcc3528b3081b3033c07e804b001a116406d8337020e109c9bb80130ada13b441a828f0911033e0828023001a13b49f080fd0992003422c80db26e60eac0c380cf05422f4432a83db09ea16b4486915d077206845b487a5001e00442b4856b07f2036415584071136226443888d50a8e288c5978b5b0406496a06cc1051e62041c1488247234a20d4286829c819f033c9f09373001a061c27a915d077216fc10f800f002215a42b5827504920ae2067d3e101fa003422c80db26e646940b1883502561a7c27a84890b7e110c286816c80e32e7c36c837b2649009e0008ea8801b058408282870472009c08b81050202114c2a880230d8200341058071018a08ec0674071820a045c2a8821501b2008c3e282a5042e0c7403840cf8d82061c067842b0fd5033e140845a818b482c1408698801b08542a8938b08a64dcc519810501b2008c3e281170096061c8ae80c5001e0032013c105050e012c1a085510416045c10a81870096036401382b90306114c3e28071054a4874062893280e3045c06c844d00e20222062c7c526e60ee48ae87210ad60044073827706a2052a013c1050aa2008c0c18453004e4dcc2a98239170e28cc9df831e804f012c0c38b95089a009c2e58b011706)) (q (ReplayFast.packedGroup 6 0x20c78182a30cde19ec0ac80b10396111c583826f02b501c6038800d14fa2cf44fb807715d207ec07187fd101e2e4c00689f714fa01dc57493f1200a0734581407180e22bb400689c3041204745038087838a376a038c00d00e226d44fc8ddb09ba234c40780870d9a215a043c00d16ba2762038ca6700e202c40ff804b010e024454084bd11aa1ffc94b82a31479024603b8b411bb623543ff929705462c42043c0b103fe024454080d7190901c600689d10eee28c45cb846f0f620752025c00d0056048456a89e91656298c03b804b0e6243dc037cc39088e30ea025c02b14c62b54621800d13d22cac3fe880f17ba486c11e402b801a0e1c8e08071061601bc07c802b167a27dc53e80771fda038a015c04b089611441c3800d00de03e4038830b010e0e244378801013a00ac99c409d8e6202fa043c387001a03e408e8ff315c1012e1c3800d00de03e403889c300960d044da830b0db227641c4886f102e19bc1828a9313cd012e22889ed136a270c3e489fb124a21bc025881713ea021c36c89d91526279c33787e0810f270c4fd89b5014e27e2042c0b315c501be038830b23820e1c006806f167a27dc53e8077010a319c2238c7501a6256c7a08087035e3272042d1c100de2cf400689f714fa01dc4a1807106160e1c1a081af193a2474437880101d202d45c9406f80e20214038830b08a2112c292809d00de003499c8c5f153a31b2037c525089601bc54187ad01b101be10385250896031c3bc87ad168631ec5fb8c8700ee034c09b90f70ffa1fe4407889d02ea05e40378435029e132464883c32611031e1038525089611441c3800d071a21ac40780c701aa04dc0f7813b2009035600681ad12b62faa063c00d018d0276292845100e20c2c00689b513f6080c3d6838d10d223e44ec89f1013a40a2042c387068101c68e083870cee003403886e50f661b7c06a8aaf01e211442258525060e02dc04289b50cf619e404e84c9149e3d4c869857721d5021600687b308a20e1c37286df010a4c3c99c87b3070e1b9436f930f001a08a405a846e810b0e1c37286df040e33a4435880f0a4a112c22881d301a629d459a807702f6136c04240f1801a2cf44fb894314fa2c6c03b90ad10d6074c407817b099219e2071d0f715d231d4398844718cd03561c380710dca1b7c8e0800d01f233a44378801019e2cf44fb8a7d15d233445c940cf8aa2042205fd0f718bd026e00090ea805700ac53a8077166901c68e0800d013627e403889f68137033c8e08207017e035459e8c9b14fa06bc19680770cf632747a086410f5a074c04d40d5817e112c29280d500e3154403840d5870e1b7c06a40bf840e47041c380e30dbe326c228844b1fda02fa071c0cf238203c4071855117e103c61c3899d0289038e3e193f681b329d47e58a3081ab00345a089f91946335454e8c78819f0e1c36c86df0dc613c436c86e30465031e637885712b502de05b89fa817f2bb4635802b18f102de5a18207070e2a0c1f08077215a0e344ad81d310d631ec407844b109e05ea053ce4b13e1027e1008a62813b27b44e8862113f502160c381d880df133c8d84067990629fc5f9813700ce01bc04281c1006101be0338bf300de08c2047c37b054d02165f9806f94fe0c9c59f40678616019c64c83910d4a3112033c30b172a0e4462280670a4a29fc65082030a46146463481811929019e5758391188a0c2c6418bf306e604f428b8c9480bf14940da84f480a70034231404b83fa37d40f884030fb501162118c608087017c48b403f967a4704595401f8696007a015c0b32575009e05a8cb8804b1244247802a80330a0405f4015a45e00547f3802504b6009c02189330bd2006417d88e5007e0a640f9809f0a0a0c041cc9342803317a44999169268a0a6400c803f067a0ea2021c02504b6009c33d85c71b9a3094701802504b6009c499806700861c6c40e83930aae052c282811e8087171c03393db048a01bc3ae91a1004a24cc0a6817d03ae0e640c481ad041a257a012c0251ebe3c6c24e8f58807f24cc15f814d0a06228a013caa5045e1d2a00ac22d049a009c00a803f245e3d6494487a2807f093c126922f06de3d6a00ac22d0029009e127824d045a0054013922f044a21b2013c36f245e0096117854a802b005412b922f004a092c796849f1e25009612b801d84963cd200ac031003a022c00a401d8062041400aca41093e04c2006c04b002a119400e803f0682069400a8465003a00340218187004a012c544803f03be219c42d81550682009c1b28101186e05bc12f926b0bf500fe00a8465003a29cc012803f019e0efa01fc465004a005400e8a73030e003465b8fc110ce216c5fd8027007e0d9407a8c370a3e318465a858525d232c46168163073d00fe2328025002a00745398187001a32dc5fd87b7004e1eec0258adf0c8601144ac83370dae03d4083808503350076013804b0d82029c006805304160404047803f026a0074025808f0d820034013801500a6082c01f813506ca045c19b86d906a64b0c22c403f801a029c3608027002a487408380f5020200fc02580310dfe1b8419b8341073a1eec36c809d257e052a04ec1d107ed023e006803f0096277a01fc08f09924874029803f0d82029c00681050202027401881772482120204ec03f004e012c05383370682) (q (ReplayFast.packedGroup 6 0x9a4823403d9e220a04094403780be11644e58278806b48bc00e402983b62d0200ec01d1e8e00a49a68f52805301040238f03006a184402280290b2a00747a38f55006e00c403288cd104e20bc41591670fea45c40248f511e6200f479b8911050a380c20d8f490b620174021403d8c220114014803d009300749938f46806f00747a380491eaa011c7818611008a00a42ca9341006e3d447988863104e1a2c01e8f3d1e6e1a0c2f98911050a380c9c08f48808f00749c18f46808b00747a382fd0bda3f5a021c0431e9900a6014801d084e3d1a014c595003a3d1c0148047044e3c0c413882f1056459c3fa9171076e3d3420d8043801601e47a54041803a4e2c7a3403d82d63cc201bc68b01ed007600e86c11ea500760208611008a01347a583ff003a06fc01e83ad10ea458496c8f371fae010c8ee8749015d0076022804d1e9617c41ff8041003a3c0c1cd8f4d012a21d48b383ef09f6174443f87f7006e04b430882fd0cc24e240698e62809b0eac0208045074618442408080808b007402083ab092601ec02283a30a79007604980ab009a3d2c1d58611090200747aa849902163c0c02782c3013210bc09540ab875618440498481003a3c0c1cd8c6110ea21fc205916710623d2c04a937f09ee46cc07b917e812732cc020401d87561a84022804f003901ee7a6848d02160eac24985511e0601347a580950756184424080410b26039c43a916703820784753404d8756024c055860d08164adc689807b1e9a124c246811102150076781801d0e9d01061d5861100823f5c0b58611008203b417e4041806218447a3804d1e061204068804f008214cc00e404d80623d1c02684d11ea901367a3804507fe3d2c02680c31e990116022861101da032c07940c38186011424a8cb30061032e0658fd681e73d1c07d8cb3020e00c41fe83ff092a03cc7a58e051e99041e7a38cb30062496409c81c3157503ee7a38f550926127c8a8803081db0264083802281a304b47818f47006e164c3088481093e12540c58f551e9a1a4c1d8887522ca459c06884a3095e3d24362804f1e5503462418e5b09ee27347a5409381263d5479b8f0304fe03b43088481009e3cc416640939e063cdc7a386110902013c07d80990125013e30884811e06034402740fb9232244441e916110fa23c41d686ad134503461168f47006e164c1d8887510fe45843fb80fb050224640a982eb01a204340fd8e00809f18442408f0305fa3d1c02780fb82d63cda027c0370b26013c0db80fb032604e4046803081bf07d40028052805b46940b186e3005a0d3c34e85dd01be2d1a016d1a502c61b8c0a6802d048a0d342eb414589da008a0a1c4f5021105067b48f0b08063dca09ed3f3029504ee0d48098826b06f42ea40ad8ee21eec33d80ac82671dc43dd8933053e145c029406b89921154264836302462f540358ac502822fc2098c5210771022e07785210115048612c8120825f102c0ca410f83ba043a094d22f1ef500263e18008809f09fc02741218b16115a07bc12902cd01d633e8074811f03dc945808f0241021e0438b42820b04145cb4077968601dc05d408f840e023a05bc0831b01003600680b680bf003402f412b801a354200dc01b04cd049e00681ac819300340644125801a072a091c00d036901ae006806a8243003409040e1801a038208fc00d169504760068146822f00340ae4107801a078a082c00d14550406006878e81f3003434840f7801a27aa07ac00d08dd03ce0068c1c81e300345da40ef801a1182074c00d13ad038e00689e481b300344ec40d7801a2722063c00d13a902fe00689f0817700344fd40b9801a273a058c00d13b9029e00689e2813f00344fc409d801a276a048c00d137d023e00689c68117003422e4071801a117a037c00d13c10076798837b24fe00747aa406d811e121a025cc9d1886055c649402b801a0aca00bc7710cf60a8c025802b12ee07d400b84ef0f7a01fc5914017854625dc1b3839500960d8c3de8b47002e2c8a015c2a3005619dc1b180830f7a061c4bb836715e607d4550918f04e201bc019806c80df19bc165406d8e4e1a241d08fa51401012e025882315e5012e151897703ea1ef4486402b854628540464007976e001600281f500562cac5ee821d17050016036830b0056003433c84c9000a2cac4f48c4300962e0c53180ef00ee31243d58dbb227a01ba002c00d00da0c2c33c84c9011619dc32c800501de001c151809d0172020c227846f039500160368071010e28b4038800d00da0c2c33c84c901222ba44e1811d0f5644f46dd800515bd0246038808700da003404889b5064e2762048c071010e01b40cf8a7d064e2fc2043c00d139e2ad459e819f160101c6036830b00e22d0c40d86d90cf605441518b47160d01c6006806d011601c44da8a07146202c4041867b043101c60368327001a0c2c33c881b17ee19ec3f88645017501b6038802b001a01b459589e918862e0c04f8a6300ee021c62381af18921eac89e8c39088e30ec90d8dba80db01b4038800d0722001e0b4800680db01c400681af066a029c0b482a308de01b40e5407180e2012c00680a713a2024455d40a7866a020c0b7809d8db20272048c04b00e20cd436c8083001a0244237816f013b0a8c33782628123012c0388335001a19e4264808b0db2) (ReplayFast.packedGroup 6 0x49ac403803b04fe1a1c2d78053026a000c2b386e7094e0bb4368401197e20024104800f07220dc40138ac715962b043da863d0e6e0de45598011120a00ec33385fd0d8e172c0818bf48023034c40092c11405003e1b08363004e2b2c4ca8ad0800f001c005c3910211001e1c8806d270d000602d87710016017401b8031000e148400093270aa21b043df8a3b0e4a044c00786e103ee49ea007c52509c9002e01b800700ba148400093270d82145c2aa87bf0a4a1e4c3cc802f14760a7c1ad82dd090e381c60b86e100a9001e00583910016000429086c100ba31841a093270e1202dc1a980070dc1002e290922f0aa2149453b8223023a2082000c52501421544360805f016e148401e80010016133400786e1025e23945db400f8a2e1484098835922ba15ac2b6801100260fe424490331f16100c820400b8dfe01041ac800b2079000601e85510d82017c05b85170aaa14843df87710112038400780010dfe0d6481e400fa07e1bac1ac9022800315443b880890002006c51b803d0d82017c05b8525001e29dc0238bed00b230f408b8ae2801f14842aa87bf0a2e03843b886e50aa214940258025026245747c590410ad6003c0088101080601cc3ae83f91fd100f602f830b00021544290852515be3184539803d0ee228dc00d80890d8e012c1ac880d18c500f6290855122be00f4822405f80ba00c42a887e30dbe15440fb405d8a4a028202dc5250119016604280be80ab149402a405793620b7c07f405586520692029c01901c6304c6048c0280a3013c30e8048809f2a0c0278bf7064e2d0a027cb4300a2312405d804917ee013c0f34051872201dc01a404f826e321a026c203071a21ac40784ff261d0006000808a8097000409940498002019a023c00101910116000884c8087000404b403f8002059201ec0010ec500e60008b7c806f0004078402b800203ba013c001159d008e0008bd880430004600401d8002029a00cc0011829005e0008bfc802b0004607400d8002066a004c0010055001e000840b0872476428b8070800b014c000c005000200740a14005800e00060048391001a002400b801d010e48bc04180090546000400b801d0cee005422780050c45005601184c901ea0492006c7c300120a8c000922f0046005c00e8361041e03340b484ec80030004917841b01310026004922f0246008433d866f0f86020c33b8015001a0064227401582d608fc0238f30801b48bc00c80488013046c01b867b004e00543378291001a1324010801d010619dc0048063089e288201bc00d0cde1c2c2e74027802a19ec3e18027003201fa013c015001a1f0c3b88717000a06c41214015801a008433d866f003a001400a922f1e620c6c798830b099201640468a3903450056006866f003a1dc429682ef0ee2401a006c015245e008c38287710d4219bc3e1836d0fc2003200ac67b0f861c8436980270e4e0c2c9e58021003a2f3c185801d010619dc00a91f5018a4a7a013c41b00010036185801d011e012c00686a514de2b52010c03f003b1144000c0010722000400cc005066d0006013922f000204ec067801908b100069178027010619dc0008f15003a4dcc01b855123f24e2c0858031004200e404d4037804e020c33b80011e2a19f4084937327c22432000c027000248bc04c802300a200660028790800300640139373006e000412e80432716020c33b830d0e4e036a000c03726e648bc01380830cee4e2c000884503d100de07e802700a2112c324844303da131c15484f5015a212a00cd22f004e020c33b86590ca24dcc77a88450b1e00dc9f091f900ca44d43e98827105e20ac8b387f522e20064090803d1e2204a403c8f6e8033009c33b8083245e19448fc93e100ca03f49b98ef50b623d8478380191ec900de0138677245e020c3289373108a3bd401b80438dea06745a0401980a2112c00c4037810619dc0a040278cf6013c917835d009e48bc01b8099004e1f2c15180df0089009e021844b004e288201bc02716020134021844b009e48bc01b866c809b013c021844b245e01540268f310cda03f4005853122ba20d43de8761001e0c7a02ac04f0086112c9178144809f0e4401380430896283a021c027008648bc22c81f5009101360138b0080930c8407a801c808718b4021839112ee192c49a860900ea1e2c023cb250681010e0b980430f960e6415180e5021e0dfc054813c808705cc316822106820cdc3e1804e804f48bc02480470cee020c11082850cf61c3c02e86e5009a05bc1ed865900460f8c22784c9082a239c476916522821fb4449805700b6189402a8d6509d603fc8fc82c10182173403e8027016a03ac021405d809a012402380830dbe05ba027c0dd074a0bdc39e836a809b001419b8049854625dc00b8047010619dc0fa922f0046113c2648b43010e2ccc59e846706c22c9a023c1970546011c3168583022a1d1422592b70cfa19ec0528075009201341a0831d170e0cda026c70b09e901269178f312531011e023862d245e160c08a874508964adc0cb830b00460a8c02487c305a20e94052813b1e6202d407c4049a45e0c2c03440478c5a160c08a8745008e48bc1858023089609e2023c047245e020c33d80a51a7d011e0cb82a30c5a112c94c404594320d1c120400d989232743dc800c8087154459740419f1a)))) (q (q (ReplayFast.packedGroup 4 0x18402684cf17dd004e0078be8802303644568ac4801f2974007804901b21edc06a400f888a000a005c1270069000e5b98bf1000601240d5800b2446038a005c0110016003c0048363001603a4024800303722fc2008c01100120d8c5f880490f6a000c9118397072a0e44074806f02fe1cdc30b813f119e0f6c42d928524d6031c12f8bd1094a064401686aa80230024024800307222fc4008863d2446035c71b85cb0ba62fd403587e28023488c058400f8a360272005cbf10006488c024400380122fc4007801d004e0d9c1b0801900461ccc0d980170a3a0034007801d17e200241c8802706ce00641b08023000600540c2800b099218e4467885b11864c7c9359255056a097c1ed84a5032225d45e8400b80160022007c00f00122b141b3804e801f2fc491d800f17e21874004809106c203a43999262801f2fc410480d880070024001801d0162024431e836706c2038c07487330145000e5f88209000610a40138ac70f6a18f4069894115be146c4ab8ad080072fc41048009001e00441b380030046008400a80190e66061406987ab252a4c0c4678d4d04fe0d22001cbf1000648ec60140038c7a004c48280030c263042009cbf10f6a08248de400381a618f45f887b5041221844828613261a199c4c58bdb0c3218541bc81850e6e) (ReplayFast.packedGroup 3 0x2e008800b245e048c004804f00a2012400a80b924762cf2005c0110012005c1c88771072a047c006800f011a002c00f8012802f48bc043805100120056360800f07223cca009c4a5005500460088c9b001204641c8809f0092003c1b381051682493432d40119936027c024923b009d003e0048391000648740b586c107a2015a005c03300072fb4001800b17ba001c007869b00021b0435f81190072010c898400f80060004027400b962a012400780d900060004103800b00720cbc022872880170364001800114ba049c21980130166002c0088ad08017000c108838714ba002c19b812701b21f143db8a4517da)) (q (ReplayFast.packedGroup 2 0x142e98250800b0024024800f01720044000802b000a2cf42528ced04be233c42d851b06c62cec9358b268023002c001800700921ebc372804f0d5202f401f8011166a4c3447f8b5311f9004605c800f094a111412f8b33016a0a0a005c0070dca206a003c00b006e0024003800100a21b0400781190051) (q (ReplayFast.packedGroup 1 0x1b9408c800f000200dc9178f3080030024002805100022cf405c804906ce488c55a4005801200141c884c90211001600386e50012046402486c10016) (ReplayFast.packedGroup 0 0x80090722000c58080f50d2a00d2000c00d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31848 : (runProg 6 (evenMask 217) (s31848,get4 s31848 0) p31848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h76 h84 h86 h88 h90 h94 h100 h104 h106 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z7098,(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R Z4905 u76 76) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,(R Z5563 u90 90),Z1931,Z1931⟩,⟨(R u113 Z2732 113),Z6314,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3642,Z7424,(R Z167 u36 36)⟩,⟨(R u18 Z1095 18),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2125,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6562,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3829,Z7762,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1388,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z1388,Z1388⟩,⟨(R u110 Z2326 110),Z5972,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3099,Z6716,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4330 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5356 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6100,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3239 63),Z6888,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,Z7132,(R u65 Z29 65)⟩,⟨(R u18 Z879 18),(R (R Z4931 u76 76) u84 84),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u110 (R u104 Z1964 104) 110),Z5604,(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨Z2773,Z6410,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z3686,Z7589,(R u65 Z227 65)⟩,⟨(R u88 Z1216 88),(R (R Z5041 u76 76) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2157 u46 46),(R (R Z5787 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2965,Z6594,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z3873,Z7816,(R u65 Z441 65)⟩,⟨Z1405,(R Z5236 u84 84),Z1405,Z1405⟩,⟨(R u110 Z2388 110),Z6007,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3118,Z6743,Z3118,Z3118⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (R (R Z4562 u36 36) u100 100) u106 106),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5391 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),Z6135,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3261 127),Z6936,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,Z7161,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R (R Z4966 u76 76) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2013 104),(R (R Z5712 u36 36) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2821 63),Z6448,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z288,Z3732,Z7631,Z288⟩,⟨Z1248,(R Z5103 u90 90),Z1248,Z1248⟩,⟨Z2237,Z5828,Z2237,Z2237⟩,⟨(R (R Z3015 u90 90) u106 106),Z6626,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z484,(R (R Z4010 u36 36) u100 100),Z484,Z484⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5275 u36 36) u84 84) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6031,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3162 127),Z6810,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),Z4757,(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨(R Z1763 u106 106),(R (R Z5471 u36 36) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2633 113),Z6163,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3294 127),Z6999,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,Z7341,(R u65 Z116 65)⟩,⟨Z1025,(R Z4989 u76 76),Z1025,Z1025⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R (R Z5754 u36 36) u100 100) u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2881 u24 24),Z6492,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z3771,Z7676,Z349⟩,⟨(R u18 Z1303 18),(R (R Z5149 u36 36) u100 100),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2264 u36 36),Z5872,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3062 127),Z6682,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4255 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1529 94),(R (R Z5313 u86 86) u90 90),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2515 49),Z6070,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u110 (R u94 Z3213 94) 110),Z6848,(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4821 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1879,(R (R Z5535 u90 90) u106 106),Z1879,Z1879⟩,⟨(R Z2694 u100 100),Z6276,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3326,Z7035,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z7104,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R Z4912 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1951 104),(R (R Z5569 u90 90) u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2743 113),Z6331,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3649,Z7451,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1142,(R Z5024 u76 76),Z1142,Z1142⟩,⟨(R Z2134 u106 106),(R (R Z5774 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2929 49),Z6567,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,Z3842,Z7773,Z406⟩,⟨Z1393,(R (R Z5204 u84 84) u86 86),Z1393,Z1393⟩,⟨(R u110 Z2330 110),Z5983,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3106,Z6723,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),(R Z4406 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5373 u36 36) u86 86) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2542 49),Z6110,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),Z6893,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7137,Z35⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z4936 u76 76) u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u110 Z1968 110),(R (R Z5613 u36 36) u100 100),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2777,Z6416,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z238 65),Z3701,Z7596,(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5046 u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2211,(R Z5797 u106 106),Z2211,Z2211⟩,⟨Z2978,Z6598,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),Z3877,Z7842,(R u65 Z450 65)⟩,⟨Z1409,(R (R Z5251 u84 84) u106 106),Z1409,Z1409⟩,⟨(R u110 (R Z2395 u106 106) 110),Z6012,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨Z3122,Z6764,Z3122,Z3122⟩⟩,⟨⟨(R u110 Z704 110),Z4642,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5401 u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u82 82),Z6140,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3266 63),Z6945,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,Z7166,(R u65 Z70 65)⟩,⟨Z969,(R (R (R Z4972 u76 76) u90 90) u106 106),Z969,Z969⟩,⟨(R u104 Z2060 104),(R (R Z5716 u36 36) u100 100),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z2840 127),Z6459,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z297 u86 86),Z3739,Z7647,(R Z297 u86 86)⟩,⟨Z1273,(R (R Z5108 u90 90) u106 106),Z1273,Z1273⟩,⟨Z2242,(R Z5845 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3019 63),Z6656,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4106 u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1471 u30 30),(R Z5283 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2476 u40 40) u46 46),Z6042,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3177,Z6820,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4770 u84 84) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R Z5510 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,Z6234,Z2645,Z2645⟩,⟨(R u127 Z3298 127),Z7008,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z7361,(R u65 Z127 65)⟩,⟨(R Z1046 u17 17),(R Z5006 u76 76),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2086,(R (R Z5758 u36 36) u100 100),Z2086,Z2086⟩,⟨(R (R Z2885 u24 24) u40 40),Z6538,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3794,Z7681,(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,(R (R Z5153 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2274,Z5915,Z2274,Z2274⟩,⟨Z3080,Z6688,Z3080,Z3080⟩⟩,⟨⟨Z569,(R Z4266 u86 86),Z569,Z569⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5321 u86 86),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2525 113),Z6080,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3218 94),Z6858,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4849 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1892,(R (R (R Z5542 u36 36) u90 90) u100 100),Z1892,Z1892⟩,⟨(R (R Z2698 u84 84) u100 100),Z6286,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z7110,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z4919 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u110 Z1955 110),(R Z5580 u90 90),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2753,Z6342,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),Z3666,Z7487,(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),(R (R Z5029 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2140,(R (R Z5778 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u113 Z2943 113),Z6572,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3855,Z7794,(R u1 Z415 1)⟩,⟨Z1397,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1397,Z1397⟩,⟨Z2341,Z5992,Z2341,Z2341⟩,⟨Z3110,Z6730,Z3110,Z3110⟩⟩,⟨⟨Z669,Z4470,Z669,Z669⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2546 49),Z6120,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3252 127),Z6899,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7144,(R u1 Z39 1)⟩,⟨Z924,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z924,Z924⟩,⟨Z1990,(R (R Z5663 u36 36) u100 100),Z1990,Z1990⟩,⟨(R Z2801 u86 86),Z6432,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z261,Z3713,Z7606,Z261⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5055 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2218,Z5803,Z2218,Z2218⟩,⟨Z2987,Z6610,Z2987,Z2987⟩⟩,⟨⟨Z469,Z3881,Z7852,Z469⟩,⟨Z1413,(R Z5267 u84 84),Z1413,Z1413⟩,⟨(R u110 (R Z2400 u106 106) 110),Z6022,(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨(R u63 Z3127 63),Z6776,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,(R (R Z4737 u76 76) u90 90),Z708,Z708⟩,⟨(R Z1735 u36 36),(R Z5413 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2597 49),Z6150,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3270 63),Z6974,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3561,Z7295,(R u1 Z90 1)⟩,⟨Z978,(R (R Z4977 u76 76) u90 90),Z978,Z978⟩,⟨(R u104 Z2070 104),Z5724,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z2849 127),Z6474,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,Z7655,(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R Z5114 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2248,Z5853,Z2248,Z2248⟩,⟨Z3042,Z6666,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4190 u84 84) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1481 94),(R (R Z5296 u84 84) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u110 (R u104 Z2491 104) 110),Z6054,(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨(R (R Z3201 u30 30) u46 46),Z6826,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1812 u100 100),(R Z5518 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2656,Z6248,Z2656,Z2656⟩,⟨Z3317,Z7022,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7389,Z141⟩,⟨(R Z1070 u86 86),(R Z5011 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2099,(R (R Z5762 u36 36) u100 100),Z2099,Z2099⟩,⟨(R u104 Z2897 104),Z6547,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z380,Z3810,Z7743,Z380⟩,⟨Z1366,Z5167,Z1366,Z1366⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5956,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3087,Z6706,Z3087,Z3087⟩⟩,⟨⟨Z583,(R (R (R Z4276 u36 36) u86 86) u100 100),Z583,Z583⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5329 u86 86) u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2529 113),Z6089,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u110 (R u94 Z3222 94) 110),Z6875,(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z6291,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3372,Z7067,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7116,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4926 u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1960,(R (R Z5598 u36 36) u100 100),Z1960,Z1960⟩,⟨Z2766,Z6348,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z207 1),Z3675,Z7575,(R u1 Z207 1)⟩,⟨(R u88 Z1162 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2150,(R (R Z5783 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u113 Z2953 113),Z6583,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z429,Z3863,Z7809,Z429⟩,⟨Z1401,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1401,Z1401⟩,⟨(R u110 Z2378 110),Z5998,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3114,Z6736,Z3114,Z3114⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4514 u36 36) u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u88 Z1649 88),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6130,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3257 127),Z6929,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3506,Z7150,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z939 u17 17),(R (R Z4948 u76 76) u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u104 Z2006 104),(R (R Z5708 u36 36) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2805 u86 86),Z6444,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z268,Z3725,Z7618,Z268⟩,⟨Z1239,(R (R Z5074 u86 86) u90 90),Z1239,Z1239⟩,⟨Z2229,Z5812,Z2229,Z2229⟩,⟨Z3002,Z6619,Z3002,Z3002⟩⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5271 u36 36) u84 84) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6026,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3151 127),Z6791,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4745 u76 76),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5464 u36 36) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2622 113),Z6159,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3274 63),Z6981,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,Z7331,(R u1 Z101 1)⟩,⟨(R u18 Z985 18),(R (R Z4984 u76 76) u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u104 (R Z2077 u100 100) 104),Z5748,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z2859,Z6484,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),Z3763,Z7664,(R u79 Z334 79)⟩,⟨(R u18 Z1296 18),Z5144,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2255,Z5864,Z2255,Z2255⟩,⟨(R u127 Z3051 127),Z6672,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R Z5308 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6064,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u110 Z3209 110),Z6843,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z5529 u90 90),Z1817,Z1817⟩,⟨(R Z2670 u36 36),Z6263,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3322,Z7028,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z162,Z3635,Z7396,Z162⟩,⟨Z1075,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1075,Z1075⟩,⟨Z2107,(R (R Z5766 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u104 Z2902 104),Z6552,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3823,Z7757,(R u88 Z391 88)⟩,⟨Z1375,(R (R (R Z5194 u84 84) u86 86) u90 90),Z1375,Z1375⟩,⟨Z2312,Z5966,Z2312,Z2312⟩,⟨Z3094,Z6711,Z3094,Z3094⟩⟩,⟨⟨Z589,(R Z4294 u86 86),Z589,Z589⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5341 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6094,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3234 63),Z6882,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4866 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1922,(R (R Z5552 u90 90) u106 106),Z1922,Z1922⟩,⟨(R u49 Z2718 49),Z6304,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3392,Z7080,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,Z7099,(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R (R Z4907 u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1934,(R Z5565 u90 90),Z1934,Z1934⟩,⟨(R u113 Z2733 113),Z6316,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3644,Z7429,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2130 u106 106),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),Z6563,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3830,Z7766,(R u104 Z397 104)⟩,⟨Z1389,(R (R Z5199 u84 84) u86 86),Z1389,Z1389⟩,⟨(R u110 Z2327 110),Z5978,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3100,Z6719,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z630 15),(R Z4378 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2539 113),Z6106,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3241 63),Z6889,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7134,(R u65 Z30 65)⟩,⟨(R u18 Z882 18),(R (R Z4933 u76 76) u84 84),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u110 (R u104 Z1965 104) 110),Z5605,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨Z2774,Z6411,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3688,Z7591,(R u65 Z232 65)⟩,⟨(R u88 Z1217 88),(R Z5042 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2189,(R (R Z5788 u36 36) u100 100),Z2189,Z2189⟩,⟨Z2968,Z6595,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z446 65),Z3874,Z7817,(R u65 Z446 65)⟩,⟨Z1406,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1406,Z1406⟩,⟨(R u110 Z2389 110),Z6008,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3119,Z6745,Z3119,Z3119⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R (R Z4578 u36 36) u100 100),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5392 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),Z6136,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3263 127),Z6937,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,Z7162,(R u65 Z65 65)⟩,⟨(R Z965 u84 84),(R (R Z4968 u76 76) u90 90),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2029,(R (R Z5713 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6454,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3733,Z7632,(R Z294 u86 86)⟩,⟨(R Z1256 u17 17),(R Z5104 u90 90),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2238,Z5834,Z2238,Z2238⟩,⟨(R (R Z3016 u90 90) u106 106),Z6627,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4018,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6032,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),Z6812,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R (R Z4758 u36 36) u100 100),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z1765,(R (R Z5472 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6164,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),Z7000,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,Z7342,(R u65 Z117 65)⟩,⟨Z1027,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1027,Z1027⟩,⟨(R u104 (R Z2082 u100 100) 104),(R (R Z5755 u36 36) u100 100),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6534,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3773,Z7677,Z353⟩,⟨(R u18 Z1308 18),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2265,Z5875,Z2265,Z2265⟩,⟨(R u127 Z3063 127),Z6683,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4258 u86 86) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1530 94),(R Z5314 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2518 49),Z6071,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3214,Z6853,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z746 79),(R Z4823 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1880,(R Z5538 u90 90),Z1880,Z1880⟩,⟨(R Z2695 u84 84),Z6282,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3327,Z7036,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,Z7105,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R (R Z4914 u76 76) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R Z5573 u90 90),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u113 Z2744 113),Z6332,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3651,Z7459,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1151 u24 24),(R Z5025 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,(R (R Z5775 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u49 Z2930 49),Z6568,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3847,Z7775,(R u1 Z408 1)⟩,⟨Z1394,(R (R Z5205 u84 84) u86 86),Z1394,Z1394⟩,⟨(R u110 Z2331 110),Z5984,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3107,Z6726,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z648 79),(R Z4419 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z5374 u36 36) u86 86) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),Z6112,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),Z6895,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,Z7140,(R u1 Z36 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1969,(R (R Z5615 u36 36) u100 100),Z1969,Z1969⟩,⟨Z2778,Z6418,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),Z3703,Z7597,(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5047 u76 76),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2212,(R Z5798 u106 106),Z2212,Z2212⟩,⟨Z2981,Z6599,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z452 65),Z3878,Z7846,(R u65 Z452 65)⟩,⟨Z1410,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1410,Z1410⟩,⟨(R u110 (R Z2396 u106 106) 110),Z6018,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3123,Z6767,Z3123,Z3123⟩⟩,⟨⟨(R u94 Z705 94),Z4646,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1712,(R (R Z5402 u86 86) u106 106),Z1712,Z1712⟩,⟨Z2594,Z6146,Z2594,Z2594⟩,⟨(R u63 Z3267 63),Z6968,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3553,Z7170,(R Z87 u82 82)⟩,⟨(R u18 Z972 18),(R (R Z4973 u76 76) u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u104 Z2064 104),Z5721,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2841 127),Z6460,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z298 u86 86),Z3741,Z7649,(R Z298 u86 86)⟩,⟨(R Z1282 u90 90),(R Z5110 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,(R Z5847 u106 106),Z2243,Z2243⟩,⟨(R u63 Z3024 63),Z6662,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4126 u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1478 94),(R Z5284 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2477 u46 46),Z6043,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R Z3198 u46 46),Z6821,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4771 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,Z6242,Z2647,Z2647⟩,⟨(R u127 Z3299 127),Z7011,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,Z7365,(R u65 Z128 65)⟩,⟨(R Z1048 u17 17),(R Z5008 u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2089,(R (R Z5759 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u104 Z2888 104),Z6539,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3797,Z7685,(R (R Z377 u24 24) u40 40)⟩,⟨Z1344,(R (R Z5154 u36 36) u100 100),Z1344,Z1344⟩,⟨(R (R Z2289 u100 100) u106 106),Z5942,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3082,Z6702,Z3082,Z3082⟩⟩,⟨⟨Z579,(R Z4270 u86 86),Z579,Z579⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5323 u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2526 113),Z6082,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u110 (R u94 Z3219 94) 110),Z6860,(R u110 (R u94 Z3219 94) 110),(R u110 (R u94 Z3219 94) 110)⟩⟩,⟨⟨(R u79 Z750 79),Z4855,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1893,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1893,Z1893⟩,⟨(R (R Z2699 u84 84) u100 100),Z6287,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7112,(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1957,(R Z5583 u90 90),Z1957,Z1957⟩,⟨Z2756,Z6343,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z200 1),Z3668,Z7488,(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R Z5030 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2144,(R (R Z5779 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2946 113),Z6579,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3858,Z7795,(R u1 Z423 1)⟩,⟨Z1398,(R (R Z5224 u84 84) u90 90),Z1398,Z1398⟩,⟨Z2347,Z5994,Z2347,Z2347⟩,⟨Z3111,Z6732,Z3111,Z3111⟩⟩,⟨⟨Z671,Z4482,Z671,Z671⟩,⟨(R u94 Z1645 94),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2547 49),Z6122,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3253 127),Z6900,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z7146,(R u1 Z40 1)⟩,⟨Z926,(R (R Z4943 u76 76) u86 86),Z926,Z926⟩,⟨(R Z2001 u40 40),(R (R Z5668 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2802 u86 86),Z6438,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z262,Z3716,Z7607,Z262⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5059 u84 84) u90 90),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2219,Z5805,Z2219,Z2219⟩,⟨Z2989,Z6611,Z2989,Z2989⟩⟩,⟨⟨Z471,Z3882,Z471,Z471⟩,⟨Z1414,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1414,Z1414⟩,⟨Z2401,Z6023,Z2401,Z2401⟩,⟨(R u63 Z3128 63),Z6777,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4740 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1736 u36 36),(R Z5414 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z6151,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3271 63),Z6977,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,Z7305,(R u1 Z91 1)⟩,⟨Z979,(R Z4980 u76 76),Z979,Z979⟩,⟨(R u104 Z2071 104),Z5740,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z2850 127),Z6475,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,Z7658,(R u15 Z309 15)⟩,⟨Z1287,Z5116,Z1287,Z1287⟩,⟨Z2249,Z5855,Z2249,Z2249⟩,⟨(R u127 Z3045 127),Z6667,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4210 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1482 94),(R Z5299 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6056,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R (R Z3202 u30 30) u46 46),Z6827,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4792 u86 86) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1813 u100 100),(R Z5519 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6255,Z2665,Z2665⟩,⟨Z3318,Z7024,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3620,Z7390,Z146⟩,⟨(R Z1071 u86 86),(R (R (R Z5012 u36 36) u76 76) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2102,(R (R Z5763 u36 36) u100 100),Z2102,Z2102⟩,⟨(R u88 Z2898 88),Z6548,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3813,Z7745,(R u88 Z382 88)⟩,⟨Z1369,(R Z5175 u106 106),Z1369,Z1369⟩,⟨(R (R Z2293 u76 76) u100 100),Z5958,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3088,Z6707,Z3088,Z3088⟩⟩,⟨⟨Z585,(R Z4282 u86 86),Z585,Z585⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2530 113),Z6090,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u110 (R u94 Z3223 94) 110),Z6876,(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4862 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1918,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1918,Z1918⟩,⟨(R u49 Z2707 49),Z6292,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3375,Z7069,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,Z7117,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 (R u104 Z1961 104) 110),Z5599,(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨Z2767,Z6402,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z211 1),Z3679,Z7576,(R u1 Z211 1)⟩,⟨Z1168,(R (R Z5038 u76 76) u106 106),Z1168,Z1168⟩,⟨Z2151,(R (R Z5784 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u113 Z2955 113),Z6584,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,Z7810,(R u65 Z434 65)⟩,⟨Z1402,(R (R Z5231 u84 84) u90 90),Z1402,Z1402⟩,⟨(R u110 Z2382 110),Z5999,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3115,Z6738,Z3115,Z3115⟩⟩,⟨⟨(R Z693 u46 46),Z4522,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5383 u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6131,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3258 127),Z6930,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7151,(R u1 Z44 1)⟩,⟨(R Z940 u17 17),(R (R Z4950 u76 76) u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u104 Z2007 104),(R (R Z5709 u36 36) u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2806,Z6445,Z2806,Z2806⟩⟩,⟨⟨Z269,Z3726,Z7620,Z269⟩,⟨Z1241,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1241,Z1241⟩,⟨Z2231,Z5813,Z2231,Z2231⟩,⟨(R Z3012 u106 106),Z6620,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z480,(R Z3911 u86 86),Z480,Z480⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5272 u36 36) u84 84) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6027,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3152 127),Z6792,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R Z4747 u76 76),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5465 u36 36) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2623 113),Z6160,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),Z6995,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z7333,(R u1 Z103 1)⟩,⟨(R u18 Z986 18),(R Z4985 u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5750,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z2860,Z6486,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z335 79),Z3764,Z7665,(R u79 Z335 79)⟩,⟨(R u18 Z1297 18),Z5145,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2258,Z5869,Z2258,Z2258⟩,⟨(R u127 Z3056 127),Z6678,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4234 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R Z5309 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2510 49),Z6066,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3210 94),Z6845,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4817 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z5531 u90 90),Z1871,Z1871⟩,⟨(R Z2671 u36 36),Z6264,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3323,Z7029,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3637,Z7397,(R Z163 u36 36)⟩,⟨(R u18 Z1082 18),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2108,(R (R Z5767 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6558,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3826,Z7758,(R u104 Z392 104)⟩,⟨Z1376,(R (R Z5195 u84 84) u86 86),Z1376,Z1376⟩,⟨Z2313,Z5967,Z2313,Z2313⟩,⟨Z3095,Z6712,Z3095,Z3095⟩⟩,⟨⟨Z590,(R Z4298 u86 86),Z590,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6095,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3235 63),Z6883,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4867 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R Z5555 u90 90),Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6310,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3393,Z7081,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3403,Z7101,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4910 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1943,(R (R Z5566 u90 90) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2738 113),Z6326,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3645,Z7431,(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,(R (R Z5022 u76 76) u106 106),Z1129,Z1129⟩,⟨(R Z2131 u106 106),(R (R (R Z5772 u36 36) u100 100) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2926 49),Z6564,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3831,Z7767,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1390,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1390,Z1390⟩,⟨(R u110 Z2328 110),Z5980,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3101,Z6721,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5364 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z6107,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3244 63),Z6891,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,Z7135,(R u65 Z31 65)⟩,⟨(R u18 (R Z885 u17 17) 18),(R (R Z4934 u76 76) u84 84),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u104 Z1966 104),Z5606,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2775,Z6412,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3697,Z7592,(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z5043 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2191,(R Z5789 u106 106),Z2191,Z2191⟩,⟨Z2972,Z6596,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z447 65),Z3875,Z7835,(R u65 Z447 65)⟩,⟨Z1407,(R Z5238 u84 84),Z1407,Z1407⟩,⟨(R u110 Z2390 110),Z6010,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3120,Z6746,Z3120,Z3120⟩⟩,⟨⟨Z702,Z4630,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5397 u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),Z6138,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3264,Z6941,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,Z7164,(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2058 104),(R (R Z5714 u36 36) u100 100),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z2834 127),Z6455,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z295,Z3735,Z7644,Z295⟩,⟨(R Z1259 u17 17),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2240,(R Z5838 u106 106),Z2240,Z2240⟩,⟨(R (R Z3017 u90 90) u106 106),Z6628,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4058 u76 76) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1464,(R Z5281 u84 84),Z1464,Z1464⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨(R u127 Z3166 127),Z6817,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4761 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),Z5486,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),Z6166,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3296 127),Z7006,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,Z7357,(R u65 Z118 65)⟩,⟨Z1037,(R Z5003 u76 76),Z1037,Z1037⟩,⟨Z2083,(R (R Z5756 u36 36) u100 100),Z2083,Z2083⟩,⟨(R (R Z2883 u24 24) u40 40),Z6535,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z3774,Z7679,Z354⟩,⟨(R Z1311 u30 30),(R (R Z5151 u36 36) u100 100),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2266 u36 36),Z5879,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3071,Z6684,Z3071,Z3071⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4259 u86 86) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1536 94),(R Z5315 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2521 49),Z6078,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u110 Z3215 110),Z6854,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4825 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1886,(R Z5539 u90 90),Z1886,Z1886⟩,⟨(R (R Z2696 u84 84) u100 100),Z6283,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3328,Z7056,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3432,Z7106,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z786 79),(R Z4917 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1953 104),(R Z5577 u90 90),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2745 113),Z6338,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3661,Z7481,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1153 u24 24),(R Z5027 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2138,(R (R Z5776 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u49 Z2932 49),Z6570,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3848,Z7788,(R u1 Z411 1)⟩,⟨Z1395,(R (R Z5206 u84 84) u86 86),Z1395,Z1395⟩,⟨Z2339,Z5990,Z2339,Z2339⟩,⟨Z3108,Z6728,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),Z4422,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1629 u30 30),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2544 49),Z6117,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3250 127),Z6896,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,Z7142,(R u1 Z37 1)⟩,⟨Z917,(R (R Z4939 u76 76) u86 86),Z917,Z917⟩,⟨(R u110 Z1970 110),Z5621,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2779,Z6428,Z2779,Z2779⟩⟩,⟨⟨Z244,Z3704,Z7599,Z244⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5050 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2214,(R Z5799 u106 106),Z2214,Z2214⟩,⟨Z2984,Z6600,Z2984,Z2984⟩⟩,⟨⟨Z459,Z3879,Z7847,Z459⟩,⟨Z1411,(R Z5259 u84 84),Z1411,Z1411⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6019,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3124,Z6769,Z3124,Z3124⟩⟩,⟨⟨(R u110 Z706 110),(R Z4733 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1733 u36 36),(R Z5404 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2595 49),Z6147,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3268 63),Z6970,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z88,Z3559,Z7171,Z88⟩,⟨(R u18 Z973 18),(R (R Z4975 u76 76) u90 90),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u104 Z2065 104),Z5722,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2846 127),Z6464,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z299 u86 86),Z3756,Z7650,(R Z299 u86 86)⟩,⟨(R Z1283 u90 90),(R Z5111 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2245,(R Z5849 u106 106),Z2245,Z2245⟩,⟨(R u63 Z3025 63),Z6663,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4127 u86 86),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1479 94),(R (R Z5292 u84 84) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2478 u40 40) u46 46),Z6050,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R Z3199 u30 30),Z6823,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4773 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,(R (R Z5514 u90 90) u106 106),Z1791,Z1791⟩,⟨Z2652,Z6244,Z2652,Z2652⟩,⟨(R u127 Z3300 127),Z7013,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,Z7374,(R u65 Z129 65)⟩,⟨Z1063,(R Z5009 u76 76),Z1063,Z1063⟩,⟨Z2090,(R (R Z5760 u36 36) u100 100),Z2090,Z2090⟩,⟨(R u88 Z2892 88),Z6540,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3799,Z7686,(R (R Z378 u24 24) u40 40)⟩,⟨Z1357,(R (R Z5155 u36 36) u100 100),Z1357,Z1357⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5954,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3085,Z6703,Z3085,Z3085⟩⟩,⟨⟨Z580,(R Z4271 u86 86),Z580,Z580⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5327 u86 86) u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2527 113),Z6083,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u110 Z3220 110),Z6861,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4859 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z1894,Z1894⟩,⟨Z2700,Z6288,Z2700,Z2700⟩,⟨Z3357,Z7065,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7113,(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R (R (R Z4923 u76 76) u84 84) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 Z1958 110),(R Z5585 u90 90),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2757,Z6344,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z201 1),Z3670,Z7568,(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z5035 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2145,(R (R Z5780 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2947 113),Z6580,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3860,Z7796,(R u1 Z424 1)⟩,⟨Z1399,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z1399,Z1399⟩,⟨(R u110 Z2376 110),Z5995,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3112,Z6733,Z3112,Z3112⟩⟩,⟨⟨Z676,Z4490,Z676,Z676⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6123,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3254 127),Z6917,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3500,Z7147,(R u18 (R u1 Z41 1) 18)⟩,⟨Z934,(R (R (R Z4945 u76 76) u86 86) u106 106),Z934,Z934⟩,⟨(R Z2002 u40 40),(R (R Z5669 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2803 u86 86),Z6440,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z263,Z3722,Z7609,Z263⟩,⟨Z1235,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1235,Z1235⟩,⟨Z2223,Z5807,Z2223,Z2223⟩,⟨Z2990,Z6612,Z2990,Z2990⟩⟩,⟨⟨Z472,Z3884,Z472,Z472⟩,⟨Z1427,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6024,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3136 63),Z6778,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u110 Z710 110),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1737,(R Z5418 u90 90),Z1737,Z1737⟩,⟨(R u49 Z2610 49),Z6152,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3272 63),Z6979,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7320,(R u1 Z92 1)⟩,⟨Z980,(R (R (R Z4981 u36 36) u76 76) u100 100),Z980,Z980⟩,⟨(R u104 Z2072 104),Z5744,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z2852 127),Z6476,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3761,Z7659,(R u15 Z318 15)⟩,⟨(R u18 Z1290 18),(R (R Z5138 u36 36) u100 100),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2252,Z5858,Z2252,Z2252⟩,⟨(R u127 Z3049 127),Z6668,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1483 94),(R Z5301 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6062,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R (R Z3203 u30 30) u46 46),Z6828,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4799 u90 90),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1814 u100 100),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2668 u36 36),Z6256,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3319,Z7025,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z149,Z3632,Z7391,Z149⟩,⟨(R Z1072 u86 86),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2104,(R (R Z5764 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u104 Z2899 104),Z6550,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3816,Z7747,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1370,Z5183,Z1370,Z1370⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5959,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3091,Z6708,Z3091,Z3091⟩⟩,⟨⟨Z586,(R (R Z4286 u86 86) u106 106),Z586,Z586⟩,⟨Z1553,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2531 113),Z6091,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3232 63),Z6877,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4863 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1919,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1919,Z1919⟩,⟨(R u49 Z2713 49),Z6298,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3378,Z7070,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,Z7129,(R u65 Z27 65)⟩,⟨(R u18 Z875 18),(R (R Z4928 u76 76) u84 84),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u104 Z1962 104),(R Z5601 u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2768,Z6404,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3680,Z7577,(R u1 Z213 1)⟩,⟨Z1174,(R (R Z5039 u76 76) u106 106),Z1174,Z1174⟩,⟨Z2152,(R (R Z5785 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u113 Z2956 113),Z6590,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,Z7811,(R u65 Z437 65)⟩,⟨Z1403,(R (R Z5232 u84 84) u90 90),Z1403,Z1403⟩,⟨(R u110 Z2383 110),Z6000,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3116,Z6739,Z3116,Z3116⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4538,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5386 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),Z6132,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3259 127),Z6931,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3524,Z7158,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z941 u17 17),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u104 Z2009 104),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2814 63),Z6446,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z270,Z3729,Z7622,Z270⟩,⟨Z1242,(R (R Z5081 u86 86) u106 106),Z1242,Z1242⟩,⟨Z2235,(R Z5818 u106 106),Z2235,Z2235⟩,⟨(R Z3013 u90 90),Z6622,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z481,(R Z3982 u84 84),Z481,Z481⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5273 u36 36) u84 84) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6028,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3153 127),Z6806,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4751 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1761 u100 100),(R (R Z5469 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2624 113),Z6161,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3292 127),Z6996,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7338,(R u1 Z104 1)⟩,⟨Z990,(R Z4987 u76 76),Z990,Z990⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5751,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2870,Z6488,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z340 79),Z3765,Z7666,(R u79 Z340 79)⟩,⟨Z1298,Z5146,Z1298,Z1298⟩,⟨Z2261,Z5870,Z2261,Z2261⟩,⟨(R u127 Z3057 127),Z6679,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4238 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z5310 u84 84),Z1493,Z1493⟩,⟨(R u49 Z2511 49),Z6067,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u110 Z3211 110),Z6846,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4818 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1873,Z1873⟩,⟨(R Z2672 u36 36),Z6272,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3324,Z7030,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3639,Z7413,(R Z164 u36 36)⟩,⟨(R u18 Z1083 18),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2109,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2109,Z2109⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6559,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3827,Z7760,(R u88 Z393 88)⟩,⟨Z1377,(R (R Z5196 u84 84) u86 86),Z1377,Z1377⟩,⟨(R Z2318 u46 46),Z5968,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3096,Z6713,Z3096,Z3096⟩⟩,⟨⟨Z591,(R Z4302 u86 86),Z591,Z591⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5346 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6098,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3237 63),Z6885,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4869 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1924,(R Z5556 u90 90),Z1924,Z1924⟩,⟨(R u113 Z2727 113),Z6311,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3394,Z7095,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7102,(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5568 u90 90) u106 106),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u113 Z2739 113),Z6330,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3647,Z7432,(R (R Z190 u84 84) u100 100)⟩,⟨Z1141,(R Z5023 u76 76),Z1141,Z1141⟩,⟨(R Z2133 u106 106),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2927 49),Z6566,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3832,Z7768,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1392,(R (R Z5203 u84 84) u86 86),Z1392,Z1392⟩,⟨(R u110 Z2329 110),Z5982,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3105,Z6722,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z645 79),(R Z4390 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R Z5371 u86 86),Z1606,Z1606⟩,⟨Z2541,Z6108,Z2541,Z2541⟩,⟨(R u63 Z3247 63),Z6892,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7136,(R u65 Z34 65)⟩,⟨(R u18 (R Z887 u17 17) 18),(R (R Z4935 u76 76) u84 84),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u110 Z1967 110),(R (R Z5611 u36 36) u100 100),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2776,Z6414,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z237 65),Z3699,Z7594,(R u65 Z237 65)⟩,⟨(R u88 Z1228 88),(R Z5045 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2197,(R Z5796 u106 106),Z2197,Z2197⟩,⟨Z2977,Z6597,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),Z3876,Z7836,(R u65 Z449 65)⟩,⟨Z1408,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1408,Z1408⟩,⟨(R u110 Z2394 110),Z6011,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3121,Z6747,Z3121,Z3121⟩⟩,⟨⟨(R u94 Z703 94),Z4634,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5399 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6139,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3265 63),Z6943,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z7165,(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R (R Z4970 u76 76) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2059 104),(R (R Z5715 u36 36) u100 100),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z2837 127),Z6456,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z296 u86 86),Z3737,Z7646,(R Z296 u86 86)⟩,⟨(R Z1260 u17 17),(R Z5107 u90 90),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2241,(R Z5843 u106 106),Z2241,Z2241⟩,⟨Z3018,Z6655,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4074 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R Z5282 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2475 u40 40) u46 46),Z6040,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨Z3175,Z6819,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),Z4764,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),(R Z5509 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),Z6168,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),Z7007,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z7360,(R u65 Z126 65)⟩,⟨Z1038,(R (R Z5005 u76 76) u106 106),Z1038,Z1038⟩,⟨Z2084,(R (R Z5757 u36 36) u100 100),Z2084,Z2084⟩,⟨(R (R Z2884 u24 24) u40 40),Z6536,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z364,Z3793,Z7680,Z364⟩,⟨Z1341,(R (R Z5152 u36 36) u100 100),Z1341,Z1341⟩,⟨(R Z2267 u36 36),Z5882,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3079,Z6686,Z3079,Z3079⟩⟩,⟨⟨Z567,(R Z4262 u86 86),Z567,Z567⟩,⟨(R u94 Z1542 94),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6079,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u110 Z3217 110),Z6855,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4839 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1887,(R Z5540 u90 90),Z1887,Z1887⟩,⟨(R (R Z2697 u84 84) u100 100),Z6284,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3351,Z7058,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7108,(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4918 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1954 104),(R Z5578 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2750,Z6340,Z2750,Z2750⟩⟩,⟨⟨Z194,Z3665,Z7486,Z194⟩,⟨(R Z1154 u24 24),(R Z5028 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2139,(R (R Z5777 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u113 Z2940 113),Z6571,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,Z7790,(R u1 Z414 1)⟩,⟨Z1396,(R (R Z5207 u84 84) u86 86),Z1396,Z1396⟩,⟨Z2340,Z5991,Z2340,Z2340⟩,⟨Z3109,Z6729,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z660 79),Z4438,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5376 u36 36) u86 86) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6119,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3251 127),Z6898,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3495,Z7143,(R u18 (R u1 Z38 1) 18)⟩,⟨Z922,(R (R Z4941 u76 76) u86 86),Z922,Z922⟩,⟨Z1977,(R (R Z5653 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2800,Z6430,Z2800,Z2800⟩⟩,⟨⟨Z247,Z3706,Z7604,Z247⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5052 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2217,(R Z5801 u106 106),Z2217,Z2217⟩,⟨Z2986,Z6607,Z2986,Z2986⟩⟩,⟨⟨Z463,Z3880,Z7848,Z463⟩,⟨Z1412,(R Z5264 u84 84),Z1412,Z1412⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6020,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨(R u63 Z3125 63),Z6774,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R (R Z4734 u76 76) u84 84),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R Z1734 u36 36),(R Z5412 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2596 49),Z6148,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3269 63),Z6972,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,Z7172,(R u1 Z89 1)⟩,⟨(R u18 Z974 18),(R (R Z4976 u76 76) u90 90),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u104 Z2066 104),Z5723,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2847 127),Z6472,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3758,Z7651,Z300⟩,⟨(R Z1285 u90 90),(R Z5112 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2246,(R Z5851 u106 106),Z2246,Z2246⟩,⟨(R u63 Z3037 63),Z6664,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,(R (R Z4150 u36 36) u100 100),Z512,Z512⟩,⟨(R u94 Z1480 94),(R (R Z5294 u84 84) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2479 u40 40),Z6052,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R (R Z3200 u30 30) u46 46),Z6824,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z5517 u90 90),Z1808,Z1808⟩,⟨Z2654,Z6246,Z2654,Z2654⟩,⟨Z3316,Z7015,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7375,(R u65 Z130 65)⟩,⟨Z1065,(R Z5010 u76 76),Z1065,Z1065⟩,⟨Z2095,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2095,Z2095⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6546,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3800,Z7687,(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,(R Z5158 u106 106),Z1364,Z1364⟩,⟨(R (R Z2291 u76 76) u106 106),Z5955,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3086,Z6704,Z3086,Z3086⟩⟩,⟨⟨Z581,(R (R (R Z4274 u36 36) u86 86) u100 100),Z581,Z581⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5328 u86 86) u90 90),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2528 113),Z6084,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u94 Z3221 94),Z6862,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4860 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1896,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1896,Z1896⟩,⟨(R u49 Z2705 49),Z6290,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3359,Z7066,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7115,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4924 u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 Z1959 110),Z5589,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2762,Z6346,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z206 1),Z3672,Z7573,(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),(R (R Z5036 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2146,(R (R Z5781 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2952 113),Z6582,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,Z7805,(R u1 Z426 1)⟩,⟨Z1400,(R (R Z5226 u84 84) u90 90),Z1400,Z1400⟩,⟨(R u110 Z2377 110),Z5996,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3113,Z6735,Z3113,Z3113⟩⟩,⟨⟨Z682,Z4498,Z682,Z682⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2549 49),Z6124,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3256 127),Z6920,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7149,(R u1 Z42 1)⟩,⟨Z935,(R (R Z4946 u76 76) u86 86),Z935,Z935⟩,⟨(R u104 Z2004 104),Z5676,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2804 u86 86),Z6442,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z267,Z3724,Z7611,Z267⟩,⟨Z1236,(R (R Z5066 u84 84) u106 106),Z1236,Z1236⟩,⟨Z2224,Z5811,Z2224,Z2224⟩,⟨Z2992,Z6618,Z2992,Z2992⟩⟩,⟨⟨Z475,Z3885,Z475,Z475⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6025,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3140 63),Z6781,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4744 u76 76) u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1757,(R (R Z5424 u90 90) u106 106),Z1757,Z1757⟩,⟨(R u113 Z2621 113),Z6158,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3273 63),Z6980,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,Z7322,(R u1 Z100 1)⟩,⟨(R u18 Z984 18),(R Z4982 u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u104 Z2076 104),Z5747,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2855,Z6482,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3762,Z7662,(R u15 Z320 15)⟩,⟨Z1291,(R Z5141 u106 106),Z1291,Z1291⟩,⟨Z2254,Z5863,Z2254,Z2254⟩,⟨(R u127 Z3050 127),Z6670,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1490,(R Z5307 u84 84),Z1490,Z1490⟩,⟨(R u110 Z2496 110),Z6063,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3208,Z6840,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z739 15),(R Z4814 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1815 u100 100),(R (R Z5525 u90 90) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,Z6260,Z2669,Z2669⟩,⟨Z3320,Z7026,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z158,Z3633,Z7395,Z158⟩,⟨(R Z1074 u86 86),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2105,(R (R Z5765 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6551,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z390,Z3817,Z7754,Z390⟩,⟨Z1371,(R (R Z5193 u84 84) u86 86),Z1371,Z1371⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨Z3093,Z6710,Z3093,Z3093⟩⟩,⟨⟨Z588,(R Z4290 u86 86),Z588,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z6092,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3233 63),Z6881,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4864 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1920,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1920,Z1920⟩,⟨(R u49 Z2717 49),Z6300,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3380,Z7079,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,Z7131,(R u65 Z28 65)⟩,⟨(R u18 Z878 18),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u104 Z1963 104),Z5603,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2769,Z6409,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z3684,Z7588,(R u65 Z226 65)⟩,⟨Z1181,(R (R Z5040 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2156,(R (R Z5786 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2958 113),Z6591,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7815,(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5234 u84 84) u90 90),Z1404,Z1404⟩,⟨(R u110 Z2384 110),Z6006,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3117,Z6740,Z3117,Z3117⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z4554 u36 36) u100 100),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5388 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),Z6134,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3260 127),Z6934,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z7160,(R u65 Z62 65)⟩,⟨Z961,(R Z4960 u76 76),Z961,Z961⟩,⟨(R u104 Z2010 104),(R (R Z5711 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2815 63),Z6447,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z272,Z3730,Z7626,Z272⟩,⟨Z1247,(R (R Z5092 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2236,(R Z5819 u106 106),Z2236,Z2236⟩,⟨(R (R Z3014 u90 90) u106 106),Z6623,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z483,(R Z3986 u86 86),Z483,Z483⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5274 u36 36) u84 84) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6030,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3154 127),Z6808,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4754 u90 90),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5470 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2632 113),Z6162,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3293 127),Z6998,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,Z7340,(R u65 Z115 65)⟩,⟨Z1023,(R Z4988 u76 76),Z1023,Z1023⟩,⟨(R u104 Z2080 104),(R (R Z5753 u36 36) u100 100),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z2880 u40 40),Z6490,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3767,Z7673,(R u79 Z346 79)⟩,⟨(R u18 Z1302 18),(R (R Z5148 u36 36) u100 100),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2263 u36 36),Z5871,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3061 127),Z6680,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4250 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z5311 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6068,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3212 94),Z6847,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4819 u90 90) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1874,(R Z5533 u90 90),Z1874,Z1874⟩,⟨(R Z2673 u36 36),Z6275,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3325,Z7034,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3641,Z7422,(R Z165 u36 36)⟩,⟨Z1086,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1086,Z1086⟩,⟨Z2121,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2121,Z2121⟩,⟨Z2912,Z6560,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z394 104),Z3828,Z7761,(R u104 Z394 104)⟩,⟨Z1381,(R (R Z5197 u84 84) u86 86),Z1381,Z1381⟩,⟨(R Z2319 u46 46),Z5970,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3097,Z6715,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),(R Z4306 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6099,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3238 63),Z6886,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4894,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1930,(R Z5561 u90 90),Z1930,Z1930⟩,⟨(R u113 Z2731 113),Z6312,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3395,Z7097,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31848 ok31848)

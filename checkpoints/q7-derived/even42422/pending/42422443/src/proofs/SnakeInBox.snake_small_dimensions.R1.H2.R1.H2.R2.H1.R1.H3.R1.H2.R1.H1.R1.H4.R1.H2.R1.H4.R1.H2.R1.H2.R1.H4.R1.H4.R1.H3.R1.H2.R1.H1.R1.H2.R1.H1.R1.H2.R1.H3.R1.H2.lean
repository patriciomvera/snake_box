import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s39532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712114419) (lf 8117396131735627300876) (lf 57349)) (node (lf 10537361555) (lf 3178833) (lf 134154512400466) (lf 10537361555)) (node (lf 1515689) (lf 136349643374616) (lf 1515689) (lf 1515689)) (node (lf 67626072694859) (lf 1008926170815397978) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 40134926016521) (lf 16980599027) (lf 8707800032884510294036) (lf 40134926016521)) (node (lf 6509830169) (lf 3391869) (lf 6509830169) (lf 6509830169)) (node (lf 1459221260487163908) (lf 95668786282536) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1827023) (lf 1099000915631702052) (lf 1827023) (lf 1827023))) (node (node (lf 85771370446980) (lf 8658034801) (lf 7453331373773036159014) (lf 85771370446980)) (node (lf 57727112224777) (lf 11678277678) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448843) (lf 138550679928886) (lf 5436448843) (lf 5436448843)) (node (lf 6912794663) (lf 13959422032) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190542357) (lf 3162407) (lf 8117504242315940200504) (lf 46731190542357)) (node (lf 16308986035) (lf 8264843985735028801552) (lf 16308986035) (lf 16308986035)) (node (lf 123159329751240) (lf 1135007169977909302) (lf 123159329751240) (lf 123159329751240)) (node (lf 13429788193594314408012) (lf 6936777487219280986120) (lf 13429788193594314408012) (lf 13429788193594314408012)))) (node (node (node (lf 1597575) (lf 8121147495) (lf 8707773006888699510796) (lf 1597575)) (node (lf 51131384569877) (lf 3440987) (lf 51131384569877) (lf 51131384569877)) (node (lf 67623924949035) (lf 9298275989428408090648) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 14966390792) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 110510650499205) (lf 68727329366077) (lf 91270471270436) (lf 110510650499205)) (node (lf 1351843) (lf 89619861962768) (lf 1351843) (lf 1351843)) (node (lf 113812943986823) (lf 7600878305864728363048) (lf 113812943986823) (lf 113812943986823)) (node (lf 942181) (lf 1062942977796333610) (lf 942181) (lf 942181))) (node (node (lf 13892706443) (lf 3293443) (lf 120957419880486) (lf 13892706443)) (node (lf 1044936279962468516) (lf 14631329882) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 136352864600136) (lf 1695823) (lf 1695823)) (node (lf 66528037642313) (lf 15570108479) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10537312389) (lf 3326257) (lf 111063291478076) (lf 10537312389)) (node (lf 12416491669) (lf 123154966773776) (lf 12416491669) (lf 12416491669)) (node (lf 12470512453668972421138) (lf 1008916274136842312) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7449731119) (lf 8560181037701221892104) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 172037) (lf 2039929) (lf 9002749779680795328532) (lf 172037)) (node (lf 121506572181645) (lf 3342691) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860061) (lf 123155772080156) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057741) (lf 1044912086343999500) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 2885787659) (lf 139104127525053) (lf 8707755005684329529380) (lf 2885787659)) (node (lf 30239321546759) (lf 1008913529116033048) (lf 30239321546759) (lf 30239321546759)) (node (lf 7047094345) (lf 1134999473396219944) (lf 7047094345) (lf 7047094345)) (node (lf 1925315) (lf 1062972119954849848) (lf 1925315) (lf 1925315))) (node (node (lf 114908697059469) (lf 3375377) (lf 114360618450986) (lf 114908697059469)) (node (lf 1053944578863022218) (lf 1008916278633300040) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297806) (lf 14227996756) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1049465172316979368) (lf 6789032397843495747592) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14429642899) (lf 3522875) (lf 8560226107782356140102) (lf 14429642899)) (node (lf 65424767508531) (lf 9150512881256066826256) (lf 65424767508531) (lf 65424767508531)) (node (lf 7852433491) (lf 1008922871206674508) (lf 7852433491) (lf 7852433491)) (node (lf 8657969257) (lf 8707908112678497615880) (lf 8657969257) (lf 8657969257)))) (node (node (node (lf 9597689991) (lf 141303956283625) (lf 8560090972305744085012) (lf 9597689991)) (node (lf 1319067) (lf 3482023) (lf 1319067) (lf 1319067)) (node (lf 17248526521) (lf 1008892084881031196) (lf 17248526521) (lf 17248526521)) (node (lf 139103322218653) (lf 1004396186398179364) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 15944059559947) (lf 115457138689183988937637950) (lf 8707908128071660404772) (lf 15944059559947)) (node (lf 1384489) (lf 819747502097350696) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 116559910174766) (lf 50033081294923) (lf 50033081294923)) (node (lf 827429) (lf 14966898758) (lf 827429) (lf 827429))) (node (node (lf 5570207763) (lf 3391773) (lf 8560226096787239862322) (lf 5570207763)) (node (lf 7583686697) (lf 1008923977362178134) (lf 7583686697) (lf 7583686697)) (node (lf 44535388905489) (lf 6863008546213539004462) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520954912905) (lf 3342663) (lf 129755928952906) (lf 88520954912905)) (node (lf 1515577) (lf 756688305382555672) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1008919573745631310) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 8707601870102859120652) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 90119) (lf 139104933028069) (lf 7674692288364302270476) (lf 90119)) (node (lf 12550627475) (lf 3342673) (lf 134155183489116) (lf 12550627475)) (node (lf 16711622825) (lf 900803493458673688) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 1135030259722092640) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 79791760605864921497911300) (lf 16846315739) (lf 9002956945263654748180) (lf 79791760605864921497911300)) (node (lf 1319069) (lf 3539325) (lf 1319069) (lf 1319069)) (node (lf 56630151028807) (lf 11274911784) (lf 56630151028807) (lf 56630151028807)) (node (lf 12987084341976450695200) (lf 1004413778718703654) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 3154255887) (lf 17249050849) (lf 8707709970787567370278) (lf 3154255887)) (node (lf 57728185999369) (lf 13087719478) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996941) (lf 116560715481146) (lf 5167996941) (lf 5167996941)) (node (lf 15638257831) (lf 1062972121565462608) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182981046450943836164) (lf 3309863) (lf 120958627840056) (lf 10182981046450943836164)) (node (lf 12416606373) (lf 8264898028930557345808) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229322158224) (lf 8265069188806141919290) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 138554371817700) (lf 8560117987306438590472) (lf 138554371817700) (lf 138554371817700)))) (node (node (node (lf 1335443) (lf 7986798647) (lf 8707800028486463782924) (lf 1335443)) (node (lf 85837127663781805736280076) (lf 3318163) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 8264898035527627112476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 666609717040283660) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 92919001391241) (lf 114852675792889672121417788) (lf 6789167521225479897124) (lf 92919001391241)) (node (lf 1351717) (lf 89619862257680) (lf 1351717) (lf 1351717)) (node (lf 118211393151111) (lf 9297978760649094119464) (lf 118211393151111) (lf 118211393151111)) (node (lf 942115) (lf 1004413779524010034) (lf 942115) (lf 942115))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 8707854085975643488294) (lf 7600842263877932630150)) (node (lf 1044936279962452104) (lf 1335408) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929432590) (lf 14362001484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 108807751488355205487820872) (lf 15839518828) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1237015) (lf 3309875) (lf 8560226102284798001212) (lf 1237015)) (node (lf 16443220133) (lf 8264925050528321617936) (lf 16443220133) (lf 16443220133)) (node (lf 133605361361107) (lf 8265069196502723313736) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 114358336749576) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 11074084997) (lf 70926621122665) (lf 8560036929110215540756) (lf 11074084997)) (node (lf 8117288054694580748428) (lf 3309929) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 8264925057125391384604) (lf 12685107357) (lf 12685107357)) (node (lf 51132995575837) (lf 738671709124853780) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 5033517067) (lf 9445872513899808129212) (lf 8707773020082839044132) (lf 5033517067)) (node (lf 88859811084653856798556166) (lf 878294296783290396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077023240) (lf 8265105207707556298792) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1597603) (lf 1004413780195098684) (lf 1597603) (lf 1597603))) (node (node (lf 114909770817677) (lf 3178773) (lf 120957688315946) (lf 114909770817677)) (node (lf 3154468879) (lf 13087146060) (lf 3154468879) (lf 3154468879)) (node (lf 44535523156041) (lf 14362214486) (lf 44535523156041) (lf 44535523156041)) (node (lf 1925227) (lf 7748263089678137262088) (lf 1925227) (lf 1925227))) (node (node (lf 7896026202252887867526) (lf 3350935) (lf 127556637229126) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 1008885488885170192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820693) (lf 1008926169741606988) (lf 6241820693) (lf 6241820693)) (node (lf 1990771) (lf 7453151215494289850380) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208351879) (lf 9445854497302812360888) (lf 103364025614356) (lf 11208351879)) (node (lf 1269911) (lf 3277173) (lf 1269911) (lf 1269911)) (node (lf 140750106329248) (lf 8265069172313467502620) (lf 140750106329248) (lf 140750106329248)) (node (lf 9298167940976811344028) (lf 909817291058266148) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9887580933094851559428) (lf 2105567) (lf 8707628905994274553894) (lf 9887580933094851559428)) (node (lf 57727112241189) (lf 927848736896958504) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328513094859710474) (lf 136351119769646) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16443613413) (lf 945866978798223434) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403094675) (lf 3522845) (lf 129754318340146) (lf 10403094675)) (node (lf 167133283991592) (lf 1008926176385433690) (lf 167133283991592) (lf 167133283991592)) (node (lf 62128917192777) (lf 8265123225404600696878) (lf 62128917192777) (lf 62128917192777)) (node (lf 15772246187) (lf 7674584199774221926408) (lf 15772246187) (lf 15772246187))) (node (node (lf 720660063086346376) (lf 3162443) (lf 8707908148962381332554) (lf 720660063086346376)) (node (lf 66524279021593) (lf 9150341748868272947224) (lf 66524279021593) (lf 66524279021593)) (node (lf 135804116164807) (lf 9298276019115222040654) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 91268860657676) (lf 68727597867123) (lf 68727597867123))))) (node (node (node (node (lf 1106053) (lf 16712114389) (lf 7674737324360576057356) (lf 1106053)) (node (lf 14698373275) (lf 3277139) (lf 8707908158857985982556) (lf 14698373275)) (node (lf 16711622809) (lf 1116976278525280280) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 1826879) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 84122371432583) (lf 16846119099) (lf 134150351650836) (lf 84122371432583)) (node (lf 15100813465) (lf 3441023) (lf 15100813465) (lf 15100813465)) (node (lf 47834057990151) (lf 119858042454056) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709890896033) (lf 1044926379995160614) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 3154239495) (lf 2105569) (lf 8560199068592405823526) (lf 3154239495)) (node (lf 101716168335497) (lf 13423370312) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315529805) (lf 138550948364346) (lf 7315529805) (lf 7315529805)) (node (lf 16577781927) (lf 990907373118521426) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235091) (lf 3260715) (lf 8560280143281303289912) (lf 117108257235091)) (node (lf 12685041813) (lf 100065222246416) (lf 12685041813) (lf 12685041813)) (node (lf 63227757764691) (lf 9150566947541339553850) (lf 63227757764691) (lf 63227757764691)) (node (lf 16913375460) (lf 7748479262460251439112) (lf 16913375460) (lf 16913375460)))) (node (node (node (lf 872488965) (lf 16712130775) (lf 129751768203276) (lf 872488965)) (node (lf 121506572230805) (lf 3473761) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393259) (lf 95667980976156) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 846753702135431180) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 6198790635083801870468) (lf 139105067180253) (lf 8707664933691781955620) (lf 6198790635083801870468)) (node (lf 10773348921001831055364) (lf 878287699444989976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 9297996775047603634216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 14966734898) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898505) (lf 3211529) (lf 101166478721066) (lf 44531361898505)) (node (lf 10994736874783047434250) (lf 16644595832) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405666967751) (lf 16643981388) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835915945) (lf 1044956066809110620) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838675991) (lf 3506487) (lf 129754989428796) (lf 5838675991)) (node (lf 1098981675520901284) (lf 8265042144118633463824) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8929206034056162730178) (lf 8265123239698251857992) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129856946281) (lf 8707809033486695284744) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1105927) (lf 13872528070710259515496) (lf 7305676346494193844244) (lf 1105927)) (node (lf 270359) (lf 3244397) (lf 270359) (lf 270359)) (node (lf 1548445) (lf 819740901605031964) (lf 1548445) (lf 1548445)) (node (lf 123709890978005) (lf 1004411578487455764) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 13624254603) (lf 1056879) (lf 9002947946860493013028) (lf 13624254603)) (node (lf 127005338443943) (lf 878301993364799516) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035209) (lf 9150593959243499175976) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852597349) (lf 12617244732) (lf 7852597349) (lf 7852597349))) (node (node (lf 936828446616682632) (lf 3293461) (lf 8707908131370195288106) (lf 936828446616682632)) (node (lf 96218744414351) (lf 1008919579315667022) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 136354072559706) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960523) (lf 8707493781512778776584) (lf 7449960523) (lf 7449960523))) (node (node (lf 31337759285257) (lf 3227973) (lf 114362765934666) (lf 31337759285257)) (node (lf 135802102669479) (lf 85772107743256) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785941) (lf 1117015860944044108) (lf 121510330785941) (lf 121510330785941)) (node (lf 7718199347) (lf 8707529812508821061644) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 13356032135) (lf 1153058410180968632) (lf 111060607123476) (lf 13356032135)) (node (lf 1826967) (lf 3375481) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 8265105201110486532124) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 1004418176631062564) (lf 1826911) (lf 1826911))) (node (node (lf 9887797112474035109892) (lf 2023663) (lf 8707664934791293583398) (lf 9887797112474035109892)) (node (lf 31338833174537) (lf 1008898686447255592) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 12214435894) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892455) (lf 990902975072010314) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3490079) (lf 9003056040948131495986) (lf 14161207443)) (node (lf 63225878470707) (lf 1117015865977405536) (lf 63225878470707) (lf 63225878470707)) (node (lf 101553901350691461298487368) (lf 900819986133090358) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129722712141) (lf 9002749773083725561864) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 828750302635262088) (lf 3342667) (lf 129756331606096) (lf 828750302635262088)) (node (lf 1515703) (lf 109961363914776) (lf 1515703) (lf 1515703)) (node (lf 1108007568553951430) (lf 9150593983432754987092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867093) (lf 93467883945996) (lf 68727597867093) (lf 68727597867093))))) (node (node (node (node (lf 1597573) (lf 16443547861) (lf 7674755338759085572108) (lf 1597573)) (node (lf 18143888187405) (lf 3473751) (lf 18143888187405) (lf 18143888187405)) (node (lf 67624059232307) (lf 8265123213309972791320) (lf 67624059232307) (lf 67624059232307)) (node (lf 120410684874907) (lf 846751503112175624) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 110511187370119) (lf 68727732084829) (lf 9003056024455457079316) (lf 110511187370119)) (node (lf 303139) (lf 9663963152) (lf 303139) (lf 303139)) (node (lf 12027736550504451858438) (lf 138549740404776) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9445746397716005126304) (lf 1004413778987139114) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9731956871) (lf 3219847) (lf 8560226090190170095654) (lf 9731956871)) (node (lf 128105521160357) (lf 14227767331) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241755149) (lf 117661166649416) (lf 6241755149) (lf 6241755149)) (node (lf 62129454243881) (lf 1062972121699680338) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10537345173) (lf 3178801) (lf 7674737350748855124028) (lf 10537345173)) (node (lf 16443138197) (lf 113259361976336) (lf 16443138197) (lf 16443138197)) (node (lf 12470512453668972429395) (lf 927851479636213832) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7584211023) (lf 8707709954294892953608) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1409392645) (lf 16577781975) (lf 8707908114877520871436) (lf 1409392645)) (node (lf 121506840682645) (lf 3162467) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126003273486450842) (lf 10469605404) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718605853) (lf 1004418175020449804) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 7379454317793767399558) (lf 141304224653533) (lf 8707691955289546227748) (lf 7379454317793767399558)) (node (lf 15369281669) (lf 878301993096364056) (lf 15369281669) (lf 15369281669)) (node (lf 7047028807) (lf 963862685006004264) (lf 7047028807) (lf 7047028807)) (node (lf 1990887) (lf 12348809272) (lf 1990887) (lf 1990887))) (node (node (lf 5435957257) (lf 3178765) (lf 8707709972986590625834) (lf 5435957257)) (node (lf 129204361715851) (lf 1008906383028650038) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717199) (lf 13825343566) (lf 131405532717199) (lf 131405532717199)) (node (lf 128108474212521) (lf 1099008066416705644) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893319) (lf 3359035) (lf 9003056046445689634876) (lf 10268893319)) (node (lf 1098981675520786580) (lf 1008885487811264528) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8929206034056095482002) (lf 981897974504865868) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129722695761) (lf 129751499767816) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 2617368583) (lf 13872528070710259417144) (lf 8117333085738890510356) (lf 2617368583)) (node (lf 221199) (lf 3211631) (lf 221199) (lf 221199)) (node (lf 516155) (lf 927827290380402716) (lf 516155) (lf 516155)) (node (lf 121510733455517) (lf 9932890132) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 13624369291) (lf 1007711) (lf 127554355527716) (lf 13624369291)) (node (lf 8486322024707362447522) (lf 11274616867) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127556839325832) (lf 100067235512366) (lf 127556839325832) (lf 127556839325832)) (node (lf 893029) (lf 1062952873400721468) (lf 893029) (lf 893029))) (node (node (lf 1204243) (lf 3424537) (lf 8560136024794692288562) (lf 1204243)) (node (lf 130853629149326) (lf 1008922875703066708) (lf 130853629149326) (lf 130853629149326)) (node (lf 53331750412305) (lf 138553498501216) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960235) (lf 7748299118475156291592) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428900450345598984) (lf 3162439) (lf 9002947967751213940810) (lf 10330428900450345598984)) (node (lf 1107986675685277862) (lf 9297861658262689251352) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 120960574963860) (lf 1135043453861691468) (lf 120960574963860) (lf 120960574963860)) (node (lf 16443662515) (lf 7453223273088327909388) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13745036271621) (lf 8389615707) (lf 7748569341049868779540) (lf 13745036271621)) (node (lf 2214830105) (lf 3539321) (lf 2214830105) (lf 2214830105)) (node (lf 5704851461) (lf 9150593952646429409308) (lf 5704851461) (lf 5704851461)) (node (lf 778319) (lf 1004423674189283364) (lf 778319) (lf 778319))) (node (node (lf 702640716170477700) (lf 2105473) (lf 8560118003799113007142) (lf 702640716170477700)) (node (lf 2751766537) (lf 1116985077504344104) (lf 2751766537) (lf 2751766537)) (node (lf 981897982089117834) (lf 119858981978166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047274535) (lf 1062972121162809418) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3227941) (lf 7674755362948341383224) (lf 1220629)) (node (lf 12550856883) (lf 5756068777307456864272) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 8265069186607118663734) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727060930637) (lf 7453250292487068925960) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3959660571) (lf 3440975) (lf 9003056057440805912656) (lf 3959660571)) (node (lf 12416639145) (lf 117657945423896) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 1008923971792142422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798484) (lf 7305712370893166362636) (lf 13724936101522781798484) (lf 13724936101522781798484)))))) (node (node (node (node (node (lf 90117) (lf 139104664576213) (lf 8560117989505461846028) (lf 90117)) (node (lf 10537361547) (lf 3211601) (lf 9003002015344788996178) (lf 10537361547)) (node (lf 1515673) (lf 138548666662936) (lf 1515673) (lf 1515673)) (node (lf 50033349713947) (lf 9150593986731289870426) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 40134926082057) (lf 16980599019) (lf 9002947938064399990804) (lf 40134926082057)) (node (lf 6509830161) (lf 3416479) (lf 6509830161) (lf 6509830161)) (node (lf 1459221260487196676) (lf 100066832859176) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1843297) (lf 1004396186532397094) (lf 1843297) (lf 1843297))) (node (node (lf 85771571798148) (lf 8658034785) (lf 7674692302657953431590) (lf 85771571798148)) (node (lf 3825541129) (lf 13087653934) (lf 3825541129) (lf 3825541129)) (node (lf 59928820162635) (lf 109963645616186) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040927463) (lf 14966980688) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182728842672787832836) (lf 3211559) (lf 8560226100085774745656) (lf 10182728842672787832836)) (node (lf 133603213631667) (lf 92368640737296) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322158224) (lf 900822185156345914) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13429788191944845590604) (lf 97865662087176) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 1204363) (lf 8121147479) (lf 114358605185036) (lf 1204363)) (node (lf 51131384569869) (lf 3490139) (lf 51131384569869) (lf 51131384569869)) (node (lf 67623924949019) (lf 92369446043676) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956382669815962) (lf 990866691188293640) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 92919001325701) (lf 68727329235005) (lf 8560036937906308562980) (lf 92919001325701)) (node (lf 1368227) (lf 927848735286345744) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 8043600163634562908200) (lf 127008023060679) (lf 127008023060679)) (node (lf 876647) (lf 1099000916034355242) (lf 876647) (lf 876647))) (node (node (lf 11745222791) (lf 3318163) (lf 127554489745446) (lf 11745222791)) (node (lf 1044928033423917192) (lf 15033720928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523139655) (lf 138551887888456) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642281) (lf 15570108511) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14295474325) (lf 3162419) (lf 9002920938456868274236) (lf 14295474325)) (node (lf 16443187365) (lf 9664593936) (lf 16443187365) (lf 16443187365)) (node (lf 120410953392339) (lf 109958679593032) (lf 120410953392339) (lf 120410953392339)) (node (lf 110620845065368920025317422) (lf 111059801817096) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 303109) (lf 66528440393833) (lf 6567788569145960087572) (lf 303109)) (node (lf 121508719730837) (lf 3178857) (lf 121508719730837) (lf 121508719730837)) (node (lf 1423205656064114716) (lf 10469900316) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 53332555702301) (lf 1062926485121916940) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 5033271307) (lf 9445872513900345131228) (lf 9002902910864219226148) (lf 5033271307)) (node (lf 56628540153895) (lf 89620399128600) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416009) (lf 8265069178910537269288) (lf 5436416009) (lf 5436416009)) (node (lf 1925283) (lf 1099000916973879352) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059465) (lf 3408145) (lf 8560226092389193351210) (lf 114908697059465)) (node (lf 8633913991695749628042) (lf 116561319460940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125265038) (lf 136353669906516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9150634525732254580904) (lf 6936606350433440595976) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12282159239) (lf 3178813) (lf 8707800060372300988486) (lf 12282159239)) (node (lf 30239992635415) (lf 8265105194513416765456) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933397) (lf 1117009263874179148) (lf 5704933397) (lf 5704933397)) (node (lf 7584161873) (lf 9003056017858387312648) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 10134560903) (lf 136905641238713) (lf 101165002326036) (lf 10134560903)) (node (lf 1319063) (lf 3506545) (lf 1319063) (lf 1319063)) (node (lf 17248526497) (lf 85769423781916) (lf 17248526497) (lf 17248526497)) (node (lf 139103053717661) (lf 1004400584444756004) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 42333143932939) (lf 2105595) (lf 9003056033251550101540) (lf 42333143932939)) (node (lf 2751782949) (lf 878301994170105896) (lf 2751782949) (lf 2751782949)) (node (lf 58829979623499) (lf 117659421818926) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906709733) (lf 1004423676470984774) (lf 15906709733) (lf 15906709733))) (node (node (lf 5570256915) (lf 3440925) (lf 115460666966066) (lf 5570256915)) (node (lf 7583686673) (lf 117660831318102) (lf 7583686673) (lf 7583686673)) (node (lf 62128917192781) (lf 1008901980485681198) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943787) (lf 6272631650169745866760) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094446217) (lf 3375433) (lf 134153975529546) (lf 101715094446217)) (node (lf 31339772715033) (lf 7600815246673852039192) (lf 31339772715033) (lf 31339772715033)) (node (lf 12617996332616565440534) (lf 9150593980134220103758) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16309182643) (lf 9002749775282748817420) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 155655) (lf 16980582645) (lf 103363488743436) (lf 155655)) (node (lf 14698111123) (lf 3162451) (lf 129757942218856) (lf 14698111123)) (node (lf 16711622809) (lf 954846689524023320) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 9298276029010826690656) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 79791760605869319544422404) (lf 16846315707) (lf 120956211920916) (lf 79791760605869319544422404)) (node (lf 15100813469) (lf 3359103) (lf 15100813469) (lf 15100813469)) (node (lf 43435608825863) (lf 113260972589096) (lf 43435608825863) (lf 43435608825863)) (node (lf 106390194929471084095471648) (lf 1004418176765280294) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 5301739535) (lf 2105597) (lf 9002857875967457067046) (lf 5301739535)) (node (lf 101716168335525) (lf 12483584058) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688525) (lf 123157785346106) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911047) (lf 1099000918584492112) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981046451145187332) (lf 3162411) (lf 127555697705016) (lf 10182981046451145187332)) (node (lf 12416606357) (lf 756683909751963664) (lf 12416606357) (lf 12416606357)) (node (lf 123159329702032) (lf 8265105217603160948794) (lf 123159329702032) (lf 123159329702032)) (node (lf 15906717924) (lf 7305757404690416893960) (lf 15906717924) (lf 15906717924)))) (node (node (node (lf 1597587) (lf 7986667575) (lf 115458116829196) (lf 1597587)) (node (lf 85837127663780156267462668) (lf 3375457) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 756690506821730332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 738667311078342668) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 110511187435657) (lf 114852675792886373586534460) (lf 93469494558756) (lf 110511187435657)) (node (lf 1315073083908046852) (lf 107212048302096) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8486466157489772093634) (lf 837761894768394280) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13060808272824844976162) (lf 1004417078058942514) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 1187857) (lf 3449251) (lf 8707908129171172032550) (lf 1187857)) (node (lf 1400875) (lf 1597552) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 14630469708) (lf 114912858300615) (lf 114912858300615)) (node (lf 108807456308923179341512744) (lf 16375513151) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1677910035) (lf 3326259) (lf 8707800054874742849596) (lf 1677910035)) (node (lf 16443220117) (lf 7600878292670588829712) (lf 16443220117) (lf 16443220117)) (node (lf 120410819158163) (lf 927851481917931592) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 8560226073697495678984) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000375941) (lf 70926621122617) (lf 8707610881700160389140) (lf 10000375941)) (node (lf 8117414157133615939732) (lf 3342697) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 6863008536317934354460) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556701) (lf 1004393986301149204) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 9597722763) (lf 9335178535360133824700) (lf 114360215797796) (lf 9597722763)) (node (lf 88859811120682653817520134) (lf 10469269532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 963862686750916648) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 936852082962071612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114909770817673) (lf 3195157) (lf 127554758180906) (lf 114909770817673)) (node (lf 3154436111) (lf 138551552344140) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412365) (lf 136353804124246) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253401) (lf 3547567) (lf 129755660517446) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 9150593946049359642640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045589) (lf 119854284357708) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 7674512144379207122956) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 13355835527) (lf 1153058410315284664) (lf 8560136008302017871892) (lf 13355835527)) (node (lf 1269903) (lf 3309941) (lf 1269903) (lf 1269903)) (node (lf 17181409440) (lf 8265096193911231774748) (lf 17181409440) (lf 17181409440)) (node (lf 1135030266232520860) (lf 1004413778584485924) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 81000833945388945089052676) (lf 2056439) (lf 9002776811174164250662) (lf 81000833945388945089052676)) (node (lf 3825541159) (lf 954870334661230632) (lf 3825541159) (lf 3825541159)) (node (lf 12175328519691929477130) (lf 138550143057966) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 15906676901) (lf 1004418179181199434) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3359007) (lf 134152364916786) (lf 12013707411)) (node (lf 1369155862459121680) (lf 1135026965952036954) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 53331750363153) (lf 837769591349788726) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224444023324234301610) (lf 90169080578056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 828750302635278484) (lf 3195211) (lf 115462680232016) (lf 828750302635278484)) (node (lf 1405154423445192728) (lf 95667712540696) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 118211661586583) (lf 8265105231896812109908) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306159701) (lf 8560036924712169029644) (lf 66528306159701) (lf 66528306159701))))) (node (node (node (node (lf 1138821) (lf 139104664461525) (lf 108861046964236) (lf 1138821)) (node (lf 1286173) (lf 3293523) (lf 9003074085033454960744) (lf 1286173)) (node (lf 1531963) (lf 1134990677303197720) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 666607518017028104) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 92918464454791) (lf 9298289549712696230074) (lf 8707854076080038838292) (lf 92918464454791)) (node (lf 1319057) (lf 3473791) (lf 1319057) (lf 1319057)) (node (lf 12027736550504854519879) (lf 123156577386536) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1153045214564942032) (lf 1004400584847409194) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5301723143) (lf 3162371) (lf 8707773021182350671910) (lf 5301723143)) (node (lf 128105521160359) (lf 1597516) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436448781) (lf 13422395464) (lf 5436448781) (lf 5436448781)) (node (lf 15503777959) (lf 1004423677276291154) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537312403) (lf 3309867) (lf 8707854095871248138296) (lf 10537312403)) (node (lf 16443220147) (lf 102264245534736) (lf 16443220147) (lf 16443220147)) (node (lf 63228026200147) (lf 1116994970223247418) (lf 63228026200147) (lf 63228026200147)) (node (lf 1957999) (lf 103363220307976) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409359877) (lf 16712130743) (lf 134149814779916) (lf 1409359877)) (node (lf 103914386186381) (lf 3490145) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109995) (lf 100066027552796) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 909804096918732812) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 7379382255801213173892) (lf 139105067049149) (lf 7674674287159932289060) (lf 7379382255801213173892)) (node (lf 1315106069256880132) (lf 878294296514854936) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8486466157489704943750) (lf 900812289551695912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 1062972119552196658) (lf 1876163) (lf 1876163))) (node (node (lf 1140957193) (lf 3260681) (lf 8560118005998136262698) (lf 1140957193)) (node (lf 10994736881380117200906) (lf 16912769148) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858267791) (lf 16912449612) (lf 114912858267791) (lf 114912858267791)) (node (lf 128108608430249) (lf 1062970465587028060) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5838659603) (lf 3522871) (lf 134153036005436) (lf 5838659603)) (node (lf 1098981675520901268) (lf 900799097828081680) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8043744303020015894674) (lf 981894677446475848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211053) (lf 9002956938666584981512) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1006706695) (lf 113643749955258445950943288) (lf 7453250299084138692628) (lf 1006706695)) (node (lf 270351) (lf 3260781) (lf 270351) (lf 270351)) (node (lf 2072765) (lf 9297978754052024352796) (lf 2072765) (lf 2072765)) (node (lf 139103322218715) (lf 909808494965243924) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 11476787339) (lf 1056863) (lf 115459727441956) (lf 11476787339)) (node (lf 127005875314855) (lf 954870333855924252) (lf 127005875314855) (lf 127005875314855)) (node (lf 127557309112518) (lf 9298167911833444024360) (lf 127557309112518) (lf 127557309112518)) (node (lf 860261) (lf 14966816828) (lf 860261) (lf 860261))) (node (node (lf 936836693155233932) (lf 3326229) (lf 101167015591986) (lf 936836693155233932)) (node (lf 131403384971431) (lf 113262784806990) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434569) (lf 138553095848026) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255266891) (lf 6051198663690790535176) (lf 8255266891) (lf 8255266891))) (node (node (lf 84626873552489231146975240) (lf 3260741) (lf 8117504252211544850506) (lf 84626873552489231146975240)) (node (lf 100617327796375) (lf 6862891440528599253016) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 1135030259721961548) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 9002677717688710758412) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1122313) (lf 2056315) (lf 8117477200926966628372) (lf 1122313)) (node (lf 1826959) (lf 3424633) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 9298122869240100470812) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 11006369828) (lf 794719) (lf 794719))) (node (node (lf 9887797112474236461060) (lf 2023647) (lf 9002812839971183280166) (lf 9887797112474236461060)) (node (lf 57728185999399) (lf 1008913530189774888) (lf 57728185999399) (lf 57728185999399)) (node (lf 129206509461643) (lf 113261912113206) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449944167) (lf 1004423676739420234) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013756563) (lf 3522847) (lf 103366441533496) (lf 12013756563)) (node (lf 11289668611578869858322) (lf 136350381572208) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 101553310987325458780586000) (lf 963870381587398710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 68726792478797) (lf 91268592222216) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1269787) (lf 3391821) (lf 134154378182736) (lf 1269787)) (node (lf 12416639145) (lf 10201169944) (lf 12416639145) (lf 12416639145)) (node (lf 999917328870719638) (lf 1135023662652325972) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13724936103172250681444) (lf 8560054939110678544396) (lf 13724936103172250681444) (lf 13724936103172250681444))))) (node (node (node (node (lf 1138823) (lf 9298276040563618513108) (lf 111060070252556) (lf 1138823)) (node (lf 33537319477269) (lf 3539287) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064422427) (lf 1008889886931681304) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675210) (lf 909801897895477256) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 110512261111943) (lf 70926889558125) (lf 6789149506826970382372) (lf 110512261111943)) (node (lf 319523) (lf 10939924496) (lf 319523) (lf 319523)) (node (lf 12027736550504854511622) (lf 783718701655769128) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1153045214564843680) (lf 1004418177033715754) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11745239183) (lf 3252619) (lf 8707800042780114944038) (lf 11745239183)) (node (lf 128104447385737) (lf 14228676692) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315496973) (lf 119860189937736) (lf 7315496973) (lf 7315496973)) (node (lf 66527500755017) (lf 1099000918718709842) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268876933) (lf 3211569) (lf 108864268189756) (lf 10268876933)) (node (lf 12685090981) (lf 116557896908816) (lf 12685090981) (lf 12685090981)) (node (lf 12470404365078758055954) (lf 954873077803089992) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7584210991) (lf 9002857859474782650376) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 2483134469) (lf 16577781943) (lf 9003074034455920082956) (lf 2483134469)) (node (lf 103914654638221) (lf 3195235) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126003273486385306) (lf 113260167282716) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332555767885) (lf 9395757068) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 7379454317793767399556) (lf 139104664527069) (lf 103365099356196) (lf 7379454317793767399556)) (node (lf 1026913085091496068) (lf 954870333587488792) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4899528713) (lf 1008898681950797864) (lf 4899528713) (lf 4899528713)) (node (lf 1892547) (lf 14966784056) (lf 1892547) (lf 1892547))) (node (node (lf 5436088337) (lf 3244301) (lf 8707755008982864412714) (lf 5436088337)) (node (lf 837765199679471754) (lf 107214598438966) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532684431) (lf 136353267253326) (lf 131405532684431) (lf 131405532684431)) (node (lf 136904835670185) (lf 5460866824533992112136) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12282175639) (lf 3391803) (lf 9003074060844199149628) (lf 12282175639)) (node (lf 1499191) (lf 79172354015248) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1008919572671742028) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 134149546344456) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 4764852231) (lf 13872528070710125199416) (lf 8560054943508725055508) (lf 4764852231)) (node (lf 188431) (lf 3285391) (lf 188431) (lf 188431)) (node (lf 516151) (lf 954848888547278876) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 14966489108) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 13624500363) (lf 974959) (lf 129753378816036) (lf 13624500363)) (node (lf 8486285992611741450374) (lf 11275624488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044949476249747592) (lf 102266258800686) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315693605) (lf 1062952873400983612) (lf 7315693605) (lf 7315693605))) (node (node (lf 1543675923) (lf 3490073) (lf 8707709977384637136946) (lf 1543675923)) (node (lf 130853629116558) (lf 1008922877850550356) (lf 130853629116558) (lf 130853629116558)) (node (lf 62127843434513) (lf 16643981424) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846266603) (lf 81372987424776) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428900450345582600) (lf 3211591) (lf 115462277578826) (lf 10330428900450345582600)) (node (lf 1107986675685277846) (lf 92369177608216) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1098999269653364884) (lf 8265096221399022469198) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 7674584201973245181964) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 40133852209157) (lf 8389615675) (lf 114359142055956) (lf 40133852209157)) (node (lf 2214830097) (lf 3187075) (lf 2214830097) (lf 2214830097)) (node (lf 1459221260487196744) (lf 1116978477548830748) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1843423) (lf 1044925280483532836) (lf 1843423) (lf 1843423))) (node (node (lf 702640716170477700) (lf 8658067577) (lf 8707691956389057855526) (lf 702640716170477700)) (node (lf 7046766629) (lf 1116999921246863400) (lf 7046766629) (lf 7046766629)) (node (lf 1053955576127045770) (lf 123157516910646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449927751) (lf 1099000918181838922) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944596496403) (lf 3260709) (lf 111063023042616) (lf 15944596496403)) (node (lf 12282388627) (lf 83572547584016) (lf 12282388627) (lf 12282388627)) (node (lf 114912858284177) (lf 954863184077553718) (lf 114912858284177) (lf 114912858284177)) (node (lf 110016824881924623630630988) (lf 93467615510536) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 6107144219) (lf 3457359) (lf 120960372670546) (lf 6107144219)) (node (lf 12416639129) (lf 119856968712216) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 9150593984532266614870) (lf 1794139) (lf 1794139)) (node (lf 13724936103172250566740) (lf 97865930522636) (lf 13724936103172250566740) (lf 13724936103172250566740)))))) (node (node (node (node (node (lf 155653) (lf 16980549875) (lf 8707691942095406694412) (lf 155653)) (node (lf 12550643867) (lf 3244369) (lf 127558113624156) (lf 12550643867)) (node (lf 2039993) (lf 8264961083723387158552) (lf 2039993) (lf 2039993)) (node (lf 67626072629275) (lf 1135026961187209306) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 79790579942186610048679940) (lf 16980599003) (lf 115458653700116) (lf 79790579942186610048679940)) (node (lf 10805813401) (lf 3441021) (lf 10805813401) (lf 10805813401)) (node (lf 1630279) (lf 102265856147496) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450695248) (lf 1004400584578973734) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1171471) (lf 8657969249) (lf 103365233573926) (lf 1171471)) (node (lf 7046897705) (lf 12214255651) (lf 7046897705) (lf 7046897705)) (node (lf 6241755211) (lf 12482871354) (lf 6241755211) (lf 6241755211)) (node (lf 16577798375) (lf 1062963868517138495) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981046451145187346) (lf 3227943) (lf 8707800052675719594040) (lf 10182981046451145187346)) (node (lf 8929061901273685835922) (lf 756683907336044560) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912791167120) (lf 102262098198586) (lf 114912791167120) (lf 114912791167120)) (node (lf 13429788193594314358860) (lf 7674674271766769500168) (lf 13429788193594314358860) (lf 13429788193594314358860)))) (node (node (node (lf 1335435) (lf 8121147447) (lf 8117504218126684389388) (lf 1335435)) (node (lf 85837127537679366701088780) (lf 3539291) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 94902964506261946789871642) (lf 6715371533333206204444) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810525) (lf 1044909887320743944) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 114852675792889672658419804) (lf 8707610890496253411364) (lf 110511187370117)) (node (lf 1400995) (lf 963877532305375248) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 8264961092519480180776) (lf 118210990497927) (lf 118210990497927)) (node (lf 942183) (lf 1004406082942500914) (lf 942183) (lf 942183))) (node (node (lf 13892706439) (lf 3326211) (lf 129753513033766) (lf 13892706439)) (node (lf 8560118005452542083208) (lf 15033983072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523139599) (lf 13825065036) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129453998121) (lf 15571083368) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14295408773) (lf 3227955) (lf 114361826410556) (lf 14295408773)) (node (lf 16443187349) (lf 136349106503696) (lf 16443187349) (lf 16443187349)) (node (lf 133605092925651) (lf 1117002666804346952) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943823) (lf 8560199052099731406856) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 9463472261) (lf 66528440393785) (lf 6789149498030877360148) (lf 9463472261)) (node (lf 121508719730829) (lf 3211625) (lf 121508719730829) (lf 121508719730829)) (node (lf 173731159187484) (lf 136349911810076) (lf 173731159187484) (lf 173731159187484)) (node (lf 68725987057693) (lf 1062972117002059788) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 2885804043) (lf 9445872513900345131196) (lf 111061680865316) (lf 2885804043)) (node (lf 56628540137479) (lf 107212585173016) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047028745) (lf 927833889731887144) (lf 7047028745) (lf 7047028745)) (node (lf 1990851) (lf 891816086688284732) (lf 1990851) (lf 1990851))) (node (node (lf 88520417976457) (lf 3457297) (lf 8707800044979138199594) (lf 88520417976457)) (node (lf 1433647) (lf 123156241842252) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 138552693194836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117020816129196200) (lf 7453115184498247565320) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14429642887) (lf 3244349) (lf 115462009143366) (lf 14429642887)) (node (lf 93694038668630720082395158) (lf 8265123208911926280208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 1135023662652096588) (lf 64327135158293) (lf 64327135158293)) (node (lf 8657969233) (lf 9003074032256896827400) (lf 8657969233) (lf 8657969233)))) (node (node (node (lf 11208302727) (lf 141303956185273) (lf 8560117993903508357140) (lf 11208302727)) (node (lf 1319055) (lf 3178869) (lf 1319055) (lf 1319055)) (node (lf 12617973920) (lf 1116978477548535836) (lf 12617973920) (lf 12617973920)) (node (lf 1135030266232520916) (lf 891802892548751396) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 15944059559941) (lf 2105591) (lf 9003074047650059616292) (lf 15944059559941)) (node (lf 31338833174565) (lf 900812295390167080) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519692063703115) (lf 123156980039726) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16443580645) (lf 1044943972181205062) (lf 16443580645) (lf 16443580645))) (node (node (lf 5570453523) (lf 3473693) (lf 120958225186866) (lf 5570453523)) (node (lf 7583637521) (lf 1117010368419266646) (lf 7583637521) (lf 7583637521)) (node (lf 53331750395921) (lf 95665028431918) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846250187) (lf 6789140484234552836104) (lf 16846250187) (lf 16846250187))) (node (node (lf 101715631349897) (lf 3424585) (lf 8560280153176907939914) (lf 101715631349897)) (node (lf 66524279136297) (lf 8264898033328603856920) (lf 66524279136297) (lf 66524279136297)) (node (lf 12618104422856248672278) (lf 9298167932724164952142) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056519836713138) (lf 6936723446222775697420) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 155659) (lf 136905641205973) (lf 8117414146134136815628) (lf 155659)) (node (lf 12550627467) (lf 3195219) (lf 134155988795496) (lf 12550627467)) (node (lf 12416524441) (lf 1008889885857775640) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439179) (lf 1135043453861691504) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 79791760605869320014209030) (lf 16846250203) (lf 127553281785876) (lf 79791760605869320014209030)) (node (lf 10805780625) (lf 3383707) (lf 10805780625) (lf 10805780625)) (node (lf 56630687899719) (lf 116559507521576) (lf 56630687899719) (lf 56630687899719)) (node (lf 12987084341976450596896) (lf 11140849702) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 3154239499) (lf 17249018081) (lf 108862791794726) (lf 3154239499)) (node (lf 92919941079177) (lf 13087752250) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 12483166266) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 14093639762) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657363) (lf 3195179) (lf 129754720993336) (lf 86321931657363)) (node (lf 16443187379) (lf 9150341744470226436112) (lf 16443187379) (lf 16443187379)) (node (lf 1728595) (lf 9298122885732774887482) (lf 1728595) (lf 1728595)) (node (lf 16913375466) (lf 7453331357280361742344) (lf 16913375466) (lf 16913375466)))) (node (node (node (lf 7158066364012550996100) (lf 16712130803) (lf 120955675049996) (lf 7158066364012550996100)) (node (lf 85837127663781805736230924) (lf 3408225) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399648939) (lf 9150341751067296202780) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 1004392886252634124) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 110512261177481) (lf 139105067245805) (lf 8707628904894762926116) (lf 110512261177481)) (node (lf 1315106069458231330) (lf 1116999919636250640) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 7896134315035445444742) (lf 8264979106917989695528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892581) (lf 1004418177570586674) (lf 1892581) (lf 1892581))) (node (node (lf 1140973581) (lf 3383707) (lf 9003056034351061729318) (lf 1140973581)) (node (lf 32438747488267) (lf 16643981347) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967755) (lf 15033172044) (lf 131405666967755) (lf 131405666967755)) (node (lf 108807751456828358694338600) (lf 16375513183) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1677910023) (lf 3359031) (lf 115461338054716) (lf 1677910023)) (node (lf 16443023509) (lf 900799095412162576) (lf 16443023509) (lf 16443023509)) (node (lf 133605361377491) (lf 8265096218100487585864) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 8707800026287440527368) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 11074117765) (lf 66528306077753) (lf 9002758786880050085908) (lf 11074117765)) (node (lf 8117414157133615939724) (lf 3178861) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 819740899189112860) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 765693306889125908) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 10403029131) (lf 9445872510601273245884) (lf 8560226089090658467876) (lf 10403029131)) (node (lf 100617059377319) (lf 10940022812) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 8265123222106065813544) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 1004417078730031164) (lf 1876069) (lf 1876069))) (node (node (lf 720655664502898824) (lf 3227925) (lf 129753781469226) (lf 720655664502898824)) (node (lf 61026049777679) (lf 954876383787122766) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 123159932829786) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315742795) (lf 8117197971152999383048) (lf 7315742795) (lf 7315742795))) (node (node (lf 31337759301653) (lf 3178821) (lf 134153707094086) (lf 31337759301653)) (node (lf 101717107957927) (lf 1116971880479064080) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433429) (lf 1135026961187029068) (lf 7852433429) (lf 7852433429)) (node (lf 7852679219) (lf 81373255860236) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208417415) (lf 1121531563521933496) (lf 8707709960891962720276) (lf 11208417415)) (node (lf 1826971) (lf 3342709) (lf 1826971) (lf 1826971)) (node (lf 17181376672) (lf 9298113862040845713436) (lf 17181376672) (lf 17181376672)) (node (lf 1135028616763703452) (lf 1004417077119418404) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 9887797105876965343236) (lf 2056431) (lf 97867675353126) (lf 9887797105876965343236)) (node (lf 2751782921) (lf 963877533915988008) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519692063694858) (lf 102266795671606) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16443547813) (lf 13556768842) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161191059) (lf 3408159) (lf 8707854092572713254962) (lf 14161191059)) (node (lf 167133283942416) (lf 123156241973344) (lf 167133283942416) (lf 167133283942416)) (node (lf 62127843385361) (lf 837769593765707830) (lf 62127843385361) (lf 62127843385361)) (node (lf 1941613) (lf 8560027915313891016712) (lf 1941613) (lf 1941613))) (node (node (lf 828746454143238280) (lf 3244363) (lf 120960238452816) (lf 828746454143238280)) (node (lf 1405189058262908968) (lf 100065759117336) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 135804116164759) (lf 8265123246295321624660) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415253) (lf 8707610877302113878028) (lf 68727329415253) (lf 68727329415253))))) (node (node (node (node (lf 1204357) (lf 16980549861) (lf 8560181039900245147660) (lf 1204357)) (node (lf 15944730714125) (lf 3359063) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064487979) (lf 8265069170114444247064) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 738665112055087112) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 110510650499207) (lf 2072701) (lf 9003001981259928535060) (lf 110510650499207)) (node (lf 15100813457) (lf 3506559) (lf 15100813457) (lf 15100813457)) (node (lf 12027664488512367419398) (lf 11275206696) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1013431976714698912) (lf 1004403883382341674) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5301985295) (lf 3187075) (lf 9002920926362240368678) (lf 5301985295)) (node (lf 128104447402121) (lf 13825761358) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 113263120072776) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 1044950569250971730) (lf 1908841) (lf 1908841))) (node (node (lf 14295408787) (lf 3326251) (lf 8707908139066776682552) (lf 14295408787)) (node (lf 12013838485) (lf 109960827043856) (lf 12013838485) (lf 12013838485)) (node (lf 50033483997203) (lf 1135009369001164858) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584211051) (lf 8117414143935113560072) (lf 7584211051) (lf 7584211051)))) (node (node (node (lf 2483101701) (lf 16577880279) (lf 8560280119092047478796) (lf 2483101701)) (node (lf 121506572230797) (lf 3514795) (lf 121506572230797) (lf 121506572230797)) (node (lf 846779546229620890) (lf 102265050841116) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718605901) (lf 1004413776973873164) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 7379454313395251101828) (lf 141304224719085) (lf 101166076067876) (lf 7379454313395251101828)) (node (lf 11342749829) (lf 10939990040) (lf 11342749829) (lf 11342749829)) (node (lf 1646665) (lf 8265042157312772997160) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1004418177973239864) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 3293449) (lf 103365502009386) (lf 44531361882121)) (node (lf 102816082649227) (lf 16913031292) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 117661569302606) (lf 131405532717255) (lf 131405532717255)) (node (lf 136904835899593) (lf 1062972122370768988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838921751) (lf 3277113) (lf 8560280145480326545468) (lf 5838921751)) (node (lf 1098979476094877844) (lf 927820693310636048) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8929188018558074372242) (lf 9298140907827865796680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 120955406614536) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 2617319431) (lf 13872528070710259515448) (lf 7674611227969055965204) (lf 2617319431)) (node (lf 778273) (lf 3309933) (lf 778273) (lf 778273)) (node (lf 16980091037) (lf 9297996768450533867548) (lf 16980091037) (lf 16980091037)) (node (lf 123709890977949) (lf 1004417076045676564) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 13624270987) (lf 1007735) (lf 9002956954059747770404) (lf 13624270987)) (node (lf 100617059360903) (lf 1008913529384468508) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362699792520) (lf 1116985074618597416) (lf 114362699792520) (lf 114362699792520)) (node (lf 7047258149) (lf 1044938474622804028) (lf 7047258149) (lf 7047258149))) (node (node (lf 936836693155233928) (lf 3375385) (lf 8560118010396182773810) (lf 936836693155233928)) (node (lf 96218677297294) (lf 963886881576763476) (lf 96218677297294) (lf 96218677297294)) (node (lf 44535523123217) (lf 15033303136) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255266859) (lf 6567707497755597504520) (lf 8255266859) (lf 8255266859))) (node (node (lf 10330320810210796666888) (lf 3293509) (lf 8560226109981379395658) (lf 10330320810210796666888)) (node (lf 135801968320663) (lf 702645109854011416) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206549) (lf 136347495825484) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846332147) (lf 6125057699778824273932) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13745036271623) (lf 8389615731) (lf 8560199058696801173524) (lf 13745036271623)) (node (lf 999887088542466190) (lf 3449251) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5704884297) (lf 8265123215508996046876) (lf 5704884297) (lf 5704884297)) (node (lf 778331) (lf 11006631972) (lf 778331) (lf 778331))) (node (node (lf 86321394720907) (lf 1958111) (lf 7674674288259443916838) (lf 86321394720907)) (node (lf 57727112241161) (lf 92369916395560) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314768011) (lf 116560447045686) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986815079) (lf 1044946171204460618) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161240211) (lf 3178789) (lf 8560136028093227171896) (lf 14161240211)) (node (lf 11289920813158002606098) (lf 136352529055856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 101553901283135817486237712) (lf 1008906378532192310) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68727060930661) (lf 8560036922513145774088) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1946378259) (lf 3359055) (lf 8707854109065387671632) (lf 1946378259)) (node (lf 12416639129) (lf 113259898847256) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 9298276022413756923988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936103172250681428) (lf 8707628891700623392780) (lf 13724936103172250681428) (lf 13724936103172250681428))))) (node (node (node (node (lf 1204359) (lf 2023543) (lf 8117477196528920117260) (lf 1204359)) (node (lf 33537050976269) (lf 3359067) (lf 33537050976269) (lf 33537050976269)) (node (lf 67624059232299) (lf 9298167903037351002136) (lf 67624059232299) (lf 67624059232299)) (node (lf 8191345281055680184474) (lf 945830694914506760) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 84122371432581) (lf 70926889558077) (lf 7453232293481722200100) (lf 84122371432581)) (node (lf 352291) (lf 13087408144) (lf 352291) (lf 352291)) (node (lf 118211393167559) (lf 6863008542915004121128) (lf 118211393167559) (lf 118211393167559)) (node (lf 843877) (lf 11409285162) (lf 843877) (lf 843877))) (node (node (lf 13892722831) (lf 3260675) (lf 9002947947960004640806) (lf 13892722831)) (node (lf 128105521160329) (lf 14362632278) (lf 128105521160329) (lf 128105521160329)) (node (lf 59929625468941) (lf 123158724870216) (lf 59929625468941) (lf 59929625468941)) (node (lf 66527500754985) (lf 14764728412) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117108257235077) (lf 3244337) (lf 8707755018878469062716) (lf 117108257235077)) (node (lf 12685090965) (lf 117657408552976) (lf 12685090965) (lf 12685090965)) (node (lf 12470512451469814947858) (lf 963880277192048712) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7449927759) (lf 7674737322161552801800) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 106501) (lf 16577650871) (lf 6789140490831622602772) (lf 106501)) (node (lf 121506840682637) (lf 3228003) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126002723126591642) (lf 116558702215196) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725987057749) (lf 9396019212) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1138699) (lf 139104664527037) (lf 8707709969688055742500) (lf 1138699)) (node (lf 1368103) (lf 981891931351760920) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 92366493548584) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 1044936275599548472) (lf 1892515) (lf 1892515))) (node (node (lf 82209907356971112272592904) (lf 3293453) (lf 111062083518506) (lf 82209907356971112272592904)) (node (lf 1053944579064422562) (lf 109962102145096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092566125297862) (lf 138552290541646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117020816129425608) (lf 6051162634893771505672) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14429659287) (lf 3440955) (lf 111063962566726) (lf 14429659287)) (node (lf 31339772796967) (lf 8265069165716397735952) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820755) (lf 113257214492748) (lf 6241820755) (lf 6241820755)) (node (lf 8657969261) (lf 8707854069482969071624) (lf 8657969261) (lf 8657969261)))) (node (node (node (lf 4764917767) (lf 136905775554793) (lf 7453286327881157722132) (lf 4764917767)) (node (lf 778263) (lf 3441009) (lf 778263) (lf 778263)) (node (lf 516143) (lf 963856087936237596) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 1062930883168428052) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 7453250302387237781643) (lf 974943) (lf 134151425392676) (lf 7453250302387237781643)) (node (lf 8486322021408760414342) (lf 13087604776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127557309112456) (lf 109962840309806) (lf 127557309112456) (lf 127557309112456)) (node (lf 958565) (lf 1004418178912763974) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 3522841) (lf 108863597101106) (lf 1812111379)) (node (lf 1071952929991475342) (lf 1135023667417153620) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 16912449648) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726091) (lf 8117233999950018412552) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122774184073) (lf 3227975) (lf 120959835799626) (lf 84122774184073)) (node (lf 1107986675685179542) (lf 6715371531134182948888) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 134154714497172) (lf 8265105228598277226574) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577880243) (lf 90169349013516) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 22541666230281) (lf 8255332443) (lf 8117504222524730900500) (lf 22541666230281)) (node (lf 6509830173) (lf 3219847) (lf 6509830173) (lf 6509830173)) (node (lf 1459212463857270788) (lf 1134992876326748188) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1827035) (lf 1062939679261450276) (lf 1827035) (lf 1827035))) (node (node (lf 79174300680324) (lf 8658067569) (lf 9002839861568947552294) (lf 79174300680324)) (node (lf 31338833158153) (lf 1135014319756378152) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 12214730806) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927719) (lf 1004418179583852624) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509587) (lf 3309861) (lf 8707773031077955321912) (lf 46731190509587)) (node (lf 16308953267) (lf 8264825971336519286800) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573265) (lf 8265123229802647207990) (lf 123709085573265) (lf 123709085573265)) (node (lf 13429788193594314408036) (lf 8560054936911655288840) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3959644179) (lf 3490127) (lf 127557442535506) (lf 3959644179)) (node (lf 16711622839) (lf 123155503644696) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 9298167937122211463254) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104933028083) (lf 7674674273965792755724) (lf 139104933028083) (lf 139104933028083)))))) (node (node (node (node (node (lf 286725) (lf 16443662549) (lf 7305757406889440149516) (lf 286725)) (node (lf 14698127515) (lf 3293521) (lf 129757136912476) (lf 14698127515)) (node (lf 12416524441) (lf 8264979098121896673304) (lf 12416524441) (lf 12416524441)) (node (lf 104575551798932480008470554) (lf 1117015860944175200) (lf 104575551798932480008470554) (lf 104575551798932480008470554))) (node (node (lf 79791760533807327459983364) (lf 16980598971) (lf 8117513229723985657876) (lf 79791760533807327459983364)) (node (lf 10805813393) (lf 3506557) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 109962437656616) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600452128) (lf 828753597277077542) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1140973575) (lf 17249050873) (lf 8560136018197622521894) (lf 1140973575)) (node (lf 7046766601) (lf 12215148598) (lf 7046766601) (lf 7046766601)) (node (lf 7315497035) (lf 113262180548666) (lf 7315497035) (lf 7315497035)) (node (lf 15638257863) (lf 1062963868517261392) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981044251920580612) (lf 3260711) (lf 115461069619256) (lf 10182981044251920580612)) (node (lf 12685090995) (lf 7600815242275805528080) (lf 12685090995) (lf 12685090995)) (node (lf 123159329751184) (lf 1135009369000869946) (lf 123159329751184) (lf 123159329751184)) (node (lf 138554371817700) (lf 101164197019656) (lf 138554371817700) (lf 138554371817700)))) (node (node (node (lf 1597579) (lf 7986896951) (lf 8560226075896518934540) (lf 1597579)) (node (lf 85837127663781805736280084) (lf 3277149) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665770) (lf 756690504405811228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817045) (lf 1062924286098661384) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 110512261111941) (lf 114852675792889672658288700) (lf 9002758795676143108132) (lf 110512261111941)) (node (lf 1466531) (lf 1008895936393117712) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 819747498674798632) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 1004411580500721714) (lf 942187) (lf 942187))) (node (node (lf 13892968591) (lf 3350935) (lf 134151559610406) (lf 13892968591)) (node (lf 1044936279962468488) (lf 917539) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929465358) (lf 14227767372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66527500509225) (lf 15838576735) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822122132367603810436) (lf 3277107) (lf 8117504244514963456060) (lf 7822122132367603810436)) (node (lf 12684927125) (lf 138548129792016) (lf 12684927125) (lf 12684927125)) (node (lf 118211795902611) (lf 1135017065582264392) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943791) (lf 8707773004689676255240) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10000343173) (lf 66528440295481) (lf 91269397528596) (lf 10000343173)) (node (lf 6936696433977169445004) (lf 3228009) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548475) (lf 138548935098396) (lf 1548475) (lf 1548475)) (node (lf 68725718556749) (lf 1099000914021089292) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 5033385995) (lf 9445872513900345000124) (lf 8117477209723059650596) (lf 5033385995)) (node (lf 88859811120685952419553314) (lf 1135014318682636312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 9150512894450206359592) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 909830485197799484) (lf 1990819) (lf 1990819))) (node (node (lf 114908697043081) (lf 3522833) (lf 115460130095146) (lf 114908697043081)) (node (lf 3154468903) (lf 10939662412) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 123159664394326) (lf 1712209) (lf 1712209)) (node (lf 1117020815994978472) (lf 7674476113383164837896) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14429905047) (lf 3277117) (lf 120959567364166) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 981863891120898064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852499029) (lf 1008923970718318668) (lf 7852499029) (lf 7852499029)) (node (lf 111225898279995991999184976) (lf 6936642381429482881036) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 13355786375) (lf 1153058410315284712) (lf 7674692292762348781588) (lf 13355786375)) (node (lf 1826977) (lf 3228021) (lf 1826977) (lf 1826977)) (node (lf 17181409464) (lf 1134992876326453276) (lf 17181409464) (lf 17181409464)) (node (lf 1008927827197329564) (lf 1004411579561197604) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 42333143965709) (lf 2105583) (lf 93469628776486) (lf 42333143965709)) (node (lf 22542605918217) (lf 107213658619944) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500821782538) (lf 11677859886) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15638241445) (lf 1062958370959122502) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 3490077) (lf 127555295051826) (lf 10134659219)) (node (lf 167128854757392) (lf 1008926174237950042) (lf 167128854757392) (lf 167128854757392)) (node (lf 62127843418129) (lf 8265105211006091182126) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846250155) (lf 7453223270889304653832) (lf 16846250155) (lf 16846250155))) (node (node (lf 6789122479188201341064) (lf 3457353) (lf 8707854105766852788298) (lf 6789122479188201341064)) (node (lf 66524279136281) (lf 756688307798474776) (lf 66524279136281) (lf 66524279136281)) (node (lf 12618104422856248573974) (lf 1117005965339525198) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 7674593209172499939340) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 9518673074317735018500) (lf 16712114405) (lf 9002857861673805905932) (lf 9518673074317735018500)) (node (lf 14698111115) (lf 3227987) (lf 134156257230956) (lf 14698111115)) (node (lf 16711622825) (lf 83570400526360) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 122606552866852) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 79791760605869320014209028) (lf 16846250171) (lf 129752305074196) (lf 79791760605869320014209028)) (node (lf 1319065) (lf 3408255) (lf 1319065) (lf 1319065)) (node (lf 56630687948871) (lf 117659019165736) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345474257) (lf 14966636582) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5301723147) (lf 2105593) (lf 111061815083046) (lf 5301723147)) (node (lf 128104447402149) (lf 13423108168) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241787981) (lf 136351925076026) (lf 6241787981) (lf 6241787981)) (node (lf 16577781959) (lf 14966997074) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268876947) (lf 3244331) (lf 134152767569976) (lf 10268876947)) (node (lf 12685041829) (lf 95667175669776) (lf 12685041829) (lf 12685041829)) (node (lf 50033618231379) (lf 981886980865081402) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554371817700) (lf 7674692286165279014920) (lf 138554371817700) (lf 138554371817700)))) (node (node (node (lf 1089541) (lf 16712130791) (lf 127552744914956) (lf 1089541)) (node (lf 86322065875085) (lf 3440993) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399583387) (lf 9297915703657241051164) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 1004400582834143244) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 110512261243017) (lf 139105067245789) (lf 97867541135396) (lf 110512261243017)) (node (lf 10773348921001831055364) (lf 1134996725959720976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 837761897184313384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 11946156082) (lf 1925349) (lf 1925349))) (node (node (lf 1140973577) (lf 3178761) (lf 9003074048749571244070) (lf 1140973577)) (node (lf 10994736881380318601250) (lf 16644333688) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 114912858300559) (lf 917580) (lf 114912858300559) (lf 114912858300559)) (node (lf 136904835915977) (lf 16376389748) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3691192343) (lf 3424567) (lf 127555966140476) (lf 3691192343)) (node (lf 846777896962130068) (lf 8043681215233716191248) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 120410953375891) (lf 8265105225299742343240) (lf 120410953375891) (lf 120410953375891)) (node (lf 1076488969238724782) (lf 115457848393736) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 11074183301) (lf 70926621024313) (lf 6567806583544469602324) (lf 11074183301)) (node (lf 270363) (lf 3195245) (lf 270363) (lf 270363)) (node (lf 16980091067) (lf 8264961085922410414108) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715726983244) (lf 1004396185324437524) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 11476770955) (lf 1056887) (lf 8707800041680603316260) (lf 11476770955)) (node (lf 96218610196615) (lf 13087506460) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 1008898683024703528) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 1004418178241675324) (lf 7315726437) (lf 7315726437))) (node (node (lf 7674566190327676371080) (lf 3277077) (lf 134151828045866) (lf 7674566190327676371080)) (node (lf 91277957943849737030778894) (lf 1008919577168183374) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523155985) (lf 14630649946) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315742763) (lf 8559919828922833928200) (lf 7315742763) (lf 7315742763))) (node (node (lf 31338296188949) (lf 3195205) (lf 8707908146763358076998) (lf 31338296188949)) (node (lf 101717107859607) (lf 6198808653873847435288) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206611) (lf 123152819290188) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255332403) (lf 8117234002149041668108) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 13355901063) (lf 1153058410315186360) (lf 108861583835156) (lf 13355901063)) (node (lf 1237135) (lf 3252619) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 8043744272225569259548) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471708) (lf 945846088077295652) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 9887797112474236461066) (lf 2056415) (lf 8560090982201348735014) (lf 9887797112474236461066)) (node (lf 7046766631) (lf 981891932425502760) (lf 7046766631) (lf 7046766631)) (node (lf 129207314800843) (lf 109963377180726) (lf 129207314800843) (lf 129207314800843)) (node (lf 1099008067021611172) (lf 14966931530) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 12013723795) (lf 3440927) (lf 8707908135768241799218) (lf 12013723795)) (node (lf 1466419) (lf 123158389456992) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 9297996782744185028662) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727060930667) (lf 8707601867903835865096) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 828750302635278472) (lf 3293515) (lf 127557308317776) (lf 828750302635278472)) (node (lf 1405189058262794264) (lf 102264782405656) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804116066455) (lf 9150566961834990714964) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867109) (lf 9002758782482003574796) (lf 68727597867109) (lf 68727597867109))))) (node (node (node (node (lf 1335429) (lf 16980549845) (lf 8707754992490189996044) (lf 1335429)) (node (lf 33537051025429) (lf 3424599) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064487963) (lf 8265105198911463276568) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407855819) (lf 846751500964691976) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 92919001325703) (lf 68727732084845) (lf 8707908119275567382548) (lf 92919001325703)) (node (lf 1843361) (lf 3539327) (lf 1843361) (lf 1843361)) (node (lf 12027736546106405347334) (lf 136350717116456) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1153045214564941984) (lf 846770194809847850) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9731956875) (lf 3195139) (lf 114360350015526) (lf 9731956875)) (node (lf 101716168319113) (lf 13826023502) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315628109) (lf 116561655005256) (lf 7315628109) (lf 7315628109)) (node (lf 66528037642343) (lf 1062964968028889170) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 86321931657349) (lf 3359023) (lf 9003056044246666379320) (lf 86321931657349)) (node (lf 16443138213) (lf 9664299024) (lf 16443138213) (lf 16443138213)) (node (lf 50033618214931) (lf 9298276008120105762874) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584211047) (lf 8560136001704948105224) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 73733) (lf 16577880247) (lf 8707854071681992327180) (lf 73733)) (node (lf 88521223348365) (lf 3539297) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126003273486450858) (lf 109961632350236) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 51133398229021) (lf 945832893937762316) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 7379454317793297612932) (lf 141304224719069) (lf 8560118002699601379364) (lf 7379454317793297612932)) (node (lf 15369314469) (lf 13087473688) (lf 15369314469) (lf 15369314469)) (node (lf 5436416071) (lf 900812291967615016) (lf 5436416071) (lf 5436416071)) (node (lf 1925351) (lf 12348547128) (lf 1925351) (lf 1925351))) (node (node (lf 5435957261) (lf 3326217) (lf 8560136020396645777450) (lf 5435957261)) (node (lf 129205167055019) (lf 1008901984982138926) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 123159127523406) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835899561) (lf 1062977062656868447) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893331) (lf 3326265) (lf 8707908141265799938108) (lf 10268893331)) (node (lf 1098981675118133396) (lf 981863889644388368) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8929206032956583854226) (lf 1008916275210747976) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926084186217) (lf 127552476479496) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 4764803079) (lf 13872496543863466164280) (lf 7748398204264028389396) (lf 4764803079)) (node (lf 221207) (lf 3342701) (lf 221207) (lf 221207)) (node (lf 16980091037) (lf 900805692481929244) (lf 16980091037) (lf 16980091037)) (node (lf 139103053766869) (lf 945837291984273428) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 11476885643) (lf 1007727) (lf 120957285662756) (lf 11476885643)) (node (lf 6715398561535624495238) (lf 107212853608476) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044949476249747592) (lf 1134999473396514856) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7852630117) (lf 1044938474623066172) (lf 7852630117) (lf 7852630117))) (node (node (lf 936836693155217544) (lf 3408153) (lf 103366038880306) (lf 936836693155217544)) (node (lf 130853629149350) (lf 981901280086278228) (lf 130853629149350) (lf 130853629149350)) (node (lf 62128917192783) (lf 136354475212896) (lf 62128917192783) (lf 62128917192783)) (node (lf 7181262891) (lf 6936642379230459625480) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330428900450345598996) (lf 3342661) (lf 8707800062571324244042) (lf 10330428900450345598996)) (node (lf 828762948696850582) (lf 8264843990133075312664) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 134155184283858) (lf 138546787516492) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443662547) (lf 6789140486433576091660) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 40133852209159) (lf 8389615723) (lf 8707773011286746021908) (lf 40133852209159)) (node (lf 1318945) (lf 3506553) (lf 1318945) (lf 1318945)) (node (lf 6778691657) (lf 9298140883638609985564) (lf 6778691657) (lf 6778691657)) (node (lf 778327) (lf 14966620196) (lf 778327) (lf 778327))) (node (node (lf 86321394720901) (lf 1153058960071049438) (lf 101166210285606) (lf 86321394720901)) (node (lf 3825541157) (lf 107213658914856) (lf 3825541157) (lf 3825541157)) (node (lf 1053962173398212802) (lf 117659958689846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274567) (lf 1062960569982378058) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161436819) (lf 3195173) (lf 108863999754296) (lf 14161436819)) (node (lf 11289920815357025861650) (lf 138549404860528) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 101553901350691461298454544) (lf 1135007169977614390) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129722662989) (lf 6936741458422261956616) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1946378251) (lf 3408207) (lf 8707908152260916215888) (lf 1946378251)) (node (lf 16711622839) (lf 116558433779736) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553853078) (lf 8265123247394833252438) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724918087124272316500) (lf 6936777489418304241676) (lf 13724918087124272316500) (lf 13724918087124272316500))))) (node (node (node (node (lf 1335431) (lf 8121147507) (lf 8560199054298754662412) (lf 1335431)) (node (lf 51129237020685) (lf 3391835) (lf 51129237020685) (lf 51129237020685)) (node (lf 32439015923739) (lf 1134990677303492632) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 9127583752) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 92918464454789) (lf 68727329366109) (lf 7674593222366639472676) (lf 92918464454789)) (node (lf 417827) (lf 878297594512916496) (lf 417827) (lf 417827)) (node (lf 127007486189767) (lf 819747496258879528) (lf 127007486189767) (lf 127007486189767)) (node (lf 876645) (lf 14966669354) (lf 876645) (lf 876645))) (node (node (lf 11745222795) (lf 3285391) (lf 115459861659686) (lf 11745222795)) (node (lf 828755251310133384) (lf 14362894422) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947084) (lf 13422690376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642341) (lf 14967079004) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14295441557) (lf 3309873) (lf 7674755365147364638780) (lf 14295441557)) (node (lf 16443220153) (lf 119856431841296) (lf 16443220153) (lf 16443220153)) (node (lf 12470512453668838203410) (lf 981894675969966152) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7449927727) (lf 108860778528776) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 2483200005) (lf 9150697582724241866934) (lf 90169885884436) (lf 2483200005)) (node (lf 103914386137229) (lf 3260771) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 117658213859356) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 14966423564) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 1006739467) (lf 139104664395965) (lf 108862657576996) (lf 1006739467)) (node (lf 30239724216359) (lf 1008895936929988632) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 1116985074618302504) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 1044936275599810616) (lf 1990891) (lf 1990891))) (node (node (lf 79724190736521) (lf 3326221) (lf 8560199070791429079082) (lf 79724190736521)) (node (lf 1053937981793255562) (lf 981894680869027912) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191291231262545068174) (lf 123159530176596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117020816129425576) (lf 6272523563778688778248) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12282159251) (lf 3506491) (lf 114362497499206) (lf 12282159251)) (node (lf 31339772796951) (lf 927820695592353808) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995624981) (lf 981901273039798348) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584194641) (lf 9003001974662858768392) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 4765048839) (lf 136905775456441) (lf 97866467393556) (lf 4765048839)) (node (lf 86441664369572614215221262) (lf 3457393) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12685090977) (lf 981870486714155036) (lf 12685090977) (lf 12685090977)) (node (lf 123709890928797) (lf 1062972117538930708) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 1155085) (lf 974911) (lf 8707854084876131860516) (lf 1155085)) (node (lf 8486322024707295297670) (lf 783718705078321192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 11677564974) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 13288333382) (lf 7852564517) (lf 7852564517))) (node (node (lf 3422724115) (lf 3375389) (lf 114361155321906) (lf 3422724115)) (node (lf 3154452497) (lf 1008923975214694486) (lf 3154452497) (lf 3154452497)) (node (lf 62127843418185) (lf 138555109113976) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726059) (lf 9002677715489687502856) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094462601) (lf 3293511) (lf 127556905664586) (lf 101715094462601)) (node (lf 1107986125593821334) (lf 6862945483724127797272) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134155184283796) (lf 8265123242996786741326) (lf 134155184283796) (lf 134155184283796)) (node (lf 16846315731) (lf 8560027917512914272268) (lf 16846315731) (lf 16846315731)))) (node (node (node (lf 40133852274697) (lf 8255135803) (lf 8560226080294565445652) (lf 40133852274697)) (node (lf 2214797329) (lf 3375485) (lf 2214797329) (lf 2214797329)) (node (lf 1459221259950292996) (lf 9298275991627431346204) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1827031) (lf 1062972118612672548) (lf 1827031) (lf 1827031))) (node (node (lf 85771571798154) (lf 8658067553) (lf 7305757421183091310630) (lf 85771571798154)) (node (lf 57728185999397) (lf 11677319203) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 136351656640566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798663) (lf 13959299135) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944596496389) (lf 3326245) (lf 114361557975096) (lf 15944596496389)) (node (lf 12550824083) (lf 85771570872336) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 9298167919530025418806) (lf 123709085524113) (lf 123709085524113)) (node (lf 13429734148749317144652) (lf 8707628889501600137224) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 6107389979) (lf 3539279) (lf 129756465823826) (lf 6107389979)) (node (lf 136901614297257) (lf 10201464856) (lf 136901614297257) (lf 136901614297257)) (node (lf 67626206978075) (lf 1135024762163953750) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905641320661) (lf 101164465455116) (lf 136905641320661) (lf 136905641320661)))))))
set_option maxRecDepth 524288 in
private def p39532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc417d872aa5871bb4960d0b500861b3495c52bfa5761bb485a804305321ba48c686cd0d661ab425a84c1097213148bf91771f0e019c257852b22f61d3495792bd85f60ac295dc6ed216a010c374918d0d9a4adc95d847f055f12d415752bb8dda42d402186cd13aa248c4be92b985f6489295bc5070a364ac68bd80d11ffd4abe4be892313aa25d448a89d90dda42d402186e523161b3435986af255e418c958847f0a0e145c28d851122f646247ff917f0482012c07d81471f0e13ec95ac5210a5645dc37b92b380ae125a958c6e523161ad435986ad1d7612d426084b9098a45fc8bb8f8700ce12bc0238533005a497c0f0814b01654abe4be892313aa25d448a89e90dda42d402186e523161b3435986b10d5a3aec957917b0a0e120c23f85bb0b8612d426084b9098a461c8bf91771f0e019c25784b10bd6148429984e909ca030c2fd8fff0b6e01140a38175016603ec1428274a55f1acc35792b1255e13f2958c6ed216a010c372918b0d9a1acc35684830902144425a84b9098a45fc8bb8f870a56019c25752af8b861724956d1890c1a461a955c91f14d21fe2953d0b50076463c14c86cd0566146c36686b30d6225d44be8915124627a44ea8483250a16ec2e385c120c646248c3816d0b6e17ec306917b01861d3427552a38a420a7c36689ef231e1bb415990b493df1c543b6836f053e1b3435a86b30d5a1f9c3e686ef0d561bdc37c917721ee01c425989ef05ba4a6641e81c707b527be1868f87026603b2157c9ef22f64a8c4ea892312fa274448d893b01a23ffc95586cd017a0abc07649efa5561b344f789d5124625f495392ab13de273448a89e90d5a02f4013801b097245dc257852109d21d5c89880cf1ffe274448d893b0d9a02f494c80eca5573aec01e8041008600dc7ff9063216a3e1c066928b0dce45fc954c4c1231527be36686ad017a009c00d89ef231e1ba437286ed231a462c85a874d097245dc257852109d227a448a8975149a4894392877e93df1b3424185bb0d62009c0118ebb250a171c2e090632312461c2db820f255245dc25b84bb13de45fc7c3928b1ffd4aa601386b1004616dc10785fb0b6a1b3435680bd0036004c75d84af0bd61484090827509ce08e44f481a7122a07844ba8f87098a4a9e8c586e7216a49ce14c82b293df17ec05e84b90976462c7c389ef0dc604ac8c6874d01da49cc27552a38d9a1ac4013802301a23ffc01e84830b764a8c8bb84b923161b948c785c70b824624952d1870c1a16da951c5bb0d621ab40138023003612bc29584f122fe16dc260918723161704372918ea54327a453d89cca53f006c00986e723164a7c2628f87056e02d294fc6eb231a1d3c373918b08fe274448d8a5125214a664ea892312fa274448d8a51139a24544f4812b017a4a6485a86eb231a1d343bf84e90ab6148494ec58522fd4a66095801b0026489417080b502663e1a157c0d11ffe00f406d9131053a1ab4013801b026e45fc94c82af216a1b9c8c584b9253745dc29584aea53304ac00d801305c2020405a8f86a52f00ec1595295804e006c2908523095e45da949c5b7230d4a463dd877e93df083c2fd801b002602d405980bd1d7607840ee827501aa034c8bd91310eae0a74170850909d627a44f78915124625d44c9928d216a0c3487b928f868e0cc2946c03d053a1b84157528b8036004c0658147250e02ca944d28520c6008c0098ebb08f611fc2e3803d006e46247ff8f870482032c0d3928783c2077413a52858dba01042e68482925306240c3800f04f206b4114895f12c224b4494896b12ae097c02981d8a50717140b08188a5031b7c159527f907a071c2fa527d84fa097c344896b151a28aa93dc5fb0c1a461c3e581610b3d49e60c4927792f649d652d894ea4e727a453d8938a4e3217443088f6a4df06c4411926d83b249ae42c926992b628d453b526784ca098c1ad88f107b9499622d81af104a0f2c42c9263935a2a3453840bb819e03e205cc0bb002202e2930c67b0d35293e2388a4e8f0b1c2418983cf00da0b723c0c7850d3e1e02527c76901b613ea1b5c7bb0d9e22841b5899b133a246448d8a4f148e1df4351872aa4af001c0029256a4bf05a40b38274a4bb17bc41f525b8f5a150292ccbf517d6233634087ad0a89232e46588e31199495e3e6837483cf06ec1fa81e6a4ab1a042a049df9452277a91fd23f1315494e53d89e8a4a324544ec524f800e000437c82c8a487001c0029242a49b29ec4c5524b93b627aa924c00700061d3c19849b7837a09d2493c927136d284648f8a10a48f1bdc24b524592322912921c4150f9a0dda4d3c91f134d276e48c89daa48327a491fca7b149926364c682c8930729f44c1498d930629f44c6523d9202215291dca7b130148e64d2898f94de263a91bca31128b29844a2479183820714016478d8f221abc3c65235838606fc01641b9837206dc0165233910a081c30f523180e20b72917c28908d548b64dc8a8d14fd48ae049809f005948a63e187bf2329489e25c84c51f3d489614c82aea447238c1028438a43f487c90d9221175b36842b78baca44315a42a98dbaa43f487c6e78bbb0ad6368a90fd21d176736dc2b28bb2a43b15742b085491779486e2af85630a9a36a290cc8e9242f01a40368274a42b48548188519240d485628d85172059) (ReplayFast.packedGroup 6 0x25f448a8923131627541998413070a4b541dc8481096a4a2a96ac0cd00461acc3588ebb0b7617342da9063038e20f494584cd0bed4b4e1228102a5270dac957918f12521f2c8c386a7017a008c36686b30d620abc4a79293139a275448a892313d225f427585fb0b6e17448318041257a1bac95c90b4a57b4abc8c789290f9a454c3538715231a1bbc958c6cd25614a7e957918f12521aa435386a506d61c5428482af25124a7c37752b18f062284969529f807a4b52494c36b253e4a6c8c489292262033c06d92e4a537146428292b092531b34494918d24861bac85a92b912fa248c4ea929f06d6008c00d92af231e1acc35692bd22f603449528fff0902144c25a84b9253645fa95ec6cd1252463492186eb216a4ae44ba89151472262c94f829906d602f400d86b50d661ab475d85090a021d5c7ff917f0d560cc406680cb028e1bdc37c834522ee43dc16f84cd0962071c13a86910b154a9635986b10b76170495252a391821e3294fc929231a4a2636692af231e0dac157894f13aa248c4be86eb216a0a6492192bc92530dac05e92af231e1b3496b90b5256e0abc4a789cd13a2245448d8a39125224ec528917b01b603448988fff053a1d3c01e80ed0d561dfc09586f70f724a7c8bb84cd22fd253e23f847b007a16ec7ff80cd251124a6494874d06d64b5c85a92b7017a006c957918f0d9a27a451c84e90a4249248bb86f709721aac949894f22e64a564508782a4931acc35684cd095d253e14f838f22a524a63a6836b25ae42d495b80bd255e463c38a86cd0d5a45fc26087b925261dec4509173129e24544f4892909d2134c94a494fa55e463c4e69285249124a6957918f0d9a1d343dc836b25ae42d495b84c125261dec4509173113e462405e802300361acc35886ad1d6e3ae448989a313d2282c51c84eb09d217ec29084b325ce16dc2dd85d108f6418c4e889d313aa010448d891f124624ec4a7897d071e454c14f815f06ee4a8c0ff8928a5cf17848c385c10b3a05940b09153072a418a949c0bd00461b3435986b1149a294448a891b13d22744275847b0bf616ec2e09292a5af1db4957871505521bba960ca4d14f628e2156c29905594afe17d90b4a52f0a6494b436ba5ae4abc8c786b30d5e4b044ba891514160dac02280471ffe418c28485190b9a45ec8c4927b09f90dae960897d124627544bd891f129e4b5c95f90b500860dac957918f0d9a1ad435986ad005a056496d90630b9a12040c384b5098212e40e5917f22ee02cc25781470a564b967ff92df8a1245ea96dc15912fa248c4ea8975122a282c957918f0d9a05ac0b69153230e1f342e0859d0902178496d52c1a57e4b0296bd2bf216a010c14c92af231e1b3496f804720c64b5c94252dfa57e42d4021829906d64abc8c786cd0d6a1acc01692e325af2754491897d25794afe1b586b50d66012401686eb231a4abc8c786cd257e3ffc28d803d25ae4b7c971d2850906418c2e0816d230d4b7e375918d0a361ad43598049005a05648c786cd0d5e27344e889151236268c52892df071e454c14f87cd06ee104c1a0913125c31d3c3bf52df8dd646348c7917325bb22843c052db8d661ab425a84b925b312c48bb52d78dd61eec8c652bf80921bac8c692bf25a31eec69752c7850a07aa95fc51125a14a3e0a3917e931b274c48f894f03110dae9479243231a0dac8b9898d008249261d39062931b4a3c921918d06d645cc35a86af1d7642d401d8fff131a44c496c8340931b4a3c85a806521ee0ba4921918d0536019c8bb86f700a20d1c4c69248a4871bac02190b486d7019487b82ef0d9a4abc8c7805100ca43dc03391770dee0074947836b226200f47ff84b90022490c48a8a430e561ee496852438e9e000c14d86b50d6226044c589a305960ccc92183bb08260e148a9436b80ca43dc14d86cd06d642d417492bf05590dae947806521ee019c8bb806300c20044957918f0d6a1abc75d86eb231a12e401e80411ffe418c19f834506d64b0e07c822f046e09d2947c06521ee019c8bb806300c20044957918f0d6a1abc75d92c309724b1c85a86eb231a4a3c89892d71ffe0cfc1a0834525b245cc96d8275040a02ec1b5c12b05de0daa96dc011028a03f296cc06300c2004411d842f04e94b5e961806521ee4b1c85a86eb231a019c8bb84b90dee0144366851b08fe273448a89d9092e1484375918d0a360a6c957918f0d661abc96a874d09f645ea96ac6cd08fe273448a8a390dd6463435592cf0f9a22848a992d3871e45ca947d2c3258e42d4375918d0e9e019c8bb84b900224abc8c786cd251e45cc45092cf0a3614447ff92d1a2fe051c07e52cf88fe1e0c966c9d1259729bc528528fa586019487b92c7216a1bac8c6874f00ce45dc25c829b0d9a4b2c7ff851b018211fc4e6891513164a3a965c06521ee018c030801d00221ad43598ebb047609d411980f9245602541778c86847708ec964c14501f14b1e03290f705361b3417482b0a587019c8bb8051003a4b0a962c34722614b0e4be892313aa25d448a89d90dee4abc8c786cd0d661ac425c8499090217842dd85c10b6a461a95fc6af0d6a019c8bb86f700ca43dc4ba89151302014414d82e905920d1419f52bb91421fe2957c6cd0dd21bb48c690b500864aec95f92c312ee25f4957891912461a8c52289d508fe)) (q (ReplayFast.packedGroup 6 0x141c903530392220a5c234530192220a5c23552ff8236054a97ec45525f7242c23552f98ce624142b7868aa5ef0a4c23552f58a221b6423f52958dae4a52979c6db0e9e0a740609297066249344ba52f1925a2522977c881120e23da432c46f0d0219fc259469b92221a6a42fc85f10ca23da4d1c0c9066124b653d89a282af34b43bc8d5882a3055c13281508d3719ec14b869a92571b2c3fe878683e319cc50a8a17125a24ac51589f90d16094c29441ed83da098c0f852ed833e177a975c1770b710f2622d83c8a5d30abc4e752e78dce040a972c03708fd4b8e237806b024e12ca96dc51723d94b6628d9022a5af1b9c96ac04d02054b4e06884f8a583081c10184f8a57b19fc3c8802d040209d295bc56f0aae2ed24cbca8d132d0896339868b044a4ad6516888395062582440c88311021b2a958cc390c5a34aa957c293255b046c0aa42bb8ec21eba081c2a1057503fe07f801302054a9e15182daa54b034427d5231854648c294fc90f07fa11b280cd0190a12141c8145019a3ae146c80c529d8dca218c39f529b83f6182a92dc681024e496a949c0d109f91506237835b0a8201c42595289911216a430f527b9f5a146c7a352478a2e14648145153a04a146c8fa4eb78dc629463ae878a946728d45194a458096497c01649ef83760a3c1fd81ee93d319ec32f8696930319f444888f6929f046c149814c92631aac9608782924717340af818885631b54158491f8e02017c24c491b851a07ba48cc20900592456912836b81120ace4bb82af94fa24c20d9c14709a202d2098c6cd0262462c37390b50532010c159813123161b9c37286e3231a4a9c7ff897d1246275448c9173036604c48c586e5231e25f449189d5123245cc1b591530f9a25d448a89e913461b9c371918d216a010c14c86cd0d6a1acc35886af08fe120c97182af0b7617044f7918722f616dc3a685fb09d6003406483772262104c1a0491992fa248c4ea897b123e29a44bc891b14a204c48c586e7216a010c372918f0dc6463436688a11232120c3c189ef0e9a45ea48cc13123161b948c786e3231a1b3435986af0a0e4adc28b917b231227bc27e92bb0c1a1f2c8c3436b8262462c37386e50dc646349538fff06d606ce28385170a2245ec8c4917f048a4adc098918b0dce1b94371918d254e3ffc0d98f87008a21c60a380fa86d704c48c586e5231e4a141c89062836704c48c586e7216a010c372918f0d661abc4a784bb098645dc8bf852b09f504c6366836b1f0e00dc0d990b505320c0409890f713b224544c082b1098a25dc48c8931148a21c26cec7bb0ef924a614a89110afe4982098c36b1f0e06cc85a8301053200dc36682b11b3a0dac7c384c5255e00dc098917b231e1b344be892313aa11fc24085090a0a16ec2e685c112523ffc8c49063230e01c4025824125b617ac0d381ef051a040a6cec36b1f0e13149578037231e1b3435986b1125201c46ce897d1246275424085bb0b9a1704831918725b616d26cec36b1f0e06cc85a8301053200dc36682b092530dac7c384c5036642d41808299006e1b348bb805713b22454494812b011224c448c89770561276614c8975056124a61b58f8722ee015c38a84d9098a00dc098917b13b2491c2908523253921c614d86f905ea0154164808906c61caa0d9c36b1f0e0c1c0d9486d90e2239443645e3848a04020d9c6eb231a0dac7c38037026245ec28387bb056e32f2098c9290d661abc09884fc82c728545468954826304c48c492af231e27bc494836b1f0e13144a789cd122a276438a86b30d5e1ab427d92b522fe13742878d9b0bae177c2c686190b4605e46ce816300a2015c96c41638e2a0dac957918f12523e1c262894f139a24544ec92b509ba14844e7891912621acc356924722ee058c25881b100e2022c17a90f682c70dac7c386b30d5a3aec75c91770bc612c429b8a1500de01c4496827521ee255413b82f503ae022a098d2af231e27bc494836b1f0e13144a789cf123224c44e689151416276438a86b30d5e3adc75c92890bf6183493d918720c61f2c2cf8599001606cc0b184fb256a45fc26e81310a2614447ff918d0096090407d86eb025642d41808088826318946cd86590cae194462b8da71b4209f447f868924fa28bc098892b010e25640eb528992521acc35784fc93df17342e385c120c646248c3816d2549253e36686b30d5e12042e385c1255a13f2494c36b1f0e4abc8c786cd004603447ff8031098a24a44a7848125364a948c4492986d63e1c0688fff00621b344ea892312fa24a48c686eb216a0c04912492993a2246c528893b139a245451c89d906d63e1c26280d11ffe00c406d9131017a4abc8c792b7254e1d3c49492b122fe454c95a89ee9317227c28e8782925300c428a813501d90dae957918f125246242e386cd06d64a6c157847b13a2246c5289289257924a6957918f12521f2c8c386a706d6008c36686b30d62262c8bd80d1254a18347ff85b9007a1784949917f0a261304944847b231a27443dc891b14a21dfa949d2af231e1f2c8c3860d0d4a1b3435986af09ee14842959177097212042499243a4a227324c5d2af231e24a43e691530f96461c35486a706d602f401180130d9a1ad43588ebb253e3ffc06680cf22624a4c2838501231a45fc3759243028e42d4969927312ea) (q (ReplayFast.packedGroup 6 0x491e1539340a2a71b744ec4a9780964b0a54ac29d269524ae374892a952719cc93e4a9185464e9a547c2a327490b6e15182da951b0a8c9a3422584fa0892541c0cd25151a26481868895031b7c95d498b8dae262a53ec3e724c929ee923915294eb19ec9c04a6f8cfa4dca530c51b262128d601b931893471d5c4d14a298cea4a6a511c03f25010ac614c82b08477011411d49238082248a0d9c0450365272e36a92b886e70a7c1b942ab85320aaa197c29d065d0cce14e833286630a74198468b8ce61a2a1e5c45b07950b2e14d82ca858f0a6c16342c985360b221e3c45b078d0f1622d83c4884f1164213434f88ba0d3a1bbc29f06ed181e33a86068c1719d430545278cf2149a4b7c9cb12dd27064e589c09367272c4d9495d939625724a3c9cb128d097e51a825e92cf28d44b349fd946a27f24e4ca351445256e51a895a801f272400749a1939226824bfc9c912fd24fe4e4893e926f272449b49ab939226aa490ca291241281e5148a06927b28a449e4a139452284a52fca6114bd27ee53089fa93cf29844f34a1794ea285a4f2ca7513c929a65418a80943f2a0c50f49f3950627ca4ddca83137528f65468a3c924b2a344924a1d951a287250aca8d142927d654689f493732a344dc49ad951a26b252dca5b14d1289e52d8a26938f296c4e349b594b626d2502ca6f140927b653789ec938b29bc4e2499d94de267249dca6f12751e8e53e87a2940729f4501499b94fa266a4b9ca7b12e5244e53d8912941729ec50548e195262382545ca9711c1296654788e094832a544704a3f9522238251eca8b11c11e8e52c87a28d5728fc3554a3b947a1aaa51cca3b0d5525ce51c86aa92e32904355425f92e2097a4b7c97304bd25ae4b7825e924b25ac12f400f924a003a490c921001d247648e800e922f245c00749139226003a212c459084910a622c84288857116421546098cea18222f2c6770bc9179e33b85e68a5319e429452218abe48829d7c6730d111a1633986848d0f19cc3435379861a4de29bbc30f26ed4d36186934ca6370a5c98d533f85464cfa989c67f26254d461529350a69311cc9a4532f88064cba97cc28325f14c3e3ab930ea5ff0a4c97f52c188e24b02969c47125a54bae3f192eaa52711c494952978db64a5a4f4c28b13d149260339248a54b11c495252898cfa4a22919c65b24651516340854486770a9419d433f854a0cfa19ec2a50679186e33e861a89ff11c427f44f988e213e227bc47109ed14fe340853e8a7b1a0429e45438d02150a2d8c4730b610b7615182dc85b30a8c16c42df85460b7a1a0c2a5068116e623985b88b6711cc2d942d785460b5a258c46f096117e633f85f88bef19fc2fb45f58cfe17d21c2c2a707090d0e1528342896711bc25944af88de12ba255c46f095512b623784ac89f711c427d44fd88e213f22dbc4730b6d17c633f85f08be719fc2f946978cf61a5a311c67d0c45187e33e861e8c3b19f430e46218cfa188234ac67b0d291a4e33d86928d3319ec34c538b88de4e2a9a7c6eb25a94cf6239933ca6570a9499546c98d924d3a97ec28925f949fe33f927e8f0b0a8c3c253ad82be0dd4978818892c319cc3448a2d1506258422c81f924fa08a408280df02994eae0eb93a9945e256653a8958a74f0b5c16e870d06b14e9691882dd0e1213629d1c3550246046c058496d92da097a16dc6ad0dce4e3416d53a182da497c98992e2a73f0104240539da6aa06224d7ca75135d4e6e1468154a7331fdc9cbc481272b2754535539382be4d5a9c8c28f08d54e3e4a88a6aa71b019403884d8a71701c438984b2a713048c08f802ca70f00643598102a70b1aec01092a6a70706ec1ed53818cba1a5a95bc563256d4dfe2e085cd21094df62e69046a6f706f425153798542012499f86ad02054dde150870925ce004416e537583f2089a9b9c20f022e09d29b8c9030c7e3d5c9b7c27d26db28dc9b5c22712d3272c4b4468d8ce61a329b4c7090e854d9e8239105043a3fa29b2d08d0b9248129b1c1bb07ad4d8633989030d1221447aeca2f14e729d45394f578ce609f431f86889e773d5c7ae822104463cea7aecf5d043a3d329afc7090e7d3d5e7ab8f43043e3e529aec06526b7011c058535986ea24b44e65203a12a170c90153578082061c9aad30709014d4e23985dc894719fc41c84a30bed4d4623887690d954d3e35d802105b94d36024806501614d2e3a780c10d560cc45208995939226529a4c16d0b6d4d1e99d933ea68b007405853438b7a434a9a0c385005a0cd4106843aa67f019416e533d8cfa19fc2d8533b8e221c3447b4375853e0dd22dac47302da16d299cc887087116fe7da85bf1f5d4cde4858468a66b11cc2da53338dd6040a49aca2912694cc6151870905b14cbe147845308d14cb6102824ca6571da406d8340a6530a2423253278da61cb2992c35726471eac3d386caa6430a740608332a63f131425d91c8a63b3ffc0e88fcca6372444236501da03a4c6c2839036a637141480e5319898a1b4c240501da042145c80e4f41826e04e47a0531791d6238c437531591fa229a989c1bd0be94c4601e930ca61f0a740648332a61b1b6424149d594522752985c26104d207ba4a8ca2912a14c261f487f6a60f275c4a9c9c912a54c1628b85191ea1224e35b86b9112548c63899230a40f) (ReplayFast.packedGroup 6 0x23e414994cb0656151c232843f088e308405585810a8a48c46e8d38303760e440f54c21998230826b9c4d10e89330692f8047034d32ae3378c6d8f1a30b68948d3098431e346108c0b05021a3451589b9184e0fa48318fff2312087c61c4c27998232aca118c269843407428491dd183f1904321863b18d91d8e149811b129e532c03992ff0a8e5324235846d087e114422383e1073e0e741cd840307e21014995876306b6019499f92310d5a1adc38487110682004c05b857f0f1237443378c211baa303c0d48a6f0bee307c6168d730c8237d26b9cc0b035e06c46b94dd5a25237546e18c1118ca24140ed51299ab631143218df51abd303e6c88c0b203a14245ed8bff0e4647945fb863f17a1302e60591e7181d37462ef85dd0cd6183c33e933a984319bc9b291291ba11d8e99582a500e6151c08d88f111ea1eb41a987630f565054009801b0046009c06b80b704ea15fc26684d1035207243c686ef0be21b2c2d285ad0cde3084903912926cb31046ac864d1bea3552894cdcf197644a46e052078f1a307c6168d9117a219146fa8c0b23cf2f84894c72326c937d680e87791be714248f34d91920631f61409416985b311c4818d4503b618fc609920723b9307e4818c2d183e31f40ed8df2985b31e46168c4298f321ec43c8d8e985b09f4a148a2d14d2191448188a70fe23502610c78d18f2356c3378905185a31fc61081db1be930b6a528d911c0e4fac894921121be09f41748c2c9c0f1de46984c799bc6381c7058e0318f24f746e854cb86b20d5447387ab08da10041f8933ea993114c97d54c787e22a44a62c01100360402a1cc205089a091a6f3c20504e92f3603f943897832f047038bcd0ab2379a5e0cbc10ade156c6f14bc19796155c5e054c38f5a049c2a154c1a982356a9ccc1b5273152f606794bca983355c2b78ba4a97f02b40aa54bd8ebe0cfaa5dc9b908554fc643f93f0a8f307e443f862d08561d1ea3c82288e8b1d143568746a97312c42a242d582460b541ad419d8322067401654b7808a03e29c0c67303624e0434654878f5a521aa5ac9110d2d52ce3b38340a963095c21554af84fa158ca1454ad90f222a2a55c95b136152a6a3c8226a94f1de49fb54a5a94631e43268dd0a94719143208c64a943011c059549fa69602caa4ec527293727ec51854998c7a0a04a495497838e17daa4ac365192d524e9d793a5114d52464d98a8aa7d723fc9f5548fa7120d6aa46c47308e21872a45c79327ad52262d181c8a90f049c1ad539990560f22051d25b26564eda04bc09703de07b40ce81b8812f025c05181b9273200b2a0dd41b13f152164b789fea907082c13a54818c4251fe13592549b2321ec43c8d90a8fb0fe423688e511ce51baa3dca89045151e64b389bea7ef07e443d93f7045102ee02580baa8ef01f40ed5475837a4ae2a39c4591372249421481a906de0f6aa38c26b0c4151be166835b28db09bc1ee546b8b4649fa9dbc127276d51a60769467927e275aa32c9211325518e92289cea8c301cc15e945f8e2a0c9aa2ec0950059516e023934b005951668d985cd20d1515e9a580b0a8ab4e949d7545384d605520edc27d0302076c7ab5451910608a2a27c16f0059513650b8a2ea89712742695449a8261202a23c26508d5511650a944394561a3295ec6e70e8519864848660835b03dc95e41ab835a06ac1ba89a712395106195943b83f250eaa1fc201040600b2a1ec1bd0bed50ee2209420a87306bc0ec52fb85264beaa1bc68d03b74ea40ed47dd8fba23daa1ac72d286749144bb543191ce0d6aa17c88f087550b64f284c8a85711043cf54298c8a23fc345542792164e42a12c8ed0875508e0fc942190f610aaa0fc75f067926de33f89b6832f279c518418d832e0634016541d93fa2902a0dca170bcd50664889408a7af041412c93d6a82f1a349d481d8a74f24149d392f8a82b0d541ad87a70681504e4bf89d6a82321fc270860aa81f48d41ee540d822a14a2a05c8910c455026147840d08d9501e31186210b4619baa02c4871056500e0da85e68f3f21ec0fc84590c8a23fc13e8673145628b44dc888314d210ac2148227045222a4453926501821d3c3e6815f01ce1dfc526924d125a25cc198837510521e7c51e540181524ffe146814ca7fb24b44b9837510521e5c51e53fb866e0d5a9fcc04b01f54f763bc88fd0c9a07ec43c84e111524f7430553f791522a264b48a88a7eb04740aa53f390fe10aa9f8c1ff0c154fbe24f86caa7db019495353eba74e1a2a9f4c709254d0a2e1459260a7cf151c34d53e5840e18829f1c7990a4d4f8638984b0a7bf09ac0a753dd93922a1a9e9c27d27a54f6e0c08226a7b323c42fb53d788560cac1ac53d582360d62330c66127794f4e97c93d1a56a08a29e7c01b06814f360dd81eaa79701149e4c0d102014f1e11492b50d154f163cc84870a514f0e48989cca78315fc9dfc29524c14ef61458696a777121c26453b9a69602d24a3c94714494ede3d68358a76b28444e953b394d229629d8c26f03dd4e9e45493a594d228b29ccc19103d54e064928a2aa6e70a24236534b80c2018c13a53478dc61cfa9a0c28f08d94c6612f8a40a623006c05852c38dba4e6295dc6e326bd4ae624e85f6a53723fc945c645275d4a06215927d938228da932c8a70dae22a24b0c27d12c1)))) (q (q (ReplayFast.packedGroup 6 0x353462782790451353641283e710a530362dd85cf1a9a303460e8d7594fa35fa606cc0d14fa313c3268d74981b2f5c3268c0c9a9b437c8498fbd232645b437081d12725055e0ab8d54995f0d0436082a5005a05d46574cab85261004236846526361144223843f11f20caca648caa9a3715ec080873d009a0ca2655cd0b1ab235546208d4d10fe508c31c89b914fe055c45441f183a6033c149840108ca111c1a086c1023611b4473835b059e0af4228843f121e23a447188f9263651f419582a501be53240398045015202b49158175195e346c0f88cab186e2f446198c430ad20932655ccab1bea1d8c1268cf883e3343c62281f11aa132ae13e8df51b6a19149d78a2b1372508c65585691b1d36d66da85691c0937d613e81fb0c5a37ce9e893ae83e309f4a3c41d3a992046c14992ff129e532c0e9840128fa11b498d846511f2239447388e9121e10fc228844703e109361f3820283e3046ca00832b0a8e07c46ab8c011abe343c6228281285221ec0fc928083e3046c1ad82bd265602b4a00832b00e6151c0f8834101ae09d40d48d1b049a1d8e5f78bd1180607e413e942910f64a02126c28118fa1a341f38a2b19da30cc68089b9284507c608d835b062a0b4415e80ad013e500404982a500e6151c1a286c1067248ac0ba81f10a8a12c43c885f483e312bc2f88d1b049a49645f88bf917a22fb45ff8c030f32121ca02864503e10936140868d145e26bc3b1824d0e4233f46e1c3e7035e20941e5424d849a0f9c677476394fa47246778cf3090e33da0e9c2930236253ca6592ff29921d8c47288e711d2243c488835b03a6370c23284471aae4cac6b98065054a37fc1a086b70d820b746fa826907b60dec016809d1be537d613a8df5038e52e42c04dff80ca004c06b82751bea02dc2c081bb246215126facd571ae602ac6f9c78d17fa355464983e902ae1c8c8ca4dc383a64bfc4a78763121e046c473835b122223e414994cb29920fc499f86ad0d6e370c2bd8787149e3554696815718d937561528335289e10e26e1c3f108060af468d4d9194e207e4220887b2975354e3938a7c9a37355c68e8bfd1aaa33ec3908a7c99831fc49b04cafa6560a9431180d704160d04360802c9957346c61b8d0310f207ec2154ca988b221ec3cc8a3c98ef071c2fc4c1185020762605c82310a92f6624391c897a706bc0d88cf6849b34845f88cef040706bc6c841db8d6e0d020bac17502e209d20e9c94f02361d8c473835b1222243c47488e311ca23e414994cb25fe53240e981db08a2111c230932b040602ac0cf85810a8a4f349184203a65610fc6b9811b06b60194195854704060934605862517a626fc519868497a7151c6088bf318ee093c13e8bd328422f6263bcc0317fe1de49f5887b17dd30462a38d73049a01cc140868b145e2564a358281182230ac63b8e0d1bfe0fa463cc1b11b2131de686887b0856095c0fc81d907d231ea615ccaf19ae508c6154c118f1a30446138c6d0ef23262636d1e10a1240c2608c78d18221c8c6988c13060a4632609c7791abd30463c6918b205e477c90583e90a1a34c2605c2a50c36188423985ab04d2035c01683db008e0e4c2ef424d8cd609346368c0b181f4ac432086430c5231da605c2810f1a1a2c51589b91816309c1f4919325a24642605cc0b1be64072605cc0b1aa6344462381fb27e5302e3bc8c791a1a310c0fc842a849b1e346098bf3049a300c3bc8bfe849b48448c9830517b5080e995878d00ca01cc2a3933f0d6e0d0460880d70cd609d40d48c6d0406304c60742039b220fa41f38ca71952327c651862b1be9076e0e9894f02361d8c473835b00ca244448788e911c6239414994cb25fe5324232840307e24cfc91886b7049a319460581db1956080a605c66b18153196608821104ea10e40b781c9185b168c2f84c11a6560d0401180d714de52243114c0b82360d6c99f86b724621b241f0878d00ca01cc2a38c1126560d0406b827503523644616424d82360d6c99f86b7181618941268c13982619043228bd49827304c3218bd898230a9408d8335198210e41c5838d0bbd302e08d835b267e1adc91886c90f1a01941528c11066a32ac6608439071a319460581790bbd33061048211005a13f405085450b0132ae10281da98cb19ac1088275087205bc1c5838d0392168c2ee4c0b98ca02dc0238c0a98cb02846058c21832a00b2608d32b0682008c06b8275039217c42d181db0cd6303e3c68bf3180637d45ff4c0b9f9e424c28d8bf283b7068c12341d38ec6532497f894f121e35cc08d88e706b6244447488f90526532c039854703b6114499483e108060fc499f86b7049a18943328207048e09d40bc81a903a630043c68bf318062f6c5ff87230ef2482a0e9c2810d164ea40e9424d849a4cb4101c2030681076e97f894f0ec653243c6890f1ae6244447488f90526046ca6580730a8e19bc607932b0ed2036c22384fd08ca08441f0840304ea33040d48c0b242a370c60881db18c9302e6c892151815303e3b18911121e532465594c90ec62444337878d25fe253c4878d730236239c1ad806511d2238c0398547052630841f0846108060fc466093790d924cfc9188c0f0d5a1ae42a281a91036160413a83b7014205cc9234c21a9921d8c488866f25fe253c4878d730236239c1ad88e911ca) (q (ReplayFast.packedGroup 6 0x40415c92d498cb47dca61855717e9314e067834118021adc3578723267e4b549af8c54884b1d8c1f8840305261d1c0f8811b03a6033c60980972992314c212846b08a22f42212c46118060a4c5e888e911c6033c08d80f70f1a076c21282050682300435792d526be31945ff8c738ef22fca632cc550e462ffa62acfc105f24382629c76308060a4c3a381f1012e2f6a3b1c1d3054a033c04b82930236304c23688e508ca111c1a086b70d8230ac95785470e8e114421f88e903e20caca64876303ce01b448d4c4f984a306a626c6450401312e370848083cf29140f382dc91574e944554c2f8f322962615c04500ca305c99f4c27888e4cac22882930236074c0678c1306a6025c2a281012462012c0f34747880a0f16487846c86ff07e42208746840311049fb41f1989630bc613820103e223fc14082930236074c0678c1306a60af404b80df1ab63114322837f088e11ac23288e307e248c467f81af1a621914a578563145e28b44d789f30a3e137c2a283c51a760dbc2708439042235421bfcc2b06fd312e617820103e20a4c08d81d3019e304c04b94c901ee1144994878d08d60fc447188e903b61094102823506821abc9af8d310c8248447de8307192d30be10081f11c0e356a615cd0f088231123a3c7472845309e10081f105020a4c08d81d3019e304c04b832b01be0f842368465121e10fc228844706821abc3af92d526be325c6128e0718f6364c322942303f21d1a612c30505ee43821bfcd0f27ee3112100c1f111fe0a04149811b03a6033c6098353012e0cac15294c9108208041bf846d08ca239421f844706821d2435b86af0d821d7c96a935f12ca0b5460b802f008a4abc2a3868d145628b451889b914d2297c61283e9184e30ac320877927d622ac46b884d0f8d309647f868d145a29a451589b91836309c61586410ef230bc85c93eb11561c7c38b9153053221d44b94c1b98360c1c17c90b698373e2417d8f6486ff08040f888ff05020a4c08d81d3019e304c15e80970656037c1f083f1184a306c223837e984b0a040d78dc3136228cc4ad868d03b2151c03992ae983723fc60d8c9d193e309465386410882529a60dcc1b1896313462884411ad931363918c2e989735ac2208c4c985f23fc32085630ef24ebc1e9ca2f146229cc52f83d310b1306e60d8723185e313462586410ac61de443d93ea985f23fc32293af145e28ac5168a73137229a442c942311aa35ac3bc88a8983723fc6288d6d0c8a508c364d27d275d0dfe149846b11d2238c472811b03a6033c609809707e248c41f0820103e223fc14082bd29921b24008804505ba4abc35b87090a8e1a3451789af1b8633f414088ff0d1a28c452f8a2f14e61a0c64181cb0e460dfc3378c650cd51b260e980cf040204021bfc85b10b20dfc1e9c8db0f8d0dfe450889f236908060f888ff05020a4c08d81d3019e304c1a982bd012e03dc228932908d60f841f888e311d248c421292af0a8e1a345178a2b135e29cc50e8dc319fa076c0f98201040e0814117932b0682151435786bf25aa0e141db87e710b61c8c6518c9d193e3284315941083b71b2447488e3243209d416e8dd503b507c6149811b03a6033c60982bd012e53241e9837f01ee1144994846b07e2101447188e9084a07c24d9c68d1b8625864d98a36884b1b241528065267e00b435b82010682375413a41f183e24aba1e9d4c9052623e4482890308da1014706437f85020a4c08d81d3019e304c1a982bd012e0cac15280df29920dfc94f83f105aa11b423288e511c623a421f844726560d0435786c125aa291460b8045255e151c1e983db25320ed40d482690fce1a345178a73084a313c60d89610c4a18846074c1b985e306c6394c4f9962363460dc3e91815109663f8dd91b2e190c4b043d3887e0a041b783d304ea07cc3468a2b145a26e444184251b0e31543218228982f48d4016837b07b5304e1ad88e708d6301e223941486ff025c0e980cf054a046c1498c0708d6238c473835b0d92304c957804500ca4cfc01686b7068208241bf843898270a4c603846b121e53240f84c0d8f2217da0f8c54703e1301e04b81d3019e046c2239415180b0d044b3c6b712cb0b74008810083e3357c140868d145e26bc6e18d00812f074c06780df2992046c149840128fa11b423288f911ce23a4487843f08a2111c1ad8341057a0b4416786af0d8207c495785471a36025c4b38281148a3014543804d06521c546038c7f1c1a365c6f48dd9182607e43cc864304521f1c52f8964980f0a0453e868d1ade314c6bb8a2d03f2190ca284a45819e0a945224c058502151c06783410d7e10fc5438015009a0e1419483b50e2a1f9c60294a30d1628b453488a710f6343a602c28114fa1a345178a2d14e629a442888d5114e19143208c4c950f033c0804967812e07c495781d305261004232844708a210fca648547019e0cac080804b03da1d8a04bc1d3019e1004149846d121e1194228811b11ce0d6c168844706821abc0f892af1a361d7c36086bf059e0af4995843f11d2238c47288f9263651f415280df2992355c6558caf002a012c02683850b020ca41da84b50e2a132c3f3881b012e055c60686230c3617c40f9862512ce307460d8c07180a305c60a88ab08b221ec41286770f324eca4b3cd7511562a145438a7312ce) (ReplayFast.packedGroup 6 0x481e1839206a7bf09849ef551988260d02a35c05f0591142e061850b28d5545e38384aeaa2b282c4a4550d8b1a1894a865513918231caa88c21d2505543e442861aaa1b186c2fe850b1b7d542e2fe8dbeaa13113c1a055078ebe1e2aa82c21d24f249caa81c75d09f5288e14c8a22aa031da427e5433a866489228ac5150f721dfaa7fc0bf04bd53f603a80e8a9f7081c31151538602454aa7ac0c30e9a53d2959c6f7097e4acaa7cc3cd05b953de44388c4922f260c48b54f58a1a13a2a79c953030d53c640a88c4a9df036406d843a98ef20f463b4985933a2612a76c98312ed53ae3069348a9d307a418e81eaa9cf296ca72c3771246538e22087f8a9c3120c4eb897f24e5535645e94d4a9b70594a6d54df8dc253760219272a9b71f442cf54d98a0e1d343c154d7801a0ddaa6ac6e91b2d534e1a3832e9357296c529405986ee26ac4b8400f8536031402c800ea9a31abc35f881aa99f057c020818725e20dd2a66c9d52509532e265873ca98f48ec16454bb8046005407e54b9803603f2705c0451c15529e00a802301f5529624194a3a59a1dfaa4ec0230201524e371873ca9130d1c1b45479909a1fda4c5c74f131551ae2fe84ea898f131c37b80570e5602242ad8496a89f25fc15654358dee12f4a10c7c30e55505e37b872aa823494c274524ba49613a2a00c0ed06c60cc264ec2b319394fde3eb9334a7e74894a09847ea7df090407d53d18dc61e2a9dec03709024ba404453b38d6e1e1a9d2c8170f194e4e374881b0d7e1e1a9c1c6ad26f31adc3c5536582d60e129b0d26903ad4cb63ae92a4a6431ba445d881aa613296c3fb52b18b9a4e4a940c057011549de01f81d105fa301292cc7d702da174c99a5247a8924892915c0c101d9479e8f39272a433491439552078f761caa8f3d4330e5547963ab84e8a36b25fc15851918d6e13ea8b6c6d5286a0ac28a9c035056144a6159808aa03b49d40c34a13942625f27e7c71300e20b7a7c4c75d2525382e0598e07803603ea702c52b149d37fea24927289271bdc2494df58c1a4a4a6f4c0670961376628d92909bab1f5c40d4db582ee1f8c1c24d978eba1e1a6c9d2cb0ef936363e6815f1b1a0dd44d4892d12a229946c7d309030d36361f183e5030e4e3c3fb4d878d9e4a426bfc0c101e135de3a793209aeb24ec4bc449980ae12626b7c03f030e49dc9124d6b8e0e12c26a6c7d102ca167268dd2730fee334e52d897a99631f343fb4caf8fae4d22656c40b1957067c0f54ca580ca0b5a651c45910f628f2650d41324491f8615282a306ad1f763f087dc993f21ec4544c9d807e0aaa63fc0e704f608a263dc80310264c8a639c75f0f0d3156134862298a749542a184ef27dd30be0de81e89857240c42a4c29904606c42f34c27809200b260ec2830216527434648d18216286450a89fb145614a4468896498270a3c2324c0581160acc91244d7904606c4481828103ae25544ac895b142a28bc53b85e70d1a216424285470e2a135a5f4c8ff29252f96486886a97c7045c08c802c8cbf197c48693bc97bf0274048802c81c7038c0fb822897bb07e45ebc87b08512f3e2c2926092cf09ec5158a31124a251410a813c92cb0a0c2b5868c8ec720ac0da83ca878b0a4c16ac40f0789074e2208d0c812f0a4c08d81d3012e0d641aa88e708d611b42288401298d07c6322822883b706c441185e4812f076c0f894c9012e055a0edc1db012f0a4c08d81d3019e304c04b876283b707c40ed8d5483cf193410041db83e20a4c3a3811b03a6033c6098353012e0cac15294c903b6100c236931b08ca2394474843f08a2111c6ab83410d6e1abc360875f18564b549af8c2703ce0b546278cad084a334a0edc2930236074c0678c13012e076c4b288fd12ce0fc45eb8bcf26012f5e0f882930e8e355c04b81f11926074c14980cf0236304c0ed896511fa259c1f881f1057a1c8c53e8cfa979f11442238c04884b21ec22c88fd185232946619423104a10924b3c1f105261d1c08d81d3019e304c04b82a501be11b498d846511ca11442238d5706821adc35786c118564b549af8967185232b413c82010c9a32ea4b3c3e9183525960f894c912ca4c6c6ac496583b607c414987470236074c0678c13057a025ca6483f112ca0d04223930108d6382c66988f90e4635d24b2c1f105261d1c08d81d3019e304c04b94c90d6e1abc3af82dd267e4b549af8011020211449808e0b19a61c8c62a41db83e20a4c08d81d3019e304c04b94c903b630743b1d3012636114422383f11809076e0f881db07e24c6c5fe41db8ec60a4c3a3811b03a6033c609809712ca076c1a0875f18a5076e0f882930236074c0678c13012e111c980846b17ae03dc10281da92cb07c4149811b03a6033c6098097042625941a0844726022ff24b2c0cf12cd1d8e47e81f10526046c0e980cf18260d4c04b832b0e8e2fa45f29301263610fc228844707e22f3c9958bdf24622f742a2845910f6508c4128be3084b26ec33c8c2e83e30a4c3a3809703e21d8c2018bdb05261d8c201874703e25324212896518e6300a632c36f0fce0eda4b2c76308060a4c3a381f117fd10963b1840305261d1c0f88bff084a084c149811b03a6033c60980970ec60fc491884030e8e07c4a6489650f1a31943918c0092cb1c244b24c658426033c632814718aa))) (q (ReplayFast.packedGroup 6 0x3c9436a8e5b1cbe03a433e80431c7e48947c4897d13aa11fc24095431cda16f478f4e6d9e2614147754e5f8ba616ca72ac2fb1e49393e36a82fb2841392e33e868101a213fa6eccdd91cb537be37c8347077a0b1a6ecc3a11b3b099c474846c931723a4133858f87520e8c23440e98b1e549c0748e5a8b2f173c99e40e981d239dc7928f290b1e165c4c5496992d22a2a2cbd4671b3a3c3c3e585969b3b54f474f94670d9e0a743a78f0f075a3cbc2e08a61139a25cc6bfc6f90dee554a4c5d53d0b2e3a7c78f85c713164b345304597875a3cba28ac7cb0fed03a62c795271e4a272c4bb924512f24b2c17d86d50b1e54f433d868101d2392c7278e5f0e9e1eec28a872b1caa12d42c040e99e4a03a42cb85b3139625e4965897d13aa00ec36a867d0d0213dc3a48dd91e6a3c642de95308b2f272c4bc92cb12ea00ec36a82990cfe19f4340953f09f213dc05e801b0e921adc4328d7f0f764a446a48d4f1a72147478985971dc535fe2dd897d13aa00ec36a95311e6903a64748f2511e635fc2ea88672a7a037c47a8f25139625e4965897d127a09cc1ac82fb00761b5433d867f04ce19f434084f909ee02f400d87490d6e21946ce85470b0e1604095814d015a02ac0748c971926323c6488c8b19022f6c481827d03f6117408a93809b3b037c79282730cf6099c340815309a6487c6ec8f089aff272c4bc92cb12fa24f401d86d50cf619f434084f90cce199427b80bd042622543a480e9025604dc2c38d9d1e11163e792867b0cfa37bc72d858f0daa00ec6bf89cb12fa24f474c8e6d1df2199c06182130a1203c2736cf250daa00ec4e58e6d1ddd3a664be89d528ce17549594e6d8a1a1d3406195670b7655a26bfcf25139625f44ea803b0daa519caa192b2939700ec4e5458f807a163c7948def1cb63c2c47482671afe142478d8e6a9aff519c79286d111de09b473683a7072a10e474c956d090627344eb89d3125a24fc52d8d7f1d9a03b274cc0bd2ab63a62766c67b0d0204ac09b85871dfa3b3475587cb2a19528e0b283769cdb3c9436887e728ce39c473585c10186528c241955f1cd955b6a3385c11e1d55ae29189c09d33030c0608e98aa1b1fe40b2844106ed3c6e1d3846a9e1737bc72d858f1e363c2caa18efa9e1714240618f250da6550ca518f0b2a1a557e09b9468a9473c9436980c30cf61a04a5185870b7604aca348482a9473c9436994672566275c49f955e9e3739fc1d68f388b1f396c6f78f252946163c2dd85d52ad63bea2c7d4671e361eec2c74f1b9ce20eb478d458f8cfe19f46a08d490b1e353aa51cf251bde396ca3394a32ada3bac3dd85c11a8155b679286cf0e9a1434ab6893f14ae4a42ab6c50d018619ec33e80f10426199aa51d4a30e9a3bbaa51c5bb1e4a1b3c3dd851b29462982ab5c50d0f765292ab4c97d13aa5502ab3c67b0cfa25f44bc893d259603c43c195658426225433447198e3225caab1c4c525c9558637c805505ea0b22aafc67b0cfa1a043338587042604ac079555d8da65432a9dc2430cf619f42ea953a9aff03c46bf80bd01863a64aadc75f0681543623f948589823c0aa33c5d10b654ace7778f2f1e1e1704aa04e51a8ce11fa6f7cdef1cb5392e33f86810df21bdc725938b1ca13bce797884d1d7537c6a4285268b2f165c24889129bdf23cc77988e910ce3c7c79286d3007a14646f89531139a275c928893f12fe3cbc6f7884d1d764acc1d08e7705d20ac2959ceef018600f4792867f0d023a3c9c592b309b2078c188935d025603b2959d5531d1e3bbca868e212566148c78183072ab3015c25c86d30cf61a042c1812b2779554e33f86811d1e4e2c770550d808e078c18894dd80ca02da6f8c5c71e5d37be797803d0da619ec33e85c72a62274c52d94dd0bae37bc6f8862b0ff553762e386d30cfe19f40b685b90f921fda779d4dd1e3e3bcc477950d2aad18ce33d867d0c66554aaabd33d1e1d54362de950caaab17f46954ef3a67a3bac77985bd0a32349aaa9c63f1b91537672d85d30b763c94a6e83ad1cf239c473586d3007a54c4aa8c5fd139a282ca6d83991cc5537679285bb00761b54a6e95311e3d537636a94dcaa9f263423e554d8cfa1a04969554b90a255265398a3ea84719ec33e88bb0cd5270602f8701092d1f3e7ae8858801f1f344a986dd1246057c3fc87f704f207ec3e7837706ea18e43048441035e288451289af138225bc6e1800f2845551e1f4926eaa8b019c43252aba556274a9d9c6ad276554ae33d867d2a55550e45d867b0cfa175433255418a12120aa6ed41329b954fe33f867d0d0213e427b80230d7e16e2a79d4f313ad54f633e868101b61da427f553b917e19a2089c67b0cfa2254335410f821e044c489553994e62162a9bc67f0cfa4baaa9ac0432a67328424155318a32120aa97c1872a5b4e3c3fc55098ebe54243c64e39868e0b22717c67f0cfa05640b0815f1c7238bc3f185b8aa5722ec33245b38cfe19f42d9533d8fae4cf22d9c16d0b65539e3e6815f090227344eb89d3125a254ca7355299c7238bc975c47325d5549e33e86812a4b1d7427b44ad80ce12b2a91c891042210eaa52c74d0db252923e7c7cf10f60ddaa90c28f082211b2a8fc2a305420c829f0c07127c15476339863d0fe21a247ae8854aa37113c99c52f1a5e20ddaa31d4630e55) (q (ReplayFast.packedGroup 6 0x1bb4462913923560bbc1d087230e4a5734897904b071243c402085cd0f9a4b0aae6c8ed11ce1bb446291ab2bbe56e28d5c8ed11ce32648ce95cd19094676220922f184544e61d086ed0d9a1ab48d591bb20da01042e6919d0902273449695d3192a467435686ed23760e8483680410d9a173424089cd125a574c643923b0d5e1f0489c91092bb20d141b187af0af62e0a89cc3a120da1bb48dd8edb1db21b343c982bd2b86577c89c95b1190a456c2108842a33b131425c919d1f31210e3e685cd00824b0c42194911e6957963518d86abc7019c257524f8df213043958a43149248ec4ea924f08fd575e961837706ea1fe442488251e6a21eca4850b185de0c1c85295d72162202446255e18f9a057c1bb55df8d5e0e24ae055d3874241b447688f511ce0bbc18395d322115776a31847eabb7239cae2838d2b815766ab095791f32017c8ced19d249314c492455c38d5e1ab4ae154f9871210e2858c6af0d5a3dbc03293ed29f20d4cae090b1215a105468687231a1d575e35786ad11ce3dbc03294f92b8256e2aeac2870299574e7cc8065151a53e41dd915b2ba3057c71655cf91da239cae6c3890872572e130846aab932a340a383f52699571e5388854ab8b48bc0e944ff91da53bc21b8439067e08443d684feab870d4c953801b067d5706476843708720d4cadfc0d7067d56f61e68a8cab770d4c19e55b988d648bc0e98365052656de5bf8b9308822e9aadac3611a3d074e62181d31ab956ce0f280b0ab631ac435683cd29f200741c24541a5c61502a1bc281286d4e061409380a59f1b6496754798da251e26f7c2ef1bdd491e0209246aa0b00eca82551d91f65472a52c5072949481e367920691a315544684c1d8ab230720f8c27d03e1526647f94989ba30fd46e84bcd84fe2f32ad1d5a3153556263819588a9c31b84a7055518c5a5542ad7c03b2449550601e954098bb1b4c62e551180725442a98c03d2a61536636c94d8a78b154c9e246898ce61a22ad6c90314f956a637095a88c6719243194bdd88822f72a14c27d285156ae4848a7493470a744d15577809255da657c5d3195d4cbe485932ea46719f491955a9808611faad3c2a3054a56968a183472231568e1af8adaaac71b4cab14c1b98360bdc1828f6cab4303043a78330a9fb030ca7e8912ab3f048429f4f098da6010c7845497907a525aacec7030e0a23daacdc645274d564632c9590879320941e45599819e032c1ac55978d16526c29455918b465642455c9050ef222aca575595804600540a4823d01f5564e905941723955646103861eab1f020c1f18c10ab1b1aec359873cab17130c25b8f9e89ff1d8427f55898eb21b8c3655587863a02e2ac2c70b095d48760358274976b48745da8bb90aaa36ea5dac56b0aa22ed2ac1d5830ad615a42ae8bbaab07560c5e4855f1771560e2b685611b9d56061818c1aaaff3e84abec139026e3d2a7d0cfa90266408a7cecfa11f3955ee18b80b89f43130c7d055798df20b227d0c4c5097647027cecfa11f5612e47ce4fa1898212dc7d0557786364b9aabac681023a09d2ab9c6730cee37ea5e5c27f05022f2aab8c7a50d9555be4769254aadb042c2ad87990a5152d614b94b4aad31f6440d42b380760be40998085a44a0acc04254e180865382a41c0cf06812f7e47388ed118529be1468a6f17be19f4a415521921e5482ab3c62925f1557e1448468aab3204443655579a7e1fc46ab555183f65112aa1c27d044d511613e82289d47240c6054e5f8a4636f2725cefb2a7a3a8a716c7cd06e931be4818281288a076a62ec4b9273d0ac633d867f0cfa3174637862918e103aeaa98d7f0cfa1a0438a84b90da603ac0748dd91cb638b472f82b11c7e39dc7948f0f1d620a6402187d11c9625cc4e6847f0a0e3ab69698eee9c971d243a68e4b1ddd0ac607583991cb503ae36995530972542c020848113ae25fc0758ead2a6e0e5caa181611ce20ac417f838d1d69550ea8586d326ad3ab6aa980eb2a1612e4369935702b2550c0b0815f1d59550e33f867d098f1f5c2dc40eb898e542caa984b92a86165c0754ec19d820e8c73f40eb8da6010424089cf248a275c49f8f1f2aa21f0c0758f032a32051c71f80c101863a7ca9e8eee81d701043e18f032a3204ac0a38e3f043e14640755543aa16554c25c86d3008212044e792452a8655466bf87290e560fa475d83a305f639daaa1cf0f02f2550c2ec8f1f0cfa1eec7948e6d2a4e3bbaaa1c4c72aa63a3c24287152a86134c03288f504e619ec34087bb1e521ba445d87870b0e1adc3af80ad06b24a9aaa1c67b0d021f0ca9fc5811e05546633d86810b0d131eaa984850e2a1364a8584b90da6010424089cf248a275c49b89cd24a20104a8586d32aa638841839559098e3c0a93cc03f24f248922c1c1470b05543618680b4aa17542c2e68f2eaa17170c2dd9556a67b19ec3408582a567115c07f5291808a033c43852478b8655027c4c92d053e25cc1bb87492a313cd60208481139a24b40af83751b864d5a78dccd324493c4e4e892cb0ef53c2e12086669e130bfc9124efd86224cfa771c6bf0d621e3a73cc043248d395614e8347134538b672d8dd901d23c9433e8e5f1caa39c47168f892a8639ac73c86d30a0a16f4aa8847a9d9b033c19f4e998cfe1a042564e6d8b7a1414a854e559caa) (ReplayFast.packedGroup 6 0x1cd4adc95bd1ed2162429087ad0a5a03fc19e8f671e7a3d8c06194f5007a27c44ca893f280156f6181807f170556ee75f83e9190a308c6498b8310f607e433994290c8a4f4c515812d28e556e6643836517293f5e7b280ff1fae04cc5cb4f6fa1723dbc18195b2989f56c462787bb1eda0c0c6428c2319262e0c0fc864502664f4a627cc4f2b6732146118c931706566e43d959aa85b50b44fc53bb9ed612ec85f49e3890e4eec2f38a1513c5430618f8f6f0976130c86090cf0a6201c4a8b55b1a1721eec85b554991ce23c4407873710d154e647388f1101e21aa0cbc1970d194bde62680f30802114c20283f108064bdc5ed836106ca2fac04b8b7aa5ef430c97b8d7321b61efc86554f9812e2e8297bc71521b610941b0836525ee3dac1b0836529f21ef41768a7ca9f3336404b8b90a5ef33a404b8ba4a187430c86c5133885e035ca0a50c38f76436a626c0f30dda1b9c6268b27087e239c478839b088e114c2288869263611b48ce8d0d1aba310c6ad8d5504ee2e8c47d8ebd8f3e4a2a626d2f7189a03cc86188e708da0a3c1318277233a4c6c37386ed11e221a421f82b7074e0e3c2238453292a0f6c8788ebd1d7e42f65bd836517b53af63bc876f0d5e1b343c9919720ca455475e87e900824a1414f815f2b760d044e690f9017a24b44b98913058a0dd275fc3e707d2320a75ecebd232e3afc8329155217a44caa78c0cf06a953be9d5868ca92b52545d252f7989a1eec86182b725ed4ff62b28d2ea5ef32541828130989b03cc62692f6a79f0fa49a08bfea5ef1b9c1cd86ed11e2239c43492130d9a0adc47388f108da098c1479195074e0e3c84b916f07b601042e68d8d2347320c64b83e717b5313662690c30dda1b9c47888e710d2468c6ad4fe39fc64ba6137814ca4334abc0aa91bb823a1eba8d5c65d1185313607988e7218631348cec29308d9313637386ed189a0adc8ce51a38262467e426920ea33b23c44738869214e1f0c64b8b83263611b41b18c9304c60a3c6408bdb0f5a4674039934d049a0f74641519da6362e0c2c39102a2b710fc2238453190a327c64c4c4d8dce1bb447888e710d2429c3e082b701be111c2298451263611b46428c991846324c13b8c4ca2b32e9489bc36319d1440e81481331f5943466758363174d430e1cd80f2a163091407f50a786ca1c8c5d244ff91ce23c443340f391ce13fc85880f308cd1f3e3e7868c8573071c16683dc81e70ae4079506b86ca2dfa7f1c6af0d5a3b640a6957502361eba15cc6ed0dca4362079c8ed11ce231415c9103214e23b447388c50572440c83583e10f7e1ef4207930108d648bc1fc827705263f8c6af8d591a0203cc3464fe39142438c868831d0e7203fc7b885891fc614c409990c309762e52884c82510b1431e2838517218d03ce51788252a7103be079800301dd41ae83590a79aba228486e506b91da239c3df906b1142438c868846b245e0a3c130829301fe3b5c7f18f7102662e0cadb82ed0876570c8535103857242ea76ac0371da9440626780672a2d41ae97b90f09f2f156469c4ed789a202e215cc8ed11ce231415b82b89dab022497492e4884b32643bc8c88857323b4473846b04c20ae48d594f92b710ae6473846b05260994130828f0dce1abc47688f52372109464a8bff174601f41af8f9719ce0ae41c483f1151a56cc21c93cf06a9109637383a120d6239c235829304c209dc91793010d9a1e4c3df87bd21e21de444f8897250a27344e98a5b22021dbc37391372b86441c14d892d074241ac2e68ed71daa1abc36688ed07120fc48ac84390f9a057c9fe833d12e61fdc716837714561eb4161868b084944061d0906b1dae3b541c490bd22b143c664c8365174d42f60af87cd0e9e0a743de87bf0b9a01043bc889f112e4a144e689d7125a4ff44b989531c5a0ddc515895f1052248c0c3841f0d1629040d7822904be04b45d050b189fe436c373920aa0db2404836509daa922162836c82514bb1f1c42c8a7314b9412e08d8354a01f13846484ff79462297c3e344ff91ce119c20084fe9fb3146c2838fd89fcb033c07e4fc7803602ca76cc26104d60532421d3010b0d13fe27f88430f76325417783071a5e1abc85d8fc70a221abc40a88e72bb6571484f85071db242727e3c8ed11ea239c4628d5d2b8a22848538f712b7a5702421c4ff108642f447688e72161210e47688e729e2210a76dc147008a03f276cc8ed0a5a53bc27d484389fe42f447688e71932572c8ce8c8508720e3427f87150ddd13fe42187c309fe144469744ff90861f0c76c8c9505de23b447386ed118a1abc69795c52bbe140427f4ed98f860e8437686cd237641b426080410b9a3b642409109139e1be41779218908723b447386ed118a412c3dd90f1209623b447386ed118a1eec3578d2f192a357417783071086440c283851b220244e47f248439a5e0e84aef95b11a1a116443d86ed0d5e1b343c985070a363b6c807889b22b63d0c7e38e311fee492442184b9200d456e8ad91391f19456e47688f511ce5722807d00f234644e629692a49db71abc3568f8f2012467c9f687ad25493b661d0906d00821b3437691bb0b9a12044e98a5b139a24b476d8ed90f260af4aef95b122b61f340af95d6a09723b447386ed118a44e482590f1ab9e571227fc38909fe444a825c8ed11ce))))) (q (q (q (ReplayFast.packedGroup 6 0x25a417182fb12423554201840507e22ffc6ad95ad19f924860fa94c912d20d8407982fb03ea1e4c4908097186233ac6728cdf11fa1de4a5785631fed25a60fa88e712d24672115c22b049e08b24b4c1f5124225a2979c563191125a606f8c2311ce0a4c235843f192a1abc3568793299210141f88097088e326464b8c830f5e321447e882508b607e443d89692b82324a4b4c67312d207c2490c8e705261144235479f8a8e49820fac0f312423dbc3d6829911ce2e8c69c81f508ce4c6c2368d5505121564621843f1746111c2298d0d1aba1e7ca1441f592422e8c7b787ad1a72042c33c81f505c60bec3c993d3188609ec201840507e22ffc6ad8cfd2bd656b49808d54924307d47b787ad068a239c1b28b9927a641ac4908467263611b45d082770aae10fc2238453172643c40fc887b0c8a50a49f58a2b145a26e4441943b25e607c2490c365173219e417182fb0f262482b00c62529692486201840507e242f4a4a8b911202116c41295ad1b862e844d79301147e111c2298b9310f643c20fac1f5192907de1cf931a83eb4f4c7b787ad11ce07d4233931b124107d60fb881527a641ac7b787ad0d9a5804201930103e94f4e47393a788a248ba0fbcf6f0f5a239c0fb8467263611b41448921887e3dbc1a2844708a632548358b832bf6324c64290f10c8a50a40fc887b14564f4c9d389b925e650ea0fbc6cd03ee2484b005603a7ba3242b00c403080a0fc42238453192a3dbc3d6879320d62e0c64590f1190a2f6c64b8c8304f619e408588fd08b207e443d95e892431b3422881f79ede1eb447688e7260211ac91788c5051e325461181f5880a0fc414c8b83191657ec6498bdb21e20ab464b8c8302162414322897d08b606bc1268a9300f201d40fa81f7124157fe4d783c8abfb1914a1492b5045957ee5c1855b19152f265e488e7245e03fa835d06b18453dbe7b78c9517460d7c6734123895e048c1aa55f9800211faafbcfc7243e1eb419f55f5860a0bac85154cf8b9a0ef43e694ceabe72e2c5c395f18aae2e22af7d229230a1eec8c154f1998a53c466755d780da0b72aa4c447068146ee35786ad25fe46ec0a9549f8ca252d211dc0d101f903e67e3804501f23f1c47a80450476527a7f0cfe10a124322860c0451e7910be08d845f218210baa9cc5110a263f8286fc0970f5d431e86390c90a0a437aa78c54b19793db603892a69ec33d841778f6ca17301b485c526b9ed60bb48505227904a49ac5e651ab823e53c25e4c45101fd2efe5df8bc90a962eea899c8ed11ce46aa7b4d2271f6d3136135913306a927c60fd937092cb27c44b24a8ba3de1eec8f849f18f861efc84b4965a1021eec83f40f381e610fc4738c4d13e22c9c54589651ed254e405680af17462ffc13f931b08da35541448c432a92356c4818ebd888e114c6868ebd1ab9552639c8f64aa733da44b2807311ce23c468f931b08da4674a048d5504c62e8c5ff856b2a92356c1268cfd07ba0f6c18a93cf87261bba7b4cc9511ce54e46ad93cf02613d9647388f110dd2596593843f11ce3d9419487370e72356c68f931b233a111c22984511aaa2e8c6868d5d1886240c3cf89649ecb239c64a931b08da46746aa828f17462ffc03e835f1eca306c67393cf0f5a356c69c87350ab216247b44a8b88022a2c03989f101e61014aeb87151ae61d14267869b1aaa100c6ad89030ce60f843c988f117fe0a049378d49292e17dc67e81a9088e114c4128c111a1a35746518954abaf03cc62695d6abdb004c00d80b6abd7111c229845107e234346ae8c4319fa11640fc887b11f657a641281af2631486686c82ef21412a2e4f88c4d01e61004aeb8c9508be1abc356844708a6114420283f1080634346ae8c431ab61d1467e8bff08b223ec43d827903f220940d78a8b17464864af3c0970af61eba545c79300fa0d7c70a8ce715161eb44b7810b1a71577e48195db85021a32703c0111c0d57662bd8154abaf0e7c37755d397420d9464955cf991a57361b28b9aab9308fc07f40f9846603e2ae2c6af0d5a1ebc2bd8f6f9ede0d841b28b8eab87141c97255c18afa1a6aadecbeb06c22f6aaddd5b906c23364ad98ce4ab73320c64995b3835e31f290cc6af0d5a4862ad8cb7b17420a043e749df86c601fc5f5491f9312277c48f5401859226164c28366a5ef3d8c3d68584885f23d482592f7016e077c13a80d7085d4bde47a801b085e4d2a860c8ed11ea239c546806507f602da217c42f209542e61e782dc9edf2e0c1b18c809ecf01fc0418b829e7b03341198100885f10bca0a49f1989a03cc21f86af11ce23c497b844708a6114498d846d233a09dc1318265051e27c4aa490c30e723cf4039831507ba3d9c3df8f6f1f8e50548ac90a907ce42b65bd836317d542a666c836317213f1e0098fc69edf42cc84d85890f5a456419e90a9068e2fac672824d19b13d9e85c90a51ede1eb419e8f67215a3f5e1a38bea9edf487c2c490ce9ecf456419e83e7215a0d1c66c4f3d9e7a1efc2c590ca9ec72e541b18cdc9e7b43046918b951a0630dcacd8d1c989f0e4c1ed4c2596f62fbc6018bd12b362ff24f8c8f121e242f44f880b9184a3b5c39a949521b61efcadd90b2984b239c47895b1184a1efcadd886f2929309661295b293e342f46278f6f0ef23f5c3bc876f0f7e1abc47895bb292a) (ReplayFast.packedGroup 6 0xacc47388f11746347ca048bff00fe1f14200931b08da3554131856b13821cdc18a8d5b07ba093467e49c18f8a1eb447382a90d5a23c4200832108ce11b4032826305be4f3c1ed4997868e446a3e2c2b317462764abf47c1838e0f723dec6af0d5a1ebc07981f517920acc1a282e10d9a010c296c34f24490d9e188931a869f25e44ce83688567239c15486ad11e20acc39c834f0f5a579c04d83670642119c23682df04c614b41ed4755a92e2e72296c2a9279d0d9e47394090f5a579c03985210e7212d417086cd06220fe420790a922b214b41b387bf0f76446481395af12ea494492989c129ea470429a91d48a5b151c2bc95b906c62dec1268ba086cf0d9c8f881370a262e5a1b3d0390f8640a21a7c2b30e720b8435786cd0d5a1ebc1a2834f06ce1efc3dd842f06220d4c98d852d2b5e25d492695a10b0e450a296c587204d10be25a86cd085e146c91b442f8d9a409c7f59249202a0ab4a768fe286cf1abc35687af068a0acc39c84b511ce0b8415486cd0f261004190931b08da0d4c13b9031007648944ba897912ee49344ce924506ce04dc096858723ee57bc7838f05228a1f0406089a306621a8c3aa872d108e290451989fd0d1a149c69b434fabce0ace473940911e20acc38a8737085e1efc3de834f00e60c7418a931b08da098c1ee852d0f5a456485488252b720d8c5bd83e72b6114b6473846d04ca119c7e38c4c869f276436682e10566010c9128979133a10bc3de87bf0e6e1c54473940905521e4c29687ad1ec645643e28f47063e4c6c23682bd04ee277c1b38ba10d1a28ac4cb92d9244a25f449e8d7501da04341a749df8f7e0d8c4ef927b19bd3d1e34d95ba8f8b1eb47a389df09761f14808452d8f7e0b8435786ad0f5e0d147d08366885f0acc39b88e7281214b418e83151f5623c4473846d04c60f7498d8fc70d5e10bc7d687ad1ec6456419f90a91fae04dc2b48ba09faf461488d914507ce3f5a7d6c8e708da09942338c4d8d5e1ab460387ae885f3fb4814842f2bee1eb47fa8f63068e15b45c7452d8a5a27662008faa8a5b1b3402182e1244a14b44bc899d13b204dc5ca855f172d276635786ad1f5a440c5ca836709760d148e187af0f8b14d480c8b968a5b3d4429690290b0a1eb42988f630976405a296c4c302722e52159c8e728120b8435786cd05663f1c3e287bb13b200ecad7897512fa493491d9253127a31342c285210f5a14b4a7a833f227e56841a3911106223eae98d858a989b1eec3df8fc70d5e31343d6833f22860304ad083630a3603b2626c6af0d5a1ebcaf18345238256848a183531fc644624ecc7bb0f7e239ca048fc705c21abc366902713b214843d6852d067e407c7f980c90e9a0ab44ba850728212766924901511ce502417086af0d9a1ab447a87af0b120d14980931b052e0c447f58c4d00be1c049a582c9016648ec01789d88f8b239ca0482b31f8e0b8435786cd0f8a40e401d922512ea25f491d9253127a3eac91591f72492473c29087ad0a5a0cfc8f480c32c1e14248f251cfa492473c17086af0d5a1ebc2c4834526360c447f1912aa45710bc09b855f0f5a48ac19f91509f572e547b181370f5a47dc2c48f7d88024c6a3e2c2a90dde1f142c581f783ee4c023e2c7c323e10ace473940905c20aa435786cd0d5a0ca419183f9081e0af43e287bf0f7a1eecb06897512f24934929899d25ee3df43d782df21524564290805129ea0acc7d58f6285671eec3de86cd0a5a29f41598fa49efb0d141a983672b4204cc7be52f7857a3d3c81392f72c2a1eb4a1b47c585520c8c15e8329081e0fe447394092c121f0c3e2842f1f8240e43d6813327e558261548323057a0ca420783f911ce5024b048fc1207204cc5bd8b91174a585e4808a7cac130aa4194840f2c2e4bdcb04872122b1585e88191f7172a1c845d256158b0a409ab09d4c712e9584600e80b2ac1f454425c913aac1b4894ad780351e9d582e3f8885aac131eb41548323059e56142c28fad23ee12fc8e155e78e7257161548401065103e647380f91f8e48bca5b55bb87c20fe485488252b620d8c4ef95b997d60934672546b99e633dc243956c9f570ca41918fab07f2103c15e943793be4fce854915914fa2dea217c42f1a2a156c5ca523780864fca8ddd23702793f8e380946a92431c848f7442f8ada154c5cc41f581e607d4490842e9337239c202919c885f0a4c8dd86af0d5a579c21782e305f60a4c7f180732376151c473919d0d5e1ab44cd8d1f012e1ebc9f6857d0a5a34bc6aa94372b1f0f841fe841119fa2ffc0d7958f18fa255446790df935a0f2a4cdc42f05c60bec1498fe300e646ec2a388e7233a1ab41b0899b0f5a15f42968ce519be4fb448290df286f1d148958feb0a1a444286fc3e107fa1044add95bc93371abc35690de885f0a4c8dd8fe300e6151c473919d07c204ac3668c95085e57142bf80ab068a324c5ed8367120a266c4bb9225007e50da217cc9500e6151c473919d0d5e1b34356842f0f5e15f464989052b72100c5ed55b987c20fc4adc442f91ce0a4c235919d02560d142178367005e266c4bb9224ac0f482c28d902eac0b05d42db54af8aae324a6bac03b1aea48aaa56c03b01de35d66ba9224a8f707eca3d94aca7a73ee44b4c4bb239524860fa86af0d5a2484ae090de9243239c0fa919d01e6)) (q (ReplayFast.packedGroup 6 0x29cc48183e9175631e41b290a7173a3a8e4118858975752541409445282e28bc48183e929363a8c1b28baa9d472a7454d95d31721031e85e82810f5a5114a4a9417145627d448186730f4e1eac1a280f311ce1e4c4788adb192a322c5c18add193255b4365848511be323c4118ca3190a031c1f08383888e119a063cc6f0b1a0a04a0b8a2f14e623b43c988f11d46031c3f383830fc9237e2d285f08eab5604afd90bd11ce23c4ae7915b0eaa202c43347558f4e1eac07988ed11ce1d5456d8add0d96201422988c48eab525448192fd0f5a51141f48755174651dc621475587d20a04a0b8a2f14e6256448192fd11da239c3c98365214e41ac5cc885b10b2060431f87e711be075c462825b0ea9456eac095cf11ce23c48ad840510dd456e85e82810f5a511447394951206505c5178a2d14e629a4b0b915b07d2582c6a48d5d0fe2302a8add495120642f41408c95191e3264411863d0fe22144a8e87bb07c2456c233561785021eb4a229495282e28bc53989030f4e1eac1a280f30f26585c1f4949b2c1633f45d18d391aba525c085863d090a565ab05d0f1214e582ab0bc281288a505c51589f51206178456d8c9519162e0c56e956d0d96121448f89b3190631dc3f195b9253157ee3d380f30f1531e65d18d4900fa31e25d5cb2916562eacae9c6cb0b4a49faa22d44f2bf60d94a2250bda17a2ffaac0d5d31aa95256a4a8d5a9837560460d55cfab9e3502b07c8ff2c1d58564738a1aac1f1904342560d8c7618f4699541ba8361a1a4aec5f712ba17c2b04d1ef097246faafbc62304d217e2af7c281035e4922af3c8832a8544fe0da913e95132a241135455a8aa327a89fc487105644faaddc1af2b753dd617d82e31ee956ee47f8c7cab6321348f750cdab624332adcc3f11905433686682e3223156c617d82ef213d428e18382ed05f2428a115c18104554f9632d93e4ab5f4d8442a5593885a0cf2a0bc9030d194db66a18d0f0c7e07e49b68686a78b4ad43435249a7561a1a820c379253130960e383de8eab0a04339843f08962e4c0fc954312be27d44928529035e06c424287551721245e84c82fb208103ce4738a1b01e6245c5ff40f391ce03cc50dc403268103ce48b80f30eda239c50d919d012e1004ade4a1ba17a1004233931b087e111c22984511849245e079878d122e4c0492480f2922f4f1407988e71436245c6aa80f32b2610044739416ab3733f4a27824d1ab5564e3d6891701e61ba437184ff278a564c5d5549b835e256453981d9060e44225d5cba319fa513c6ad8c9515b301f4126491781e64f14473891714372b647b7491781e61ba437184ff278a1db447387930f5a245c56c8a1a970f355c1f38cfa9437525450d8c92922f56bc3d693c501e61bac371876d11ce245c1f08467087e111c2298451170e0ca41908073057a526c2b787c31782155cad68baaa937526c1268ba51a1e357cacd8c44a9372e446808ced2b3630ca5c3cebf2929245ead787ad278a03cc37586e30eda1e4c48b856f1782155c50d8b8717561004a4d922a922f56bc3d68345278a03cc3b688e70f26245c56cc401282d245ea4a8a1b1916031e14089050d1a28ac4fa867317062b646418c1d021655b422d81af1e0a40444928fe300be53bc03c815d018e245aad7c0f32b27239c1f89416a93701cc194536fa6de1a2aa27cf971745286e1b28a1b174251162ab8b9894370d943918a1b174150de140827f171150ce95a93aea8374ad4a22541788ce5046229878ca7fb111c68653f38b02054a836c72120d94f3ea4d956ca78b03cc98fd4c90f194bde643836119b92f2e5e58ba51aae33fc69d8c450ce62414346845b035e042c517896712b20752434c8e711e2103c434526d97420d8c6725249918252d248fc91f1fc548ae0d78901049a30443e1895b14ee44228e7d2fd0f1947062b48a1aa28723fc31e93aea27f506c2944fa582c6076252ec55714370a047d246618cc21e3250cc90114b925760e085b684a706bc243882b0bce286450d89fb12ba4f1412981d8a22341bc25c908ca2071214a4b5029859a0fcc190501f84d20f7a80bc1af079140564819011850226ca7fac9050d193fce48286849ed34c7c7b441f58e42585a079c8e703ea03cc7ebc40123393f0692f81c89f5b20941f388589f4b24147fb868c9f4335143208d2682e748d41ed817304e93d3e41281af24d93d1ead287bf22560d1c8a84f058aae0932626c897147914367e08fa50a1a3d3a5e4cbc91f4e14247a84bc98a0e3e8a4e0c4bb237d126e380849a8f8b141c98647bd842208242db436b806a454c25f805706d50d9e131846c856750cca0b40f383ea1ef40798bc905662e8c3e2836708024c6c9fe8d549283240c217c1d924d221521b3c0af17fe01cc47383670f5a339c08484012636119c2368d550512310c21780e71a5d10be13f813d128a28c4a1484531ab90d9e0578bff04fe01cc39c82a90d5e1ab447388f10f5e34e41a289c1085e0c8443782cd1ab633f412683671aa910be08580730e7212d417086cd0f260c442178941027a56bc4bc89772596491439586a30a361dfa4a0c94113ea14a4a0b89dfa89e292a4ecd23b1fc527061a28739096a0b8436689c12492010c9128977248a564a4e0c2e1205247dc1a789ca8f8b03cc0fa95e70f7b03cc0fa8bc90f7a) (q (ReplayFast.packedGroup 6 0xb3442d49fb8ffe21aa4adc04b034d21a60cf81ec90b70df41ec44918b4a07162fa85f1038a12ba247c47308de17c21e4c1c707be49fc15384730fc61b2a15cc0c70f561eb4473879311e2502458a82b9096a0f2469b8cfb0aa6123c1e282d5081e2e84131826508ce042c4fd85f7227e351a247cbfd19f6355c5c387211202442453b895b179a53e21e4c2b9096a031c58a88e728121eac3d687930ad20f241e282d5081e098c132846713f6123c5fa8bed16f6042c9ec913f17f1123e473840f08ce0b541448277078a24142b486730f261a345178a2b12b2285c4fa848f17a6124403f946b03aa114c223885b1a6a34f44348d0690b7116c5178a170ce650140858967187d12465cc8b91280a2e72247c2d504c64f621e4c2b9096a239c06394090f561eb4079873d079212ac2478bf518022fe43908bd8891f12d42b48b15080246742368589051247bc8df8721097e2f2a1e4c7ab057212d406388e70f5a23c4200846708da098c13289fe8573239c06387ad11e2216c15c848f081e12441e48d1c892324140638b150ce60b5413b87a70f5603cc3468a2b0922239c20784670f26114c22385e51a32348c68188699056328a2f2c40f11c112466778b0716121cec365880110d1123e15c87ad018e2c544739409091e2ff469b8cfb1aae2f4ca7c8901104a116c33c88e728122ff43c9810b04fe1004233845108a6111c6208d591a1621ec0fc9318891f0ae43d680c710b62c54473940905c20d143c98673120a301c6a58c011a7633fc0d8828108b620ac3468a2f1456285c4d78a3d0bca179c2c68491091e30745d29401233a0f843b14c1d8ce623b43c9810b183a249426f860503e6188c6a84c07812e241415c87ad018e216c58a88e72812301c33988ed0f262fd45f68b7b17f2116c0da88250506042c3468c1d145e28ac26f8a17147a24942f2860503e616343118bfa980f241415c87ad018e216c58a88e705021a345178a73180e119c236826128ee0a043468a330ce623b43c98cf319ee2e446378823183a163426f862319f218045208459088e33b2603c401018d2c561fc947d059a499a15cc7ad018e239c3d588f105720b54207826304ca119c47089ff8bee27ee257801b059e301a470c8e711e20f2639d886e85730f2447880c705721eb442d88e7281203cc58a8c011aae33fc48288e10b4a17d413189f1880211b2470c1af0502350c47083e108ce11b421f8289088e31140c0936c91c3350c7b393a718890f263d680c710b621041e4485b8a8e238468e8d370ab6216c5d048e18a8e155c2b78d151732216e05692ae8793031c47882b911ce50243d689f110b62ff469b8cfb170e53e441281af08b619e448088ed0f26042c13f956d13f227fc4fd89af12de23841e481f308460dbc68584470871216e4f880f3018e2c5447882b90f5a025c339890111ce50243c988f110b616942fa81a904d251145fa8bed16f6116c4128283021655b4acb89ff13f618944b788e1251217fc5fd485b920251145fa8bf716f64f3c42d544592020a043468a2f145629cc4fa9445080251de1f39461a0220934a309108a88b2e44ab68cf293e3240407980c7162a23c415c85e111ce50241708345090a247c4f88bfd19f62e1c46f88251b8626b453888552aae35649ccc40108a6119a4f8c5e1068a031c170891f090a03cc58a88f111be121448088f1018e0ae447394090802119c236843f04ee098c144868d0bf228ac2c685ad143a27c45fb8bd117f618fc0fd860910f2114c60149f1a02233d46198cf9030227c258ac8f105721784473940905c21e9c3d587ad068a2c9458a8905275651142ab93990502247ca0b8a2b13ea55b47eb8bdea88b2ad455b86caa7572cbc59886ca962b2c5458b86ca964b2c8c59286caa7334e649918b0720222ad29cccab720222c2215cc3f905714afe11a8100a4330df41ed515b808a02da63cc82b036a23b44788a17135e31e2878c40b10d542f61409417293628ba7b3c28103024eac7ab4bcf8c7634ba50dd2bf231521fe0d88c6f18161714a7741ff90fe07fc30440c791ce286c04b80c6976b152469740c7818e1eb44738bb5052e12d45e74bb5818e42f47b384b501721eb45da85891f51429e39087271929031e04b80c6a01f1ffc4334947a4320bec4a34c798bca4e642c68a2986de1f924a3c2e32245216e7fa8ff31eae0a0431e8bd125fa300a063d6150f5a239c85e80c7052e4c0421f885b2b5627a4a5a869b0c4a19442a38c79201e2e8c69c8d2f1aba310c6a7827f00fa042c43c80e709c228a44a3813ca01f0d94878906b17322e5c9ee8b9e98f332546458c891932580c611485b818e4c6c202885a9757423c28d8fcc90b7031c980931b217a1eb43c994952bf62eac5d18d3904fe19e408595ea90af216c467885697572eac3d580f30e7e4c041b290a724162e5c3bc8c789757525498d930119120e7c64a95cf175631e622990f097571fc43bc920e8eab111c64240c79756239c4788755018e1ffc202886a818f1d54ac095fb018d1d565d587ab01e61d5439f88e711e21014400886a97571e9c3d580f317562f7c1b28b2916564c8a5efca9d15361b2a5d5cadb15ba4c8a063d0bd0f4e1eac3d680f30f2652544818bab15b6322c5c18add018e307463d8bdf0cae403c6444bab85025114a4a9417145e) (ReplayFast.packedGroup 6 0x15ac5ff82d504c6103c03f8ce711ce1e4c4788d390b1203e467e8d351a9221bc7d485f70e06578a07ccc070b12347c5d18d550ad62ffc16a8263081e01fc47688f511ce23c41ee933b0f5e0aec3ac8fa901f2406469745e5933617926a8c4e103f637c22f2c34b018e17947b748e191c2266e4cd834a9a971c0c3a048e183e635045ff834b018e239c7b78ba305aa301c20782891aaa119c621843f1a7a238468f4d3d8c7e060413f807f0ad61a1c6798a2d04ae579a69dc01f095d34d608a8551227d29d69319108922f100c98d434bac2a0d2a434c2f91ee50d2e43481f31ab60d2c48b84512601245e1a588e7052e245c53a834b263607cc06388e708020fc46738d5d1ede325467e88fb27820afc68f90a714f934660d78cf9904a56ba48bc34b2636031c2008f6f299207cc1a5931b260235042008c9501e6233c62181811aba1fc41cf839d0736245a67bc2630be9058e0b181da99c74b54081804902a1070e1ed83d903864a9a63dd5bf08710d2e434834b03e6356a1a5c1f3069635524b5d5ff12d527fe13781548697239c4ff829308d646740f9834b12060a041f08cfd299210042288d5d192a310c322949b145e4eba1a5c8e7069627fa5fcc26f02a52f963218d2e973b0a04a0b8f5d17c927fe0f98d5b03e635540f98ba313fe239c233846d051209dc48181f317392f964819460973b10fc5938ebd188527fe20080c71edd21a60f98bfe8c0b101c434422d9046328a0f9c0c703e608b4473919d0802100cade422d845a266c0f945ff85025472116c1f3018e239c8ce822d03e6532430288e703e646741f085ff018e1e4c20089ff17ca4f045ce92f70ef2157c836460591ce07cc149846b08a2239c0f9919d018e1814116c4010459181647381f3052611ac8ce83e10bfe031c3c98901299210042238605143e27fc33982810c8a4ebc5178a2b17ca526c4128ca319092f9666c836119052f7e3ac8788840b0814226837908712f4e15182a707b12f2e7ae8856973b32241b08cde943f308c1b08c3093ff32641b08cea93f3121426c49b3943e2962467c7030e7d21fe5ee844103f252a23d5c7030e791816649836119c917fe0f988e7069516963ac878a86970fc48ce422d99d20d8464b42279106089a0f9c0c711ce3dbc0f9822d081e23c4408886a83e708b406388e71ede5024856879322b2240443f926d0b4a19cc1408605119e208c0d887ab2152116c1f389b317a628fc3e1856f145e29f48848b8f275e29dc1a5862504be07cc2ff9289173d1eae06388e71ede21fc2d288f10f551816063915910fe169435c86bf0f5e49b411688e71ede502485688f10c0a42a44d985691ec6127446f46058c0a21fe063887e919f338c1b18b9c90ff3df47b745a5818e456448088e71ede502485680f311e249b4140887f0d1a28ac4dc89b321520fe4236846704c60a241ed88cf06de114c22390d117ba16924d9c28112021a345178a731ede0f9c412922b00e626cc15e840128be216243fc5570ade21fc5cc49e38f5255c2302c0c711ce3dbca04926d07f211b42338289119e3dbc1fc929906de42b48ac82811202114c8688645275e28ac4dc8bdd088e169215cc36319b508b606388e71ede502485682b90c0a0b542078c0704ee0a24233926d087e2414467863f03023d5c5178a2d12b2220caa1822d03f2095c0ea844711a304cc5c948cf98620d8c5bf487f8f521e945ef4605818e3dbc7be86048f570fe423682632431181606388e71ede5024856926d05020ae48ac8605018e0ae44738f6f281242b48ac88f107f211b42338263051210fc1ed8453088e0e4c1c890d10fe25264848887b030230d2302d0a907ce2094a8e939921a1169666d849186c62e4a15ccce106c62e6a063c097057203cc06388e710fe31ec5d18b2916564c8c3d68d390f56239c47888cf1aaa16946ad87ff09222f944338d4907fe1c5439d81b119fa347c415855500fe278a2d2c8cf1aaa2e8c13f87ad1a72042c33c8b2916564c8c3d388e70f2633e42d28d490362208c4f48c430f1634bc07f8bf90a9e039c71d8d5d11f633dc3268cfd205a2f4c32889f912d628fc6a786050a4d16963d68d390cf2239c3c988f1179616942fa8cfd0be2098c22d8825090a1a5c93095ab0ca2151c6ae8d4f0a5223ec43c941c919f2e8c13f8b2916564c8c3d68d390f56239c3c988f1289e27fc3ff84911a9206c44678d191a3d233e085848711a214a42f389f5119e510a248c7ff11ce23c42488d198e76219a4ffc7ad289e2e8c13f8b2916564c8c4788d5b1206505c51789ff1a92216c67e83e717a527fe3d68d39289e2e8c085879304fe356ca0b8a2b13ea14a42428b2916564c8c47888de90ff27fc43f4d07870210e267cc3e1263533de478885a90ff0ae46a080f3018e21fc2f28d1f08ea34ba679c63f03021a1c9d481d490ff35546a08b2916564c8c473887f18f750245ff487f8f5a34e4a278ba302161e4c6ad828312061a3451589f50a5228bc53988f118f6352443f83e710b633f263dcd5b1206513c5d182e1068a17845e58cfd2b36404403f891e98f300640138100983b41bc25d8f5a9817423c3dd908c980f0a5c16a4bf998f644ca5fac2052a352f668c6851b1ffd216e1f9885a97a729cc63c87e718152f2e16681c724fe1f8c1ef42b9857227fe7be80c690b7)))) (q (q (ReplayFast.packedGroup 6 0xa4c5da5659906623dab29c56f15b1551e13f807d2a8d540606d950080e301c4b295657802e009407e5217a42e0b7ab2ad013097240bab29c713095d52ce41c85f6886310c4a594d1b8dbe346ab28c27f00fa49ba849d0930a0a41da4e5ca4f139613ea3edc7df0fb623da4e5c11f06b10d3e4e582fb069d593ead48a050ae1593638482dc940b28144e8564b8faa1f4c47b4ebb9d7609d2417c82f105a1b2ab24c90f080a4dcab23c58b0145591620584070e89590e24e92b904de150ab20c90f233958fe48282830ade1a32b1ec5eb00de12c2047c8310bed02360478001011958ee36e89230f9a54b2b1cc70f11ed58deace873cac6758cc3a25455a8aa3eeab1ac7e1005a4e24032835aa1f30b8c17b90f8898f177c26385d8ac670c7c384873caabf1c8442c4d3b8d7a34ea587cb0f162200b27aec6b91eb9298e1dc83af0fb20e124fec067016913de3b284f690f31144201955e81d703ac792463585222434930418b8dc2170c0b08d6e830b062c00281848a4f1b8c35b875b10be1cfa270c4e10f3223f43bc863510f21f1c53189c913fa182c12c8526a03311bc80c56318b9a51227d9c6e11f6557f612095fca733242c9cc5219906e486242dc83710b5405e1f3901691bf20d446f540d8f425032b17c90d27814f9644293e48f8320f43e04f6d8e263db289cc761227153f601894fc80b30a7c02c41ab835e06aab16cbf9195558ae2989584ac53230445d83b8a0331c2c3654cb7a032144465b4ffdac52144428d8ffcac5346142899004ac4f1decb12d2cd08f5588e816850923b9588614a8698ac3f0bac1829122ac3b005400e80b6ac33012499950219a4a34b42ab8d2e996f144c2809020996b324c6458c83192e2f6c7828c94996732dc65a8563196548868d782ef22091546b0c92210a9215446de51498a32408a00fc017003e02da6bacd752291586e9a4865b26e107d615f81f4ac3348846e78549a44215742a48de08c6f18dc3218dec9bff010c6ff54f18dba01042e693970ff552bea5794f0ac2f462c17790f6ac2b1c3416c560ba3160c1c7c3522b82a23b64868922a9fef24147fb868a919f1b9c467558f9906324c5ed824d192d52bea578c8aa4930a049245413ab1e368a8f2c0c923c9428ea0994de9eeb0a4c22993369ec3428c7ba8f60a893537c3708043289158160b085c326ad444ea6f94132b510f361dc83cd076d3ece36c86d321c13d7e28091129eb33ecc7ac85c11ebd3ece2e685c31f6556fe17395beac071f343fc55ff8a224042afec04b0ba24dc2a4ec015293957ee3e587f8abef4a8427455eb9f0e42d417390f6a437486c6d055e7abce15742b48b46abcf2d142af8b6cabb31e9494992f6aba743dc8c582f51f0d36ae2a58daaab9f2bc42b48af4ab7f015448a55b1a07e074485a547da41e17048ff52c38082173496147e38fc651f2a0bc27d282d56be3168dbea26723c438581c52265486e90d8db691eb23d4b0250878b82421a6bac6d51ae9566e15b878aab2f1b8491b558f8aae36621e3c825078d01ee03d81d8864b0a8c1508324ab17098c137814eab0311bc26a4a8990f607e454488a8aae350a493e943aa5d3082c97455578c7a517aaa1c26904de03740dc53c785064f1a364c64511fe1b22a7cc7f10c7a2fa29e3c0e70c864f1a7c2cffd02663e12a54c05f05954f6e32593daa51723ec94554a38ef2327a603cc072875153e2a78de0a93356c48f951bba3761a2aa3ec1770b6d51de51e889710a135461bc8d510871126e02f849aa8d70114059546182621cf2a2fc8ff2b2d515625d91cca8a747c428391d0a89f005c01280faa88b3fa41a38ff0a27f3ea489f917ea8871f0cad654338f9a528aa0ec8ed11e257daa0dc93d01d9505e0fc941aa80b45dc25c918aa8031914a2a53d98dd21e1a9e7c295023a15f40a943dd862e0c341ee4197832e13224a0c28112814ebe40b88050b614dc60b681a6a6db1c2c25952e9a5d2188a9b0c77927d54bde08e853ea5d318842d5866ea57f46343dd918aa55f015c48ac035122938ee0368e3a95172a2c3e187bf24154a267da84bb238d499e89283472299498e8a48347224148b68d784c51f2548aeaba85809383562c4e08fa8a2b33ea426291eea27f074483d51338e1612aa868c26325d130362478c0c93ff098c4ff50a980865292836c27d2bf941ae37187aaa0231b6476a4e3b91da23d44738e3aa01f1d8427d4f63819a032c13a4f5d80d612ba7abc0cd257d3af606b82749c774cec16f4df184c2514a6a8c26907b5353e2628f4a9a6b008c0d3465d87ce197268cc8fb0c824eba5fcc26317f1301e9168c9e976b047405695d8973b100423349fb8c5a07ec549499b994628aa470c645286607c23d7c40117391e4e08b81008e074d8442c465f88a64c0232ec8fb04f206043f88d188bcb1974a5a456b83024dc21a5c3e717390aee8358c4283e7432c171911681f3101498d40c7869654841a580f9078a03e40f985e51a3e23845ff8b2b1652031c673834b01e6239c4788c95233a0aec69c87a90f4a1d0480786ca85770ff467e82bf035e020c149845d11ce1e4c33c81150576355432f8697176a34bc621865104f235446a742bb8aa2563a07cc1f30bca23845958b29018e0d2c07988e711e23dbc20780f90f521e944fd86ca81f3347c5d18c071aaa) (q (ReplayFast.packedGroup 6 0x15842b68dca975f159c5d74a058ce619d471386730cea19e46ef8547140a530c6b486771bee525c6be8dc91c02159c5e2811d0a8623c4aec85f72b1638ec0568ccd057e3a32a0ed255281704745e293b58ac2372272bc5c10b9a395a9a4c53d0a7e23c4964c26f0bf14a3629e853f11da46d613586229e6319dc3398df90cee19cc2a392f71e2b2f0c778c5671b8d3ba644286229dcf14f429f88ed28e1187630d861d11da51fa772c211281539be5a08aa70ac22d12729c5011de938ce28785c10a2614042e68ef11c66394cafe8ee89ccb507429e4e5d91122234365470391ba095412e88d30e05392625b8ee49c8704742a14e378dba3cc2715c6770ce6371c6d7855f1bf138a633896389c4f36c470dcdc90abe380270ac0d909f937fe47885350bf134d669285030f22069c2fc816b0e0e1f943654d25802e00a40d34a01802634d22bbd5e71681140e38288350d9512f679685770f721b4426085110dde593c2818a01140649444e784bd250a11ec97a92e50b8200bc01e8e3d1dda11c40688e751dbe396470f8f0d054205b4033802c8cc719e433a8662897b12f424945cb8b963962503c75d0d9515de2608f2700a215dc2808a068aef1c542a38576940f1e2c3ae8eec89db19e433a80c90eae13b2502c6790cea19dc3398df7093a377a281c6790ce6140cb378571140627aa366c01d034d15de33c86771a52344ca258d248ae719e433a86730f8615c45008a0724a6292427286a31c9d014679696770d9a15cc02885771e3a143c2e38a0508f528262878f32940b273c5018f270ddf19e433985110f7215c22bbc5770ba3143c78e4577acee1bac70d8e7480a315cc79696770d9a19e4339857700a2144c01e847f139e280c2b887b90dde3c9a028c5770ae63cb4b3b86b50d661abc36686711c7a17442e08f312d1200bc01b8041141a28444ed89d3092611ec288850114121bac72e8ee71c4e3bdc12080511409282635a86b30d5e19c470a8e491cca39a40338241140b0344952802d02ce4b222e8c5770ba21bbe3758e748cc7277492889ed139a139c001847e8ba33cb4b3b85731c7a189435785d10a221404b4545d18cf219cc2e886632509174636686790ce6174423d8663939e280c33145d18cf219cc2e886638ae21ee479345d18d621abc36686790cea28045019253139e11fc00184e70ba115de2b987151e5a59dc15486ef140a15da2e8d3b51e2915de3c68e1b0a02010c33c86730ba204ac3e182fb0aee46d450445d18d9a010c79886b10ba238cc77480ff2976196c33185b68ba31b340218f310d621abc7158e370c1a174471485cd1bfd38ae6fa9293246603fa70dc7c32c9d2816b3b8513026e5992327c6790cea59b22b9cf2d2cee1ac47218f230dc61b9c50289cd13ae193c929897f0ae6389c70a85112cde010cb3a8e1b1c3a18342e88a231c2515ce4e78a03139a494c35786cd0cf219cc01b8f31251a1444b378573026a428c7158e6f1bea39a278ace531bea395a513c24127f128163668a05006e4b9479892f51e2928167138e1500864bd2327c9d3144e28147138e230a22171c3274a05940a171c78e4a058d9a4d24288813914094d2636680371e624a36b318f1502725992721cf2d2cee390c7914ea180ce134a2e8c5d12691390e3738e430a223a844e695a91ce93a865058ea10b825a22750ce430a22494cb3786b10d9a3a849da847b251a274a9dac5bb0b8e3c7478694eb1dd94a36513864f1e3a3c3477685d129d53a8672185110dce19e43398ea11c924a144e78a030f7e15c2327c6750ce6193a750ce430a221efcb274e43a76a1b34b3180431e623c54ad489cd13ae494c4bf92511e461b8c78b80511c86288c72e4e438d6a1acc33c86750ce2011c0b6802d017a139c77b80d101b2036c06a8e431d424a1c94682e10161014633c867700a2019c24a8ee69e2b143c78a4f318b823cc2b31d6851e6e1bac73d53b5825619e433993b50b8e1704b3185112cca15cc50189cf25ea5a0c3738e74acc704ac36686790ce65a1c78a966308fd3c5628985011e294ed609586cd140a144c28785110a025a1c78a8f3189024ed4b444f158d5e5a2c3718e411e623bd46fa8f14ad173ccc7218ef71bea3c5ab44c6750cee1f2c2cc568780865a0cb42c6e30dce39f2502c6790ce615cc502847aad07010c73d86eb1e6e14443df8d2eacef59dcb40c4c11e454b2602292930a6e034430a92c904e959fe068802cacfb078c05b567b819a3d8c943814528d559e6067802cacef1b9c37184b50d6a1acc35886cd0d5a19c426184b72ce659dc70f8edf1cea440403380432cea3c34b1e967909064a142dd85c71cb24d2478e804702da1844016812104ea4a1c11c9370acf31ab4b1e80670d6a1acc33a86710ce627344eb925312fe59bc776853714463964023816d005a03642788275250e372414a80b2aceb19d433b85c10f9659d4986464f913e193ab3bc6e31e4d59d69da8598ace7144479356718196034492a566f8cf219d43a684e4892719e433b8492acdb030c273566ba76a166e33a867702c2166ab34c16d0059599e02b8494accb19e433995a92cc728142b9564f8cf219ccb27566184824f22b2fc7d106e959764858466806300c4044544d9fea51342f3565b91421b5c3be496b82ba056c0af896aaa1b0124032950c976b) (ReplayFast.packedGroup 6 0x123c3d287a905161b2a2b6c051097b1bb437284a5097a5a042b6966f1dea39a43dc964e8adb494c4e689eb14061bbcad48e7a897b129402886e50dd21bb477b8f371cfa13042b944a580a21ba428884a38a023bda1e4c8f11b6617d429a8d3485171e943d488f10a8e0a8c1e484a3094a1a4c9df828b24c2194ca27826317be17dc29a8cb6894b0a8c3d687a911e20144339854716da2cdc59c85770ace1274a3a84d3154e135455f80ad253a2bc41f182bf1d0d128e33985470946098c9308b44894723c433992b90943151c5a28b47167a4efc2b68aa08417397447b9255106a13bc36541e991ce2394b21408f8d721af42538d4a80a34f9c50284bd00a23cb433b86730a8e1eac04784a51e46082c23984a1093a37e42518dfb0fe237f4a648ef103d1128e24e86770ce637e4251925b1ace1cec1b08cc88943151c0478f2d140a129425187ab0a7a14fc478826f25723cc2105cf2d140a1294251808f0a8e4a342a38f2d140a1294251808f1cae12f479187ab00a219dc339846f093a128424f84cf16be3974311820f041600b46fc804b27be3c52252c08f0f56281402886770ce6151c25285a908de1274250849f16be37ac72e85d70bba377c31286570cb205e46fe8c710b5a13c40d28c208b5b19dc3398b5f04aa3b9492a8d8b11e2278c514887e8b5312940478a050cee19cc2a38db31bd616a4278959e8b5328142a380510f56023c26984d50ce619dc6d98b6116be17742d488891b8e011ca618d670b5a150c4788df90fca159c0b5945d178516b633b8673023a16b45e145a9808e278c29e854309de13c408e81250d96067439980b0894b023c3d58a0500a219c433b86730a8e11cc2d784d5094a2d7c6f585ab0b52278c29e854309e21864306826528b6177a2d7c473011e1eac50280510cee19cc2a3849d093e2d7c6f585a913c61b2c277925b24aa359c08e81e90b5b0d8c6fc44a58b5a168c5ac8d4a83d319dc3398aa7178612742d68d4a8383082c016408f811e19dc33986791bba1eac50280511e5a151c26e84d50e0e12940e08ddb03d2128e2e085c71e1a183478e41e9894619e43398051140a023c3d5854709ba135438386771bba12940e08ddb0b9617ac6d48dbb03d20a3446f44a38cf219cc5a887ab011e151c26a84dd0e0e2d3c02886771bba28142e585ad0bd217ac2d78f2d094a070472e84a30026083c31085f11bca586c6dd87031236101c39f491b8cf219cc48d88df977a159c6f04703920e43c22f8c6790ce6376c3f88de30e76378466185f10816246c1b28bbc8be359240d344a38cf219cc5a887ab011e151c26a84dd0e0e2d3c02886771bba28142e585af1e5a12940e08ddb005a066c25145cb8cf219cc7968051140a023c3d5854709ba135438386771bba12940e08ddb169e2d4472e8e570c46083c105802d033636a20e0c6730cf22d3c5a88e5d0cee37742d185d70bba564432b81c10c464ba410781a50059070633c86730cae379431281c1034a19e43398b51169e30820e0c6730cf22d3c5a88e5d0cee3774ac88c6902f2168c12a84f50d96140c3f2836f070221fc6c4408f8cf219cc5a88b4f0cee37743d58a05097a014404785a30bba011c6dd88df099e394c28885131e6e4cb4720408f9e5a014425e8a050f5619e43398b51169e19dc6ee86711bb63c8c8808c55011e17cc2f88e5704d2098c0e085030c4613d4a2d408f8ce619e45028ddb1e5a1eac04780a5008e172c7198f1c811f3cb40288a050f5619e43398ddb097a151c2698c550cee3774a4b8d790b5a2d445a7808f04d206f43c88c1528fe173431084f50d961cbc3818de298ab19e43398b51169e221472e8de50e5e3152a3fc6770ce619e46ee8ddb011e06f45028e338c1a36a679686790ce6128e7198dba811f3cb40288a050f56151c26986770ce619e46ee8b51169e17dc04784a311ca23ac2818dbb1b52183471980af0e7d36a633c86731e5a1eac6f187f11bca36ec461875d268e02bc7194c558fe2378a46fc5a311be30b42f988eb107209a43c886cb09ea188a3d5c6790ce61eac6d48bb718aa12f4a754c558ce619e43d58da92bc6489a3d5ca0500a219cc2a38c5508e638ac2d687ab1682278c6a584a70d9613bc92a811d1b6f2ec46db85671b41352e4f1853d0a8613bc13794b30d951eae3d58bb7896e3b7a3d5cc55140a38ac2d685a308e6014433984a70f5613bc365947f16891eae5db85471c56129c62a85e900a2130c70f87ab24aa099439e82d50e811eae4738d4b0f560c744354c5598aa38aaa75c7071e45489e2618e1e9a6b09a4137956f0c45315650285471b6634d447888ed0a6a31542fa4d358a8e36cc253846f140a01443398d3504de495491386131cba2d045a285d728ff11d45ac5227897a3c8c2a38db31a6a17bc33888f7094e489aa38c90f0e79489e48780510e7934d62a38db3094e11bc50280510ce617d447588351bbe495427786cb16822edc2a38db3094e01442fa8a0509e213bc4758ddf106211bc79686730e86140c00b8b450ac22a9c91382070c2a37c42eb80a916b234d472b52278ce238ee14982749bbf09ac29b86229b6717cc2f8826f11e2150a6cfc7ab1e451c0e1f38702978f0f9c9134a058a8e1a6c5024bb7897a3c8a5d7ca050a8e19d49df8bb71b662ebc6cf4bb79bbe2f1c2af8bb69bbf))) (q (ReplayFast.packedGroup 6 0x2d8414581a10416239c2a38dc71bf2159c2af8bc31b5e047462944a3882219dc33980510dd259cc6e343c985261192145c20b0cea19dc339854727ce37dc14581e91b610a2e9f386750ce6386a0d0c20b122219cc0d086750a8e082c47288e700a21f5c33b8df7051612746d886bf1b9215845e2811d24aa4a4c472854717f217d20d0c1a10ba20f2410588e300a21f5c0d0861f04d2239433b86730bea371a1e4c20b0a8e238c02887d70342187c130869483430144403820b00a222dc0d084110cee19cc6fc8dfd0d621afc6e3878707911046488820a8343082c02888b70fae1b1c36286b10d72239c47188e50a8e0a2c24e8ddf24aa13c493f93130bea1e440d0890d0caa365c39e9681082259cc6cd4411ad023c9c288853a8343014445b866f042600bc3eb87d90f9219dc0d08eaf1e1a39640af85c30b3a54540c4428ba592150a105c0510a8e082c9f3841105161f5c3e984a3269212742528d350be9129602886b10cea19c43398ded1b621ffcb2596810e2a367a251c05105161f5c20886710a8e592c29a8db2851710449f380510ce6151c25386e509420a2c252944b1b410a2e2a38051094e1284251828b08224f9c10586730c1a36cc24e88191b59129e2a38411094612a49f3820b0ce219cc2538b590b4636cc24e8576895311cc238846f1cc9129e4f1808f1a96397436584ef24aa17c447b44a3851610449f3820b00a219d433886730a8e2da46f68b670b9e36cc24e84a71b625a0425089e30d96128c47588312c6d128e2fa826f24aa1d9447b428b88224f9c33a867309460a2c24e8e26894312a4028428b882201442a3828b0fae36ca145c5470cea4f9c33984a316d22d9c20884a113c6150c137853700a252cc14585731b91128602886750ce6151c37284a109a636c229bd3e70ce619d42518b6716d2104402885470a7214dc9a4853d0fae278a29bd3e7094619d410586731bda014440393e7094614e4339867516ce2da44f185368a7319d433984a51b9114de33984a327ce19d4208849d1b62151ca0e44a388224f9c10580510ce6151c251861d1dce1f5c2d185e9093a2d646d685370bd6495229bc0510f4a4064254c6e52d01128e20893e7041601443388673094609ac29c964b0bd623ac41c861f0b462d642e58dc0894713bc20893e700a219cc2a384a9094623ac47687d5110a150c24e85370d6a2d143c785a88a6f11c402886730d960a2c37285a90a6d128e9f3820b0ce615b425185731b8115b63388051082215b42a384a927ce082c339828b09462d622b6c7d70c3e09a46ff964a894710449f380510ce219cc2a385a30c3e09a46ff964b0a86127425186e90dca15cc29bd6811b41128e20885470a86127425484ef08e24f9c33985770d9510469f3820b00a219d433b86730a8e37dc5b08b5f1bd610442518dfd1006221440989e3290213bc36585371c52150a29bc6730cee4f9c5b08b5f041637ac02884a31bfa204c40186751bee151c208888513c6520427786cb0ce214dcace84d31c55128e9f386770ce637e444a8dc70ace2f0c08e84a327ce19cc33b84111b8e225433a8df700a213bc9ec857288234f9c33b8673041637ac33a8df71b8e195c6fe80510c4a2d7c5b087e711b2234c6fc87790abe159c4528daf17862a1408e8a73094613bc5da8cc9082255cc3ff880d105e278c6cb85a888232374469872310a60f848ce43c98ef23c9a108c211112210e212ec411051e11a2105c20b27ce19dc3398d4684ab1c1c6f4420b8a8e082c132826f023a0f2412a92610cea19cc5e28e0304ba4ed46d8425d90624ae212ac5470ce619d4028820b079215b42fb8db1093a049c6b4811d178a0994135867104aa4dec6d99497242e35f46578e8d185e0afc0578ccc84ab16ec02887e711ba19d412a825d11a619cc60c86171afa0f9c09c842e8c2f1f9c63b87e325320f841f9842f00fa33322fbc3c9041615b433a8673281515b610582650f3d0f2610582650a8e49841e4453b9b4e35c46048c570cba36921e4c20b0ce2014429d964b023a19cc2a385eb0be214f4238856d1cde0f246a5456d841614ec2f585f70a8e17c429e860d09de20e402886730ba215b437284d28b97172c02845f78a76151c10585eb1b6617c647585e91bbd17ae08e826f0ce2151c47b85eb08de129c29b849d0ce639bc72e84a52b0636822f5c5f90c2e14f229dc20b04de23c429d85f68b970a2c2b945af8d6a1b1c40d45ad9712159c66745a98ce2143c47b86130a223cca251c54724aa14442528bdf094512f6372881a89531ea4253854289431304724420b80a219d433b86730a8e082c2d488f10f4a1eb425087c90fb21f5c6d985f5093a14d413192611b6238042af8eed1e1a3abc0b285a1141e27b4276864f1d3a3b3471e44a191e2123c2dd895d093a12a429a8051094212f44f145a98416151c2a1849d175d128633a86730a8e005c59f8b67244e4efc930829101650a2e23886e9140d082e02886710a8e0a2c92a854308e213bc24e84a70792082cb2586cb0ce6151c23a869b1681082e2a38543094e127492a84710ce2082c33984a08adb11c43eb860d0d961a4c5a243c980a21ba479386e50a225a046d187b91e450a2e02886730a8e0f2414586e90dca15b430685350d262edc2698da10ae71444504428b80a2151c1e487d711e2) (q (ReplayFast.packedGroup 6 0x432c8a08397086a457c20a8d0c90971404284902289e74744289901a842f009401186d3099a12d4033846f0342033c10b86f90e56292c4ca89a109e6522489e44f38a0239548a04217899a073c2808507222e47c4865830d269d073e8f190c5221e05763768c5282b71e1c26684cf096a019c23784f3054e47bc86c8049072e0e3c1ca920d235e423442586dd108a01042e68481139a275c926925312a624fc0ad83e7039e0734683802d02ba085c39385010342477a10bc0bd099e019c23785f1205e068466691de82bb085c0ae81889a0f05dc1bd85dd1af533367908f23017a033c666914a82b7010424089cd24a649347908f2326ae0614006815902b6057410d821d005a40bc06880cf23be452c2808ccd8eae13a419983310f421072657c0ad297513ce2679167099e12d42798caf199a1b743e6908d008217340af92b109020f9c9ac4ccda1b248341d491ae995f43641d391ae89e710fc6578ccd09e60f240238067182602c2638c137205d13ce21f83b1054232bc0238787099a133c033846f061a0adc0638c7107ae0f6413792350e1e20dc2794ccd995e133c1d690d8999310fc6284caf887e1e1c26684cf00ce0ecc1d782a100921bb462985ef18e310fc8918c69877a314220ec41d06620d2498c4c57882a535c1994c55aab60cf4069835a98a3597423384652652238c1308c51087235b42208d808bdf11bc1eb83d904de48d4478870f0fa613ce2f786cb09e64952629c049061a040a617d2190d9530961dd8fcf068a0da2610c2f7182b1b8473c4c0985ee565a5e1c30d2461271e7b69231276e4a649c54787899a133c6048787151612d44e386eb108247bca4c871f075a0e5c1d4907b22be46940af8c15204608745e191ed117630842848d9723a130865e191ed1176010423f89d712a6062460cc5bb27252f0e02085190b92263423f4787896a133c2668c09138e1e1c54587c317861f0c3758c15205e04dc08180ad172d30569a78be9a7321e325e1c7270a024d3c8ef875d2b35271e5458be9178a2f0c4e387c32b2e1b84021850f0a02489490291df12fa1d746fa89d523fa12042e0920d11764f624e3cbc517d22a2c42091ef29321c7cacb8f09008625f44bd89d5138e12042dd9393112a22ec45e91ed234a19242224bc3978a2fa454588411786408ca4c9597289214642dd9393117647b23c3cc09008a011c0248be905ee1e1a604d17f0f86462a5f4d0cb0f8643623c3ca8b0f0e2f0e3e1902f176b144cacb4787976a526435f86b1100a1e1a1a7d23107e23db404b83450d3612d45db8bc5199e2f0c8659023069e47ba5e2c30505ee43625e1cb8b0aca04dcacb8fdc976f3ffc8c5834f21692ed642090cb20f645fca2494990b76172499091ec975f0fc41478dd118252e260d88fa518512db6418886e96d3046c1ad44e18a9a13825b3c1bb2bad06169aa818481032d9c0408b8301062dea040c08100fe2f6a5b3cc87172a01f45f84b5f907a30925acc60d0fc5187e30f938a96a31bb408146138eca184c27e4b4f8a5601c25a3d501276e13e25a2c0d50a5e13e227bc61309ed2d0616e933100d20d6259fc52b095d2cf6166835a9673208caaf4b37881a304a578c783247e4c3a55fc1f9088208a2553c63928f50976487825c86d70c041b54aa1873e3aea542c6e30f0d28a620a94d2941f131476a42c5925a0a6c3e6815f12e6244c1628e2c9413248c1098100940f1ae43588742940b111c5ce48278fba0e120f8c9b90c8a21ec0fc943b0882328c64f926503e2209c4148a9493d71bac19445ef8bde12ca48dc5bd0dc254c246fc0472cd1237622d81af12dd0bd617882f510b123664458d0691a715949e348a585261d1a448c8fd294522261f8846490a7112c2354839888e20d6200846490270cec0698ebc901b52c41e54803880a202c43647ff87fa20cc43747ed91f60afc6a947eb82ca597a3f2c5130a3647da3ead039109a40ea3e7cfc104e91ad635e86b50e791eae2d783b08ba314442e845f5891e17d413a816d17c51bbe26085130ddd1ea636c86d30dba484a3cfc5130a36433a393d1ef0a2640ba381c6e30d2a1e1a377ce5101dd1b1e8c385c320c51b0e28892d88d2b1adc357873e8d271aec359873e8cab1af435a873e8ca71b0c35a87868c9f1adc357873c8c3f49fc918461da92e3db43e0461986f60f5a30bd43f048d17de05781ec8be300e410e80f08bd71be439545d194f6144c28790368b97423c2e191fe84a3240c39383e5057e44243e78a7104a2437a2e2c80b0e0516a63a787828b3f316c6e286451b81160e35386a50b061ca43f487eb2c4d160e3538a49148e2754965847b0fda1dea2bbc04f25cd15ce14e80c1122515b62b18d368ac319ec34085828a771404afb95a88a731b7c78d95fa8a6f22ec45e900c8a6b47342e091c4895705842e287cb0b3d12a6b099224894f1b3c17d87bb0a591296322827d17d1128e40687ff0d95128614994be882309f46f9428b88024c0a107c3932531082e38384aa80a3151c34d805083d319e43398d3680a319e433980511a6d070610781c083430114b3f408f872e10e2028c08f09420144374820b0946151c0f484110ce659cc6d0408f84162394251848f0a8e07a4208828b0342239c339808f0aee1b2c2779255023a560c6db44a3894619dc208867316be) (ReplayFast.packedGroup 6 0x182c280959b0f1f1d748bd45258da611fc23d803d0082418c29283ad231d0d3e01284b50dde0d3c1df472788a24ca21a7c0250f0e1334267806705c2105c0588045069d1bbe26684cf096a019c237917f0be21404a5d9657034245ea305d17f0a2246322f8d17f231642d47ff82fb176917be08e811709f514de96290f68a5b032c92a45258b82171c8318fff230e57f48c444f38dba1b4c8cb44458f9a0dda20dd18b0dc2010c9128977248a11bc395917f02621be428090f722f60a8c91880d10eba48d420d441d8da61be4aee441b88de0a8c3898c2f2461105e1ba909b05de42da1dfd59721690dd617d90f886d30b1c288918305de43d2163d19505de43ea0e6d5990201029e4728cf6804b133426784b5004a302461085bb014e0b1c4208727039a074c361884d06ea144c1b491ec86eb40cc818853727250da6420949923e222fc9c942c7814e12d40128c0905ee1e1c1b480af01562bd41634369804a0bdc02186e1244a25e44ce878706d204ac1b64369808a029c25a80251812133c03380b12a3e0b1e266806708de52ec0d0836925660b1a1b4c78d066647441a8c51123c10cce280850723e10b1e8d285012341085e42584f283a7143c8a441cda34a144c805415ba3de17ac88b41598d36333a053c787004a0bdc02186e1244a25e44ce836d025614b41a2843f096a30842dd82a9099e019c2378f6f015e029ca8f83211f9e056419993291401056621f83af06f210fcb2e932903a500960ac81cd02b60b1c37c90a105462134012903f008e057421f83050f0e019c2378369068a3f3c10b8333982e23942334217839a056c42690dd004a40fc1cc90af058e1be485084cd0f0e0c140ae815906d20d147e783bb0d4a4a6492c90d302ca0dd44d489d52716031c151843f0da612d4033846f0046085c090847f24aa00f40d08fdc82b307340ad82c70df2428437986a50d46213486e8025207e0e64857815d109e211c3698999133e24b44ea815906ea0efc1dd83331f9d05660e6815b058e1be485082a3004a40fc023884d02ba10fc36984b500ce11bc002815908fe085c01643339332282c49682a31ce639d426690cb096a019c242846f06ee106420b8415147e29048558a1713920d44a018333218a036c46f90d30b3a16849a1860a8667267c4ea899924a639cc73b8e750a0211fc001803d09d23f742928a4504ee097a163c15b109a073486e8025207e0e6418286d30f0e12d43958a43149624b44d082c7184a42bc1b483451f9e4a6492c87eb21a50b1e0ad83050f0e1b4c25a872b14922754521923b039a213486e8025207e0e64857804702ba10fc23790a1077a37bc66482cb21560f5c00082a5246a085c23f41cd82b62134012815d087e1e1c2668067054201240e683ad0dda0e5c62985ef20be31a482341cd82b6213401283050da61e1c26684cf096a4244a4c839522d60b1c90786eb18a6449c37c83bd0e56290c91d82cb00160732163c6d30a22073c23f803d20660b1c3958a4b148e268496583691b0e4b841a287491d9a453a163c6f9224e0c3464a41cf939e274492292cb2bca1caa0aec15d039e42441d391b2839f0eb41d4906882bb437485d83ab207d00960ad884f109a211c18286d30f0e133425a8041004a05748658e7521ba42ec1c990af02be073c86d851125ea27344e789d1125a4914965872b0d461a94379877b06ea0ddc43d8ca307ce29fc9ab85c9114d073e0af884d21ba432c02083050da6210445e81cf08fe27344e7892d248a1cac352837507ce30649ab41cf8a025354862415d909a05741cb838f23650576020884d060a1b4c3c384cd099e12d40ae916b2932057c0e792f5039a483a0e7c4b5139a273c49692450e561a9437c8375224e0eec5e141cda2d60c1425a86eb18a6449c37c83bd0e56290c91d892d1bde0b1c1b9914f068a104ca0f415d80820c1436984cd096a0ea43769157234a314c0af91050df20ef43958a43149248ec49689d51bde0b1c1b992f5226a0d14209941f236100960ad83050f0e12d4033846f087e00940e6815d008a0a8401681cf02b205e442686d3072e05dc90085c326ae0f9c68341cf88de019c1508049005a05e41d986ed195e040a0e6c0670f0e056c182802502ba0a840248179099a133c0e686ed072e314c2f781cf043a0ccc9b341cf80ce13343c3815b060a00940ae84cf039a0e5c15080490dda314c2f7846f005a056425a81ce866731a47fd41cf872e1bb402086d3108231441f39357030616ec2e1894d1296271492284450e56225437c881b0fae447a0e6c041109a1b4ca4c81cd2065057602081790da6133486583af02ba3f740e6c137043a1bba0aec2a700821b4c25a806708de0114016815902ee0dec86985c30902275c4e78953248a062439582130df2428491880ad01f50096020817902b6213c4268847060a1b4c3c384b500ce11bc05e8023004a085c23f89cd13ae273c9268927127e268492285f10e561a8c37c86f302ba068406780cd039e2654028878f1ce642ac8508333184a0db420d83eb0276073420e478f8f1e0e5c8a7912713460c341a28f6c8f1f0ecc3768c5321da439c20a833282bb40cc7ee815d1fd1085e0ad884d060a1e1c26682170d86212c27980db01b226542878513205a40c48198fdd11761d74376878e932b1e1c26684cf2932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10be1fd8efc86730ce43d393d482ef33142ac8cce82b3133c2668a8b0052277c06a801500ce056405780ab1339056601489df01de13345da8159099a00a44ef80ef176a2f9c5248177194e0f842428073085e292c665442f8052277c07784cd176a05dc03380d51936127466287a117ce292400a80b100e610bc2028cd4885f19cc5f38ca7035e116c1f08903104a076421794c912aa256466b8a3d145e22643444bb5880200a2525c82b03623e94a01417780520fe401489df01aa05dc07783e1099a12140398be7199629241fb8b8919a905de5af817724fd2926140815893bf0c447b6482d84ca239c1ac48098a0e45e23ffca4f06ad14b6033846f005a068429647fda1a6170c81f45838fae16da2a0c7fd10121b2a014c927099a133c033802906421c4c432858310da0b5448782650ffe21bc7e788f1106220b42a08359101e4d422c1c4cf099a00944ef4173a33e482a014c17300ce11bc2c180d5002a008c01480b1051e06e43f2c18f03d517ae48787fe8b073db41a28173124e133c03385eb11ca11b41478583016117ae033923102e617ac0098baf016117ae7b6834502e6249c26785eb0b0701142c18bb7178a32522f5c0670e2621949188f6d054611bc058802d246a0a3c9d081ea82e7133434d846f014202b4149919d11ca239c474890b121e17ac1518f6d2462046c97f93d52b3205cc3f245eb8142249c26684cf08de03bc06a80230052503c54580ad096a17ac66a8ccf19ae329c140882507ce5474523cc152169290e13281ea924f249c01284cd099e290c233890f13bd290e1d4886d13bf2a2c6ad49278092019c18b892713392726a438a4e924f0c5c49383f1246127160ba87e502a5249e493899f82361e1a2d3c5a70bb9267620180b0924f0c5c7b680ef099a133c5458c948663242ca7b41cfa11e1734907416da0561704819400781aa133407784b52196001c0e7894c800f12d4198847f0082001c0b645eb815a02ac5f3416da1423f7481f86f9249e05b40b5872b068a0d1c86990af148642ac3e889730e923b320e7c1cf139e429492285ea866312d44e792450e561be485040d58662035436980ef099a133c25a8a8b124e056e86589df02b5249e26784cd15160cc406a86d301de12d449390db224a010c37c91e6924f1b4c07784b506d214440e790a11fba493c1a387e521550cc606a899d0662144496841cf8a221eec36981cf12990cc6266911701aa26743dd86d301de12d437c872b14862924926923b13aa0cc426684b522821f9481186c3124d267626691f1224a03543e1846f00ce0a84024802d0da603bc25a86f90e5629244ea894d20620684067899524ce493a4cac50123c125362898927807a11fa3f2c2a500ce11bc022967886630d1c3a7957900120cc206ac4cf01aa03bc26684b50dc2482c8f783698a2248da06ac4cd099e249c06a87e506d203440678a8b129a47dcad291d50a0e35924a6c0cf2246482c8a583470a2235923f2c06708de1f941508c2686d32a2c27986ed06d22eea06ac7e5124e1334267806708de0a84024802d01a6032c06a8cb71a5e3d1c66f492788de1e1c3f282a100924e223f2c4cf21b11e1e063835a8ddb0a4c0a94583899e133454544f38fca40e43f28511204d11ee530803d28d10da663891ee81df133c0778946858f0b1c17782fb21490b1e87082e3225503be3c384cf096a2534279858301de44ac17582c707420e8c1cd8389212e484c8db916f0082539a077c787099e13cc2c1894d05c2133425a8369124e1bb407791f90746460a077c5110f7e11ec4e689d713a224b44a9893f259603bc1d083a3071242648dc91710082057c0c4877f0f02110435383768ddb0bac89140efa32e45d437683ad20ca03bc96a9002924f0e6c1d4912d05d6465a1b4c4cf099a1e1c4a684f30b0612d4493802506d20bac88c85110f7e11ec4e989d114b64b2c3fb92dd0f9a441c1c790ee86d3460c914836908f6274c4e88a5b25961fdc96e87cd22ea0e3c8aa492787420e6c1c489270f7e144423d89d125964b749104927a35241fc8b088a100821f349cb87f88b071b6489587a905d60e8c16344f38da613343c382ef132a13cc18284cf129a12d42c18927008212044e689d713a224fc965899d133e43f488e910b0712144407790f325c2361ca528fef02be43ac35186a7222a03447c4499f80920b845a8499da1f60e8c89749958f861eec88d458385de488488b912511421444b12878089e70bbc1828787099a133c25a839b07520e9c01290f5208a13cc87e90fb24520da42c192c281df04dc10e80ee929b26544a6937d22460e8418290f6932b25348919127060a0e8c87b4927924e0c144ca90fd074241324cac3ad074641124a6c2eb05de252e4a5894d241a0e8c8c5494d8b9a42324a5c3a12315249e82483ad22591e1e17096190f0d213e337866b109718342ee4847a5d219aa3c3c4cf128d03ce1ad80f317bd1bbe3af8c548be3030c07645258dba4ac220dc2ef1fbd0d3e132835a804b00941a780a5015602bc267918b083604c417782fb21ee314c85a441b826212d408190b50dde565a1a7c0250f0e133426784b5069e0284056918b0262040c85a85f105f6565c20d860a869f00943c384cd099e12d4033834f00924d3405882e122fe462c87b86d30df21cac52489d50a4a) (ReplayFast.packedGroup 6 0x2b44228932908022b8c1b28b3a911306a44448ad11572277e22884032651222658a81a9153a2224564836515ad1e1e1e882dc836b0a2416a41a98f0e2a7413d88650d8a1acc36086bb08de11cc58b8b350cf2042c4ef8b151612116c7be8b250ab250a45158a37149223744928ab7035206d4a048b1f11ca17e2524c47108e607ec0fc8b211dca2c324efc9df1539279e109866a8f0f27149cc890b00421aec22983f108d60b74132878693bf2cac1b28adc938f098423448898512114444448b391662a724e2c4532cb922e623992050b7a47f2459c8b3117126764ce8b71120a2dd24cec90112062dba4cacaf316e22dbc5608b610e46594222ac28908aa4cda459d2fd0d66009c360801901fa22ca4b0c50723a522e6013801901f622e24aac5590ade2d4a3d7c3e70f5d00be220802e924f24043919546917322e435986c10f15233623884732a1d22e690a88b916920d9457348b991721acc360878b11992466485844b2b964ce2466d21527322d2a45cc6b30d822254459c789242a2c4a44cc8990c9619145ad489995a618f456a4893865655c2433c441193d21963d6846f08e2049c2a2485388e647ec2e09208900711bc23981bd0be51ffe103948c8fb7049c46647a1a44648ba35ec3fd08cd187e1fe883307b6098c94f45f58512114412545a785024a2c4b09016885f3f647f040258f7e55c2003c007004a10bc2a9c097017110be003846f1d3200942a99487024e4f843d69231276e10bc1fa90412636591a2a9c007004a019c25780712b0a1adc2a98357023e100caa48c12885f071c217927e8aa7521cac2835a8a5b22e445888f6885f0a3404e827502ea035cb1a441b901e21b2012c0251edd03ce3ed85b6804b001c012841b114a03cc0398485190e325464b8bdb0ad20a04296441b800e019c01280b70092106c7b68947000e019c012915b085e4f3c649442f800e22940398485190e325464b8c8119161c842a940f3800e019c01280b70092106c07940259eda009404e828d0836001c4a381030d5a100c6f483c9037a0e9c0f543fb87f64d8a128c82504a100964528c97000e321c012842f0afa324c012842f028e151c08e809d051a325448180071d32019c039848508de1c842d384c913ce28c43428625184617d456d943e8beb4a1c12445a784fa14b64828721032d10be012811d013a0a34003806708de054c21784b10d6e1af4385852d24aa06dc5379292885f0a34012811d02a610bc47288f124aa26dc9c88233279510be01280071d32019c23785a70d3632cc146811d037a054c7b1869b013a573c21745a7837a0a34012811d02a6027420d88a5000e3a64033846f1ec64c4c0ba802d15ea2b9457c8adf0e42569a012c007095a019c257870f004a34ec1358e99037a027414685f5080607aa012c067000e12bc38784ad2b0a34ec74c846f004a027414681bd262605d40168f6327e50096146891126021a5c01288b311ed154e2a9942d281900960de809d051a23dc4db8a6f1126009448c44a78bde32da217c02d02ea4c4a20dc8a5000e1d1220bccdf19120d8469743758c8a09f49f5436986ea57d420b40f39eda251a06ac0d505c6106a06acfeb05f63f52012c9b711ee08344494007800e03542678802800f03540128007099e243c1b4842f1ede4ecc07992e31062219c0ce93d8885f0354133874686d3229406a419d8eb21d6c47b40ef835e0f9c60840d5804a03bc64a80d5263e001a06acf6f004a001c06a890b018e0d6c1ab826510a61bba06ac02501de32640129487099a1a6c077848501aa2e345e08cc719a21e64085828328be190465f40d5804a019c0ce83f101a906761b48025290e133434d80ef000e019c039848508de031c07983570fc2041408f875f0f121ba421780a5291e06745c18c9319163234141856f0f32555a0cec19d0b4d10be5ed8c9319163c14641434f869e11aa1e6c26304de50c42354369804a521c0038067276612ca06ad4870f824db4259835b0e1e51b2012c42f094e0da49188f6d01aa1c4c00384cf08de4d349ae83f1004a0f34aad89c7072621b4a4a43cd87e20a8c1e68465075e1ba4132837d0411129e91883f101aa48c41bc842f26ba4d3422383ae885f0c44918436980ce48c406a801301620c461fa8baf051e23942364209a6461b2c3af835881ab11bc03384cd05461c4c43280a1015a48c47b6811b02b20354149919d25fe239c9e493d524b6271430f4159a87e0a1c13a815301ea48d209dc90710dd035600380ad1eda046c033871310ca42e406a8023018e4f54aad82091c7503560568f6d0142019c15184cd08de00b4063959925fd00be47f8645180d001e0ac8097099a133c545800680532e8c7cb8d54800f00bc01483e1099a1214039800701de1c4c77e80d502761a6c1fd83fd17763554a608bff0ab22e2469c849d1a9104ee09d8bba81ab00bc2668ba30d3615946aa40078052001c1888c94800f00bc0ac84cf124e3ecc25a80d500460da486c800702b6144428090c886d348dc011815b06d226520add487201e1ffa017c029099e249c7d984cd096a00bc17083111516056a017c4cd099e00bc54584a6805f00a4033802f002a02c4389842e894f03bc64a402f80ce1e84058802f02b20d1449384cd099e47c486584a723dd1186218846111ed1e8606a87130052)) (q (ReplayFast.packedGroup 6 0x22e44fd4a4b833e176245cc5f308e21b8402184b923be141424182f7194117ce237847108e646f48e291c90a0a1b8402185bd05fe54ca243c343091e0c4c237847108e6078c2ec8a19090e46f48e285050b7a2d0a243c46f08e60c4c0ef85f303c617642438865897222e2243c0a915d62d542438b4d10ca4e144a34a19862602a425a86b30d76102c3a149fb896a1acc35d846f0e8250121a1c48f096a0c4c237847121ae471c8ee8043096e12e48f69205068604ac0a38693205a030c4cec0ed127a25f4a6f434380861b8423791c70626008401386c1003202cc05a82e1063a0c549129189224225d402f8701095248ec1a2926305960d0c1de9165085a304a1c5c38b18d91a4e349962292ab23fc4fd48e1862611cc8c381e32109142e34f850b21ae1bde36e86f721b921a6013801927dd214e857839921b91bde36c86d321b6436445d8a848bf311c423991db0b8641c2247c31300560084013801908de11c458786f709a2123c86290bf2196148c58b88650bf22c0c54e83631655123e013802b0042006458786c50d661b0435d847108e65124a6f897d13aa56a4247821701fa31e42fc869b162e2c942a591ed23d609042e1907a8def009c015802100322c3c189846f08e2134c37b91bd217e472417d95971db61424809438b8a0e0e2a37bc0270056008400c8b0f08de134c42986e10ded214e23890c50626009c5898edb10a51bde013802b00420064587846f09a60c4c23894df12fa25dc4ea92452b523b6c39582fb0ded1cae8ef8509205d1bde35986c108e21bdc39587bb0f1631b21afc44f18e50c4e1af8313005600840138019161d214e2848fdc8d27141428c901a8baf23fc47043ed8b8605b41d58fcc8717146c80d431388e611bc1c584bb238a0c4c7b4835f0d661aec3a0958d063245dc1f6919b0bae07b483781d10b862aec1d485dc8baf0e2c25d846f06be3da4ac683130d661aec3a0831907da0e9c8cd43ed887e0e56487846687170c4c1c582e1270d0e2e2378f9f06263da4239838b061e0e549c28c7710ca2bb42438ae887170c4c1c5846f1f3e3dcc3d0898708de3da4359835f0d761d0418c8f8710a65632189c31308de1a4c9dd431388de3da41af86b30d760fb4189874087db11bc9dd86e10bae0e2c7b4835f0d661aec4348f8705ee48944bd89b507da210439e48b38e9a141c3bf486988de4eec37085d707163da41af84bb05f245dc912958d12f6214e42089b507d90e2e1dd846f00421aec434838b077611bc7b4839510a60c649c3485388de214c25d915d22ee0ef488648539f063e1c1de8f72872b008435d830f05b90e2e1dd86c5005611bc2388473070a3b9442984bb1f5e3e8c1c593bb071e0e5c1c4839526a63d645ab85fd26361c9cb2e866925110e2e238885309763e8c2398faf08de3da41af86bb008622cc1c6838b1f763d643e594e11a36141c420949327a522ce02186e108e6214c25d8faf08de3da43608f8705ee48944bd8a5b11660e641c88fbb1f2617043e595fb1502225454293d29167010c370885309763e1c17b922512fa27544a882a908e23e8c2398faf077600ac36283851dca11bc7ad85c302c2120c0c485050a0e084c94493d3263658a43354853877611bc01086bb10a621a69dd869303520b7a429c46f1f3e11cc1cb8389072a4d4c29a917703da41bc0e88aba8d2711bc7b4835f0d661aec15487412b1a102418f45d7806e010c7b543cd8db2570a1afc35f079a0b8423784d90d2606a445285d68c7749ac17188688baf2aac1b08a9e86bf0f341af8954879b2cac0d483cd06c62c0a1e6d58108de136456e8b2b079a1cec38a85470bae18ec2bc857f26362ab44598aa307c21e6450c463b8d8a1acc36086bb1649175e25a8b2b16261ddc237847108e6141c7d191db237a015c01b93bd011217042e182af23c641c44bb9225075a4312247c47108e614142de91da879b2c4c23784d915ba1cec5988b2b15ba56042a38471079a29dc519960f1fea3fccaef827d0c4a18a4247940915622b1c9f28abc891f11c423988e31216186c5b543cd879a2074411848f163d0f36595890508de136438a95810a8e11cc42c885107c21f9c1e6960f1fea3fcc13b86250c7611b42eb890b16b90f3623784d90e2a2cac48288510fce21643418473133a16ec31d885326fe29241e6866725fa19921e6c5bb07c211bc26c802b0d820064239850728fa2a141e692332616069a524c47108e617048ed499d88de136438a8b2b120a21444ce8a3114be141c23784d90e2a2cac48295810a8e1f1c3cd8954933b2cac23784b508e23e8c8de80570dba4ef44cac36312ab06a458148b3903a208c2478aa4911323ac471886a8f431c04a544603a6fe42442e192008bf311bc238857b25ed0f3623884731dd106a604b88b303520f34444444988921e821e6ca49159e2a7431284512c9206bc13f81cb08b60eec43280210d7611bc238847326024ca4917899d07c2100447288e311ce0b74a7d83cd06b617e408289950ce625543458a2b13ea24943018af715b22dd2301c36515d22bb45778afb27c6180c6374a49953a2b3c22889df158a4ca42008365156522260d48a9d111221942378473149231dc58a83f114962b5c57b8b632c9211449b9807d03622dd498188f907d22dbc4aa8c7c94970d943938ac89493) (q (ReplayFast.packedGroup 6 0xb8405a812b13390fb60618509007a123c25a831300420064155897d127a03b409580b5080e006424784b500420c4c09580b5001a11bca028315090d06ce831831d211900ae01e800d091e12d41898021003211bc23891bd22ee1424061802b01da04ac0598407016900ae23790bf0dc200348bb8473238a11c48de803d091e12d41898021003224fc49e89d712fa491c155906f05c259f2006c1a7091e12d41898021003211bc00680b3016e04ac17081b308f242fc3708043055625f449e89d500560fb4809402b88e611bc8e283130056051c8df8501090616ec2e1906f0482256a23cc3130032123c25a8021001a02dc1f7831505c2009c36084b708f2122488b90cb00be1c04370804309520d141a3833f228111e623c81b3891e12d4006802100320c4c05983e1036610fc1e444898626123c25a8021003200340598147016e0fbc18a82e1004e1b047ee8fe90dc2010c02f870109520d1419f944488f30c4c00c848f096a008400680b707de0c5417080b30256069c3608473007a142406180ed127224fc49e923b13ae25f415590d321421bdc92387a12a8240fc1de85c110a50fbe1898019091e12d401080b705c202cc095846f08e206a43708043244a25f449e83ef096e12e4b0491df028e595439585f087df11bc24781a9008604ac1898471237a47242609609028e59541f6c5090be10a66b048227896e13048e441a9a17e12e486c417d88de11cc29a84b923fa1704906400d87c20b2c0d9800d08f21a840d981a708e6010c17b922512ea25f449e89d502fa22540d48227117e230490787cb23fd089e8d691b10f9622ec8d9417d8d42123c360846f08e605f48cd91ad09721f2c3e891af2366455c11384830b860e6483442278a0e2a148d8417d8d42069c247817d09065504294417da4a61aa435381a70c4a123c1898027003211bc2398475044e471425b91eb068640ac06184e909d603c4076848b03f621f4304827b122628940be936a844f11d43538313004e006423784730f96170c2c984eb01860fb41a18227096e138c29a4227a3e60eac83d41b3834e123c1898027003211bc238847323b646f486291a1096e12e4370804305ee47448ef9225068625f44ea81b3044e120c52485f90756478a113c6c108e215520d9c043112a22fc8f185c10a7100361f082cb091e12d4237800d091206cc1f7803d05321b8417b922512ea25f49298973127a275411341b3834e123c27286e1008606ca272c313004e006423790bf21763f7425b8343219506ce44a81a7091e06cc46084e529b24b340d444e588de472c25b84e48353141ca6c848314ae06a44bf82f7244913961898027003247c41a190308367123c189802108de42ec8cd900b05320bdc25b84b9244a46948d78975036625cc18a87012209122600685a107c20b2c0d3848f06260084237847905321b8402182f7244a25d44be925312e624f44ea82270912466c80584b709721c048d291af220a0c540d9448988de11cc2948483091212dc8e285350b86138e1d5906e891314a427184b909121bec24686ff09c914a618980270d82006423784710a520d0cb2a8555950a0e2a294c027003211c42f1821689cb0c4c013801908e6120c2dd84e50bf619d41f68245068619a48f58eff0c6a200c2e086012a962d921f6c47307da40aa271c313004e00642379013068646fa113c1a70c4a123c23784730a12030c07880ed09d613a413d8555025a07ec244879d0a5247144fb9247044d11e624784b508de0fbe85f84b908f243621a1c24510e106a623990d30b8617040ae400d87c20b2c0d386b30e9a1d5c00690bb21b6544c855400d834e0f84165874d0eae00343598473235a47fca899146801b0bdc021869f244a25ec4da897514161d443a9874d034e189424784b50686003423a84e30b3219dc0d4400d801a0bdc021869f244a25ec4da897524a61d443a9874d034e189424784b529c21654273867903510d0e24780430d3e0bdc9128975141612d40d386250e9a1d4c3a8897b136a11dc0d4c1cb068616841f082cb00421acc35d81a907de0faca90828f104a0eec2368a5905be242c534873d11520c8457e45a187c223e49a044878042006409580b5064211e6a90958c88ef19dc33a85a08687116c1f542cb887e304a0d3c019091e12d40108313034e02d417080b3068611bc2398487268616f42e385c908ee11e48e29201210a238491284b912ea47f491d8315223e017c38082cb077a0e648b144878032123c25a80210626069c05a82e1068611c4239848723b6434c282850a890f006424784b500420c4c0d380b505c20d0c013846f08e2121c8de90c5096e1b8402191d1244a25f44ea891b1db6406a243c48f034e121c1a1450b8dc254d2243c4b50042006418980b30bfa186c2398a4a834f0d0c24783130d8211bc23884730256069c86290d3217e4d0c2f984b72196051c7ee803d018603b449c893f24a6275c2859530834f0d0c2478487034d186e238847316ae2334a4687ff0c362d7413088e30d2e22620d3c313003212d401080b705c204ac015846f08e61b84021922512fa27542f984830b7616f42e491c5210a12dc0d391eb0426051ca56902a8be70c4c23886930a0a143c0a391d0890f0d0c24784b506261acc35d80a9090e1d0418980a913f617cc43283130152) (ReplayFast.packedGroup 6 0x18be33d867d0c6631ac630862f18e918ce33d867d0c6618dc6e0420f873e083a0dfd029059a216c15a82b7037e22644ca45ff87e217fc6a883db11c61caa52bc04528ad203e39d9558811f0ea40474801901e20043654a4b8f9a1b5c450874f0ff22994926892d18ad16760b085c30b39227e36e85c70a2e227c955930c94931a5c54d836316510f66418886a80df01bc90e433f9216205c22988c681b7036c3b4833e840b08141bc886907b10496092802c87eb0fd49e64a45850653e2512d4c5029928662ad95f093f71444acb40018002002c0c349f780860bf4894802093c73ee426191f0938f1b743fb92c314d6157ca66499d8e120a8c372886124e2592c385c7670d9505f6384831502f908263859638801b00341044159801a05622a0c00d0a812656006948e91bf003446f44a3801a128a0d0c00d034125ee0068e5c8a07003428141c1801a070230bc00d0c2d24ae0069634835b00340d6482f801a20ba48dc00d281d2386006954291b700344f148cd801a562245cc00d17c522ae0068c16831b00340c648a9801a291244cc00d26452206006932490fb00349774873801a24aa438c00d110121a60069234837300340dc4791801a1e42016c00d00591b2e00686ca90a31c842af87c711b62142432cf291e063bbc3df90a890c7296c93a8d8e90ab0a84151894690a7253401e93c280b3057c3e680588ea309f43a845d784fa175a37fc9030dfd009e36c80268ba3151c2e846bd92022ce230cc90f0d7906fe0df8618906b033c218405180a23c1a401c0511e011ffe00683450d2e4e22007c675001d1f8622d95e88f570f8ca4d479d88822a223a9c27d26dd1d4647f94008e5b09e467946ff87ce42f20d5c29f03551bde2a8921a8d3f09e49ed46998f322972324c641115518de32486368be709e494545af87ce2f321ecc8eb07bd0b2eaef83e70be628ba148c2910d31006600c869725f64e64ad1425d80a23b2a00cc2a7054a0f645948019166623f4165843710e60972165cb29166623f400c83d9161621ec12ec69715b60afc3cd845d054609741658655165e2ad439188251b863a44a4840198d2e2ca41ec80190b5e0d845704019960e1a5c594879b07b2117415382a316be0fec56d8b33156a2c2c58e88fd10f619dc00c8b2f104628fc539872307d23a8a00cc2a7054600622d7c2a705460a9421b843511d6407a1ecc3d9052620d21ecc5af0dee0f6458345af8dfe0a9c150872d04ba0b2c1d783b102f21f9c2d78aa915862dcc13f81af07ce23ec67c45af8e5a0a8415383b1075e09742d781a302f20b2c98186ff165e2b3455a8b230d3e19140d783e724911cb620086f68dff2abc37f8b7687b30a9c15183f907af0f641eb88e50e57098c23446ff86c61a5a37dc40f07291bdead1869680330ff400c43fb854e0a8c1fd46c991fe1a32362c28f266d1b0617890a084bb592412e42cb854e0a84201932f05961eaa12ec2a70542101412e83af0762204469246bb91ce511a359c35511ce1aa6132846c8d3f2a6c2b78b228d2f2c0431ac0c70fc10d9e1ec83d711ca0d9a30dc19f0769182613e928a8c0309e43648bdc8bff23ac4728447138e10e22fcc903221117ce41281af12b226bc53981d7202e21540bc8c648bc71c2418a933e8b43010436e8d8c8b2b10043934593848203449fc45558d463c4a29cc6f90daa0ba439645358ade158c5cb4529a012469c10f906689cb09f4321856501ce46ea271c6dd0901123e4878467071e187a245c7a129da0082244c82507ce17fa243c9010e422f1a23cc5c1210511ce1f0846c88e30a04a77446fa7521a221f7c2811a310fb608d8b3c868711049ba431384d207aa165c19f08060eba113d0d103dd06ce3709540834f0bdc17590a082fb13443a040218dc20ab200cc83307b10036006938702fa11c400c91a1001a0c4c36286b30d821aec18d831723be45ec1d491e310da21349d5401982fa0034238843f0032478c1d183c900410066237847102fa46f400c803d001a0c4c35986bb14921b740d38481096a12e48ef831b0e81069e0be8a4908e611c48ed87cb0032003418989d713a6254c52d951120e20e848bd94792aee477a0bec0190a122c4a015c41506ee48e49874027896e148c4a692a129e900660069387001a0c4c18d846f0032151c2698227162100661898019004202b45884021953a26545954019801a0c4c18b831b0042006423784b52caa0fbcb0480b30596009c8cd84b9235d009e0068313004e00641d4834325da05f458d400d8626008400c8473091e12d40d3800d00560fb417084790166072c24384b90912461c85a8fff10d2062c0d9448983960b84189846f08e60c740f181a923fa062c846448783960c4c2378473238a42fc8bb81e3031641ba23cc31308de0fbc18e847887db12d41898021003211bc05a83ef07da11e68bb8fff096e4a3a1f7c31308de59540a3829887db0c4c00c84b5004211e405b402b801a123c25a831300421acc35d801908de11c4239802b218a42d40d48509063a02dc3a181e310c61ff49a98b42805700f4006848f096a0c4c010801908e200ac05980b707de04ac170831d055645ec4be85090186506a015c48f005612e400684b50626008400c847107da477c8bd831d08f3286405a43ed891e00f425a83130042006428480c307da)))) (q (q (ReplayFast.packedGroup 6 0x55744e78a0313a6296c4e6925324a21b4c6bf81630366554c075950b0a463a0424b85570012002c02e805b25861fe427386310e4625542b844ad82c60b8425684a91cd512b6b0c813489533c9406185470082099caae89cf248a35fc0d98e4e8917030c28985112a4e553472243bd8cfa1a0479c95251df5058e0b181b30082099c23e92850b860b9e10f8f1f1e5e165c787426d81861404288867d0d0239fca928e6a84cf030c289863282c723a4133826d02c6163c797426d826a09b4abb816284e33a24a9e8e8282c7058c73b426d8366273c922826d1dc21b7406194351e4909b636e80c3026a551403388c70de2508479241b3818604d433f86810365058e06181350cfe1a040b181b3896a12dc2568ee082c700844be89d50dc2010406192f5129a565c0b18e450a02553477c41638d0219f410f8f1f2a4a030c60a95970b761734280952b1df503a618d934e8187087c78f848b1e5e147407486810cfe04d425a84ad1dc212e4792826d04e609c413381631d760c742458f2f0dba3c0c2b08e3f007a06cc1de8eef01861424aa089d7127e03b4173812b01710ef607486810cfe04d425a84ad1dc212e4792826d04e609c413381631d760c7433e84f9081657b20d9c0e90d0219fc09a84b5095a3b8425c8f2504da09cc138826702c63aec18e8d731e05058e2458f2f01d212d478185610d0219fc09a84ad1dc212e479288e911e60f844358d730dba38fc01e81350cfe19f4170831b062a39dc74780210e02017c0b184a912fa0ef41a389d51d623a7c975953d1e1e3bbc2e081b2891723a4133821f1e3e122c72d953b074a11a2245c21f1e3e165c78780e9096a3c0c2b08e3f04e609c4133826d0b8605844c58e770dc254147698aa1043e3c7c2cb8f0f0b8605844c58e770dc203a425a8f030ac238fca828ed3117e18dc340867f026a12b477084b91e4a0f84172848b1d1d18de370821f1e3e19ec33e89e724f1122e09a827111e6313c2f1416385ca122a074c13504e609c4133826d0c6e3c0c26684d11dc23c946bf86d302c63c3c07496050b8631744e689cf2476491448a80eb0b8a39dc1d18ebb05e64c9c1f387a0922b076479740e9826a087c78f8e5b01d238fc36ac1470b1b090407f41d98b821b4c62e89d713a6254c52d885a82c718dc09a8f0309a23c942668ee11c2201cc10f8f1f0cf619fc33e858d0b2e519ca9b8f2f1cb63ac402085cd18ba1b543e689cd13ae274c961892d12a6296c426800f2ba2248c12681af04f237dc0b181d890b717340208179043e3c7c33d867d0b1a4a0cafd85dd2ac91b5610f8f1f0b2e54dc79785251d6118de33d86812a7d17161748c148ac3158409a445780ca0c549f442e7843e3c7c138867b04ce23cc33e8cad0b8a19920a7c56f198504d60a784571e06216c7108a811cee1b8426a84852aa60b9cadf9597026a18ce3198e3e88af5464095885b1c422a0473b86e12b7e554c02b84568a3b17042e68f0f28ce396a0a7c85b1c422a0473b851d1e4a18dc7708057029e1b8499e812b08af0be448a414f8cf61a04781921f1e062a0473b8e2110b6147479286371dc209cc133814f0c6619f434092d308ae3662319c67d0d021404756451d8cf61a0431983010daa2454095851c90b7388442d84c51e492a8e26a8a9f8e0e1cfa54ec6b10e7d2a6e76795371d492a065408d9c951323643654a818736099c474846a94df1b7425d92b090b712d431b885b1dc12976a9b8e928227087c0898f1e932b146cacb48ef80460d02464d285139a24b40af87cd2ba21b74942847313a60f9c98448c78cfe1a04461c7070965216e25d8e208e574bac76e46398e121d0231bc67f0d02082a0c2c041030918c6020954e8c5f1b7cb0145578f961f342ab8e708c4f19fc33e8ea925d63baa2edc67f0cfa3acc9758f188b671fe435392948aaf54dc731451da43e16247814473a50a0104a7944578a463bba158cea91d56148c753424b834617d2124c01b0169087e10f82130c6e176c317421f843e092415881a30a3a19ec33e824b1b92374c3188dc08563092410f862511de23a433e868108ae068c46485b32a4a3c3c7368eee8497092c31e86271b99092e6e2862b1b7d092610f81790a3a19ec33e872b0c5e318463185570492067c5ea42498a3a19ec6308905056206c42398470843f1474312826704da092c124821f187111ce474826708e5087e1258e5b043e38fa31bc51d0cf619f431b8dd31b9218e463046379186319c3158c5e8497092c33e851d0c4a19ec136863710b6231c6e98dc90c7217d463048c78c4a092c31b885b0cfa1474461862504da231c31585f518bd231e13685f518cd230e31686451b99216e47788e90cfe19f49d788c28c6f18dc33e86811d5918de787851d0cfa55522edc8ef0c4a0cfa125c62511de23a43c6824b118e115c2fe824b0c4a19fc33e949d0b72176c31745578aae318c3168dca8c5f147433e862f0c6e18fcad7463798be189c62d45fd8d7e1ac43c5424b8f1a19f434092d30a3a189433f826704da1ba445e878b04961afca4e85b91cb618dc42d851d0bfa18b461c485b8a3a19f4695472b8a3a19ec33e86811b7236ec3168c588bfb147433d867d1b9231842fe82211d9d18de7648221187114762828eef2a4e1472319c05500ae554a28ec67d0d024b4c794851d1c7d) (q (ReplayFast.packedGroup 6 0x55dc436453b89de22348da854486f30de422385fe841b0cd4106942506b114e617c82fb1f8514b652482c10096063407d45278bd2183c308805d000258aa28ec06d00d2016a180c4c50602305225fc057061212fc0e88033011514560248b5089d315342b644e78dba4e7a256c5cd12464c1c27144a9845e016a24bc4970b7a171c8444497a10e42521e7c9031f5a49a407743bd87a20f3c1de80d781ae016a245c87b08821292156c2892871099e30f827104ce1c2a037c6db05590006000806e88fb0004a2b44618002295a22ac001133908260008208833b00040ce40f3800203ca1e1c0010a590ef6000846082b300040ac437f80021f3a1bec00110250bfe000882685cf0004b3d42c3800258da160c0011ec50ac6000921684eb00049dc42738002149a138c0012cb109b6000928684cf00043ee421f8002379a10cc001115105d6000817483b300049a541b380022a5a0b1c001267505860008a8c826b000442f4113800221f2075c00124e103a60008a828187000492f405d800223da02dc00104e9009e2068454801f20bc435400d800201bc2574009828e3b5a000c0090dc2030c0008513007a06cc851847e8003003471f85bb0002087c78f867b0cfa3c2c72d400d8186151c09a821f1e3e38fc00486e100860034a33800f1e4a52142e28c15189603ac17f89d314b6009c0f18eb51d863bcc28a4027801e3c9400480c30a8e52142e29553090a30541708e8f026a011426994dc801f030c09a86812202003c25b8ee0801f553477780c30a02444c004400d8002396a004c0011bb239da000c00f0b86003424594e11cee003c2e181b3001a122c0b086312a9a000410e8e3e800300041d48ed28003010400785c303660034245847d13ae25fcaa684df0012000409a83bd1c8e4a5cabb8e80801b0024797800f02c2170c00081b30082030c09a821f1e3e003428885130a023be471a80e9284609b4109898d18950036777800f0b8601040d9847d139a24b492880010dca1a0409a91010186151c1398ee12ad63a3c15185e30e12115c1dd87eb1d621f641cb800d10ca39da007c2e70013030c01380090a221404245800f0c4d009e36e81b30082173424089d314b6275c4a987e710b5002600486dd036601042e68481139a494c9288681026a0004880816305c2030c33e8027001e176c75395250dc6189c0ec956b00ba3a14152875f0e121b2c3e492c310824d7a007c6dd036601042e6848113a6296c4eb8953139a24b4000871502c604d4039867b0cfe19f43e6852502be1684716892306ee4b0c3fc845b29c609e447d800f24de1d446fb4027a4a649443408135000244040d980c30cfe19f4153836f25d6176c76e95250dc6189c0ec956b00ba3a2c3af85e30e120df436540098dba06cc02085cd090227349298681026a0004880867f0cfa009c02d8009053a1d3c08981d92a9a54a20ecc0c30a8e19fc33e862723ca0ac4291872a82271b740d980410b9a12044e98a5b139a24b4000871502c61f34292815f1c5a4b0c3fc897311f60b0c53e4009804e1b740d980410b9a12044e98a5b13ae254c4e6892d043e00243e6852502be248c1bb87f904f20dfa004c05b0dba06cc02085cd0902274c52d89cd24a64944340813500024404061805d2a7a189c3a681130ff21a94770852309d2002424b411380b6009c0d985cd043e3c7c4508a9b0226084c1228e2f0c61016e36e81b30082173424089d314b6275c4a989cd1416000438a8163026a01cc0b087cb250657ecb0288630b3a4b0c13c889b24dd009e36e81b30082173424089d712fe0004511805b03b2099c138889b0432009a138c6dd036601042e6848113a6296c00081350ff255dc2ab40278d0204d488080c311422a6c138953d0c4e009cabb8e6684e339841c78e9284cf0a6c36e81b30082173424089d314b6275c4a989cd125a058c06186710f9a14940af8e2d12460f0c1bb87f904f2116c16082152876214ca7f89be84331b740d980410b9a12044eb8953139a282c4e980010e2a058c09a807302c21f2c94196050b3a4b0c431821924dd076602d86dd036601042e6848113a6296c4eb8953139a24b43f38681026a000488080c310b63b8401382710bc60eecae886272a7a017652e8e9a80b71b740d980410b9a12044e892cb13ae24fc0b180c125c20d94076400182c6010406185471e4a1b4c133955d13ae274c4e8895314b64b2c00084df2a7a549c02e82f305d207643f385cd10b6016a0ecc6d3018612a40ec8ec11e7112a67258e950746398202ec0012a4e137c061854700823c94133955d13a24b2c36980eb00ba3ce472581d98f724b8202ecf252a1603acaa980012a4e54f406185470082099caae89d125961b4c0b181d900b7016c3918f2925c23a7a02dc0012a4e030c2a380411e4a099caae89cf248a1b4c6bf81b30e52271c3dc87cd0bb500067778f2502c6000417795528003016c000805d0186099c3408e5e80bb030c2a380411e4a099caae89cf248a27349288d7f02c606cc3dc87231cfe14e4aa980eb2a16148c79c8497138e0024353853a8003030c2a380411e4a099caae89cf1406275c4a989cd24a235fc0b181b3026a1f0c17795531d1e542c29184970aea000409581cb2699016e0b182e1026a12b4b0c84a91e4a058c1778e0f0186151c0208f2504ce) (ReplayFast.packedGroup 6 0x2fcc69683cf19e10df645c86ec83eb2b54281958e8193032456f8ad507e233c46988bf319be34bc0fa8c8881932b7c1cd80731ede0fc4223845f194a03242a38d730afe1a02064cca5000e2fe4376837d096a134c34a85ef01912b86a098da095bf025c56ecb9719120d946974ad786ca1c8c5bd8ba1079e2e4254ec6b915392af61358358956332c4076893b14cd1fb655e8405158d140e3f6850315620d8467e4ad599ba56d46434a199432308a55ed31f15792b4e60490ca95a3587cb0b4a1b978a286a55ecabd158f27143c64a19992632641ef8c8482ef444c865414fabe605dcaf98a19029d221e40495091216221c1a7402980520d945634acf974e2dec5c885a717412b3646d8542959322641ad4ac78ade324a562d0cd2b1d221e4858809110d2b0665e8b850ade32ea55ec3f10f1a114c9808b9719e234b46448d2f1a62594c5f9486b8dd222d44354a9180ca329408d8a90957742d450d8007280a565a139c27327a129f600a9344948734bc64487231a611a064a3958e8563115c1584631898218c21f9c4c30d0106fe1f981be8037032c00d46178032185a3a8c4cf0ea11c3e387925c895b0104256496b8b9a58ea440c6351101222e4458aba8a77240453e43d384fa4a6a106c7a50a75047e08f820c84ab133c12a42e792020f4a00dc01b05cd1d6622d896a84e71d6413948ab97a622aa064d113019114068bd850122fd202600993108d870114a5c80b08cb31b0c818851323e116862d08511101116868be85012309143e2878abc819342ac06490ca8adb0ccc86394490ada47720c7c18f148512de2d084b68b7317742ef86590b71092600982489357244c4e684808efb26ac3be450f8a1e2b0248dcbd312352b0e966877c9583461428b9180896f3ffc8bf8513096d2af68c9851123012aee1c0843683a7074c816851323d9167e3418c1f0b3d2ae62ec8175098d03ce0ba80f28b3f167c31e863f18cd2ade2a59452956b2f6c64b8c93202a320a25bd17f22ee42d425b95968ea3115c3e082548b3b0d2c677458f8296050c02d43df88821d4206cc0d909f10dee2c7859c81ef2fe40a983df022e0a9c1bd802c81eb03d407b802c95672ab469f41a7834e16823f6cd5717fa33ec6ac8d1d0fda3392558c251180256ec6af450399d623fc28146658c1e1992443c161110e556a17ccf8705f242d2281cce519b22fac66e80832b650dfe475850282df09a40b7837f076d2abe17e82e51ee52ab6b068fa09557070470a467f83b219fa26bcbe1197e32ec26b8cb8810b00d40424aa9818605d42ee42e980861be41748636954b269c222475798f62a5a291cf5f2235032685090bf218a1d5c0648523249655aa550c1b9005a030c0f54a9b80ae015487f4a97867a0cec357801302052a361c7839b07b52a2603889c094af09fc5c04a4384de290a4f7c39b13dd123e487839b25ce11b4223848f002609949bb94148c3f0e4430f49efaaee295a158c28f13de4c2c15844738b9a11ca543c2b1063d2a0e8608df09503240442c4a7d920623ec7044a5d8dba1b8436c90e485631c241584a57874e07b2511cf4b0976404a435c19d0f1517a637185e8831707440c5476b91e2239c43545038ed6140a0cac195005910f6445843c93f723ac4fd4a03833a1e220d6c0f5035927ee3b5883693cf4674485878c85830b0408041c9803607224e3d29927c1200600084b08f4f56f45f3451d8a3a0b5a386c1490282016a27fc3450d2e1d1c132835506b21c343d3880109fd1cae00d872a877b117c1de499d9f7213149054847908e00b24c6c13901dd1eae00384d285bb058c16e46098c121eac51744978b92125a4c5c4970b9a480a395c0110e55139612c84e492ab1734819494da63a3d2a48ac175266923de284907691e73f442838fc8895f0824257483b8dd6541a41bc83b106e1b2a474c97b038218821c2c6bf070922a695b88a8918f1d9402e48a98aca2efa447c6af29051bbe3778356911b1d7c36541c98046072243ed443202921a635792d48cf719ec26184b71f150fde9b483f726ed2196183863690c714ac960485faa5a062242dcf7b098a452a429cd4f205d10ee232846704ca50c215bc43b111e0ada413c827231920be5278cb68f9720bc804413b8f9623ac09d482f826e04cc7c747878dd631ca388c7110f0d044e0898788904f074484747dda2e61f747c94813a71613623eec1d120d11f3e02d886905611f2e405890711891f2619b82b68f43013454342b780320adc544472b803a24aa394d2fd01fd1c2e11e823500b51a061768501027200dc02a86808433033c10c93f88d03022476a892f0d3a531a338c6e30ebe19c210cc0cf036608dc03682188cff072402d467d850a26da338c78906a61c24338467ba33212ec7c746718e7a044e417811285f715142c342b380861b8417d84b9056518de36995dc83cb07940ef82c08c6707940ef805a8c631b4ca31894c8c4f473c07f4611a5f61e322ffd47108cd17c60228fe48bd34de439e416b82d600b22edc1b9258d1716b20874482df05bc0e4403b807617c20e2c8310389168685a82e321ed167685982e321e9165ea9087448b1f0bac17b909e8aeb1d3c578457189860be44fd452d809607740f082c10a5a03ec11781d88adb141428785c723b115860dd805a831f063c0cd87fe8aaf))) (q (ReplayFast.packedGroup 6 0x87caf540f581ee1d7c07a43099f0e462c8c68bd921ee015436c8a0e85e3574c17883091ee50bce8ac84c309823eda178c2f305e23eda184c30905e2448a234c7091681118602e8209107d053e372885d10c2202c50140f78e8a03dc0a7435d84d60d72061c0c312b508162238204889b1fec35087f4832b06940ca4367812e15ec30e84b286a3432c17e8fa8843f2abc10f433385ee3daa16dc7070e81087e3608f6a840b0a4c487846883e7236c29e41a7a10a16f4845416f8ba229ea0acc5670a9d044e62081f91a1503d6371872f022502c6a9c82da812b07ec303401f801202e400f8147028a456c0ec8095121e2a0c2354095801202e43a2801f22b6019c0a380452c3a57b4063892b05322b52004c01f012a1d1c00f8009012b05143614009803e13f407a8a9d0d86002437294c91035002600f86c3012a13f4004869527a2069c07a865525ae133c25a80450162031c20b869b2992390c952856d0cde3d5c0d6815908a205bc02d41a784d604fc23040b1816213f400f86550d2a4b5c02293a323563f941a08101012a04fc102821f089a06b40b740f5803e13e409f80b109fa002432a8a9d0d2a4b5c26793d101ea1b945648acd254a1a6c20b81a719162adc64941a783e60ccc1a840f5803e13e409f84fd099e002432a80951552068429f80b1008a00b48d580f50d2a4f4496b8073034e1a6c2a484170ab20f241c88367196a0f8c2d0455989fa007c00480b1008a195427c8095027e2aa401691ab096a133c96b869527a2068429f80f5034e1a6c20b94c9019a0e741f8846b0cfe2394616866b0ad9069e06f85df0bba189434d94c90cd6168c2ac83f106f20f2421f81a7184652bc6499417190902c627e801f008a019422b80970161156608081c90581154e47889fa89fb007c27e81470f550f8e75f83e319fd152e020939c8a9356f45ff45418a9634e227fc86b0f1913f627e801f10123b6a27ec01f008a290a27cc6c3003d125e24b898a898f146c7f444b7990e34843918d1e894723cc28d88f6833b1ba40ce88ad0f11117e548904a870719ac263430584ce13f209ac7610eca04d434a42db8f3e3f6a163d59721950ab625185410cd109ce42585de84cf1d8446341f58ab64adc5dd85591b79070e2d685650ac62e2a0adc55115c1035613882dc814329247b780c70dde4fec08940298d2a4f4200fc0a101720354b2080a10e8a00a402494dd01aa5874af6801f017201cc98d837d0386151c163402981aa028405c9641014200a405c80d5158e0f24223931b0e4e27143a282ac81ab101405080d500920e6c980845e81ab101405080b9299202843a2815b07c2001caf680b9005201cc13383f1194a2b8c0fa93cf071613e4a4f80d508ea32320fac0c703ea151c721854884cf02842a9415b81424c7c05c414f84e62a1206ec52b2322578a050c02900e603744e2931b0e4e12dc1338547029e056cb2080a10792025c22382ad02060e3c16d8367058f2b44ac742ad97b2581c50d8c97192632146118c99109a122a0adc14f0a8e001c98d85871ede056c064890f0705056e00382ad14fa202498d87a71ede01240ad80c9057a0de450d8ab4855b1f6c7b74267800e12dc06e931b005201cc06382672c82028404a919d012e1bb41568e4311ca045c35b86af0d2a22ac9538ce306d252bc5624267800e031c39389c514923dbc18282c704ce13fa182ccb71ffa4c6c7b780c705765254a6182c713960d6434a826509e61194182884d087e324c64a8649193112de06e8ac6894f469c812821d20f90b1ea61882e84e7202c108c907001d0376014821107360e8c1d0838904e61fb404b94c9052611ac4718049012a185c98082a102061abc3ab82ad02860374427921481bb485406e866a855b129c376421187e21014014807304e6084404b8ca50cb2151c6b9857f2b1e0356163851b01a9084613980c7000e0fc42028073101229f4a4a8f6f0f4e1cac02384b7168e056c38885e3267e134c35b854709f603242bc844704220ab44c0958f06de0aec4858ad7159e2ffc6aa8ad919f912de1c5802884e74c7c1f8880904e6540c0638f6f0f1a221c9db4273800e3dbc3c682730fb6114c42184d283830844a8040dd8382188406e88468387246c1b388e5071e119a0b0c5cd119103269db932b0fb500a60648029029e070c7b2890f0e8e59042f5931702c209941ad8f6e83870324014814f2636151c03984b700921fb48ce83c9012e23941c781030d5a04c49f681c32c3e563a3f6c049101229f43d3c0c712563dba25bc0c90052053c003931b138a151c3f6807315762f1464b8bdb192a324cac78c99120619ccaef8379292e28ac6428c8f08b221ec4118a3d0f661ed4905414f9ae6590476b40f78d6e1abc3a04029818e03245728adf01922b940038029233a028404a9641012e0a4c472845701ee4b9c25b81a7192e3afc3d3402995ca55dc52484b501922b94003931b1ede530c133949515ce2b4c014814f07d22dea133c72f0e6a243c3a3826506b60d6413385e295cf001c098935f096d2b9600384d3053202e4571c09715a92b7e2e280b894873a840584681a11a173490640c9880a03222adcbb91b76156c6e745039a5e14d4696445f818e5874af680b900320f8403988b912561bb41f892fb0a8e07d2064c0c900e60fc49808a431a62) (q (ReplayFast.packedGroup 6 0xdfe478837e8c5f0a8c3e742b78f920ada30bc4c32bfd13f601b84fc8a6b1e543cb897289af204c19344d38e661b2a253c467105a119224ec36b0d1111866ab83df1a1d0c0e6758ba706c6357217fcc3106c6310a111c223094d00263c6932f05fe00245f4802909a5002698091cf01fe0bfc0bc8be90606002401485870f1a242c2fe80a109b20f841f8852b093a48c423088b11ec21a4c26b42ffa60214d40148617270617f43c68a4905fe1bacb0c8871121618761f8846085ff14d4014862f0c3a0edc29a80290c2e17f43c6858712160fc400484d908c214c417f461d8a6a00a430e862f8012137230ec5350b0e4edc7b745358802185a281c5350a05185e1dc8be90c0f586405045ed881a1b12230c4dd09b2161c298849d08c10dae140836a81b7272406d45358bda14d42b28ba28bdb2e842b38d5489a7134c26e806726b517ae26585448bcf2a8c26e455b92021f1a294c26b155614fa034d2310fb601a221ed5830ab5088e111852886ab22041aa826b0879102e00a9610881310242054543824a150a0d0c125034214fa2f1ca49294e0682056c0ad0156007a0fac4bb22b9048e7e793b703ea01c435681228bbb0d5435d8356844708841118fca858722b445a82c28b7309f434645b1857a21f22adc55b1766159c2b18bb08b5b16c430145a1955216e22bbcc15207d153e01b80411ea508c6118854e82b71bdc0ad85631b5514e69f0927f1f9d07d69db807111023d741aa415983ea22a40ac424784d6099412343078a723dc418390e28a9b1ffc1ac40699eda0b5cb0a80690a8905660ac8bbd0a9a2efa2b6c79b148114ee29d88ff120a3832092c1210249156eac18bad1b4508e602186df24e6334c3174231847208c402d45598e0a0f0a2aad5230fc610dc21a87df0f790d7600c888b086a22641ae42e785ce58fa2a7c0110d99102e205801e891f142428d91e88867123c3bf42ff8ece10cc47782fe89df13bc41b44f589ea00b22a4c8711189035e3e5813702723d0a069c0d301ad087e10f91a28a7b0b8405044fd898a219227dcc370882340a27ccf5b0b9a3eea26dc9551f990b2e14082ca89672dec5d28ba106962e42247d2cd08fd11a623485190a36464a234d0050a2e4002212c47f0aaa18da20dc27b16f90dae141827d16f10d9e026823a86a30ec49b283b886671b645618480861322ec3c64303809e4cca17dc7251ab50bc62128c9481434c6c0504271888e2a5a116c5ed122906669e080d592121e32050c0a103da066405081ed045a10fc0a780d502f20a3c236890b04e24ffc9cd80df0a8e324c611906d193109c60bc8c93192a308c5c1963f145a220c138932f193109c613e864506861d52116cc130141070e0e18ac083670a9402580cf037206ca102c4cb05f5053e13293b081ab02840f680d5183603d61d38c1281ab02840f6857705f1028605080f501aa324c0a784fd10da202c64c8811191a2f6c3f385eb2c92320c61181af09161cb464282050101053e5ed886d10223234140880b1932450c5178a170bd6243c641886f16da06bc40e8c8f13f2179a06ac0f50142106c98b8f6518360bc40818011121e035207ac0a101ea324c5ed8c95192e19cc482814f190e13f439095db23163edc5158ebf01020de47ba8097190a3264640861d0f3608b4647414f99262f6c1408c95120a19cc050814f1d7e0de4642845904e23dd404b8c991902187443d879b191e208c51f8ca3142e28ac614868d090a151c26d4271992a2f6c64980a1170658fc5178a2b142e27d4138414f896a32540508f870262462c38f814f02563dd404b8303216a4b5426c8f6d0f1a0c22181d5bf06d643dc7b6917684e313642428c292ada323c24e8c8a829f324c64a8b832c7e28bc50b856f22fe2f6c05084d9090a30a42c3849d191d03d605082f104e20c0c0a783331f6e020404b80f486671c9425b43039f0e462c26284b684e30284178938d09ba1364547871306ce582c0a7836516f60fa45d2414f97fe0fa46ad40f7a8560f4a07acf6d1ed22fc41f48d2081430c0c07b814f0ed6222407a86e32c82271448793b304e211a40504303805203de07b85c501ee1d147b7848f0e4e271417c8c231932324c199927d07a503de1a8964101ee0d442bd830325ce004c37392d70d2a233c9af84fb16d20e2c20b435186064b9c00986e706a2123e7b7848f07290d4634a8a9d26be3dbc440954908750c0e07b84cb0a8e1c5417c8c9317b63254181857b1912322c34c8779138a3262181c2f919262f6c1408c951fea28ac4dc8a2f14e624143398b8306c632041818c970667031c39389c5072a1d1c6118c99088e0994642944106b10c0e4dc8fad1906525c39389c506f2323c6118c99190a06c441181f9088221ec22c8ca32916249207bc0f725ae054429e40f781ee590417c8b832afe1c9c07f40f785f22f6c25a84f90e2a271464c84b306a203da17cc2f906660c0c17c453d8cb255fc5cb44fd990e324c2b48c9486a313542428f6d012e0d4464b8c9317b6323c5c19437192a06c4411856f28990d461a894c107d22ff45ff856f16f513e685a860b222503de07b8c97192a2f6c64781b119260a0441184d5090a4bcca2644b3992a324c25a84d5093a322ca5786990ef205da1f1cf411f09087e1f18c0107ca2fb207ac14f0ed61b8c15280f481ef) (ReplayFast.packedGroup 6 0x46c61f836516fe58bcb208c3707c20ff404182531865046e2438c45023630dcb17829705aa0aea277c2ff16fd046e6218487188a20c448681cb018e13bc5bf83c500ba287c1e282952c82046c98083fd06b6007c28ec1910a3913be0e58487188a04ac25a829705aa10142774487890e30dc14b891108da4f0420082ba890f310c14b891108da121c7eb84c798460d8404b8c30890f310c5bf82bb090e0fe4619446f8aa202821facc432732311c32083f52bbe28b4534840112060d3c3bc83c9087e327c237434f8c8223fc1fa8b7f05061a2c5168a69098e2dfc1fa836318620cd634180c705762c5459b8c3317a20cd448787af18890cd659b8b1508ce0d3c20782bd0669131e21f889108df111c61a42ef91fe190448783f5000e0a4c1e28c4317a2308c3bc82810d1628bc4d79641253e11ac1f08c33087e06bc9f588d511ae0f2c1778ff687eb158c62143cf803e05421bec007003e05520ebc28108de075a113c5e309b907262659516832f001c00f415b815a056a02fc007003e0f1402f4145970e2ff209fc50b2169017e003801f062a267c056864f00e61c54003801f063a027c18a85af0d6a4f440cb82271d9a06dc09f8d3117e634b41e7805f19e104fe06380ad0c9e01cc38a8007003e0b8418e809f06360c542d786b527a2065c1138ecd028a04fc0db83c91eea11b479e88e300b6017c228810101a259c40e49101280e19ac29190c680bf001c00f8315063a0b840958751237e445c02f9140844f19640038d3117e634b41be829308da0f3c01188e5123633c20cbc007003e0c542d780ad0b02521c2a3831d0e2a01cc0cb8d311a262fcc6978cdf1a5a3dd41e795df08ba1e6c3398d3319e228bc51591c10f8229cc69488230ca9065e056864f27a216bc2c0814b000e007c18e846d11f20f2418a9487028e151c170871500e6111c19e800702560fd4113834700be2fac6728cdd0502065a113c4c72249017e380805f044d16be003801f063a4c6a291c02112ea48ec2d091c3228a148c4cb8fe28b43145c4b0459fa16a14f4acb455f8dae26944d3892d25961aac532877b0e2e1fca2aec293015a4fd22a9c2c725b647c2277c0b9014112c61f080a088bf007c050442d8e0e132c59f43f5a29a146c7f843d18fe22f2c8a1401d806a301200ac015003a02d2094c06102510da62d78339a956405a19acbd1188230cc80a8c4486232f446208c33188a01fc12642cb80520b2a16cc3d105b10b2e2c5865f0f190a3607f86610b1509c62438d0084cf320c64b8bdb0596324a128c119144907364818250836f06dc0e68d1284a324146ad42279c720d1c4c241eb852a04742be8154839b347c2b18d1c836f06dc2ae855f1aa906de69685691a5d0646476883527a903d62ef870b0f221682055c2670bdd02a62778552813b171c83e4091831a07aa003c4030e4e024400380f50399024600381910399006e0db87e4800f0a3400381cd0122089c08d809d08060d1434b8aa1015602a40ee801b02a502a6113828d000e0734048811b013a100c1a28697154202a41fa811b08be054c19c83352905089e0e680a9000e09c40e680a901562b520c8c0ab2c89001e20181cd015202ac2e2800681eb02a405585c4800f07340548007080603d4a1e88e5233903d6188828d0e8e064420181cd015202ac0a180f526363dd404b8ca506d20bec2168c8c81eb02ac054809d03220a3428a81030d62245407a83f510da180c0c88097263609420e6c227080602840f6828d03de012c0dd930b09620fec06381cc8963100c05084b103d9163e0f68541865212c61d38b368413082425844fb8e42215a216c385192e308c6498c83193209f44128cc084a3094468b8d3f0ad235021fdca870651094668b8c8d04a234fa1c2c3850c7e18f462343859ab2192c62043839566167c3238d2c84a3338467a82511a850bce02b89f68323277c0c8419f85e635ac4e04191833e100c0c88383015602a42e2814704e22b8a1c1c40303d909c600382988323100c0c88c1284db13ec691419188064c6c113809d0a82100c136828d03760fec2b0819103d509b6201828d2c5a025c2a082270b1e027405480ab080617141468143136e1b340dc919d11c606dc1368f7507061884311842d11c2173c13883850c3512de25b8c888323064445c454184d2100c1468caa85f70bec2a044b7943232643bc8c9485f712dc85382fa81b3185406c46df8dba4aaa28cc5192072145c81a45198a36146490846218b0213c41c1442d8c422ae20cec8eb11c60672113c28d0806089a1c2c42d070a564a366c85515b5147676c894f0a39150664b90a7190d13a681084e90a823552225c44b284d1b163d88c4c883709e420d46c38a223d42360cfc50a2e3efa35dc5170a0e41ca101cd551ab62ffc1018cfc8d3322ec34c46b7974a44dc6ad4029880200a2323caad0c8e3562014c40500511a866758c3119b60f7c672465d97362dfc5c88ba7174a19745bd46999182002230ed5cd1a8100a6a08930100521e342fe8009115a242ca13801f0c39139627288d28cff19343ce46358642134418f45e39186135224fc49f1599154639d886c82b715440ad453b9c0e178a06ec4cd01b906fe31a81be86631a0c29d42a788960cc20b5c2a702d519a6152888c83e323fc0f8465591f651da31bc90110a1))))) (q (q (q (ReplayFast.packedGroup 6 0x125c2aa809d0f7e375c6ca84150b5d10de21b840110d237d221bc389073607040688613086e16b42db813507460e8484885a1114217143a78a4b082a11e483c85110f7e361223cd0910dae11e4a1987bf1b2626922e2d09120aa415c28885c11a4d16b61d183a1212216dc3e6829f07120e6c0e0813509be168445086d707c216b431285c514961fe4532892d141605d482b94330fd6536c6a685fb27e24b4c9498a210a561d244d7905112e61c043b145c587420e8c1cd85a1026a0e240e085b709ce16b6848876d119609cc2e3908a84e7228452585af1b8904d62dd85a107460e84848839b071207042d685b71496416c18c813504e516de1d0838920bd09ce13992928b5b0e241cd81c107460e8484885a10f76417c2dd88a10dae1f3452587f90b5a2994533874914164b2c94987810bf6536c82b860d0b5f145c82c45ad8dae1df43fc41c18ed20704a4145a392e61bc43a045a187420e6c83445998ff24e5451a444d9082113216cc2d90f19059e28391de810b059c4ad400b9ade002c042456982be1f34a97402b82be1f3401541698d1e22dc337416782d2059ca5345598db222ca2a8c5110b4106ce00381b282370e8c08d454d828e17c220dc27d083512a602f9586884b08dc25441f18ce607c2143c6cf0849068602281a0835b0a1c0d642a5854a19c22a4c1f911fa11741ef8a930f7e0d24ab845158e2a0ca2269c73909a503c602f80f089fb08b4a8344fb8dc61694a838f75172e34bc1b18cdf06b2242c35443cf800e0f3a277c401064d139e2dd860302eb37d430686bf168a16dcaca817487a31b9c1e8428d828e0a321aec51b06b90bbe283835c8373034452480450a76120c0dc870a816f0bbc28d80b68993011411d44c78a564cb2243c6e320d61cf42ac93b2890751ac705806100c61c2a053c465014e119a23ec0ff074e0e8499444618e9e28a21aec03706b9113e06880dc886b08842e4843380820624983848285871ba41614427a71e32c21ffc6dd0ff1058e3888163298a253a16cc8c125f50aee05680a082c723ac472816305b104ee15d813a84470f141e4931b1eea1c9c223822287ef173427343f58a3640421e8c30f0c71062e17e818a81e3001c12340b580be133c4fe4065862a019402280b4816f11fc07889d0816b02d400380b68787063c1ad43c18c1a54021aec4c50f761b3c27e86a30865077e11e870b03be11f20f2c1e510110d563e18d1e81e303044c7893b259635dc07884410b510d3e262920c866b001c22f431190f611041ba42ef808200f47e942bb8032241c39887370a910a562f59254852325742d6426d99be34bc1b18b9684d71aec84942538a0e4172123c321003d059e0b3870c845b4c7c165931b048e4c7c2c5405b845a016a111c22300dd091e3c686e30dd24c7c43684530011088e2308d5e820719343218d5881af0ca405040718c0e083c0e386eb07420e24165830b1076586408193b7002200a4388807104462f7c1ac826b048e10d41298f9d04da01c47ce80d71729094e18583f684474edcb0c81c704a60d641e1824700de3cec1118081243e242414842538dd61692107c6eb041e1694377420f8dd6083c1c7844f0f0e0d52107c43b0dd60e2441d835c838f01343c681c7019e532407e41c7809a1baca6494bb0b4a153208dc515014101be0e3811b00de50645e8411b9882046c62141c780de2f4400382ba823701bc5e8932f00de2f440038295188d01be06381c705de311403783ff106651bc188406f986606bc0378c37038e0bbc622873b02363104621820f16fe15bc1298c4711fe0a04339890f081e2db461f882b1fea51345158485062228142438c35195230ea188c20f09dd0bbe08d8c411886083c5bf856f038e1004177834b18650bbe0e3820f16fe2c5417f420f838e046c620820f07ea31120e3cc43023631041298c47038e0a561a78c38838f071c622820f84a6311c08d8c4105de30e20e3c2951886308c391811b1882031c0e38c332ca656b45bf82bd16d1071e0e5801f00f70fc4050406f98860c442638311023631041298c4711fe310c2b495db1462297c5168a6914560a043398acb05c201ec1f083c51fae025c1e48c4511ca30c421f84470e420d2c3cd8c350f8e30cc651887b0ede1dd44118821103e2114a7c8c3f12e21aac98a8c3d038e083c4bf8a11181e18ac546806f0b32168c86a41fd906651ba03dc2e10622046c6208253188e23fc62185692bb628c452f8a2b137228bc539895905022b2c1e284011fae025c62283c911ca30c4390834b0d7a13ec21f84470f360f4442c87c7186630fc3f487ef186a2354410876f038e4a644b88a8d06de0e444a9897f085201bc12b81fd207a01ec0c443118576046c6208b7f188615a41298c4711fe576c03f82ff145626e451789e50ce6031c1888b15066a243c16a8c33087e099422d95b306b20cac2238c3510f6109c1e08a3d0f321ed461d84c9090a121e50280c887fb1f340af885e87eb0fd461c425384a64e6461143118236072c1888363162a30c2129d4c904a62dfa14acc31090e308a08dc11b09de310c14a811b18620d8448883fc8a47154422f448786c2310a129c3651885046e08d809716fd046e6218253188a046c61f8911052e249c1fec9f11845094e14b82d504a630ecae082ba84a70a5c16a8c231886) (ReplayFast.packedGroup 6 0x13143b9892d0d5629acaf088291962427442c86fd14e226b44dc880c8057000c062815f01ba0e6c1c483a307c200ac01c8f9b1c32385c36e85cd013a0cac05f8f4303821e847c682130a0e10ca05fc5cd00821f340af851b019e298423984331136225c4e689d304f208544968a5b2ba2578465881af287620944de89bf137626bc12f8a59079602fc3a582c4813b03741cd803900560e8c7cd8003008203143e6889f0b9a1b7470b8e1902be0a7c1f08f770e9e02749428473086627344e989d104f24934496897314b64b2cae895e10ff232c40d78421083e226c0fa82290ae64b84ad081110a6a1f820fac82912c6257c4d78a3d0dfa0f2a04ec02b073600e406e8f770e9e07d41d18f9b0006010406287cd113e3e5436e83890a22146c2838f8f1e863e34026826b1f224f247cd85cd0f9a0a7c109823d046a02744918949141625cc6a686f10bc212344008f8a84d7013406e8039073600ac1d18f9b0006010406287cd113e3e541d082a101ea4f2201cc0dd0746000c062802b04d63eec3e686d7114201042e6896b149600e41ff82131e7e29ac02689d50f8a4f247bc426b8056000c062815f01ba00141cd83a3074209ac18b88a112d6084c3d08f3a862f3efc36086d9086909ae06e83a31f7600ac06280030f9a1b5c450826b14ca17343fc426b8056031406e8003125a282caf0841303be22843e685cd07fe033c53392cb29b23d14a8083c10bf612ac7a4402b818a0374002800307360e8c7e28f9900563dfc135896b1246228c4a492751f7a24b450589d32bc24a1420981df179254041e085fb09563ec2015c3a3000a03747e280030b9a03141cd8f99082a04d4af08f51135201344a88923042600ac9e48fa684d7084c10e87a11ea107d600280dd1f7203741cd8f93096a031400181f50f9a2284129c0410b9a01c20fac0dd07463eea01cc039043a0ff20efc88f04d5031606e83891f060e24062825306321b9c25a82db03e9076e02b870105da38e2062c3890736455c0018389074645ac2e68033062e1b5c24089cd018a274496589d314b649441298319114201c435281db0932077c96b8ff883bf146c0ef41db80060e241d1916b062e2284a78884104a61b9c18c8a9e818b0e2400182530632076c062821d25ae3fea0edc00300660c5c129871507120e8c8b5839b07c2455c36b85cd030a12044eb895325062284a7880711046076c3538a1514e22a041994317871200148b44253871200148b4838922ce0e2406e82531f0503d611e80d10c1a37d40ba8b450d7e03d2129c4c507120e8c8b580030b9a00cc36b8481139e491406288a10b32043e3529206818b0e241cd915680a712b42928279125a57840fc95d10f9a057c14f85cd0082043c215874f12e6014c12986f30fc1014e02980c51225043e412845b035e057c14f8041137a26fc4dd89af14e6097c52c8f351f5a043c37987b10e960d343d1429b925a5782148c30b246104a62e681288493092480542879f263eec4508fb884e73e4c10e8f4a816f1b6405b425391ba29e47d64249a066228481841ff86621a2a0f2c5cd0b9248220efc8a10dae16ca09ac21d0072057c3e6841525e20622094c6dd02be1f34a7240dd862e100c00f409d9f3612b47c040718dbe138a01ec6d10079000e1d08003000a423a01ec8a30b8e1662002c401073618441cd80711edd000e1d183a121221b5c2d088a10006001404e851b007a227c06781290f02295452989d514b611fc3f984b51082037418c86e70e86281c09a40dd87460e8484886d7013a146c01e85a1114204a43c08a5513aa11fc25a8005019e000c34091110982558c83d8f5b062e065c12480dc82530e843b68c0b07460e8484885a11142001404e80cf007a227c28d80030dae0c64373812908fe274c52d87f310822a7439f81358e0a1c1c2dd909126fe422c3068290825312d4b22874109521c1c60e40cf8dae1fe49ca8a60800b0e8c1d0909107120012001c3a3074242441c48003000b1f3482f400387421db400284a3074642442d088a10dae000c3fc8a6b14ce275496587830e9a29847e4400387420e8c84885c7074241c41d183a121221b5c2d088a10eda0014251874d0f06294c52d87f310822934929966f25960e241f0809d007a4b3c25a80cf20be000c4a540cf87120e8418c86e70e864da43788a3b05360a7c821409d87423f34002c437013a01341d183a12122168445086d7071200140b38253053e1f3409480cf04d6040420086af0426520c2098bf5088632646ae89c30ee21c62094c50720a61d3c1398a4d0f76596a002c1350c4a027402683a3074242442d088a10dae0e24002849703fe16a42ba8a4d14aa493492989d52ac63d5418b905d134647940cb81e5068a1484a5b8129046a077a0f2c19703c907fe726904f0006414a002c04d071209ac7ab8d330d5e546ca4140038f9a0a7c45086d70e9a53642af8931149a294c37986f524a6296c3fc87f30b82212438e87170e360a1c001800524ae13ac222845b083226cc0ff457591421b5c3a785a9149a09ce926892d04e5125e830907520b610542ba447989864b9221bc31925ad09ce3e68c56826b0e6c1d1809d074204d42d0426b88024b5209ac76d11964244450826b1a6502761d183a121221684450876d07360e2409a81c10b6e16b421b88cb04e6)) (q (ReplayFast.packedGroup 6 0x1dc17582f71faa146c85242db81620b9410d42c587c24ca2150c4d10b1506360528099031a176a14fc2e1000e007c258429b896a0a465ec859e84db015c1fa426b878e23ec53a4091850a001c524826f00c20484048425f922221e212ec405138906b60d695d484b7485403b425397b201da0f3c8fd03cd08f604b8ce0846b0b843a2810e8437086c289851b2235086e7f685111fcd083e7f5851b2255080619c8c1083eb011ca6e80ad26b9069e0d386c703a216fa0efc35308a9075e1b787e702f2033a0e0c64504fa50a495a8abe817f172405f419399ba2e541b18d1e83070c540f64117861a083a03bc19300ee045c1e281828327100408b4135900a20543654077a636060c09a811700ee031c1f68077018e34bc5f98cf11a5a34c42d88b6883074c6c08b8077162a04d49cc8595018e2fcc2818cf11a5a34cc037834b1a620b544878265140a0d644498d0481a7034c5504135800e045c03b8b1528125484a0c8b3711f2242c2ca84471a6234bc2818d2d19e234cc682806f104a19cc18894290f66266a094c8211529045e56e809700ef09b403b806f0b2a105a03bc117082d01661e98a2f14e61e6c5198a2b0c8a19cc48083e70b4e20940d7887d1f5a328c91e807703ae1be438f887700b1045e149800719be2fcc6978279299234cc7eb840111ca24442328d2d087e111c339864507a63414515887b03f2152412d81af28e633c2088d1032819043e5688003128d03ee98f80fe81bb15448eb850523e9033e1db80030765031628887b905d102fe2e39090817b12ec95740b7861e4d7a04ec05f02a1021e8d88995217501de22e856c807b0e6c0268117007901c6150804d1172064c3c94053861e4b5a01ec727020100e64128c2a80170744005402bab5211fc36990b6800b049429f400380e200f4373831900a600e4001802b0066031406e800500ee173436e94e680ef12d43a0870727a501c601e86e70632031402987cd00720a7c00186d7114201c403b8a6514d627541299285096a1dc42d14077818a00e402986d711421f343fc80530b9a000a038c003018a00ac02986d7007222843e680330b9a094c1ff856900fe020c53689a106d900f601c805300e2228401e80c50f9a037400185cd04a625ac52582130f42216a038c03d009a014c062800500060e8c3d48077017a01c4af089a912a22822038c03d018a014c3e68039005600140018413082a077c8a884c500e21104256407780a6000c2e68039005600cc062815f053e0014043809d00aa01dc49695d12bc20eec20a80b70826077a05bd13b052243a203bc5cd006625244e6818700ee0fda04ec15f053e244c48e894914ca269c094408780ae12ec4d5403d800a021c00180dd018a00ac01c805307461ea401e821d02be17342a58433026a3da426284f3091e38148a8403d8f9a00cc0af90390b9a131401e854b090201c410d89cd113a080414d4087818a014c3e6803901ba000c450808710a6094a043c8a1043a25aa038c4c504a5014e00283a3241e00ac06e83a300a612d41a7945506321b9c16d405387c20e841d1839b00060374062802b0072014c18c86d902be01c42a5821d25ae40ca038c07107c20e841d1839b00060374062802b0072014c18c803302be0a7c0f28603030202744e689d7010e24fc8a78437078240cca7e91e2813b1b6497292f5079a146c8f9809d23c501c61f083a107460e6c00180dd018a00ac01c805306321b64019815f26ae0794301807123c60f048a78087129227340c192f5043a47cc04ec4e709b5021e3a78415249a24b41978373068a0eec9988461224d01c600180c502be1b649ab83e107420e8c1cd80dd005600e40298033079a275c4a98183043a10dc26d405380a6252c0f2807105de478a038c6030b760f048a78555082a01c427380b7206501c626e91f30a22360a029c6d90066057c2a58481042608744e689cf241a40cc49692450f42453c20a810f06ed00e61cd83a32366014c1cd8003018a00ac01c86dd0f9a00cc0af85cd0a3629840678473086627344e9889b125a296cae895e1196201c426280771f5a15cc6c84053800a0e6c8d84039873600148d8839b0006031405f81110056021c01c8181013a10dc71890070976014a04ec6e706321c1c2658740810f02fc08883190072084c36b80c5000600ac019815f07360e8c1d081f5046a021c38384cb0139021e49695d107761b9c019815f053e070404380fa846b057c4209459084e061a043c033010e24cca2c901c83eb2524a2c8186838329bc80340fb809a03ea043c12b26be1d1454d84b5010d03ee07d8e07017a593454d8912822304441cd91a482230e6c00180c5005600e412e81110302130c02941118736000c062815f005602fc18c83a30dce1b5c01980dd074204443839459030e25445358cb11082179c04e41118cf6149205fc39b07460e84a2c80c5000600ac06e839b245a01c676880538dae1f34019807107ee4b0c44d8897139a014c4e7403980721d3c36b80c50f9a000c015829f0736173449184ad1292254425a84c512e629ac3788cb1108246bc04ec319257900e636b80c50f9a000c015803302be0e6c1f085cd095a4eb421984bb08b6141c01c825d1d2e3b1c7028ec480731b5c3e6803302be0a7c2e6896b124612b49d684331136225c4a4927512a2) (q (ReplayFast.packedGroup 6 0x22401880331ffe418c98f847c84eb00dc8c684b505c20c3c18a90b51f0e00d413a808900ae45dc265859f050b3adc2804275855e25dc0104037896a0b843df917f09a2132c7c391770db200dc05e8057216a0224187892f13b243da136cf5b0b863eba125c401063d078647588310411034e0f080d2846f01744bd8304845f2e945c880651741006629680191c1508b605e917684432fc46908cef202a3472105cf87097645da103d5971fba3dac86d90bf026609b209fc469027d07a6acb90d683cb0d1434b8898801b003436241d9801a19520e2c00d11b906e60068758833b00343f0418d801a259a0c2c00d19450596006947282b700344b64153801a249207dc00d12dd03d60068a3c80c7018ca5040f3996e01da065c15102a604740ad40bf83ca02fc845406b81ce01ba032c90316f60a040d783e700ca28bc344862500d62e9c97e806f1ece18b45cd8b9f110a0cfa035c6890c4a2094a8e83d30c562e6c0378b9f040e092a032c82507ce06bc4818959135e29cc60883cb1f5a0bd403982bd0e2a13bc5c1405b90821a0c25986830a0501462018b7a802b13a42ae8502801b08b4793805b1e3a200c07d8015001a014403285bb0baa173c72c80f3008214ac18c8eec80cb016c78e800d100603ec00a805110c2019407588af045a3c9c339806b01e6032c0ab40f381f6005440184cb0e0e071410540cb801a0054430806501d608b4793880301f61c1c372852b0afa3bb4524850712f60bda035c05b1e3a003400a886100ca03ac457822d1e4e200c07d86790cea19941a9860f0d22141c07985331b710196401805b1e3a03ec00a84cb001a58ac298806b0b02082c89986910fae173c29388f480b703ec401818500ed005600a8edf10060194065807301ea003402d8eb91cea306c786818b1cb20e6475780211426059202dc0f51cea00343eb80cb006e019403980f5183606347918f1d098a173c1a9805b1e4e1ba49908841004245b44ba86f124a619a42768e9c831b032c79184c52b2e061618b85050a2e3bb42638f2680cb200c06580f5001a3c8c73a81851e1a01940c64185801a06140c6c3a51cb10616262800d060216ec2e48f1d06a6016c1848f2681f7005476f40f58196000c00683a910063c8c7688eb9069e396403280f51e1a3c7423393290b9e05a207ac4c50da607442e48221030903364e3812281973c8c18b80151dbe200c70f84cd089e3bb4065828d1e4d032e3dd827480cb170cb358a3480b70f34950818c80a31b9438394ca80330ba4a50401580a2005400c84851ed20cbc4f0897f126e387c7918e59097e454c75c80031ce9014600683ad074a005406b801980320c5c00a800d10063c8c72c8147058a11f44f08e7512fe0e947848eb88033005403283171e1a200c79182c505ca27742dd85c913da0d4c276854d1d3900562428317001a005402d87d70196014400c84d5015a189a00cc0f5117a033400c88cc81eb194c9d980f4819b0b0c45680ea8197003406580e9019903d646686e529260d3436540e98dca16949c1819d01d6524a066c0151e4d032e00a8f27062e1e34394857b0afe07a202dc01500ca0c5c07d8f16802b01947868803001a1f5c07a805f14921db43728485062e13440dc8015294e14ec9488e0b266a0dfca1e4015862e121402f800d0fae134402d80cb27ee05c400a840b050a53a2065c4d100be0c5c07480cb019a19f47e340e99db60c5a02dca49008a16d407488df27f208bc11b8c0d00c2016a0dcc00d0b9e06e207ac80305d61b6407a85bb067201940068373066612044e6925103b238742e78e2286e700342ea85d31e210bae70f833905d61b640ec9251139a4b9428b80651e1a0d4e18b8f1d02ea3bb219cc4bb1c3d0bae33c86770db2141c0c6866324a612544e695f880cb0c5c03285bb0b8616f44018e591e3a090419c808480cb01942cd8165001a39641cc8eae80cb28344ed81d905d60b1418b88031c3e3a3479184d100c90cbe249832f1c490d3e1d6800c82cb1f440b2847685cb12e41728c5c869b1d6c075432f8cf219dcb3342e980c60184212400d801a0ba40dccf1d01eb145c03b400d862e200c79680f51c3e00dc0068e59065e06e471b83f71e1a2734306925125a607642958ede837312d425d84c51dbe06e4791400d9c3e00dc1168f2710063cb41a684b50976131476f8f230e0e0d3c78685c106323bb42c9852b029200321a7c7072bfa58f400396450b161a440f7434d9e5a38dc78695fd0673001c2c64333806e0104709400d81b200320dcc52b085a03642c08691000103d618b8803028e03d425a84830a5a06e4197c22d1e5a3c9c72c8eed0082173418c41b9828e120c29d81b904be14bc2c040f590060c5c0a38f2d01ea17042e68f0d1cb214b4afe40f5845a3c9c4018317028e29240228f2d0daa39640208e3706323c3477680f50a750c660c692a10f890c5e71e82e90a3601da17bc6751a550bae33c867709350ba6793822d81f608b471e850900ed08b677688030eba08b43c542e5a486124a162c4b9092503ee8e780fa856754341868196853f141c03b42758a0e59bc920855883b319e433b8057097612520c6c5072cdd02d63dd82b28047043cabb82e1003e097c142810f053e29241f082c505ca011411980b504ea0764268818d06f6008c0d0815885cb) (ReplayFast.packedGroup 6 0x45dc02b803e825f1b949af83150e121cf425a87850b3e1b949af831513fe1c2439e84d50f0a098c097829b0a1e42c4232412f89fe17f41ea870e8187161c113406d8f0a00cc03681f5014101b6097806d061e0b84019878504de098c25a80c30b76291a097c06d062a0c3c3c28ac70535030e39380c280db1e14131870902620b5439e4033825e1e143848b67061e09a4131831503760fec0de800700da09bc0638359043200cc6b582a504160a42019c345053613f41f18033174504be3c2870903062d9a094c167212d048e021854e8233093c12b825900fe04f410a81d4811742b45ff403f807e327404541119f9e077c091410b8d2613ea082c40100a1035616c80d5061202ac165886d054211ba06ac19900524c6a067d4b501aa4f04055873b00a103165f4805081571a643c640a38dc627aa040c24b00a101f69f0831e80f73f2c28d908080eb1eec0b3406989820312032c1390c2d0146157807b00ca2e0c0288c93050601a4a4a89011ede031cb1f8a2b137201d41f8810506f21c9c64c8c85143201bc22c887b08824f5c3d981f902ca207407a407580d201ec0328b8300a2324cb1f8a2f14e626bc51b8a2b0ade0a0ca4a89011ede0d14641845b104a01f410f8bdb0bf248f41268dc3202e06bc3da871700ea04bc164847101ea06e407d898708462a9203ec06900f601945c18051192658fc51594951202100c9978c130e4e32642238c8514321ecc0c2406580d201ec7b78345292a01441b28ba10e460d9403e8b9107ca01942fc8403265e29dc3938ba714660f4c037407d92020fc408283790e4e2e9c5c995b700de07e41e9848b07be175c51587e90fde1ecc3df807d030901ee003801f00f6028203ec1292ae101ee04b8293010211ac47c800700a201a403d807d19260fc400182dd04cd01ee00380692b7a014415e80a3057a001c03495bd00a201ea040c00700a201a404b95bd01020af4055807b86c23394674887d00f502ae04b8081057a001c03495bd00a2028e64b8c9310fa56e2040c05100fa53242288447096d01f6003801f000618ea028c081014601a403e83652636025c02840a380d23dbc00395bc8103244405189e9010224a403e931b0396007c11a8911052e031c128816300ba0fc498082970a3a0b5a040c0a300d201f41b29301087e4c6c1f0949512021c8c2f28ba708a20fc40378b9104f20204a5a865100ee042c34d4081839602047a740a3815601a403e83652602028ca4a861d0fe2114c5d340a380d201f41b0823d0146033c49482fb26024c6c1ce908c819f24449e08744815701a403e83610156033c11e861c819f07dc034807d06ca4c0421f8911052e033c3a293c1296a56ac4f4865100ee2e9c34d806f02172e7c2bc93dd1731033e0e5801f2636000c18340aba6024c6c051839f01564242051c911014502ae980839d263501f698d93011222325c32f8c99122e2f6c03e8c8d0fe20e7c051839d2121028e0c093a700dd01f648b801f0cbe326403480a303d624a464582fb00ee138403e40a3922e2f6c32f8c9900d2325c4809301087e24445c1827f13d201bca5a865100ee0bc40358aa7192101f6a4f8c9080d3325400ac069088e0b0c6ad930100fa33f400a8c132cba4ca46ae80ab00dd005616180691ab601f467e93010146357400a844900de100c055cd5504fa240c3048bfe802b028c6ae82c31ab601f467e83e506de00543a282fb021e0af4135401588060b0c03e93011aaa2ffc16285470029028e034807d19fa4c046aa82c31ab6246422592fb06de2ffc0328369071a347c00482a680fb0de4034c06900de028c0558ba3019e0f841618d5b08060fc49d38bff19fa244403e8825035e25046aa40cf87c24bf46ae82c31ab61f9c3f88d410346100c1f893a708a22ffc67e8911019e01f40d78d5506de0802055d2fd1aba0b0c6ad800717fe01dc04b83f1274e339c67e8911057e370c6aa89b114660fba051c06901071c9c03740698106084c07f806880f70fc466c4069810634340348bff122e0a3c5d18b271aaa100c236890b01ee3572034c08317460b0ca4a8f6f03960fa403e801f00d2028c1f1869b1aaa05641f882c480d32e8c6868f6f018e151c03d835906b60cac995811126364c041de80691a72042c05541118396355410195711aba04161f889c480f7151c0e5801f020a02ac03d8202815734340fc9301087e151c5d1827b00ee039c09e89431106580463f408384260b0c0038293003e2ffc0888d5512224c6c0ad814d129e054408c857f0e8a0bec68f823500ee058c04192a701564e0c286415b82223554980931b1222084c16180df02b615fc11a94c507e206420add301087e4c6c488800717fe09e468681f908b20a4c1be9621020a18940ad81af07e233f2088cd0d05261a0c08880df05ca151c1be811d09d10b960e094c91ab9044604b8ce7000e2ffc1618d5b120609e468681f908b2007c149814d02a2041408e8547270234e434682c51a9228ac4fa811085bb158c03b42c5992a33f437f8d5a85870b84157d521050b007c20280a083230b740c882d684eb467498d858882b751440ad408984c20c4a01bd577014100ce25a82e1006e463413a80310636134414283be806343dc1708f87063e0154018892f126e48ec4eb8fe3059245dc34e84cb22fe0a1423c4031896a)))) (q (q (ReplayFast.packedGroup 6 0x9ec0738012817f0f7400f40bd85c2014205bd3051e9a146c7de4087810e402a05ac17300410246048814e8153017c15040a38a8e032a032c6ad00c900de001803680e301c423e406d8dce02da00ac2e1002900363db800c80d312d40cf40658d72127a02ec64126c1014e488804f820a467200bd4bb03410006295858101b213dc348868f000212ba009c77903cd004637080bc8013066c0828047009e0144194806500d2004418f8709292650441e4965d00123b8c0d284bc80230694082801108ce2394032846504c60f6c1b782772cba0144023804f063e0b341e48303265201bc98d804b02f20e0c1cc837910fe0a1c468824880230144023804f020a0ca498d804b0026242c00884b500ba132c00b805280bb0144170804f008e012c1039215002f090c0d2866e8023011c082931b0026118c025922b020a4c6c0328047009e014418f82cd0022064c1c892990b16067a009c0c700ca0144023804f020a0c7c16683292636012c00b8013002211b48ce937304c601b402e883d088e0654229833b0146064c104858b1381028e41e8739018602a4336825a80db23ac1c883da80d3187c30c4065808e013c028810506520c7c38480c70096005c009801105be019439b890f072a0b5439d826506b210c422a806900ba003c0f087690a8a09d407940658146242c3c680a31216238c0088047009e0144082831f06521c2416f806d2652119425382610022011c0278051063e0ca438482df012e012c00b8013032a197405a8439066e23641cc84d300ca0a1c0998248816b0d0435f94d106a101b6051890b11f20044023804f00a2041418f83290e120b7c04b82bd2636012c00b801302f210fc2238727032a01bc036865d0706106c9db8159016a05140ff8753145e07e44d78bef19da370c68740b587c60a6c2c440a38022011c0278051020a0c7c194870905be031c009846d08ce09941ac8069140a01b6009805105c2013c023804b26560d04079864f099612d41c5820680d3028c1af955a80cb2e9c6018d231aba09c46af406380be165c05c405583ba018a029c16f00ed013607a8a2a808701b44b94041878a356a01fc105263500ce08283c8806323f43bc867e80571b9439e4021826200c47c3803f18a642d4019817d231600ac8c68a1b257e02d4010917712f213345a792cb0ab245ea015c051007e00c47c38131006605f462990b500860b84010897d13aa010425a80d500564624282812e808300c47c38033051a3ffc098878b00ee1d7496f403f80623e1c019803f01e20144190931b054100fe062918d04a600c47c380490066051c11d8052806745fc019918b00aa00fc03280cf231a1ee405f90f700d242d4026810f08fa10740209062817f014401880bf1f0d033e0188f87019e014405fc30d017d033e0288033064200cc8c5917f00623e1c08b804d297a1f0c29b8ce6817f019401f82e1077d019602a917f00623e1c280851309923ffa02ac0311f0e02b4019918b22fe00fc1aa404d8066462c87b86f9021e45fc3e186311ffd00fe8bf92a9006700c47c3805f22fe4c6c2814031807e462c05f803107a243dc02a82ed00664634026806522fd0136019918d017e00fc8c5803107a2013406d8053853e45ea026c0c7017e00fc8c5803107a2035c026853706ae337425d917700a645ec068823b085a04040a488630001014e019829f231900ce05f803f231600c41e880d70262071c52894bd22f644c429b89a319ba26443c680e914b601dc2f48895231e11d42264031817e035c01f918b00e604c4019918d038e29449a780cf00a652f48bd873b21ee14dc1f9803119d233941738ce6806701dc3b680d7017e01343058507006608ec8bd40bf80ee04c4039803f2316035c17c80c5017e58cc85a918d0ae245fc283917b01d645dc3838b4f063e1d02075d0b5018a46342b8917f0dc201cc17c84bb017a04ac06b803f2316141c28b917b2312034489c85930c26418c0759631231d02fe8c684b5148e0efc2dd860b0a0e145c01980bf22f5035e01f918b01ae46347ff8eb725be01da06bc76d04a500fe01f8ac70e2a131495f8d1e807f04f48bd8715007e2b1c8c6807301ae0d741b38ffe827b2b1c177918c825f1e3c3c540bfa31205d42c986c680db207c43a87e911f603d4ae34033807e02b47c384b50256132c4f39177231a015c0198fff0a7a0fd2019c03f13ce463436c80ad1f0e132c8bb80570af612d409580770a2e141c8c4917b01b24a9452792d30e1a1d24898860d00660a748c390f70a6e0bb40ed8701123e4ef44c18591147100fe05682bb064a01b44f3857b007e46340a4814106520c9c03b804d09b2135c9c687130a2e141c0d6918922f61e8489c80d101b20d64317406d815a137201fcfff231602b47c389e706ba4632019c03304c60b54019831505c21e1401b803f04de098c384806d02aa518409589e7099629747c3822d216901b6019815b096a0c541708785006e00fc0368709027a0ee409792a3017d056e3c2870928c104f61dc84b5216202fe05f8a46825f0a6ca3040338f0a00cc22f4037861e00da01fc03f061e046a01fc78504c600fc430846c807f1b949af831505c21c243c2806d025e3e1c372873d096a418c01f8a470b761b1c2e4818102e2160c6ea91890cb601ba01fc6e50e7a132c25a9063216a) (q (ReplayFast.packedGroup 6 0x1f9c17081470a8e02b402d871305a600840a2822100e60cc43429655035228bc518850b0a3629cc52f86370445016e02f8007048e065ca8f80930d96016c04b82de80b7017c0038247032e02b40df85390cd608342c0405780be0e7c00383a9048e065ca8f83ab0726201c40c8093013e050c0a5805725320b4c36585d901222ae202bc39f2636017c1cf80070752091c15e8197087e20442dd87e705c2051c09f80ad028e151c02f8007044201cc037814500ee146432487211abd00de102858a803b01cc93686b700b615bc1b18beb0696336200bc6b306ad00562688105002a07b405083ab166d0056268810500fa04140108015006e04140108015002e01b402b84d1099612d404081050042005400b8057099612d426882f9040e48541c988bf0039020622f82f9040e2eac0438041004208741398fdd20262534179406d89a2041401080a10e7600540368399138a007202bc1050e4e1344082805700fb1cec050405789a2132c25a8105004200543848017010200dc17c8f6b217e436c02b86d900ee145c283808b21ae4314095857b0282052489c80d100fa4ef406c8a4f06b21ff4004862e802f005c95d4081820a134415482f9096a30542dd8081020a2712040c10500421b94ab4801d8102041426882f9096a1b9404d801d1f72305460489950a2e16ec7a58fb51baa023c042826c803b026c040810509a20be400a84cb096a0074103921501561c9c05440ab8b763052054d31b0cdd007608282f9006a0aac4be89d501021c2415186e5014a305437085bb1036375404287d30b960f3400e805720de062c8e2401d8b76007493b81a720e205a489c80d1046d029608287268137020408284d105f2132c25a86e51ed642fc02b90db0db2026c80893bd07ea145c28385bb1fba435c86294d11baa4a943fe857b0b19026e09581331fba01dc28b808b21ae023e1228241075d022e36c85170a0e435c862807d01361ff486995b12c0a15da040c0170e0500562688105002a0414268808107520e5c1eb4015802a0ea418f845e802b2714393931b0a8e119c23283c90876238c13080a10c6a12cc1d6808f0116005418182ff0d6e0d8c3ee83e70882358204dc5d51402289a04cc1270529024647485ab09e901f62e7817480cb012cb30406380c603e469f406380a22e6c039856f2c9201bc1b18ce10df62c5421f8453088e34246a2887b03f250a41ba81c12ae228ac5168b1919ea1dbc3ba95a11372220c53481f1131e2f5c3cb83711475011641283e7185500b690290d71aea40b2014c41b06d6295a011cde92616200200fd6330651005e98f862701d2100439983090e764e9498f8a49272604d43ae810a801f095403e4005800a003c268869a801f003c18e8062801f4c6c002c05f001e03fc8e7800f000a02a4028804500be0c7407e80d101ae005c1229328802f017c07f400f80ee02a432c805f1492014418e800f0e761cdc07480170152006e10b8076802f1d741088d96801f02a403b805f001e074c0558486801f01dc0548658800b017c0548159087a133c00780050cb201da007ca4901ba4f42002c0050152017c0ac843d099e292400f809b002d0016054805f02b210f426794c308ae01dc05781c3000a00a4001800f04360b8c058400f80be29240ac843d014a001404c84cf015202bc1f080f10d2a14a4319812101e5001602f843d0132133c0ac80a91492008c0758005051e006a002c05f015201dc21e8021004602bc0e18099014a056426794c308ae29240928543000a00b403288e70f4a13c40488735001e21cc15685d08123233c9a382da8047017c21e80af038602a40ac84cf2986115c524952101222a7456686e300460082079c0a501f903c6204802081d7529c0d040dd8d5e1afc3ae81f281b701cc4e28727088e4c6c181806f0d4249b418884908197032c0b340d781ba01da014d31f005102fe47280be81ab146c81940cfaaee483c90680cb8f7601ca03fc6c324f501ce0828015802a4c6c6aa401580a20054020c59500dd0056028840100e62e8c04b8ce7000e2ffc13e801500a201041e48f7506da35744cc83d30c8a24b45178a2b145a26bc4dc8883088e3434a1d834309162f741a3817b1b8638b2039c07f17fe032c0289521081a304c0e6843f0c0a01cc2728d2e80ff2f94028807f087e1bec03f80511ab6100421f8b2708ca119cb2e826111ca238c6ae80f71a1a354421c8cfd06de169a03fc07f035e33f40288b27080227141bc8d5d01ee343203fc1cb0256084c0288b2700fe356c24e8a2f12b210044e28d5d01ee34341bc80ce80ff04ac13e868300a2031c20780d51a3e10f403f8687145e28b45188a3712b2220c4a2811903aa08a4096818d038a117467e81fd19cd0356065880f00a1032e0288d41179e032c420840f121e0e5402082d52a4206d421f8ba304ee2ffc0378d3d1a3e1cec5b68d49036203540998139278a08aa06ac1810e5a075409b8957110608aa065c051080235046ad80510196356c6a08bff050203545d183c91eea10fc6ae848929f233f443d83791a1903566a08d5b179e2ffc1408689145e256402880d5019f033c67e40d59a82356c5e78bff05021a240288b270b2a0de44e2806f1a1a50ac6ae40cb800e304ca048ba3087e242c1418d5d019653e2067c98d0695032e43d93fc8187) (ReplayFast.packedGroup 6 0x28ac48283e7202e03bcaf780451f5a1f340af80790e3e55844c4898712a2296c4d381890ff20ddc0068866808f565c86d4017808e005c1d1811b075202bc1ca8098802f031400b80032aee01dc05a8057012e032a00bc051000655dc436830d00e6016c98d80851aae4e646af859500de50a41b18a2b19d226e400b843b0656111ca1d8d0e81334c6c18684650876119c13180bf0039022698d801c810f22dc45f8b9d00a101f62ee830b094d017632292f9145a29a44418a2b137228dc2b788ff08b2219c5ee81f9157e21ecab880e1114e1f340d580b102a6041c0434041820a014440580c5027500ce3d680988053072c01440238ac6017200dc051080e031c028801b0066063c1e1835905a20b3c05180ad008202ec044931b051e20e403e89b700460322056c0510036163a051c051003602bc2a085f6806f031401b807280670a3c00d80510146053c98583270ac23f3c01940a380a202bc00d80732636031401bc02d1515006e02880732636304c14794090166548447c89ef00360ac405180ab011e0c7c05781b70042165441c80ad00de033c3d985b908b221ec2458a2b108a03d200dc28f018e014400d81ef062a0f0a00dc0d100a24c6c063826f06b20d6c995831503da06cc01b801a81a30a3c41c8050819f0ae402c40bb80e6031454540b984fa09ec03240b392164d0201cd5df145e29cc4d7890307ce06bc80b803903ae11c2019cf69006502c622e810901f501fe03f851324f5004e009822e8083004c020401d8026007201bc013006d018e00980628053004c01440ad8026036a055c01324d902a60098faa8147004c35b409f8026572200cc013003101560098054813b004ca50409b802611f204bc0130991024e00995b68123004c281408f80260c0a046c0130175022e00990b0810b004ca604081802603fa03ec0130b1101c60098a9880db004c5d3406580262e8202fc01316f5016e0098ba480b3004c5c9402f805e1b2a029c013171d013e0098ba8809b004c2c240498026161a017ca49002704140094025938213540034013a63600940178013052627fc6f8957509d1011e024802f008e02cc03380b90636001c14c8047005e55ec7d54047808e000c6094047808e10241d48556808f000cabb802f05665044003838f075210fc0e580c700e6011c1e180df0d6e114c98d8727019e1c84181843d24da01bc891916720da533c0104047809a55dc003838f0752072c159802f018e01cc1e186b7019e1c848b38021008e4232026c3a703c6304a01ec6e52c6500b6009858a804b0414009802f02a2013402882e1005a00f40178013004a12d498f913f058e0194a29404d80a20b840168013004a12d498f8552805b0cd4017801302a2013401e802100e6004c012931f005a07444b28071094101360178013009a0ad40a889ff05261654160404d8dce004c671403d804200bc009812b004a01440a884b505c20a4c1e484a1005a023401e8933010a26d41dd83ea80871dbc021402d805e00b2020ca4900aa0102023d4cf041e0582020c04701a500ce26c8006804b004c01283cf013a001c039810505265904027931b11f2028c490806c804b0094017c1051eea017c03980130f1a2a2a012c051052600cc009800713fe37c40aa9575007a2a240294007817a00bc0198c87008200bc0038bf1020a4c6c68e8281012e3374b208d211eea348c039804f11ca10fc1e98059145633bc2238d0310f600940fc834902c900be0268050804b0094017404d809a3df468e404d80b601f4341921f009a064c5f88d21020a2c542ce405b80fa1a0c90f82d5036a243c13280c7032601bc1ac9399140a0cac02d407d88024c6c9cc8595009a064c21e8d1d1a4601bca4393b701020cac1ca9571088e340a026cb3728121034a0c890b009a1c9c223806f032610f468e8d231a06224c9db404da812242c47c9419166e5484223819300e6345468e8b951a4634846818b150f3258fc22c887b009a33ba02dcd232ae2340a029c07d064500b67d48013a992014420083c9087e467447288f9052620e404b8747014a014c003807300de016c0898d0b19ca2ff46ac8d5710f61e6c13c80131a6e04540ce8cfb02ca29fc6ac815700ee040c64f4013852600b408e814d00ee037c009405b8a8e10048ce88f9014a01bc13e80770c861a2c5168a690f1a01cc1e4843f052620e404b8747005a022c38a805b0ef2017446b8ff680b7190c13e85470d1628b444180e31462297c003812b19d634446018d5f0f3607e42b5855b00b61042045c643087e0ca41d4808b1a22357c0fc80b50a361042045c779112202d4687408781825194ad040859be24ab41fd4081857a01440c982cd044101f602f824a809b2094026406d9eea025c003812b1abe33a46008d572bb60a045158a2d04461c9c41c89b9110601bc687943b0c8a122c0e0832d0686173402d40578042581c05a884d01a900b698f8057020a00b40cb805f016a088a02bc14700be1db402b807280b7146c23d405780ee1eecb03402d820a229402d806d00ae53440cb814b005a025c41c833c805b01b402d8057032e01f42ca8147032e0b8402f812b263619bc1c19215005901f61d4803280db1e3402dd399032d015e01981970b2a0e7c98d80570b9e189402f839f000e0ea412382bd032e201c40888190b76))) (q (ReplayFast.packedGroup 6 0xe405c807308be23f40628021000a007c0058363108a1ecc3df8897005a03d40a28a2b0d910046202845100de111c00787e710220eac031801103022ff42458bee801f01cc22f890f0a4621b41ec81b7001e002413a8363006900e60398b2d1a1e355c0228c00806f342c5f7803919d9001e00280071142002a000c1810001007603e801c806b032400e403388760072018c2b700390006000815c805f521c00e402d962a0072014c0012185009e1ad801c804b0b4400e401f800239ca008c001207d002e00090dc801300048654007800242ea002d0db000301440008595010100060628005005200040038009099601fc03b4009800e10041548005063e000403b807f169e2f22003c029000e002c00a800880171004000800500120aa400583b1076a01dc05b931b048605e4024807300de02e49cc84470192033c018808e800f001403b800727a6146c5114009800a0092000c0c50802009c00483ab00024ca40404009804e100400582a90762027c000c0290012000432c84cb003e0132004c009000a4f4c014802d004e00440258009000a4f4c01a82e100160aa452e805d244a25f449a8c150b7651f49b881cb2502472a016c007002a0092008c00905c240c409980112395000600482e10552011c00084010552001418f80270012002c25a8969005a033402e808c80030b841548009008e00bc002800904b600d417082ab12fa24f425a89e3000240c4099803b23c100be17082a9000a00249e98206801301e41548401000a0c7c19480770a22146c8118009002a0014003802f1445002620080770a3601cc3bc82e1004e00cc60a85bb02da002400d859526e100ce23a800b05520ec404f8ffb047240ca013c401000a07b40138827007e0b841548401000a002c1da831f004e565c016c005096a267401793d2804f100400281ed004e01ac0e88020804f100400282a900160ed418f802d004e00dc0198029002a001a019c005096a30740198b4f025100de17082a90802001418f908d2b2e00ce154800b076a001425a8c1d005f002c9f09299000a0aa4088803c805b1b6c01a82e1055625f44ea802d0a2241ea016c47920f5009e20080050552145200fc52b07150066084810d01d9002e05e8051080200b400c800b000a0aa418f82d1059e0b3400f83990fb21b940f2802f004e298c6da93292636119425385ff014e52741328769002a085c034401f818a002c15483b90032001418f82cf003e047c004816a803f00641548005063e0b340058351005a0b3c98d84a7072a01e400f932b012212d4019838b02ee0724103402d80a200a600295c4804f0e0401781e5066e2af4a17401980a2100400c800b2651006600c8005014100660058c1300160e54044800b2cba4c6c1b7837900e601bc01380ab011e1804067400b87220e4c005808b010208cc2fa400b870e002c06284b500320014889944900520bf40104019896a0062014c5bb016e2f245ac8f588017031400282a905f20aa452e800700ee11d40108029098602a4811807b0266002a00cc019182900a6154800502462974912897d13aa13e42858c15016e2f2403f800127a629847a5401989b626540e74005803602f402882a9018a4e642ca8f7d00f2001425a8c150b760e14337921503d100160628005005202f404e8019005a015403080670532565c60a816f0b7608c2014c105003600a425a80bd000a03140358c1500e6302c0c0808280534c6c0028036804f006c035401d817a3204013801d088e0a2a013c01d088e02f464086fb012e339200ec01d17d6548466d801d17d6009c04c8ce500e633ac029825f00de030c66f402797d6197c05e8c81004e17b4037843f19ca01cc02981f9120a234c66f401d803a33ac014865f19c900a604b801d04ba33aa00ec09b0052339414480bd19020b5400e402999b6026c039887b017a3204014804f1892007437d843f004601da027ccdb013601cc051804f0186358a051c44115fe0114029409b817a3df46404097812e026600e8cea812f02f49cc8c80803b014c00e80bd0b2a320200ec01d05fd02562208044803b007403b40418f661eec0ec401d8aca039c0e080730d0602f464080410396100406783790039010600d8040810f0a0c140805e810b34046018d590072357a03ac07500d901160fc88fd0ade19140224069a4aa01a4274817680f30294040401f8d62007a03ac07306ca3262035c077007f01cc035803f17f901ae052804180be01ac040804100f21de4601806f17f60d8c3218beb00ea021432b902c810b03145fb92150c1a021c0b6407980be020403580c520610106037805f00d618a434185670102408c01684b5120a07ec1128079008101d6341805f0ace02040359023005a0124019807480f31ddcab38a2b143a18a428396050129010602f806b2ace28b44419551087e159c31489f30bf6020434180c50a3e40dc26f86670cd601042dd805f00d60d8c34185670102408c01684b500920314a24881718022fac217803300061f54010405d820a026c11f83b0808b01140bd875280af4be45168a69110628ac4dc8283120a21ec55f8867068655c45ee844124ca4c54072815f2b420dc44c9899112a2296c0c387f7001b003480a4045a5f228b4441828300ba05fc1a1400d904a116c97c8a2d14d228bc53989af12b2) (q (ReplayFast.packedGroup 4 0xf7c2458a2b145a008c07a84110eea220c40e8821108a0d0c0b2804302fe24e400c4003850a103c1ca843f036a01bc487884100020194502939900b201b443d84a507be1b5c039800100ca021c43d80230c8a07e402f890507a610442528a2b145a26e4441842928760d0c34f80c102fe2ac2000c01b0002000c22f8073000e000400189c5000a35646018d5f0ade002a002c00100061c9c004846504c20014016801d00660cac3d0802500620004001872700de001c0068017004255f40a29571006d0026000843f088e0ea4002802d00e60004001872700de001c00680c5004205142b79429001228bc51587f1148a29cc795920f11aa0102006c0390882343a004c0730c8a00245f6805717dd00260398645001a33b45828094800f00043a3826500060e541d4801708de21b43b583d1004e00161b18072800304140398001138a0e5422f8005000e35642b7808506c600b2002c00108be0e540628004800f000406280068003114c0048001080201d2000c07308a600246ac856f180600046af807500170d2c1b1802d1a0100062298009180611440378447087e003c3f388110002018a004c1050022031422f800b000b007c039800500521efc00a8008803f01cc06281b7001216041b18029005e0094015400b887e111c228806f0022) (ReplayFast.packedGroup 1 0x20a4c6c00d805100e600040018013005a1e6c22e83f900be019402d8087120a01c42ca939906f201bc0368059012617cc322887b03f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39532 : (runProg 6 (evenMask 217) (s39532,get4 s39532 0) p39532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h34 h44 h86 h88 h90 h96 h102 h108 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s39532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u90 Z2995 90),Z6978,(R u1 Z3 1)⟩,⟨(R u79 Z645 79),Z3689,(R (R Z7836 u44 44) u108 108),(R u79 Z645 79)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R (R Z4950 u22 22) u86 86),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2312,(R Z5863 u120 120),Z2312,Z2312⟩⟩,⟨⟨Z160,(R u127 Z3151 127),Z7156,Z160⟩,⟨(R u15 Z765 15),Z3874,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5193 u22 22) u86 86),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6232,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R u63 Z3269 63),Z7345,(R (R Z298 u86 86) u102 102)⟩,⟨Z986,(R (R Z4254 u22 22) u86 86),Z986,Z986⟩,⟨(R u34 Z1925 34),(R (R Z5351 u22 22) u86 86),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u49 Z2610 49),(R (R Z6635 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z472,Z3498,Z7669,Z472⟩,⟨(R u90 Z1268 90),Z4764,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5651 u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R Z2777 u22 22),Z6807,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3023 63),Z7014,(R u65 Z27 65)⟩,⟨Z690,Z3737,Z690,Z690⟩,⟨Z1465,Z5056,Z1465,Z1465⟩,⟨Z2345,(R (R Z6012 u44 44) u108 108),Z2345,Z2345⟩⟩,⟨⟨Z180,Z3195,(R (R Z7183 u44 44) u108 108),Z180⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4014 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1798,Z5239,Z1798,Z1798⟩,⟨(R u49 Z2511 49),Z6343,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3325,(R (R Z7388 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R Z1018 u88 88),(R (R Z4296 u22 22) u86 86),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1977,(R (R Z5380 u22 22) u86 86),Z1977,Z1977⟩,⟨Z2664,(R (R Z6677 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u90 Z502 90),Z3551,(R (R Z7707 u44 44) u108 108),(R u90 Z502 90)⟩,⟨(R u90 Z1328 90),(R (R Z4795 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2109 u33 33),(R Z5757 u102 102),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z2826 63),Z6853,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3071,Z7052,(R u34 (R u1 Z44 1) 34)⟩,⟨Z715,Z3774,Z715,Z715⟩,⟨Z1510,(R (R Z5084 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2362,Z6091,Z2362,Z2362⟩⟩,⟨⟨(R u1 Z200 1),Z3223,Z7263,(R u1 Z200 1)⟩,⟨Z925,Z4108,Z925,Z925⟩,⟨(R u34 Z1830 34),(R Z5284 u102 102),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2535 113),Z6488,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z383,Z3392,(R (R Z7469 u44 44) u108 108),Z383⟩,⟨(R Z1074 u86 86),Z4574,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2027,(R (R (R Z5400 u22 22) u86 86) u120 120),Z2027,Z2027⟩,⟨(R Z2696 u120 120),Z6719,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z3596,Z7779,(R u79 Z551 79)⟩,⟨Z1345,Z4881,Z1345,Z1345⟩,⟨(R u34 Z2144 34),(R Z5798 u102 102),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u24 Z2877 24),Z6881,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3108,Z7104,(R u65 Z115 65)⟩,⟨(R u79 Z742 79),Z3830,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1645 96),(R Z5161 u102 102),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2390,Z6176,Z2390,Z2390⟩⟩,⟨⟨Z249,(R u63 Z3247 63),Z7290,Z249⟩,⟨Z970,Z4202,Z970,Z970⟩,⟨Z1873,(R (R Z5320 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u49 (R u34 Z2551 34) 49),(R (R Z6584 u44 44) u108 108),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3452,Z7615,(R u1 Z415 1)⟩,⟨(R u24 Z1189 24),Z4680,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2043,Z5431,Z2043,Z2043⟩,⟨(R u113 Z2738 113),Z6748,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z602,Z3651,(R (R Z7810 u44 44) u108 108),Z602⟩,⟨Z1394,(R Z4928 u102 102),Z1394,Z1394⟩,⟨Z2189,(R Z5832 u120 120),Z2189,Z2189⟩,⟨(R u113 Z2956 113),Z6915,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3002,Z6985,(R u1 Z8 1)⟩,⟨(R u79 Z656 79),Z3696,(R (R Z7845 u44 44) u108 108),(R u79 Z656 79)⟩,⟨(R u90 Z1435 90),(R Z5012 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2318,(R Z5870 u120 120),Z2318,Z2318⟩⟩,⟨⟨Z164,(R u127 Z3162 127),Z7162,Z164⟩,⟨(R u96 (R u79 Z787 79) 96),Z3879,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1771,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1771,Z1771⟩,⟨(R Z2477 u44 44),Z6264,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R u127 Z3293 127),Z7351,(R u15 Z308 15)⟩,⟨Z990,(R (R Z4264 u22 22) u86 86),Z990,Z990⟩,⟨(R u34 Z1931 34),(R (R Z5356 u22 22) u86 86),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2624 113),Z6648,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3505,(R (R Z7678 u44 44) u108 108),(R Z484 u26 26)⟩,⟨(R u90 Z1316 90),Z4780,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2081 u120 120),Z5683,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6826,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3036 63),Z7020,(R u65 Z31 65)⟩,⟨Z695,Z3756,Z695,Z695⟩,⟨Z1470,Z5069,Z1470,Z1470⟩,⟨Z2350,Z6031,Z2350,Z2350⟩⟩,⟨⟨Z184,Z3201,Z7190,Z184⟩,⟨Z864,(R Z4038 u120 120),Z864,Z864⟩,⟨Z1809,Z5246,Z1809,Z1809⟩,⟨(R u49 Z2522 49),Z6420,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z349,Z3331,Z7393,Z349⟩,⟨(R Z1022 u88 88),(R (R (R Z4302 u22 22) u86 86) u120 120),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2002,(R (R (R Z5384 u22 22) u86 86) u102 102),Z2002,Z2002⟩,⟨Z2668,(R (R Z6684 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨Z512,Z3560,Z7715,Z512⟩,⟨(R u90 Z1332 90),Z4809,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2115,Z5764,Z2115,Z2115⟩,⟨(R u127 Z2849 127),(R (R Z6864 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3082,Z7065,(R u65 Z64 65)⟩,⟨Z719,Z3799,Z719,Z719⟩,⟨(R u96 Z1529 96),Z5098,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2366,Z6103,Z2366,Z2366⟩⟩,⟨⟨(R u1 Z213 1),Z3227,Z7270,(R u1 Z213 1)⟩,⟨Z940,Z4124,Z940,Z940⟩,⟨(R Z1843 u44 44),Z5299,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2539 113),Z6504,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z394,Z3412,(R (R Z7479 u44 44) u108 108),Z394⟩,⟨(R u24 Z1132 24),(R (R Z4612 u102 102) u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2031,(R (R (R Z5405 u22 22) u86 86) u120 120),Z2031,Z2031⟩,⟨Z2700,Z6725,Z2700,Z2700⟩⟩,⟨⟨Z562,Z3613,(R (R Z7788 u44 44) u108 108),Z562⟩,⟨Z1364,(R Z4898 u120 120),Z1364,Z1364⟩,⟨(R u34 Z2154 34),(R Z5807 u102 102),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2912,Z6893,Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3119,(R (R Z7123 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u79 Z747 79),Z3847,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5168,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2397,Z6203,Z2397,Z2397⟩⟩,⟨⟨(R Z268 u22 22),(R u127 Z3251 127),Z7305,(R Z268 u22 22)⟩,⟨Z974,Z4224,Z974,Z974⟩,⟨(R Z1894 u33 33),(R (R Z5325 u22 22) u86 86),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2572 113),Z6607,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3458,(R (R Z7625 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u32 32),Z4696,(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R u24 (R Z1204 u22 22) 24) u32 32)⟩,⟨Z2047,Z5499,Z2047,Z2047⟩,⟨(R u113 Z2745 113),Z6757,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z613 u108 108),Z3661,Z7815,(R Z613 u108 108)⟩,⟨Z1414,Z4935,Z1414,Z1414⟩,⟨Z2229,Z5837,Z2229,Z2229⟩,⟨Z2966,(R (R Z6927 u44 44) u108 108),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u90 Z3007 90),Z7002,(R u65 Z19 65)⟩,⟨(R u79 Z660 79),Z3703,Z7849,(R u79 Z660 79)⟩,⟨(R u96 Z1439 96),(R Z5027 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2328,(R (R Z5934 u44 44) u108 108),Z2328,Z2328⟩⟩,⟨⟨Z172,(R u127 Z3166 127),(R (R Z7166 u44 44) u108 108),Z172⟩,⟨(R u79 Z791 79),Z3883,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1783,(R (R Z5203 u22 22) u86 86),Z1783,Z1783⟩,⟨Z2495,Z6283,Z2495,Z2495⟩⟩,⟨⟨(R u15 Z317 15),(R u127 (R u96 Z3300 96) 127),Z7374,(R u15 Z317 15)⟩,⟨Z1004,(R (R Z4276 u22 22) u86 86),Z1004,Z1004⟩,⟨(R u34 Z1936 34),(R (R Z5362 u22 22) u86 86),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2635 113),Z6659,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z489,Z3522,Z7682,Z489⟩,⟨(R u90 Z1320 90),(R (R Z4786 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2086,Z5700,Z2086,Z2086⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6833,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3050 127),(R (R Z7029 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z704,Z3761,Z704,Z704⟩,⟨Z1482,(R (R Z5073 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2354,Z6059,Z2354,Z2354⟩⟩,⟨⟨Z188,Z3211,Z7225,Z188⟩,⟨(R Z888 u26 26),Z4052,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1815,Z5257,Z1815,Z1815⟩,⟨(R u113 Z2527 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z360,Z3352,(R (R Z7429 u44 44) u108 108),Z360⟩,⟨(R Z1046 u22 22),(R (R Z4308 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2009,(R (R (R Z5388 u22 22) u86 86) u102 102),Z2009,Z2009⟩,⟨Z2682,Z6691,Z2682,Z2682⟩⟩,⟨⟨(R u15 Z519 15),Z3578,(R (R Z7725 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R u90 Z1336 90),Z4864,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2130,Z5779,Z2130,Z2130⟩,⟨Z2860,Z6872,Z2860,Z2860⟩⟩⟩,⟨⟨⟨Z88,(R Z3092 u44 44),Z7073,Z88⟩,⟨(R u15 Z727 15),Z3813,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 (R u90 Z1538 90) 96),(R Z5124 u120 120),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨Z2375,Z6136,Z2375,Z2375⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z3234 63),Z7277,(R u65 Z227 65)⟩,⟨Z950,Z4140,Z950,Z950⟩,⟨Z1863,Z5308,Z1863,Z1863⟩,⟨(R u49 Z2543 49),(R (R Z6515 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3418,Z7486,(R Z402 u88 88)⟩,⟨Z1167,Z4636,Z1167,Z1167⟩,⟨Z2035,(R (R Z5410 u22 22) u86 86),Z2035,Z2035⟩,⟨(R u49 Z2712 49),Z6729,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z579,Z3635,(R (R Z7798 u44 44) u108 108),Z579⟩,⟨Z1376,(R (R Z4905 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2169,(R Z5812 u102 102),Z2169,Z2169⟩,⟨(R u49 Z2932 49),Z6899,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3123 u108 108),(R (R Z7147 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u79 Z753 79),Z3858,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5179,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,Z6212,Z2401,Z2401⟩⟩,⟨⟨(R Z272 u22 22),(R u127 Z3257 127),Z7330,(R Z272 u22 22)⟩,⟨Z978,Z4238,Z978,Z978⟩,⟨Z1912,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1912,Z1912⟩,⟨Z2594,Z6615,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z447 65),Z3465,Z7631,(R u65 Z447 65)⟩,⟨Z1248,Z4716,Z1248,Z1248⟩,⟨Z2051,(R Z5608 u102 102),Z2051,Z2051⟩,⟨Z2756,Z6763,Z2756,Z2756⟩⟩,⟨⟨(R Z617 u108 108),Z3670,(R (R Z7825 u44 44) u108 108),(R Z617 u108 108)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z4942 u22 22) u86 86),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R Z2236 u108 108),Z5848,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2977,(R (R Z6941 u44 44) u108 108),Z2977,Z2977⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u90 Z3011 90),Z7009,(R u65 Z23 65)⟩,⟨Z682,Z3721,Z682,Z682⟩,⟨Z1454,Z5047,Z1454,Z1454⟩,⟨Z2339,Z5987,Z2339,Z2339⟩⟩,⟨⟨Z176,Z3183,Z7171,Z176⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z3985 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u33 33),(R (R Z5207 u22 22) u86 86),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2504,Z6320,Z2504,Z2504⟩⟩,⟨⟨(R u79 Z331 79),Z3320,Z7380,(R u79 Z331 79)⟩,⟨Z1011,(R (R Z4285 u22 22) u86 86),Z1011,Z1011⟩,⟨(R u34 Z1942 34),(R (R Z5376 u22 22) u86 86),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2654,Z6668,Z2654,Z2654⟩⟩,⟨⟨(R u90 Z497 90),Z3545,Z7698,(R u90 Z497 90)⟩,⟨(R u90 Z1324 90),(R (R Z4791 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2104 u33 33),(R Z5753 u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z2814 63),Z6837,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3061 127),Z7034,(R u1 Z40 1)⟩,⟨Z710,Z3765,Z710,Z710⟩,⟨(R Z1496 u95 95),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2358,Z6080,Z2358,Z2358⟩⟩,⟨⟨Z192,Z3217,Z7236,Z192⟩,⟨(R u90 Z910 90),Z4072,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u34 Z1821 34),(R Z5279 u102 102),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2531 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3372,Z7442,(R u24 Z372 24)⟩,⟨Z1065,Z4454,Z1065,Z1065⟩,⟨Z2019,(R (R (R Z5394 u22 22) u86 86) u120 120),Z2019,Z2019⟩,⟨Z2689,Z6712,Z2689,Z2689⟩⟩,⟨⟨(R u79 Z543 79),Z3589,Z7731,(R u79 Z543 79)⟩,⟨(R u90 Z1340 90),(R Z4872 u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2135,(R Z5791 u102 102),Z2135,Z2135⟩,⟨Z2871,(R (R Z6876 u44 44) u108 108),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3096 u44 44),Z7078,(R u1 Z100 1)⟩,⟨(R u15 Z732 15),Z3820,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5157 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2381,(R (R Z6151 u44 44) u108 108),Z2381,Z2381⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z3239 63),(R (R Z7284 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z965,(R (R Z4189 u22 22) u86 86),Z965,Z965⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5314 u22 22) u86 86),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6525,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨Z406,Z3434,Z7585,Z406⟩,⟨(R (R Z1179 u88 88) u95 95),Z4658,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2039,(R (R Z5414 u22 22) u86 86),Z2039,Z2039⟩,⟨(R u113 Z2727 113),Z6742,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3642,Z7802,(R Z590 u44 44)⟩,⟨(R Z1389 u95 95),Z4920,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5816 u102 102),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u113 Z2947 113),Z6909,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩⟩,⟨⟨⟨Z152,(R u63 Z3127 63),Z7152,Z152⟩,⟨(R u15 Z759 15),Z3864,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u34 Z1727 34),Z5188,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6220,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3264,Z7340,(R Z294 u86 86)⟩,⟨(R u24 Z982 24),Z4246,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1919 u102 102),(R (R Z5347 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2598 49),Z6624,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z459,Z3491,Z7660,Z459⟩,⟨(R u90 Z1262 90),Z4733,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2061,Z5628,Z2061,Z2061⟩,⟨Z2767,Z6785,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z621 15),Z3683,Z7831,(R u15 Z621 15)⟩,⟨(R u96 Z1425 96),(R (R Z4946 u22 22) u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2241,(R Z5857 u120 120),Z2241,Z2241⟩,⟨(R Z2990 u26 26),Z6962,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2997,Z6979,(R u1 Z4 1)⟩,⟨(R u79 Z646 79),Z3690,Z7839,(R u79 Z646 79)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z4951 u22 22) u86 86),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2313,Z5864,Z2313,Z2313⟩⟩,⟨⟨Z161,(R u127 Z3152 127),Z7157,Z161⟩,⟨(R u15 Z767 15),Z3875,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5195 u22 22) u86 86),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2454,Z6236,Z2454,Z2454⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R u63 Z3270 63),Z7346,(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z987 24),(R (R Z4256 u22 22) u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1927,(R (R Z5353 u22 22) u86 86),Z1927,Z1927⟩,⟨(R u113 Z2621 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3500,Z7670,(R Z480 u26 26)⟩,⟨Z1274,(R (R Z4768 u22 22) u86 86),Z1274,Z1274⟩,⟨(R Z2078 u102 102),(R Z5663 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2778 u22 22),(R (R Z6813 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3024 63),(R (R Z7017 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z691,Z3739,Z691,Z691⟩,⟨Z1466,(R (R Z5057 u22 22) u86 86),Z1466,Z1466⟩,⟨Z2347,Z6015,Z2347,Z2347⟩⟩,⟨⟨Z181,Z3196,Z7185,Z181⟩,⟨(R u113 (R u65 Z853 65) 113),Z4020,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,Z5242,Z1799,Z1799⟩,⟨(R u49 Z2514 49),Z6348,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3326,(R (R Z7389 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R Z1019 u88 88),(R (R Z4298 u22 22) u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1978,(R (R Z5381 u22 22) u86 86),Z1978,Z1978⟩,⟨Z2665,(R (R Z6679 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u90 Z504 90),Z3553,Z7711,(R u90 Z504 90)⟩,⟨(R u90 Z1329 90),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2110,(R (R Z5758 u102 102) u120 120),Z2110,Z2110⟩,⟨Z2829,(R (R Z6858 u44 44) u108 108),Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3073,Z7055,(R u34 (R u1 Z45 1) 34)⟩,⟨Z716,Z3793,Z716,Z716⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5085 u22 22) u86 86) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2363,Z6095,Z2363,Z2363⟩⟩,⟨⟨(R u1 Z201 1),Z3224,Z7264,(R u1 Z201 1)⟩,⟨Z926,(R Z4110 u120 120),Z926,Z926⟩,⟨(R u34 Z1831 34),Z5288,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2536 113),Z6492,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z386,Z3393,Z7471,Z386⟩,⟨Z1075,(R Z4596 u102 102),Z1075,Z1075⟩,⟨Z2028,(R (R Z5401 u22 22) u86 86),Z2028,Z2028⟩,⟨Z2697,Z6720,Z2697,Z2697⟩⟩,⟨⟨(R u79 Z555 79),Z3598,Z7780,(R u79 Z555 79)⟩,⟨Z1355,Z4890,Z1355,Z1355⟩,⟨(R u34 Z2145 34),(R Z5800 u102 102),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u24 Z2878 24),Z6882,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3112,(R (R Z7113 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u79 Z743 79),Z3831,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1648 96),(R (R Z5162 u102 102) u120 120),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2393,Z6184,Z2393,Z2393⟩⟩,⟨⟨Z256,(R u127 Z3248 127),Z7291,Z256⟩,⟨(R u24 Z971 24),Z4204,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1879,(R (R Z5321 u22 22) u86 86),Z1879,Z1879⟩,⟨(R u113 Z2568 113),Z6588,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3454,(R (R Z7618 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R u24 Z1192 24),(R Z4684 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2044,(R Z5477 u102 102),Z2044,Z2044⟩,⟨(R u113 Z2739 113),Z6749,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z605,Z3652,(R (R Z7811 u44 44) u108 108),Z605⟩,⟨Z1402,Z4929,Z1402,Z1402⟩,⟨(R Z2211 u44 44),Z5833,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2958 113),Z6916,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u90 Z3004 90),(R (R Z6987 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z657 79),Z3697,(R (R Z7846 u44 44) u108 108),(R u79 Z657 79)⟩,⟨(R u90 Z1436 90),(R Z5022 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2319,Z5871,Z2319,Z2319⟩⟩,⟨⟨Z165,(R u127 Z3163 127),(R (R Z7163 u44 44) u108 108),Z165⟩,⟨(R u79 Z788 79),Z3880,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1772,(R (R Z5200 u22 22) u86 86),Z1772,Z1772⟩,⟨Z2478,Z6272,Z2478,Z2478⟩⟩,⟨⟨(R u15 Z309 15),(R u127 (R u96 Z3294 96) 127),Z7352,(R u15 Z309 15)⟩,⟨Z998,(R (R Z4266 u22 22) u86 86),Z998,Z998⟩,⟨Z1933,(R (R Z5359 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u113 Z2632 113),Z6652,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3517,(R (R Z7679 u44 44) u108 108),(R Z485 u26 26)⟩,⟨(R u90 Z1317 90),(R Z4781 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5694,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6830,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3037 63),(R (R Z7022 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z696,Z3758,Z696,Z696⟩,⟨Z1471,(R Z5070 u120 120),Z1471,Z1471⟩,⟨Z2351,Z6035,Z2351,Z2351⟩⟩,⟨⟨Z185,Z3203,(R (R Z7197 u44 44) u108 108),Z185⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4040 u120 120),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1812,(R Z5249 u102 102),Z1812,Z1812⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6424,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩⟩,⟨⟨Z353,Z3333,Z7395,Z353⟩,⟨Z1023,(R (R (R Z4304 u22 22) u86 86) u120 120),Z1023,Z1023⟩,⟨Z2004,(R (R (R Z5385 u22 22) u86 86) u102 102),Z2004,Z2004⟩,⟨Z2670,(R (R Z6685 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u15 Z513 15),Z3561,Z7716,(R u15 Z513 15)⟩,⟨(R u90 Z1333 90),Z4830,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2116,(R Z5765 u120 120),Z2116,Z2116⟩,⟨(R u127 Z2850 127),Z6866,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3084,Z7066,(R u65 Z66 65)⟩,⟨Z720,Z3800,Z720,Z720⟩,⟨(R u96 Z1530 96),Z5115,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2367,Z6108,Z2367,Z2367⟩⟩,⟨⟨(R u65 Z221 65),Z3228,(R (R Z7273 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z941,(R (R Z4125 u22 22) u86 86),Z941,Z941⟩,⟨Z1850,(R Z5300 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2540 113),Z6507,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z397,Z3413,(R (R Z7480 u44 44) u108 108),Z397⟩,⟨(R u24 Z1135 24),(R Z4620 u102 102),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2032,(R (R Z5406 u22 22) u86 86),Z2032,Z2032⟩,⟨(R u49 Z2701 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z565,Z3620,(R (R Z7789 u44 44) u108 108),Z565⟩,⟨Z1366,Z4899,Z1366,Z1366⟩,⟨Z2155,(R (R Z5808 u102 102) u120 120),Z2155,Z2155⟩,⟨(R u49 Z2920 49),Z6894,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3120 u108 108),Z7125,(R u65 Z127 65)⟩,⟨(R u79 Z748 79),Z3848,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5174,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R Z2398 u102 102),Z6204,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z269,(R u127 Z3253 127),Z7306,Z269⟩,⟨(R u24 Z975 24),Z4228,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1896 u33 33),(R (R Z5326 u22 22) u86 86),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2574 113),Z6608,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3460,(R (R Z7626 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z4708,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2048,(R Z5589 u102 102),Z2048,Z2048⟩,⟨Z2750,(R (R Z6759 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R Z614 u108 108),Z3663,(R (R Z7818 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z4937 u22 22) u86 86),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2230,Z5839,Z2230,Z2230⟩,⟨Z2968,Z6929,Z2968,Z2968⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3008,(R (R Z7004 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z671,Z3704,Z7852,Z671⟩,⟨Z1447,(R Z5028 u102 102),Z1447,Z1447⟩,⟨Z2329,Z5959,Z2329,Z2329⟩⟩,⟨⟨Z173,Z3175,Z7168,Z173⟩,⟨(R u96 (R u79 Z792 79) 96),Z3884,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1786 u33 33),(R (R Z5204 u22 22) u86 86),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2501 u108 108),Z6300,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u15 Z318 15),Z3317,Z7375,(R u15 Z318 15)⟩,⟨Z1005,(R (R (R Z4280 u22 22) u86 86) u102 102),Z1005,Z1005⟩,⟨(R u34 Z1937 34),(R (R (R Z5373 u22 22) u86 86) u102 102),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2636 113),Z6660,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3524,Z7683,(R u90 Z491 90)⟩,⟨(R u90 Z1321 90),(R (R Z4787 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2089,(R Z5705 u120 120),Z2089,Z2089⟩,⟨Z2806,(R (R Z6834 u44 44) u108 108),Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3051 127),(R (R Z7030 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z705,Z3762,Z705,Z705⟩,⟨Z1491,(R (R Z5075 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2355,Z6071,Z2355,Z2355⟩⟩,⟨⟨Z189,Z3213,Z7231,Z189⟩,⟨(R (R Z889 u22 22) u26 26),Z4056,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1817,(R Z5268 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2528 113),Z6444,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3355,Z7431,(R u24 Z365 24)⟩,⟨(R Z1048 u22 22),(R (R Z4310 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2010,(R (R (R Z5389 u22 22) u86 86) u102 102),Z2010,Z2010⟩,⟨Z2683,Z6695,Z2683,Z2683⟩⟩,⟨⟨(R u15 Z525 15),Z3579,(R (R Z7726 u44 44) u108 108),(R u15 Z525 15)⟩,⟨(R u90 Z1337 90),(R Z4865 u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2131,(R Z5780 u120 120),Z2131,Z2131⟩,⟨(R u24 Z2863 24),Z6873,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3093,Z7074,(R u1 Z89 1)⟩,⟨(R u15 Z728 15),Z3814,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5126,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2377,Z6139,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z3235 63),(R (R Z7278 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z952,Z4164,Z952,Z952⟩,⟨(R (R Z1865 u98 98) u108 108),Z5309,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z6516 u44 44) u108 108),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3420,(R (R Z7573 u44 44) u108 108),(R Z403 u88 88)⟩,⟨Z1168,(R Z4640 u120 120),Z1168,Z1168⟩,⟨Z2036,(R (R Z5411 u22 22) u86 86),Z2036,Z2036⟩,⟨(R u49 Z2717 49),Z6731,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z586,Z3637,Z7799,Z586⟩,⟨Z1381,Z4909,Z1381,Z1381⟩,⟨Z2172,(R Z5813 u102 102),Z2172,Z2172⟩,⟨(R u113 Z2940 113),Z6900,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩⟩,⟨⟨⟨Z141,Z3124,Z7148,Z141⟩,⟨(R u79 Z755 79),Z3860,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6213 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R Z273 u22 22),(R u127 Z3258 127),Z7331,(R Z273 u22 22)⟩,⟨Z979,Z4240,Z979,Z979⟩,⟨Z1913,(R (R Z5344 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u49 Z2595 49),Z6616,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3467,(R (R Z7638 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R Z1256 u26 26),(R Z4722 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2052,(R Z5619 u102 102),Z2052,Z2052⟩,⟨Z2761,(R (R Z6774 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨Z618,Z3672,(R (R Z7826 u44 44) u108 108),Z618⟩,⟨(R u90 Z1422 90),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2237 u108 108),(R Z5851 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2987 u26 26),Z6943,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3012,(R (R Z7011 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z683,Z3724,Z683,Z683⟩,⟨Z1455,(R Z5051 u120 120),Z1455,Z1455⟩,⟨Z2342,Z5999,Z2342,Z2342⟩⟩,⟨⟨Z177,Z3188,Z7176,Z177⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z3986 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1791 u33 33),(R Z5219 u120 120),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2505 u108 108),Z6328,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u79 Z334 79),Z3322,Z7381,(R u79 Z334 79)⟩,⟨Z1012,(R (R Z4288 u22 22) u86 86),Z1012,Z1012⟩,⟨(R u34 Z1943 34),(R (R Z5377 u22 22) u86 86),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2655,Z6672,Z2655,Z2655⟩⟩,⟨⟨(R u90 Z499 90),Z3546,(R (R Z7700 u44 44) u108 108),(R u90 Z499 90)⟩,⟨(R u90 Z1325 90),(R (R Z4792 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2105 u33 33),(R Z5754 u102 102),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z2815 63),Z6838,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3062 127),Z7036,(R u1 Z41 1)⟩,⟨Z711,Z3767,Z711,Z711⟩,⟨(R Z1497 u95 95),(R (R Z5080 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2359,(R (R Z6081 u44 44) u108 108),Z2359,Z2359⟩⟩,⟨⟨Z193,Z3220,(R (R Z7243 u44 44) u108 108),Z193⟩,⟨(R Z913 u86 86),Z4096,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u34 Z1822 34),(R Z5281 u102 102),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2532 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u24 Z373 24),Z3375,Z7459,(R u24 Z373 24)⟩,⟨(R Z1070 u86 86),(R Z4460 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2022,(R (R Z5395 u22 22) u86 86),Z2022,Z2022⟩,⟨Z2693,Z6713,Z2693,Z2693⟩⟩,⟨⟨(R u79 Z544 79),Z3591,Z7732,(R u79 Z544 79)⟩,⟨Z1341,(R (R Z4873 u102 102) u120 120),Z1341,Z1341⟩,⟨Z2136,(R Z5792 u102 102),Z2136,Z2136⟩,⟨(R u24 Z2872 24),(R (R Z6877 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3097 u44 44),Z7079,(R u1 Z101 1)⟩,⟨(R u15 Z735 15),Z3823,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5158 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,(R (R Z6152 u44 44) u108 108),Z2384,Z2384⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z3241 63),(R (R Z7285 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z966,(R (R Z4190 u22 22) u86 86),Z966,Z966⟩,⟨(R Z1869 u108 108),(R (R Z5315 u22 22) u86 86),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2548 49),Z6527,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3437,Z7586,(R u1 Z408 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4660,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2040,(R (R (R Z5415 u22 22) u86 86) u120 120),Z2040,Z2040⟩,⟨(R u113 Z2731 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z591 u44 44),Z3644,(R (R Z7803 u44 44) u108 108),(R Z591 u44 44)⟩,⟨(R Z1390 u95 95),(R (R Z4921 u22 22) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2185 u108 108),Z5819,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2952 113),Z6910,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩⟩,⟨⟨⟨Z156,(R u63 Z3128 63),(R (R Z7153 u44 44) u108 108),Z156⟩,⟨(R u15 Z760 15),Z3866,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5190 u120 120),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6223,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R Z295 u102 102),(R u63 Z3265 63),Z7341,(R Z295 u102 102)⟩,⟨(R u24 Z983 24),Z4248,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1920 u102 102),(R (R Z5348 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2606 49),Z6628,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z460,Z3493,(R (R Z7662 u44 44) u108 108),Z460⟩,⟨(R u90 Z1264 90),(R (R Z4735 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2063,(R Z5635 u120 120),Z2063,Z2063⟩,⟨Z2774,(R (R Z6788 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u15 Z622 15),Z3684,(R (R Z7833 u44 44) u108 108),(R u15 Z622 15)⟩,⟨(R u96 Z1426 96),(R (R Z4947 u22 22) u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2295,Z5858,Z2295,Z2295⟩,⟨(R Z2991 u26 26),(R (R Z6966 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u90 Z2998 90),Z6980,(R u1 Z5 1)⟩,⟨(R u79 Z647 79),Z3691,(R (R Z7843 u44 44) u108 108),(R u79 Z647 79)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z4987,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2315,(R Z5867 u120 120),Z2315,Z2315⟩⟩,⟨⟨Z162,(R u127 Z3153 127),(R (R Z7158 u44 44) u108 108),Z162⟩,⟨(R u79 Z785 79),Z3876,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1765,(R (R Z5196 u22 22) u86 86),Z1765,Z1765⟩,⟨(R Z2475 u44 44),Z6244,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨Z300,(R u63 Z3272 63),(R (R Z7348 u44 44) u108 108),Z300⟩,⟨(R u24 Z988 24),(R (R Z4261 u22 22) u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u34 Z1929 34),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2622 113),Z6645,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3501,Z7671,(R Z482 u26 26)⟩,⟨Z1287,(R Z4775 u102 102),Z1287,Z1287⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5677 u102 102) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z2779 u22 22),Z6822,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3025 63),Z7018,(R u65 Z29 65)⟩,⟨Z693,Z3741,Z693,Z693⟩,⟨Z1468,Z5060,Z1468,Z1468⟩,⟨Z2348,Z6019,Z2348,Z2348⟩⟩,⟨⟨Z182,Z3198,Z7186,Z182⟩,⟨(R u113 (R u65 Z856 65) 113),Z4028,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1800,Z5243,Z1800,Z1800⟩,⟨(R u49 Z2515 49),Z6408,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3327,(R (R Z7390 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1020,(R (R Z4300 u22 22) u86 86),Z1020,Z1020⟩,⟨Z1981,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1981,Z1981⟩,⟨Z2666,(R (R Z6680 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u90 Z505 90),Z3557,(R (R Z7713 u44 44) u108 108),(R u90 Z505 90)⟩,⟨(R u90 Z1330 90),(R (R Z4797 u22 22) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2112,(R Z5759 u102 102),Z2112,Z2112⟩,⟨(R u127 Z2846 127),Z6860,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3075,Z7056,(R u65 Z62 65)⟩,⟨Z717,Z3794,Z717,Z717⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z5086 u22 22) u86 86),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨Z2364,Z6096,Z2364,Z2364⟩⟩,⟨⟨(R u1 Z206 1),Z3225,(R (R Z7267 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z937,(R Z4112 u120 120),Z937,Z937⟩,⟨(R u34 Z1834 34),(R Z5289 u120 120),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2537 113),Z6499,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z390,Z3395,Z7472,Z390⟩,⟨Z1129,(R Z4606 u102 102),Z1129,Z1129⟩,⟨Z2029,(R (R Z5402 u22 22) u86 86),Z2029,Z2029⟩,⟨(R Z2698 u120 120),Z6723,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u79 Z556 79),Z3601,(R (R Z7782 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1362,Z4894,Z1362,Z1362⟩,⟨Z2146,(R Z5801 u102 102),Z2146,Z2146⟩,⟨(R u24 Z2879 24),Z6883,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3115,Z7115,(R u65 Z117 65)⟩,⟨(R u79 Z744 79),Z3842,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5163 u102 102),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R Z2395 u102 102),Z6199,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z258,(R u127 Z3249 127),Z7292,Z258⟩,⟨Z972,Z4214,Z972,Z972⟩,⟨(R Z1892 u33 33),(R (R Z5323 u22 22) u86 86),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2569 113),Z6591,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3455,(R (R Z7623 u44 44) u108 108),(R u1 Z426 1)⟩,⟨(R u24 Z1201 24),Z4688,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2045,(R (R Z5478 u102 102) u120 120),Z2045,Z2045⟩,⟨(R u113 Z2743 113),Z6752,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z608,Z3654,Z7812,Z608⟩,⟨Z1403,Z4933,Z1403,Z1403⟩,⟨(R Z2212 u44 44),Z5834,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2961,Z6921,Z2961,Z2961⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3005,Z6988,(R u1 Z12 1)⟩,⟨(R u79 Z658 79),Z3699,(R (R Z7847 u44 44) u108 108),(R u79 Z658 79)⟩,⟨(R u96 Z1437 96),(R Z5025 u102 102),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2326,(R Z5872 u120 120),Z2326,Z2326⟩⟩,⟨⟨Z166,(R u127 Z3164 127),(R (R Z7164 u44 44) u108 108),Z166⟩,⟨(R u79 Z789 79),Z3881,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1773,(R (R Z5201 u22 22) u86 86),Z1773,Z1773⟩,⟨(R Z2479 u44 44),(R (R Z6275 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),(R u127 Z3296 127),(R (R Z7365 u44 44) u108 108),(R u15 Z314 15)⟩,⟨Z999,(R (R Z4268 u22 22) u86 86),Z999,Z999⟩,⟨Z1934,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1934,Z1934⟩,⟨(R u113 Z2633 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z486,Z3519,(R (R Z7680 u44 44) u108 108),Z486⟩,⟨(R u90 Z1318 90),Z4782,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2083,Z5697,Z2083,Z2083⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6831,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3045 127),(R (R Z7027 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z697,Z3759,Z697,Z697⟩,⟨Z1478,Z5071,Z1478,Z1478⟩,⟨Z2352,Z6036,Z2352,Z2352⟩⟩,⟨⟨Z186,Z3208,Z7200,Z186⟩,⟨(R (R Z886 u22 22) u26 26),Z4044,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1813,Z5254,Z1813,Z1813⟩,⟨(R u113 Z2525 113),Z6428,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3341,Z7396,(R u24 Z356 24)⟩,⟨Z1037,(R (R Z4305 u22 22) u86 86),Z1037,Z1037⟩,⟨Z2006,(R (R (R Z5386 u22 22) u86 86) u102 102),Z2006,Z2006⟩,⟨Z2671,(R (R Z6687 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z517 15),Z3572,(R (R Z7718 u44 44) u108 108),(R u15 Z517 15)⟩,⟨(R u90 Z1334 90),(R Z4859 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2121,Z5770,Z2121,Z2121⟩,⟨(R u127 Z2852 127),Z6867,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3086,Z7067,(R u65 Z67 65)⟩,⟨Z721,Z3810,Z721,Z721⟩,⟨(R u90 Z1532 90),(R Z5118 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2368,Z6111,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z225 65),Z3229,Z7275,(R u65 Z225 65)⟩,⟨Z948,(R (R Z4126 u22 22) u86 86),Z948,Z948⟩,⟨Z1851,Z5303,Z1851,Z1851⟩,⟨Z2541,Z6508,Z2541,Z2541⟩⟩,⟨⟨(R Z400 u88 88),Z3415,(R (R Z7481 u44 44) u108 108),(R Z400 u88 88)⟩,⟨Z1148,Z4624,Z1148,Z1148⟩,⟨Z2033,(R (R Z5408 u22 22) u86 86),Z2033,Z2033⟩,⟨(R u49 Z2706 49),Z6727,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z568,Z3632,(R (R Z7790 u44 44) u108 108),Z568⟩,⟨Z1369,(R Z4901 u120 120),Z1369,Z1369⟩,⟨(R u34 Z2156 34),(R Z5810 u102 102),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u49 Z2921 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3121 u108 108),Z7126,(R u65 Z128 65)⟩,⟨(R u79 Z750 79),Z3849,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5177,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R Z2399 u102 102),Z6208,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R Z270 u22 22),(R u127 Z3254 127),(R (R Z7327 u44 44) u108 108),(R Z270 u22 22)⟩,⟨(R u24 Z976 24),Z4232,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1897 u33 33),(R (R Z5340 u22 22) u86 86),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2576 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3462,Z7628,(R u65 Z441 65)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u32 32),(R Z4710 u120 120),(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R u24 (R Z1208 u22 22) 24) u32 32)⟩,⟨Z2049,(R Z5595 u120 120),Z2049,Z2049⟩,⟨Z2753,Z6761,Z2753,Z2753⟩⟩,⟨⟨(R Z615 u108 108),Z3665,(R (R Z7823 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1416 u26 26) u32 32),(R (R Z4939 u22 22) u86 86),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2231,Z5843,Z2231,Z2231⟩,⟨Z2971,Z6930,Z2971,Z2971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z3009 90),Z7006,(R u65 Z21 65)⟩,⟨Z676,Z3716,Z676,Z676⟩,⟨Z1452,Z5032,Z1452,Z1452⟩,⟨Z2330,Z5963,Z2330,Z2330⟩⟩,⟨⟨Z174,Z3177,Z7169,Z174⟩,⟨(R u79 Z793 79),Z3885,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1787 u33 33),(R (R (R Z5205 u22 22) u86 86) u120 120),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2502 u108 108),Z6304,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),Z3318,Z7376,(R u15 Z320 15)⟩,⟨Z1006,(R (R Z4282 u22 22) u86 86),Z1006,Z1006⟩,⟨Z1940,(R (R Z5374 u22 22) u86 86),Z1940,Z1940⟩,⟨Z2647,Z6663,Z2647,Z2647⟩⟩,⟨⟨(R u90 Z495 90),Z3525,Z7685,(R u90 Z495 90)⟩,⟨(R u90 Z1322 90),(R (R Z4789 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2090,(R Z5706 u120 120),Z2090,Z2090⟩,⟨(R u63 Z2808 63),Z6835,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3056 127),Z7031,(R u1 Z38 1)⟩,⟨Z706,Z3763,Z706,Z706⟩,⟨(R Z1494 u95 95),(R (R Z5076 u22 22) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2356,Z6072,Z2356,Z2356⟩⟩,⟨⟨Z190,Z3214,(R (R Z7233 u44 44) u108 108),Z190⟩,⟨(R u90 Z904 90),(R (R Z4058 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1818,Z5273,Z1818,Z1818⟩,⟨(R u113 Z2529 113),Z6472,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z366,Z3357,(R (R Z7439 u44 44) u108 108),Z366⟩,⟨Z1063,(R (R Z4312 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2015,(R (R Z5391 u22 22) u86 86),Z2015,Z2015⟩,⟨Z2687,Z6696,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z531 15),Z3585,Z7727,(R u15 Z531 15)⟩,⟨(R u90 Z1338 90),(R Z4868 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2133,Z5782,Z2133,Z2133⟩,⟨(R u24 Z2866 24),(R (R Z6874 u44 44) u108 108),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3094 u44 44),Z7075,(R u1 Z91 1)⟩,⟨(R u15 Z730 15),Z3816,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1542 96),Z5137,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2378,Z6144,Z2378,Z2378⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z3237 63),Z7282,(R u65 Z233 65)⟩,⟨Z960,Z4176,Z960,Z960⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5310 u120 120),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u49 Z2545 49),Z6521,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3432,Z7575,(R Z404 u88 88)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4652,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2037,(R (R (R Z5412 u22 22) u86 86) u120 120),Z2037,Z2037⟩,⟨(R u49 Z2718 49),Z6735,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3639,Z7800,(R Z587 u44 44)⟩,⟨Z1387,(R Z4912 u102 102),Z1387,Z1387⟩,⟨Z2181,(R (R Z5814 u102 102) u120 120),Z2181,Z2181⟩,⟨(R u113 Z2943 113),Z6901,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩⟩,⟨⟨⟨Z146,(R u63 Z3125 63),Z7149,Z146⟩,⟨(R (R u79 Z757 79) u95 95),Z3861,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u34 Z1723 34),Z5183,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6215 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z275,(R u127 Z3260 127),Z7336,Z275⟩,⟨Z980,(R Z4242 u120 120),Z980,Z980⟩,⟨Z1917,(R (R Z5345 u22 22) u86 86),Z1917,Z1917⟩,⟨(R u49 Z2596 49),Z6619,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3488,Z7640,(R u65 Z450 65)⟩,⟨(R Z1259 u26 26),(R Z4724 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2053,(R Z5621 u102 102),Z2053,Z2053⟩,⟨Z2764,Z6776,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z619 15),Z3680,Z7828,(R u15 Z619 15)⟩,⟨(R u90 Z1423 90),(R (R Z4944 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2238 u108 108),Z5852,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2988 u26 26),Z6944,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3018,Z7012,(R u65 Z25 65)⟩,⟨Z688,Z3733,Z688,Z688⟩,⟨Z1456,Z5053,Z1456,Z1456⟩,⟨Z2343,Z6007,Z2343,Z2343⟩⟩,⟨⟨Z178,Z3190,Z7180,Z178⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z3988 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1796,Z5235,Z1796,Z1796⟩,⟨(R u49 Z2509 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3323,Z7382,(R u79 Z335 79)⟩,⟨Z1016,(R (R Z4290 u22 22) u86 86),Z1016,Z1016⟩,⟨Z1944,(R (R Z5378 u22 22) u86 86),Z1944,Z1944⟩,⟨Z2656,(R (R Z6675 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z500,Z3547,Z7703,Z500⟩,⟨(R u90 Z1326 90),(R (R Z4793 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2107 u33 33),(R Z5755 u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z2823 63),Z6849,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u127 Z3063 127),Z7041,(R u34 (R u1 Z42 1) 34)⟩,⟨Z712,Z3769,Z712,Z712⟩,⟨(R Z1499 u95 95),(R (R Z5081 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2360,(R (R Z6083 u44 44) u108 108),Z2360,Z2360⟩⟩,⟨⟨Z194,Z3221,Z7246,Z194⟩,⟨Z917,Z4104,Z917,Z917⟩,⟨Z1824,(R (R Z5282 u102 102) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2533 113),Z6481,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z375,Z3378,(R (R Z7463 u44 44) u108 108),Z375⟩,⟨(R Z1071 u86 86),(R Z4554 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2024,(R (R Z5396 u22 22) u86 86),Z2024,Z2024⟩,⟨(R Z2694 u120 120),Z6714,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u79 Z545 79),Z3593,(R (R Z7771 u44 44) u108 108),(R u79 Z545 79)⟩,⟨Z1343,Z4879,Z1343,Z1343⟩,⟨(R u34 Z2141 34),(R (R Z5793 u102 102) u120 120),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u24 Z2874 24),Z6879,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3099,Z7099,(R u1 Z103 1)⟩,⟨(R u15 Z737 15),Z3828,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5159 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,Z6163,Z2386,Z2386⟩⟩,⟨⟨Z244,(R u63 Z3242 63),(R (R Z7286 u44 44) u108 108),Z244⟩,⟨Z967,(R (R Z4192 u22 22) u86 86),Z967,Z967⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z5317 u22 22) u86 86),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6580,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3439,(R (R Z7600 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R Z1181 u95 95),Z4672,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2041,(R (R (R Z5416 u22 22) u86 86) u120 120),Z2041,Z2041⟩,⟨(R u113 Z2732 113),Z6744,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z593,Z3645,(R (R Z7808 u44 44) u108 108),Z593⟩,⟨(R Z1392 u95 95),Z4924,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5824,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u113 Z2953 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩⟩,⟨⟨⟨Z158,(R u63 Z3136 63),Z7154,Z158⟩,⟨(R u15 Z762 15),Z3868,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5191 u120 120),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6227,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R u63 Z3266 63),Z7342,(R (R Z296 u86 86) u102 102)⟩,⟨Z984,Z4252,Z984,Z984⟩,⟨(R Z1922 u102 102),(R (R (R Z5349 u22 22) u86 86) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2607 49),Z6632,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z466,Z3495,Z7665,Z466⟩,⟨(R u90 Z1265 90),Z4747,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2065,Z5643,Z2065,Z2065⟩,⟨(R Z2775 u22 22),Z6790,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z630 15),Z3686,(R (R Z7834 u44 44) u108 108),(R u15 Z630 15)⟩,⟨(R u96 Z1427 96),(R (R Z4948 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2300,Z5859,Z2300,Z2300⟩,⟨Z2992,Z6975,Z2992,Z2992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u90 Z3001 90),Z6983,(R u1 Z6 1)⟩,⟨(R u79 Z648 79),Z3694,(R (R Z7844 u44 44) u108 108),(R u79 Z648 79)⟩,⟨(R u90 Z1434 90),Z4998,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2317,(R Z5869 u120 120),Z2317,Z2317⟩⟩,⟨⟨Z163,(R u127 Z3154 127),Z7159,Z163⟩,⟨(R u79 Z786 79),Z3878,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,(R (R Z5198 u22 22) u86 86),Z1770,Z1770⟩,⟨(R Z2476 u44 44),Z6247,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),(R u127 Z3291 127),Z7350,(R u15 Z305 15)⟩,⟨(R u24 Z989 24),(R (R Z4262 u22 22) u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u34 Z1930 34),(R (R Z5355 u22 22) u86 86),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2623 113),Z6647,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3503,(R (R Z7673 u44 44) u108 108),(R Z483 u26 26)⟩,⟨(R u90 Z1315 90),Z4776,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5679 u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6824 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3031 63),Z7019,(R u65 Z30 65)⟩,⟨Z694,Z3746,Z694,Z694⟩,⟨Z1469,(R Z5064 u102 102),Z1469,Z1469⟩,⟨Z2349,Z6023,Z2349,Z2349⟩⟩,⟨⟨Z183,Z3200,Z7187,Z183⟩,⟨(R u113 (R u65 Z857 65) 113),Z4034,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R Z5244 u120 120),Z1808,Z1808⟩,⟨(R u49 Z2518 49),Z6416,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3328,(R (R Z7391 u44 44) u108 108),(R u79 Z346 79)⟩,⟨(R Z1021 u88 88),(R (R (R Z4301 u22 22) u86 86) u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2001,(R (R (R Z5383 u22 22) u86 86) u102 102),Z2001,Z2001⟩,⟨Z2667,(R (R Z6683 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨Z507,Z3559,Z7714,Z507⟩,⟨(R u90 Z1331 90),(R (R Z4798 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2113,(R Z5760 u102 102),Z2113,Z2113⟩,⟨(R u127 Z2847 127),Z6861,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3080,(R (R Z7063 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z718,Z3795,Z718,Z718⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5087 u22 22) u86 86),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2365,Z6100,Z2365,Z2365⟩⟩,⟨⟨(R u1 Z212 1),Z3226,Z7268,(R u1 Z212 1)⟩,⟨Z939,Z4120,Z939,Z939⟩,⟨Z1837,Z5290,Z1837,Z1837⟩,⟨(R u113 Z2538 113),Z6503,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z392,Z3399,(R (R Z7474 u44 44) u108 108),Z392⟩,⟨(R u24 Z1130 24),(R (R Z4610 u102 102) u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2030,(R (R Z5404 u22 22) u86 86),Z2030,Z2030⟩,⟨(R Z2699 u120 120),Z6724,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u79 Z557 79),Z3602,(R (R Z7787 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1363,(R Z4895 u120 120),Z1363,Z1363⟩,⟨(R u34 Z2153 34),(R Z5803 u102 102),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2880,Z6890,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3118 u108 108),Z7121,(R u65 Z118 65)⟩,⟨(R u79 Z746 79),Z3845,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5164 u102 102),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R Z2396 u102 102),Z6200,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z262,(R u127 Z3250 127),(R (R Z7302 u44 44) u108 108),Z262⟩,⟨Z973,(R Z4220 u102 102),Z973,Z973⟩,⟨(R Z1893 u33 33),(R (R (R Z5324 u22 22) u86 86) u120 120),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2571 113),Z6595,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3456,(R (R Z7624 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R (R u24 (R Z1203 u22 22) 24) u32 32),Z4694,(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R u24 (R Z1203 u22 22) 24) u32 32)⟩,⟨Z2046,Z5495,Z2046,Z2046⟩,⟨(R u113 Z2744 113),Z6756,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z612,Z3656,Z7813,Z612⟩,⟨Z1404,(R Z4934 u120 120),Z1404,Z1404⟩,⟨(R Z2214 u44 44),(R Z5835 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,Z6925,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u90 Z3006 90),Z6991,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z659 79),Z3701,(R (R Z7848 u44 44) u108 108),(R u79 Z659 79)⟩,⟨(R u96 Z1438 96),(R (R Z5026 u102 102) u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2327,Z5886,Z2327,Z2327⟩⟩,⟨⟨Z167,(R u127 Z3165 127),(R (R Z7165 u44 44) u108 108),Z167⟩,⟨(R u96 (R u79 Z790 79) 96),Z3882,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1782,(R (R Z5202 u22 22) u86 86),Z1782,Z1782⟩,⟨Z2494,(R (R Z6276 u44 44) u108 108),Z2494,Z2494⟩⟩,⟨⟨(R u15 Z315 15),(R u127 (R u96 Z3297 96) 127),(R (R Z7372 u44 44) u108 108),(R u15 Z315 15)⟩,⟨Z1000,(R (R Z4274 u22 22) u86 86),Z1000,Z1000⟩,⟨(R u34 Z1935 34),(R (R Z5361 u22 22) u86 86),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2634 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3521,(R (R Z7681 u44 44) u108 108),(R u90 Z488 90)⟩,⟨(R u90 Z1319 90),(R (R Z4784 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2084,(R Z5699 u120 120),Z2084,Z2084⟩,⟨(R (R Z2804 u86 86) u102 102),Z6832,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3049 127),(R (R Z7028 u44 44) u108 108),Z35⟩,⟨Z702,Z3760,Z702,Z702⟩,⟨Z1481,Z5072,Z1481,Z1481⟩,⟨Z2353,Z6052,Z2353,Z2353⟩⟩,⟨⟨Z187,Z3209,(R (R Z7222 u44 44) u108 108),Z187⟩,⟨(R Z887 u22 22),Z4046,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1814,(R Z5255 u120 120),Z1814,Z1814⟩,⟨(R u113 Z2526 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3351,Z7397,(R u24 Z359 24)⟩,⟨(R Z1045 u22 22),(R (R Z4306 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2007,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),Z2007,Z2007⟩,⟨Z2681,(R (R Z6688 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u15 Z518 15),Z3575,(R (R Z7724 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u90 Z1335 90),Z4863,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2122,Z5775,Z2122,Z2122⟩,⟨(R Z2855 u120 120),(R (R Z6869 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3089,Z7069,(R u65 Z69 65)⟩,⟨(R u15 Z726 15),Z3811,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u90 Z1533 90),Z5123,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2369,Z6112,Z2369,Z2369⟩⟩,⟨⟨(R u65 Z226 65),(R u63 Z3233 63),Z7276,(R u65 Z226 65)⟩,⟨Z949,(R (R Z4128 u22 22) u86 86),Z949,Z949⟩,⟨Z1854,(R Z5307 u120 120),Z1854,Z1854⟩,⟨(R u49 Z2542 49),Z6512,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z401,Z3417,(R (R Z7482 u44 44) u108 108),Z401⟩,⟨Z1155,Z4634,Z1155,Z1155⟩,⟨Z2034,(R (R (R Z5409 u22 22) u86 86) u120 120),Z2034,Z2034⟩,⟨(R u49 Z2707 49),Z6728,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z577,Z3633,Z7794,Z577⟩,⟨Z1375,Z4904,Z1375,Z1375⟩,⟨Z2168,(R (R Z5811 u102 102) u120 120),Z2168,Z2168⟩,⟨(R u49 Z2930 49),Z6897,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3122 u108 108),(R (R Z7140 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u79 Z751 79),Z3854,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5178,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2400 u102 102),Z6211,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R Z271 u22 22),(R u127 Z3255 127),Z7329,(R Z271 u22 22)⟩,⟨(R u24 Z977 24),Z4236,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1911,(R (R Z5342 u22 22) u86 86),Z1911,Z1911⟩,⟨(R Z2593 u98 98),(R (R Z6612 u44 44) u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u65 Z446 65),Z3463,Z7630,(R u65 Z446 65)⟩,⟨Z1235,(R Z4712 u120 120),Z1235,Z1235⟩,⟨Z2050,Z5597,Z2050,Z2050⟩,⟨Z2755,Z6762,Z2755,Z2755⟩⟩,⟨⟨(R Z616 u108 108),Z3668,(R (R Z7824 u44 44) u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z4940 u22 22) u86 86),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2235,Z5845,Z2235,Z2235⟩,⟨Z2976,Z6931,Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u90 Z3010 90),Z7007,(R u65 Z22 65)⟩,⟨Z677,Z3719,Z677,Z677⟩,⟨Z1453,Z5043,Z1453,Z1453⟩,⟨Z2338,Z5985,Z2338,Z2338⟩⟩,⟨⟨Z175,Z3182,Z7170,Z175⟩,⟨(R u96 (R u79 Z794 79) 96),Z3886,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1788 u33 33),(R (R Z5206 u22 22) u86 86),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2503 u108 108),Z6307,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u79 Z328 79),Z3319,(R (R Z7378 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1010,(R (R Z4284 u22 22) u86 86),Z1010,Z1010⟩,⟨(R u34 Z1941 34),(R (R Z5375 u22 22) u86 86),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2652,Z6667,Z2652,Z2652⟩⟩,⟨⟨Z496,Z3536,Z7686,Z496⟩,⟨(R u90 Z1323 90),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2096,Z5707,Z2096,Z2096⟩,⟨(R u63 Z2811 63),Z6836,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u127 Z3057 127),Z7032,(R u34 (R u1 Z39 1) 34)⟩,⟨Z708,Z3764,Z708,Z708⟩,⟨(R Z1495 u95 95),(R (R Z5078 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2357,Z6079,Z2357,Z2357⟩⟩,⟨⟨Z191,Z3215,Z7235,Z191⟩,⟨(R u90 Z905 90),(R (R Z4060 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u34 Z1819 34),(R Z5274 u120 120),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2530 113),(R (R Z6473 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3359,Z7441,(R u24 Z369 24)⟩,⟨Z1064,Z4354,Z1064,Z1064⟩,⟨Z2016,(R (R Z5393 u22 22) u86 86),Z2016,Z2016⟩,⟨Z2688,Z6703,Z2688,Z2688⟩⟩,⟨⟨(R u79 Z539 79),Z3587,Z7730,(R u79 Z539 79)⟩,⟨(R u90 Z1339 90),(R Z4871 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2134,(R Z5783 u120 120),Z2134,Z2134⟩,⟨Z2870,(R (R Z6875 u44 44) u108 108),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3095 u44 44),Z7076,(R u1 Z92 1)⟩,⟨(R u15 Z731 15),Z3817,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u90 Z1545 90),(R Z5148 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2380,Z6147,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z3238 63),(R (R Z7283 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z964,(R Z4180 u120 120),Z964,Z964⟩,⟨(R Z1867 u98 98),(R Z5311 u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2546 49),Z6523,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3433,(R (R Z7583 u44 44) u108 108),(R Z405 u88 88)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4656,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2038,(R (R Z5413 u22 22) u86 86),Z2038,Z2038⟩,⟨(R u49 Z2719 49),Z6737,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z588 u44 44),Z3641,Z7801,(R Z588 u44 44)⟩,⟨(R Z1388 u95 95),Z4917,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z5815 u102 102) u120 120),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u113 Z2946 113),Z6905,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩⟩,⟨⟨⟨Z150,(R u63 Z3126 63),Z7150,Z150⟩,⟨Z758,Z3863,Z758,Z758⟩,⟨(R u34 Z1726 34),Z5186,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6216 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z284,(R u127 (R Z3263 u95 95) 127),(R (R Z7338 u44 44) u108 108),Z284⟩,⟨(R u24 Z981 24),(R Z4244 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1918 u102 102),(R (R Z5346 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2597 49),Z6623,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3489,(R (R Z7655 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R Z1260 u26 26),(R Z4726 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2055,(R Z5624 u102 102),Z2055,Z2055⟩,⟨Z2765,Z6782,Z2765,Z2765⟩⟩,⟨⟨(R u15 Z620 15),Z3682,Z7830,(R u15 Z620 15)⟩,⟨(R u90 Z1424 90),(R (R Z4945 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2240 u108 108),Z5853,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2989 u26 26),Z6960,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3019 63),Z7013,(R u65 Z26 65)⟩,⟨Z689,Z3735,Z689,Z689⟩,⟨Z1464,(R Z5055 u120 120),Z1464,Z1464⟩,⟨Z2344,(R (R Z6011 u44 44) u108 108),Z2344,Z2344⟩⟩,⟨⟨Z179,Z3194,Z7181,Z179⟩,⟨(R u49 (R u1 Z831 1) 49),Z3992,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1797,(R Z5238 u102 102),Z1797,Z1797⟩,⟨(R u49 Z2510 49),(R (R Z6332 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3324,(R (R Z7383 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R Z1017 u88 88),(R (R Z4292 u22 22) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1948,(R (R (R Z5379 u22 22) u86 86) u120 120),Z1948,Z1948⟩,⟨Z2658,(R (R Z6676 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u90 Z501 90),Z3550,Z7705,(R u90 Z501 90)⟩,⟨(R u90 Z1327 90),(R (R Z4794 u22 22) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2108 u33 33),(R Z5756 u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z2824 63),(R (R Z6851 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3068,(R (R Z7048 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z714,Z3771,Z714,Z714⟩,⟨Z1500,(R (R Z5082 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2361,(R (R Z6084 u44 44) u108 108),Z2361,Z2361⟩⟩,⟨⟨(R u1 Z195 1),Z3222,(R (R Z7260 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z922,Z4106,Z922,Z922⟩,⟨Z1828,(R Z5283 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2534 113),Z6483,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z380,Z3380,Z7465,Z380⟩,⟨(R Z1072 u86 86),Z4570,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2025,(R (R Z5399 u22 22) u86 86),Z2025,Z2025⟩,⟨(R Z2695 u120 120),Z6716,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z550 79),Z3595,(R (R Z7777 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1344,(R Z4880 u120 120),Z1344,Z1344⟩,⟨Z2143,(R Z5797 u102 102),Z2143,Z2143⟩,⟨(R u24 Z2875 24),Z6880,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3106,(R (R Z7102 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u15 Z741 15),Z3829,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u96 Z1644 96),(R Z5160 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2387,Z6164,Z2387,Z2387⟩⟩,⟨⟨Z247,(R u63 Z3243 63),Z7288,Z247⟩,⟨Z969,Z4194,Z969,Z969⟩,⟨Z1871,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1871,Z1871⟩,⟨(R u49 Z2550 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3451,(R (R Z7613 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R u24 Z1188 24),Z4678,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2042,(R (R Z5417 u22 22) u86 86),Z2042,Z2042⟩,⟨(R u113 Z2733 113),Z6747,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z599,Z3649,(R (R Z7809 u44 44) u108 108),Z599⟩,⟨(R Z1393 u95 95),Z4925,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5828,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u113 Z2955 113),Z6914,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩⟩,⟨⟨⟨Z159,(R u63 Z3140 63),Z7155,Z159⟩,⟨(R u15 Z763 15),Z3873,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5192,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6228,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R u63 Z3267 63),Z7344,(R (R Z297 u86 86) u102 102)⟩,⟨Z985,(R (R Z4253 u22 22) u86 86),Z985,Z985⟩,⟨Z1923,(R (R Z5350 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u49 Z2608 49),(R (R Z6633 u44 44) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z470,Z3496,(R (R Z7668 u44 44) u108 108),Z470⟩,⟨(R u90 Z1267 90),(R (R Z4752 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2074,Z5649,Z2074,Z2074⟩,⟨(R Z2776 u22 22),Z6791,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z634 15),Z3688,(R (R Z7835 u44 44) u108 108),(R u15 Z634 15)⟩,⟨Z1429,(R (R (R Z4949 u22 22) u86 86) u120 120),Z1429,Z1429⟩,⟨Z2305,(R Z5861 u120 120),Z2305,Z2305⟩,⟨Z2994,(R (R Z6977 u44 44) u108 108),Z2994,Z2994⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39532 ok39532)

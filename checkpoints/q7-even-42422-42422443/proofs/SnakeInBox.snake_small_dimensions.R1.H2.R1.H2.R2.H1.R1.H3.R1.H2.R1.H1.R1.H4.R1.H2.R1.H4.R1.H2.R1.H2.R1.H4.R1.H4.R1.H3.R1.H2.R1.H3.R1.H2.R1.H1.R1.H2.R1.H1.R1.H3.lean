import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 9003001997752602951730) (lf 57349)) (node (lf 30239724199943) (lf 7600869300864496861228) (lf 30239724199943) (lf 30239724199943)) (node (lf 6107553867) (lf 1044916484390510612) (lf 6107553867) (lf 6107553867)) (node (lf 16175194345) (lf 8117396129536604045320) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624270987) (lf 3277173) (lf 8707908153360427843666) (lf 13624270987)) (node (lf 11745468561) (lf 117659824472116) (lf 11745468561) (lf 11745468561)) (node (lf 7986667603) (lf 1098983323579875366) (lf 7986667603) (lf 7986667603)) (node (lf 16577781975) (lf 8560090967907697573900) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 102265050841116) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 131956428636256) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 129749620613180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 828743699323617300) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 98967723868206) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 765688908842614796) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925227) (lf 1099000919389798492) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 909834881834975268) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 8560172056890246201400) (lf 1409359877)) (node (lf 10994736874783114616842) (lf 7896134299634698403884) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7315628107) (lf 12818284580) (lf 7315628107) (lf 7315628107)) (node (lf 7852679219) (lf 8560181037701221892104) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (node (lf 11289668611578937106450) (lf 138550679928886) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1794139) (lf 97862910705714) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 7305793435686459179020) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99516339626117) (lf 6862999529118679597084) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 105014501302310) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990891) (lf 1044942872669577284) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 8117450179329202356244) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084564) (lf 102266795671606) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 95509714830349899516968988) (lf 909804096918732812) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1941613) (lf 7453115184498247565320) (lf 1941613) (lf 1941613)) (node (lf 3227941) (lf 9002812839971183280166) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3490139) (lf 990900775847247932) (lf 1105927)) (node (lf 33538124898341) (lf 6862999539014284247086) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714439) (lf 122610311200804) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 7305577262904345001996) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 136349106503696) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 9150512907644345892928) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 8707854071681992327180) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 7896134290838605381660) (lf 14429905047) (lf 14429905047)) (node (lf 8120705081) (lf 828737104602660872) (lf 8120705081) (lf 8120705081)) (node (lf 16443613413) (lf 1062958370959122502) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 8707908119275567382548) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 1572928) (lf 1269903) (lf 1269903)) (node (lf 12953526433) (lf 1099000914021089292) (lf 12953526433) (lf 12953526433)) (node (lf 9298240007368016167084) (lf 801715503818375176) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359023) (lf 1062942977796046890) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1140924421) (lf 3178857) (lf 8560199085085080240196) (lf 1140924421)) (node (lf 1433647) (lf 9150404814656219037748) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 122606687060006) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 6567788564747913576460) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971768328) (lf 113259361976336) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 138552290541646) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553499295962) (lf 1098983324787834936) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792889672658288700) (lf 6567806583544469602324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 9298167905236374257692) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 1044909887320743944) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 1098989367538212938) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 945853783786012708) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 131955757547606) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 105013293056020) (lf 15503909063) (lf 15503909063)) (node (lf 16040911055) (lf 8707628889501600137224) (lf 16040911055) (lf 16040911055)) (node (lf 3506491) (lf 7748515314347014651954) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 882806686598266936) (lf 155655)) (node (lf 1324114369164140550) (lf 9297969755648862617644) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 129207314800843) (lf 1062972117538930708) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 882780298319200264) (lf 16175177961) (lf 16175177961))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953428113) (lf 138550545711156) (lf 12953428113) (lf 12953428113)) (node (lf 135804116164759) (lf 1004410480452206634) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 7231952416195958210572) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 138554572243056) (lf 65424633258023) (lf 65424633258023)) (node (lf 843877) (lf 891820484734795844) (lf 843877) (lf 843877)) (node (lf 909407) (lf 8117396136133673811988) (lf 909407) (lf 909407))) (node (node (lf 85837127537679366701088780) (lf 123156980039726) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738221977629) (lf 860288693293219852) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255266859) (lf 1099005860212703327) (lf 8255266859) (lf 8255266859)) (node (lf 3277083) (lf 1098986069003108388) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 8707773031077955321912) (lf 2483134469)) (node (lf 129204361732267) (lf 119858310889516) (lf 129204361732267) (lf 129204361732267)) (node (lf 6241689613) (lf 122608700391460) (lf 6241689613) (lf 6241689613)) (node (lf 8255332403) (lf 8707773004689676255240) (lf 8255332403) (lf 8255332403))) (node (node (lf 774698310208405636) (lf 7084252365015470014480) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619602099) (lf 9150449853951027707962) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139091) (lf 882803389875388466) (lf 138003542139091) (lf 138003542139091)) (node (lf 1121531563521933496) (lf 8560172032700990390284) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 98966046916740) (lf 8264952078723155656732) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 1004379691844468744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 1062972120760156228) (lf 7852597349) (lf 7852597349)) (node (lf 1827007) (lf 7453376399873705295892) (lf 1827007) (lf 1827007))) (node (node (lf 270363) (lf 131953610063926) (lf 270363) (lf 270363)) (node (lf 516151) (lf 1004418175020449804) (lf 516151) (lf 516151)) (node (lf 68727060930605) (lf 8707493781512778776584) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162407) (lf 1062940778772791334) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 1044946171204288572) (lf 4765048839)) (node (lf 59927477723179) (lf 102266258800686) (lf 59927477723179) (lf 59927477723179)) (node (lf 1843407) (lf 129755190755364) (lf 1843407) (lf 1843407)) (node (lf 13724936103172250681396) (lf 9002677717688710758412) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11745222795) (lf 8264916043329066860560) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 123158187999296) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555816989) (lf 882810542673657912) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 765693303332306964) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3825393673) (lf 9150512887853136592924) (lf 3825393673) (lf 3825393673)) (node (lf 136902151184567) (lf 122604673794056) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 945866978798223434) (lf 1892455) (lf 1892455)) (node (lf 17249018081) (lf 1062940778772611108) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564823) (lf 136352327729216) (lf 1564823) (lf 1564823)) (node (lf 178127595151364) (lf 860278798225293332) (lf 178127595151364) (lf 178127595151364)) (node (lf 1135039063399366828) (lf 891787497707962376) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3162419) (lf 8707908131370195288106) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3178861) (lf 8707854102468317904964) (lf 1138699)) (node (lf 11142328850567594819598) (lf 8855274923874838855732) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1522279352254488594) (lf 891817740720455718) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 1135043461982748852) (lf 8560036924712169029644) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731940489) (lf 123154966773776) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 8855419053356566134862) (lf 64324987297813) (lf 64324987297813)) (node (lf 138553499295900) (lf 107758515421244) (lf 138553499295900) (lf 138553499295900)) (node (lf 139105067180253) (lf 8707628896098669903892) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550643867) (lf 98967589650476) (lf 12550643867) (lf 12550643867)) (node (lf 138001260044443) (lf 1098953083654496264) (lf 138001260044443) (lf 138001260044443)) (node (lf 13282196226605860044900) (lf 1044950569250971730) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211529) (lf 101159096746020) (lf 3211529) (lf 3211529))) (node (node (lf 12953329821) (lf 136354475212896) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575865442438) (lf 1004410478975811604) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1974385) (lf 7305712368694143107080) (lf 1974385) (lf 1974385)) (node (lf 3277117) (lf 9002893911361545863218) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 990893079265771576) (lf 1138821)) (node (lf 126456052433063) (lf 7084387488397454164012) (lf 126456052433063) (lf 126456052433063)) (node (lf 128657491869899) (lf 91265840758820) (lf 128657491869899) (lf 128657491869899)) (node (lf 17248952553) (lf 990866690986704904) (lf 17248952553) (lf 17248952553))) (node (node (lf 1946296333) (lf 3391869) (lf 1946296333) (lf 1946296333)) (node (lf 131953073684624) (lf 102266795671606) (lf 131953073684624) (lf 131953073684624)) (node (lf 1108007568553951382) (lf 1044928579018416170) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131065) (lf 8707691942095406694412) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013756563) (lf 6641602571436743295004) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 9150666042126304673878) (lf 101717107957911) (lf 101717107957911)) (node (lf 942183) (lf 1004413780731969604) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 882786895388966932) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 113261777895476) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 76972189777932) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726091) (lf 1099008066416705644) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 1062960569982205988) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 9003002001051137835064) (lf 4630814725)) (node (lf 102816082649227) (lf 8265105209906579554348) (lf 102816082649227) (lf 102816082649227)) (node (lf 1495254456089477132) (lf 111063492804644) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16443662547) (lf 8707854069482969071624) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 9150287701274697891856) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 117660227125306) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407855819) (lf 1004418177570586674) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 8707754992490189996044) (lf 8389615707) (lf 8389615707))) (node (node (lf 450583) (lf 102265050841116) (lf 450583) (lf 450583)) (node (lf 3825655861) (lf 105012487553032) (lf 3825655861) (lf 3825655861)) (node (lf 7315693637) (lf 909835982755938374) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 8117477200926966628372) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 113262180548666) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 1044940126306500620) (lf 1564855) (lf 1564855)) (node (lf 139104396091627) (lf 666607515668217864) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326247) (lf 7231925411090868355114) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1062964968028782652) (lf 13355786375)) (node (lf 59926403915789) (lf 123156980039726) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101190289) (lf 134148203995172) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028083) (lf 76969840771084) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 98965710602256) (lf 13892968591) (lf 13892968591)) (node (lf 29140480991253) (lf 9150566950839874437184) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321693) (lf 1004411580903374904) (lf 6510321693) (lf 6510321693)) (node (lf 70926889492541) (lf 882786895388770324) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3825377289) (lf 123155772080156) (lf 3825377289) (lf 3825377289)) (node (lf 1116998273120780468) (lf 891787499385962504) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6912794663) (lf 1004423676739420234) (lf 6912794663) (lf 6912794663)) (node (lf 9482761497348356702400) (lf 891806189405683748) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8191210140627507527822) (lf 138552290541646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1468229559387799623) (lf 1004396185324437524) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7584210991) (lf 1098953083654012936) (lf 7584210991) (lf 7584210991)) (node (lf 3326259) (lf 882803388063383602) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2885804043) (lf 3408241) (lf 8707908146763358076998) (lf 2885804043)) (node (lf 11745419407) (lf 8043645206227906461748) (lf 11745419407) (lf 11745419407)) (node (lf 133605361344659) (lf 945860936248999974) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 7231889365801174908940) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187977) (lf 8265105194513416765456) (lf 1187977) (lf 1187977)) (node (lf 134702591025301) (lf 119861129461846) (lf 134702591025301) (lf 134702591025301)) (node (lf 778327) (lf 111057050353724) (lf 778327) (lf 778327)) (node (lf 139104664527069) (lf 7231925398996240449556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627467) (lf 113261241024556) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998013082) (lf 1004384090159480844) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1621361844068098150) (lf 1098993770618060882) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244301) (lf 1062950674377408548) (lf 3244301) (lf 3244301))) (node (node (lf 15101075617) (lf 138555109113976) (lf 15101075617) (lf 15101075617)) (node (lf 1630345) (lf 909808494965243924) (lf 1630345) (lf 1630345)) (node (lf 13577380161132323242088) (lf 8560090965708674318344) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408193) (lf 9002902918560800620594) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 7305793459875714990136) (lf 1204363)) (node (lf 1400875) (lf 8265006130714777223212) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212746) (lf 122607492284452) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1990771) (lf 7305793433487435923464) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 794711) (lf 1098971775352168490) (lf 794711) (lf 794711)) (node (lf 136905775456441) (lf 990868890009960460) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 8264916049926136627228) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 9298240000213807661152) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925349) (lf 990899682979577924) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 1044916484390223892) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 123157382692916) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570745373) (lf 1004410478438940684) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250187) (lf 6567671468958578475016) (lf 16846250187) (lf 16846250187)) (node (lf 3490079) (lf 1062977062656868388) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 990899676335603772) (lf 10000375941)) (node (lf 1053937981860438154) (lf 9298140892434703007788) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100949364644899552838074382) (lf 115455096930340) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315731) (lf 666609713080860684) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 102264245534736) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620331187) (lf 8265123232001670463546) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9224371956933029675210) (lf 1062972119552196658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 9002920912068589207564) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 8265006121918684200988) (lf 12282159251) (lf 12282159251)) (node (lf 8120639543) (lf 1004393985495842824) (lf 8120639543) (lf 8120639543)) (node (lf 6778560549) (lf 990900776048754758) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 8560235087493820203028) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 131953878499386) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601592) (lf 1062926485121916940) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507057823917) (lf 8559955857719852957704) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260715) (lf 8707691958588081111082) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 1062977062656868412) (lf 13355901063)) (node (lf 15906218155) (lf 6863008549512073887796) (lf 15906218155) (lf 15906218155)) (node (lf 1974417) (lf 1004400584578973734) (lf 1974417) (lf 1974417)) (node (lf 139104933028021) (lf 990868890009763852) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 18143082815497) (lf 9150422809263519252496) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538930286613) (lf 117661569302606) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103322218715) (lf 1044936275599810616) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 1098959680723779604) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 8043744272225569259548) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 945830694914506760) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 1062960575552520266) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 97860561813540) (lf 3260675) (lf 3260675))) (node (node (lf 6509830173) (lf 1966192) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511622) (lf 1004400583371014164) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175194319) (lf 765686707470549000) (lf 16175194319) (lf 16175194319)) (node (lf 3277113) (lf 1062947375842558002) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10403029131) (lf 3506545) (lf 8707908148962381332554) (lf 10403029131)) (node (lf 131403384971407) (lf 9298023803242437673012) (lf 131403384971407) (lf 131403384971407)) (node (lf 133055538421906) (lf 1044940128051331110) (lf 133055538421906) (lf 133055538421906)) (node (lf 16712130775) (lf 8560054939110678544396) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 94568469331996) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 138552827412566) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827031) (lf 120952655151164) (lf 1827031) (lf 1827031)) (node (lf 1153060609606910172) (lf 8117369114535909539860) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 860278797688422412) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803301) (lf 1044957723861254236) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490065) (lf 120952453562404) (lf 3490065) (lf 3490065))) (node (node (lf 1315106069726666756) (lf 7084333445201925619756) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 15637979273) (lf 1004418175557320724) (lf 15637979273) (lf 15637979273)) (node (lf 1657395039200706664) (lf 7231952413996934955016) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522881) (lf 8560235103986494619698) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 8707908135768241799218) (lf 90117)) (node (lf 56628540203047) (lf 98967589650476) (lf 56628540203047) (lf 56628540203047)) (node (lf 7181295691) (lf 1044957719029415956) (lf 7181295691) (lf 7181295691)) (node (lf 16175194345) (lf 8560117987306438590472) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 3309941) (lf 9003056064037875679324) (lf 11476885643)) (node (lf 16174669997) (lf 119858847760436) (lf 16174669997) (lf 16174669997)) (node (lf 5839052823) (lf 1099000915765919782) (lf 5839052823) (lf 5839052823)) (node (lf 16577781943) (lf 8707664920497642422284) (lf 16577781943) (lf 16577781943))) (node (node (lf 82814444134824463330082835) (lf 105563585773596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 136354475212896) (lf 31339772698647) (lf 31339772698647)) (node (lf 17248821469) (lf 129757338239036) (lf 17248821469) (lf 17248821469)) (node (lf 1007727) (lf 7231952420594004721684) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 105564793733166) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 860285394758287372) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742795) (lf 1062977062656868447) (lf 7315742795) (lf 7315742795)) (node (lf 3277077) (lf 990899676335603748) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3440975) (lf 8707746009480191049784) (lf 2483101701)) (node (lf 10994736881380184383498) (lf 8043708252224643252268) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6241738765) (lf 14965768228) (lf 6241738765) (lf 6241738765)) (node (lf 7986896979) (lf 9002902895471056437256) (lf 7986896979) (lf 7986896979))) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 11289920815357227335731) (lf 105565599039546) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 51133398278219) (lf 122607492366386) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 7453367388276404027404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 810733704834072708) (lf 7084360458003596869660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 107764958093380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 133056612319460) (lf 1044957722250641476) (lf 133056612319460) (lf 133056612319460)) (node (lf 2023615) (lf 8560172037099036901396) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489084556) (lf 105565330604086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564735) (lf 1004413776973873164) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 7748263089678137262088) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260709) (lf 7231952430489609371686) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 1044943972181000252) (lf 2617319431)) (node (lf 24741897609229) (lf 7084360467899201519662) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 127556167467044) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 7453151215494289850380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956871) (lf 138548129792016) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 9298086860234290741312) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810525) (lf 105015708975160) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 8707908114877520871436) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 8043708243428550230044) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511308769138242404404) (lf 1004403881100640264) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15906676933) (lf 1062972120894373958) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 9003056024455457079316) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 119859653066816) (lf 1564827) (lf 1564827)) (node (lf 17248559289) (lf 105013292859412) (lf 17248559289) (lf 17248559289)) (node (lf 1080994218402152620) (lf 828737101985251336) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3457327) (lf 8707746001783609655338) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1188959098322862084) (lf 3211625) (lf 8707773037675025088580) (lf 1188959098322862084)) (node (lf 25841409253391) (lf 7084387492795500675124) (lf 25841409253391) (lf 25841409253391)) (node (lf 1522279352254513235) (lf 882810541465698342) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 1135043461982863540) (lf 6789149493632830849036) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731956877) (lf 7896134284241535614992) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 8043744299713359953998) (lf 33538661720085) (lf 33538661720085)) (node (lf 123160135155868) (lf 1098979471933562936) (lf 123160135155868) (lf 123160135155868)) (node (lf 114852675792889672121417788) (lf 6789167512429386874900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85232590957988797898440714) (lf 9150666010240467468316) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816351084699) (lf 1044957718224109576) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 1099000918181838922) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 990889780730806308) (lf 3482023) (lf 3482023))) (node (node (lf 6509830161) (lf 138552827412566) (lf 6509830161) (lf 6509830161)) (node (lf 14430036103) (lf 122605479100436) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 6789203534629336137736) (lf 16040911023) (lf 16040911023)) (node (lf 3522875) (lf 8117450195821876772914) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 891813885987225656) (lf 155659)) (node (lf 100617059360903) (lf 6863008545114027376684) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 1098983322371915796) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952557) (lf 891787497708158984) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 16174817453) (lf 8265105214304626065460) (lf 16174817453) (lf 16174817453)) (node (lf 135804116066455) (lf 891806191083634730) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034805) (lf 7453313345080875483148) (lf 8658034805) (lf 8658034805))) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 8265123247394833252438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 1004411581708681284) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 8560117993903508357140) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 100067638165556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311925) (lf 828739303625916428) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181262891) (lf 1099005867393450088) (lf 7181262891) (lf 7181262891)) (node (lf 3375389) (lf 1062958370958917668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 8707809059874974351416) (lf 4630618117)) (node (lf 102815948431499) (lf 123156845821996) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315431437) (lf 108864469516324) (lf 7315431437) (lf 7315431437)) (node (lf 7718199347) (lf 9002920909869565952008) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907479523466) (lf 7600761199080276983824) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 100617462112403) (lf 9298023806540972556346) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733439131) (lf 1004410480989077554) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315186360) (lf 8707745985290935238668) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 810733704834072708) (lf 9297969746852769595420) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 860268901815189512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 1098986074036666436) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 8560181044298291658772) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 136351656640566) (lf 270351) (lf 270351)) (node (lf 516143) (lf 990896930777956364) (lf 516143) (lf 516143)) (node (lf 7584194605) (lf 666607514057605128) (lf 7584194605) (lf 7584194605)) (node (lf 3211559) (lf 8707755006783841157158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 1062960569982206012) (lf 9597689991)) (node (lf 59926403964941) (lf 105564793733166) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974479) (lf 129749620613156) (lf 1974479) (lf 1974479)) (node (lf 13724918087124272316468) (lf 747674506507878412) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706443) (lf 95667175669776) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834789) (lf 136352327729216) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369947) (lf 882806688410271800) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 801722100888141844) (lf 2072701) (lf 2072701))) (node (node (lf 188425) (lf 9298086840443081441308) (lf 188425) (lf 188425)) (node (lf 136902151184565) (lf 882810539452432392) (lf 136902151184565) (lf 136902151184565)) (node (lf 7047274567) (lf 1004418179181199434) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 828755793682972708) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826967) (lf 138551351017536) (lf 1826967) (lf 1826967)) (node (lf 15369543813) (lf 747678908379611156) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 909801896485879816) (lf 1957999) (lf 1957999)) (node (lf 3227955) (lf 828760191998033970) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1812045835) (lf 3244397) (lf 8707908145663846449220) (lf 1812045835)) (node (lf 11745452199) (lf 9297996781644673400884) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668972421138) (lf 1004411579695415334) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 2023543) (lf 8707610877302113878028) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 131951059927056) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 9298140911126400680014) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 122608700391484) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 9002776801278559600660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 100067101294636) (lf 14698127515) (lf 14698127515)) (node (lf 855786745484361882) (lf 1099000913752653832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13282196226605860044900) (lf 1044957723190165586) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227913) (lf 882806686598234148) (lf 3227913) (lf 3227913))) (node (node (lf 15100813469) (lf 138553498501216) (lf 15100813469) (lf 15100813469)) (node (lf 1630405) (lf 891794096455729172) (lf 1630405) (lf 1630405)) (node (lf 62129856946281) (lf 7453286321284087955464) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309885) (lf 7453376416366379712562) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1044936275599523896) (lf 1204357)) (node (lf 126455515504774) (lf 102266124582956) (lf 126455515504774) (lf 126455515504774)) (node (lf 119860593516682) (lf 122606686879780) (lf 119860593516682) (lf 119860593516682)) (node (lf 17248952553) (lf 1044909887320457224) (lf 17248952553) (lf 17248952553))) (node (node (lf 3020038157) (lf 3416479) (lf 3020038157) (lf 3020038157)) (node (lf 1080969475363537040) (lf 105565330604086) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1108007568553853078) (lf 1062942977796333610) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 9002839847275296391180) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161240211) (lf 6862963500321660567580) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 9298276023513268551766) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 945863686705791044) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 891794094777925652) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 1474612) (lf 121506572230797) (lf 121506572230797)) (node (lf 33538661785629) (lf 122604942229516) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726059) (lf 5460866824533992112136) (lf 15906726059) (lf 15906726059)) (node (lf 3359007) (lf 1044956066809085988) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3342675) (lf 8707908139066776682552) (lf 9463472261)) (node (lf 129205167055019) (lf 9150548925446248644652) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 111057050353700) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 8707908112678497615880) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 94567664025616) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 123157785346106) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 1004423675128807474) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 8117477196528920117260) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175955) (lf 8264979100320919928860) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136309) (lf 74773166325768) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693605) (lf 1004413780866187334) (lf 7315693605) (lf 7315693605)) (node (lf 8658067521) (lf 8560199058696801173524) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 1523770) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 1044912086343999500) (lf 1564847) (lf 1564847)) (node (lf 132507057873069) (lf 7231790284410349322248) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162411) (lf 9002812842170206535722) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 1044956066809086012) (lf 11208351879)) (node (lf 59927477723149) (lf 8265105211006091182126) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174932113) (lf 134155384815652) (lf 16174932113) (lf 16174932113)) (node (lf 136905641320629) (lf 882782497342259212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7600842263877932630150) (lf 100065222246416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 8855446067257749012544) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057693) (lf 909832140437930040) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 909808493555646484) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 172041) (lf 131951865233436) (lf 172041) (lf 172041)) (node (lf 136351858475188) (lf 1004411577682149384) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040927463) (lf 1044946177043005514) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 990885382684229668) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 1753174) (lf 270365) (lf 270365)) (node (lf 1468220762757849094) (lf 801722101760671764) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119)) (node (lf 3359031) (lf 909824986230259762) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885902347) (lf 3441009) (lf 8560235117180634153034) (lf 2885902347)) (node (lf 16040452263) (lf 8265006135112823734324) (lf 16040452263) (lf 16040452263)) (node (lf 133055538446547) (lf 1004418176765280294) (lf 133055538446547) (lf 133055538446547)) (node (lf 7986667575) (lf 7305676342096147333132) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 9150548910053085855760) (lf 1319057) (lf 1319057)) (node (lf 101167217918100) (lf 123159664394326) (lf 101167217918100) (lf 101167217918100)) (node (lf 778319) (lf 122609103093820) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 7305712375291212873748) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111115) (lf 1409068) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 105012755988492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1621361844068098148) (lf 1098993765584724050) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293453) (lf 1098979471933243428) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453062800) (lf 6641611587432091074604) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15637995657) (lf 1004413777510744084) (lf 15637995657) (lf 15637995657)) (node (lf 1657386792662171752) (lf 8707664918298619166728) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440961) (lf 8560199075189475590194) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 80273610948740) (lf 3375437) (lf 7453367412465659838520) (lf 80273610948740)) (node (lf 58827831894059) (lf 9150449846254446313516) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241738821) (lf 105015708942372) (lf 6241738821) (lf 6241738821)) (node (lf 7986913395) (lf 7453367386077380771848) (lf 7986913395) (lf 7986913395))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 119858981978166) (lf 32439284441139) (lf 32439284441139)) (node (lf 991319) (lf 1099000916034355242) (lf 991319) (lf 991319)) (node (lf 141303956283625) (lf 1044912086343712780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3557007381) (lf 9297933718055750565916) (lf 3557007381) (lf 3557007381)) (node (lf 100617327796375) (lf 9298276029010826690656) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 990899676537126980) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 1062930883168141332) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 131953475846196) (lf 121506572181645) (lf 121506572181645)) (node (lf 95507501207548606221221916) (lf 891789698409218060) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846250155) (lf 6789032397843495747592) (lf 16846250155) (lf 16846250155)) (node (lf 3522847) (lf 1099008059235991588) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3293529) (lf 1044942872669356092) (lf 13221601413)) (node (lf 1053944578930204810) (lf 8855446056262632734764) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13893198023) (lf 122609640030244) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 6789068428839538032652) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239495) (lf 105562780467216) (lf 3154239495) (lf 3154239495)) (node (lf 1089971177462849682) (lf 8855446063959214129210) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8191345281055680184474) (lf 1098976173398417458) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 8560235083095773691916) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 9150449837458353291292) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 801715506838388744) (lf 4362543157) (lf 4362543157)) (node (lf 15906709733) (lf 1004423676470984774) (lf 15906709733) (lf 15906709733)) (node (lf 8657969217) (lf 8707809040083765051412) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 136351925076026) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 1062972117002059788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091565) (lf 8707529810309797806088) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309867) (lf 882798990016872490) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 1099005860212703292) (lf 13356032135)) (node (lf 130303739125901) (lf 7084369478396991160372) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429406352) (lf 860288695038050342) (lf 131956429406352) (lf 131956429406352)) (node (lf 136905641205941) (lf 1044912086343516172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 105562780467216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325524332597) (lf 119860592590926) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709890977949) (lf 1062954527768805432) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 747678906030800916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 8265105201110486532124) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 1004418174752014344) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 1062960569982378058) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 882803388063301668) (lf 3285391) (lf 3285391))) (node (node (lf 270353) (lf 2031736) (lf 270353) (lf 270353)) (node (lf 14430101703) (lf 860288693830090772) (lf 14430101703) (lf 14430101703)) (node (lf 16175194287) (lf 7453250292487068925960) (lf 16175194287) (lf 16175194287)) (node (lf 3359035) (lf 1098976173398392882) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 3539313) (lf 9003056054142271029322) (lf 11476770955)) (node (lf 131403384938639) (lf 113261777895476) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970954113170) (lf 1044926379995160614) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130743) (lf 8707628891700623392780) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 95667980976156) (lf 5570224147) (lf 5570224147)) (node (lf 134152566751380) (lf 123159932829786) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827023) (lf 122610311200828) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703836) (lf 8560090972305744085012) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18143888187405) (lf 131952938975276) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311931) (lf 747674510333100044) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712016101) (lf 1062970465587028060) (lf 16712016101) (lf 16712016101)) (node (lf 3522833) (lf 127550328635428) (lf 3522833) (lf 3522833))) (node (node (lf 1315106070263537668) (lf 6715425585324827770924) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1908873) (lf 990873288258060308) (lf 1908873) (lf 1908873)) (node (lf 132507192107241) (lf 7305739390291907379208) (lf 132507192107241) (lf 132507192107241)) (node (lf 3547567) (lf 9002956961756329164850) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 9003056040948131495986) (lf 155653)) (node (lf 1324087980348203014) (lf 8043591158634331406380) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5302214667) (lf 1062954525352886292) (lf 5302214667) (lf 5302214667)) (node (lf 1974511) (lf 8707691939896383438856) (lf 1974511) (lf 1974511))) (node (node (lf 13624369291) (lf 3342709) (lf 9003074078436385194076) (lf 13624369291)) (node (lf 12953444497) (lf 123157382692916) (lf 12953444497) (lf 12953444497)) (node (lf 135804116164807) (lf 882810541734133802) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 9002812825677532119052) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 113260167282716) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 138553498501216) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101304993) (lf 134148203995196) (lf 15101304993) (lf 15101304993)) (node (lf 1007711) (lf 7305739396888977145876) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 113261375242286) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 801717705861644300) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 1062977070374420584) (lf 7315742763) (lf 7315742763)) (node (lf 3293461) (lf 1044942872669356068) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 8707755016679445807160) (lf 4630585349)) (node (lf 102816082665643) (lf 8265069181109560524844) (lf 102816082665643) (lf 102816082665643)) (node (lf 7315480589) (lf 107764957872164) (lf 7315480589) (lf 7315480589)) (node (lf 7986896947) (lf 8117477194329896861704) (lf 7986896947) (lf 7986896947))) (node (node (lf 6346382602072256233604) (lf 3539327) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11289920813158069854226) (lf 8265006138411358617658) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 104576584825608357357895706) (lf 882803388063408178) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 7748515293456293724172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85771907383428) (lf 7600869292068403839004) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 127558314950719) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 1062957277017636932) (lf 1876069) (lf 1876069)) (node (lf 1958111) (lf 8707745989688981749780) (lf 1958111) (lf 1958111))) (node (node (lf 990878240020267148) (lf 1490998) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 532543) (lf 945860934504169484) (lf 532543) (lf 532543)) (node (lf 7584194667) (lf 8117197971152999383048) (lf 7584194667) (lf 7584194667)) (node (lf 3309861) (lf 8707691956389057855526) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 1062958370958917692) (lf 4764803079)) (node (lf 59926403964965) (lf 98967723868206) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714383) (lf 127550328922148) (lf 16040714383) (lf 16040714383)) (node (lf 13724936103172250681444) (lf 8559955859918876213260) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745239183) (lf 94567664025616) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579237) (lf 117660629778496) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321755) (lf 101161445589048) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 9003056020057410568204) (lf 16846250171) (lf 16846250171))) (node (node (lf 1543675913) (lf 8265069172313467502620) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719541) (lf 105012487749640) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443547845) (lf 1098987168514957382) (lf 16443547845) (lf 16443547845)) (node (lf 17249050817) (lf 9003074038853966594068) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 123158187999296) (lf 1826971) (lf 1826971)) (node (lf 1153027620231119008) (lf 81370236092436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1135039063399415980) (lf 74770817515528) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3506479) (lf 8707755008982864412714) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9731907719) (lf 3309929) (lf 9002920942854914785348) (lf 9731907719)) (node (lf 61026049810471) (lf 102266661453876) (lf 61026049810471) (lf 61026049810471)) (node (lf 1522266157846519826) (lf 882796792805621798) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1117027414004498612) (lf 747674507984289804) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1187983) (lf 8265069165716397735952) (lf 1187983) (lf 1187983)) (node (lf 64325524299813) (lf 8265105228598277226574) (lf 64325524299813) (lf 64325524299813)) (node (lf 1135030266232520860) (lf 1099000916973879352) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245805) (lf 765693304540315668) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 9298239962830412316700) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 1062924286098661384) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076870068535266164902) (lf 1004423677276291154) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3383707) (lf 1044932977064558628) (lf 3383707) (lf 3383707))) (node (node (lf 6510092321) (lf 123159932829786) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 882810540257738772) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 801715504489578504) (lf 16040714415) (lf 16040714415)) (node (lf 3178813) (lf 8560172053591711318066) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1161938600137375748) (lf 3260743) (lf 909828284765143096) (lf 1161938600137375748)) (node (lf 127005875364007) (lf 7084369473998944649260) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461643) (lf 1099000914557960212) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952557) (lf 909801896486076424) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140957195) (lf 3219847) (lf 1140957195) (lf 1140957195)) (node (lf 105564794618000) (lf 8855446060660679245876) (lf 105564794618000) (lf 105564794618000)) (node (lf 1108007568553951430) (lf 1004411579963850794) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131113) (lf 8117396131735627300876) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 8855446079352376918102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 909834889686761540) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 8707691946493453205524) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 102266661453876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 1004403881369075724) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040960235) (lf 1099008064269221996) (lf 16040960235) (lf 16040960235)) (node (lf 3391773) (lf 990902974870536228) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 8560280143281303289912) (lf 2483200005)) (node (lf 129205167038635) (lf 136350985551916) (lf 129205167038635) (lf 129205167038635)) (node (lf 7315628045) (lf 108858027065380) (lf 7315628045) (lf 7315628045)) (node (lf 16577896691) (lf 8117513223126915891208) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907278172292) (lf 85771570872336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133602945179827) (lf 8265069188806141919290) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139083) (lf 1004411580500721714) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410180968632) (lf 9002893890470824935436) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 98966516703364) (lf 100066027552796) (lf 98966516703364) (lf 98966516703364)) (node (lf 1515577) (lf 666607518017028104) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 1098986069003329604) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 8707754996888236507156) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 138550679928886) (lf 778273) (lf 778273)) (node (lf 1581247) (lf 990868890211549196) (lf 1581247) (lf 1581247)) (node (lf 8389500973) (lf 6567707497755597504520) (lf 8389500973) (lf 8389500973)) (node (lf 3227943) (lf 8560199068592405823526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 1098989367538040892) (lf 10134560903)) (node (lf 33538124849165) (lf 9298023799943902789678) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695889) (lf 129757338239012) (lf 1695889) (lf 1695889)) (node (lf 13724936101522781798452) (lf 765688905285795852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222791) (lf 7084360451406527102992) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 138551351017536) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241869853) (lf 1004410481391730744) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 828743699055018004) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2214764553) (lf 117658213859356) (lf 2214764553) (lf 2214764553)) (node (lf 105565532897460) (lf 882780300131205128) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047274535) (lf 990902981514461258) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 93462515236900) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564815) (lf 1687630) (lf 1564815) (lf 1564815)) (node (lf 15302434948) (lf 1004393986301149204) (lf 15302434948) (lf 15302434948)) (node (lf 7584211051) (lf 1044909887320260616) (lf 7584211051) (lf 7584211051)) (node (lf 3277107) (lf 7231952437086679138354) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2885787659) (lf 3285391) (lf 9003074065242245660740) (lf 2885787659)) (node (lf 11745452175) (lf 7600923348458071916596) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 909832139229970470) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 6789167508031340363788) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 136349106503696) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025331) (lf 8855446074954330406990) (lf 134702591025331) (lf 134702591025331)) (node (lf 794719) (lf 108858027065404) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 6789203541226405904404) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 102266124582956) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078634) (lf 860268902083624972) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1621357445551800420) (lf 1062964968028889170) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293449) (lf 990893079265738788) (lf 3293449) (lf 3293449))) (node (node (lf 12953329809) (lf 136355548954736) (lf 12953329809) (lf 12953329809)) (node (lf 13356277897) (lf 1004411578487455764) (lf 13356277897) (lf 13356277897)) (node (lf 70926084186217) (lf 7748434226463977652232) (lf 70926084186217) (lf 70926084186217)) (node (lf 3350935) (lf 8117459203021131530290) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 1062950674377441336) (lf 1138823)) (node (lf 126456052375686) (lf 9297996777246626889772) (lf 126456052375686) (lf 126456052375686)) (node (lf 128656686538890) (lf 105014769303588) (lf 128656686538890) (lf 128656686538890)) (node (lf 1974505) (lf 1062924286098374664) (lf 1974505) (lf 1974505))) (node (node (lf 3020136461) (lf 3506557) (lf 3020136461) (lf 3020136461)) (node (lf 131954281660560) (lf 9150449851752004452406) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 1062972119015325738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 882782497342455820) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 7084324429206577840156) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 8855446081551400173658) (lf 101717107859607) (lf 101717107859607)) (node (lf 1594336947366314084) (lf 945863680263340100) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2105535) (lf 909808493555843092) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 117659824472116) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810925) (lf 882810539720867852) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040943819) (lf 630578717038575624) (lf 16040943819) (lf 16040943819)) (node (lf 3408159) (lf 1062970465587003428) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 9003074058645175894072) (lf 10000343173)) (node (lf 837765199746654346) (lf 8265123224305089069100) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12322920488879339945998) (lf 122609103093796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 9003056017858387312648) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 98965710602256) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 138550948364346) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855771) (lf 1044957721042681906) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 8560199054298754662412) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659603) (lf 9297996768450533867548) (lf 5838659603) (lf 5838659603)) (node (lf 4362543159) (lf 122604673597448) (lf 4362543159) (lf 4362543159)) (node (lf 7852564549) (lf 945864779774967878) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 8707773011286746021908) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 119859250413626) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 1044957718492545036) (lf 1581121) (lf 1581121)) (node (lf 139104127639725) (lf 7453151213295266594824) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195179) (lf 828755793951522858) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 1062970465587003452) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 9150548926545760272430) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1974497) (lf 860280998456541222) (lf 1974497) (lf 1974497)) (node (lf 139104664576181) (lf 891789696731217932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187857) (lf 102264245534736) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 9298167925027583557696) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369885) (lf 990896933730746424) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 1044916484390027284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 466965) (lf 136349911810076) (lf 466965) (lf 466965)) (node (lf 136352328261814) (lf 909801897895477256) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577798375) (lf 1044946171204460618) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 1062942977795899428) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 1785946) (lf 2214830097) (lf 2214830097)) (node (lf 1468229558850871302) (lf 860285395295158292) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16175194347) (lf 747672308961034248) (lf 16175194347) (lf 16175194347)) (node (lf 3424567) (lf 990889780730888242) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033517067) (lf 3457393) (lf 8560280153176907939914) (lf 5033517067)) (node (lf 16040452239) (lf 8855301945472603127860) (lf 16040452239) (lf 16040452239)) (node (lf 119861130453138) (lf 990896932522786854) (lf 119861130453138) (lf 119861130453138)) (node (lf 16712130803) (lf 7453250294686092181516) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 8265123208911926280208) (lf 1204243) (lf 1204243)) (node (lf 134152768102578) (lf 131955757547606) (lf 134152768102578) (lf 134152768102578)) (node (lf 1843423) (lf 115455096930364) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975724) (lf 7453286327881157722132) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 117659287601196) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026805) (lf 76972189581324) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803303) (lf 1099000918718709842) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375377) (lf 107756703416356) (lf 3375377) (lf 3375377))) (node (node (lf 1315079681447600132) (lf 6715398563727063498796) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1908933) (lf 945860935041040404) (lf 1908933) (lf 1908933)) (node (lf 1657395039200723052) (lf 9002812823478508863496) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473729) (lf 9002920932959310135346) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1089541) (lf 3490125) (lf 7748515317645549535288) (lf 1089541)) (node (lf 10994520702001000833034) (lf 9298023798844391161900) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7315480645) (lf 101161445556260) (lf 7315480645) (lf 7315480645)) (node (lf 8255348851) (lf 8560172030501967134728) (lf 8255348851) (lf 8255348851))) (node (node (lf 95118293049483) (lf 3408255) (lf 95118293049483) (lf 95118293049483)) (node (lf 32439284424723) (lf 123157516910646) (lf 32439284424723) (lf 32439284424723)) (node (lf 991329) (lf 1004403883919212594) (lf 991329) (lf 991329)) (node (lf 141303956283577) (lf 1062926485121630220) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182836931262867980292) (lf 95667980976156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 105012756471820) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 1004423676336767044) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 1098959680723976212) (lf 2056383) (lf 2056383))) (node (node (lf 720662262378037388) (lf 136351522422836) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 95509714830349899919687724) (lf 1004411577950584844) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15772246187) (lf 630578718649188360) (lf 15772246187) (lf 15772246187)) (node (lf 3178789) (lf 7231925408891845099558) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 1062957271447273532) (lf 13221666949)) (node (lf 1053944579064422538) (lf 9150593961442522431532) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16040714443) (lf 120959097602084) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 666609714691473420) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 1179664) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376486105234) (lf 9150666026733141884986) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9224371956933029675162) (lf 1098983324385181746) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 8707809035685718540300) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 9298023790048298139676) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 1004400582565707784) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443580645) (lf 1044943972181205062) (lf 16443580645) (lf 16443580645)) (node (lf 8657838145) (lf 8560280123490093989908) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 138550948364346) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601568) (lf 1098983321835044876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104127590573) (lf 9002677715489687502856) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326251) (lf 990885382684377130) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 1099008059235991612) (lf 7305658333200028598407)) (node (lf 15906218125) (lf 100067638165556) (lf 15906218125) (lf 15906218125)) (node (lf 1728595) (lf 1004403883113906214) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 1062926485121433612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224996691971784716) (lf 8265006115321614434320) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339638464533) (lf 123159127523406) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053766813) (lf 1062950674377728056) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 8560036929110215540756) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 8265123215508996046876) (lf 6107144219) (lf 6107144219)) (node (lf 33539064422427) (lf 990866691188293640) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040911015) (lf 1062972121162809418) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 891810587452260388) (lf 3293443) (lf 3293443))) (node (node (lf 532513) (lf 2064508) (lf 532513) (lf 532513)) (node (lf 15503843527) (lf 828743701672427540) (lf 15503843527) (lf 15503843527)) (node (lf 16040943823) (lf 8117333079141820743688) (lf 16040943823) (lf 16040943823)) (node (lf 3391803) (lf 7305793456577180106802) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624254603) (lf 3178869) (lf 9003074068540780544074) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 8043708256622689763380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1062954526560845862) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 801717703512834060) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422773267) (lf 98966515908636) (lf 3422773267) (lf 3422773267)) (node (lf 134152768102548) (lf 136354072559706) (lf 134152768102548) (lf 134152768102548)) (node (lf 1843297) (lf 127550328922172) (lf 1843297) (lf 1843297)) (node (lf 1153060609204256988) (lf 8707664924895688933396) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 33537319477269) (lf 136350985551916) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504365) (lf 1004393985764278284) (lf 33539064504365) (lf 33539064504365)) (node (lf 16712081641) (lf 1062972122370768988) (lf 16712081641) (lf 16712081641)) (node (lf 3391763) (lf 129749620326436) (lf 3391763) (lf 3391763))) (node (node (lf 10773348927599370608644) (lf 6862999537914772619308) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127556637982856) (lf 1004423673115541524) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194349) (lf 7453313342881852227592) (lf 16175194349) (lf 16175194349)) (node (lf 3178821) (lf 8560280139982768406578) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 9003074055346641010738) (lf 90119)) (node (lf 1324114368627269638) (lf 8264952087519248678956) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12175328519692063694858) (lf 1062930883168428052) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175177961) (lf 9002839845076273135624) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624500363) (lf 3252619) (lf 9003074085033454960744) (lf 13624500363)) (node (lf 16174817455) (lf 131953475846196) (lf 16174817455) (lf 16174817455)) (node (lf 118211661586583) (lf 882798991828877354) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 828739301277106188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 1277980) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 136355548954736) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564941984) (lf 134155384815676) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 974959) (lf 7453313349478921994260) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 1425454) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 1004400582834143244) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449960491) (lf 1099005865245966440) (lf 7449960491) (lf 7449960491)) (node (lf 3326229) (lf 1062957271447273508) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 8117477220718175928376) (lf 1409392645)) (node (lf 96218878664843) (lf 9150512896649229615148) (lf 96218878664843) (lf 96218878664843)) (node (lf 7315628101) (lf 107758515421220) (lf 7315628101) (lf 7315628101)) (node (lf 8255332435) (lf 8560199052099731406856) (lf 8255332435) (lf 8255332435))) (node (node (lf 702640716170477700) (lf 85771570872336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357093109778) (lf 8855301948771138011194) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 121510733439179) (lf 882810542271004722) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284664) (lf 8117450174931155845132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 98966516703378) (lf 98966515908636) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653869361651925142) (lf 630578720997998600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 1062957271447494724) (lf 7315726437) (lf 7315726437)) (node (lf 1958079) (lf 9002893894868871446548) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489035404) (lf 123157516910646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516155) (lf 945832893937762316) (lf 516155) (lf 516155)) (node (lf 8389533805) (lf 8559919828922833928200) (lf 8389533805) (lf 8389533805)) (node (lf 3326245) (lf 882796790993616934) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3342685) (lf 990902974870536252) (lf 4764852231)) (node (lf 33538124898317) (lf 8264952088618760306734) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 127558314950692) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 8707529812508821061644) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892722831) (lf 8043555114444149587984) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 119859653066816) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 122607895019576) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 9003074034455920082956) (lf 16846119099) (lf 16846119099))) (node (node (lf 188437) (lf 8855364982673246896156) (lf 188437) (lf 188437)) (node (lf 136901614297269) (lf 74773166522376) (lf 136901614297269) (lf 136901614297269)) (node (lf 1099008067021611204) (lf 1099000917913403462) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249018097) (lf 828753594659684388) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 131954281152576) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 122605478903828) (lf 1613893) (lf 1613893)) (node (lf 1135037413930598572) (lf 882780298319003656) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3522863) (lf 8707854088174666743850) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79174032212100) (lf 3342697) (lf 8560280149878373056580) (lf 79174032212100)) (node (lf 11142328850567594852366) (lf 8264979113515059462196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1522279351986053138) (lf 1004410480183771174) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 1135041812513980596) (lf 7231871351402665394188) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731940489) (lf 117657408552976) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299797) (lf 8265123242996786741326) (lf 64325524299797) (lf 64325524299797)) (node (lf 138553297944732) (lf 107764957872188) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067245789) (lf 8560054943508725055508) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 95669054717996) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 1062972116733624328) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908841) (lf 1044950575089516626) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 1098976173398310948) (lf 3178761) (lf 3178761))) (node (node (lf 10805813393) (lf 131956428636256) (lf 10805813393) (lf 10805813393)) (node (lf 127008023044231) (lf 882786897200971796) (lf 127008023044231) (lf 127008023044231)) (node (lf 8855513644349823500462) (lf 7231925392399170682888) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244349) (lf 8707746006181656166450) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 945857082320977976) (lf 1106053)) (node (lf 100067236438150) (lf 100067101294636) (lf 100067236438150) (lf 100067236438150)) (node (lf 129207314768011) (lf 105014500835364) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974509) (lf 945830694041911304) (lf 1974509) (lf 1974509))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 131954281660588) (lf 9298167918430513791028) (lf 131954281660588) (lf 131954281660588)) (node (lf 999917328870719638) (lf 909820589593149482) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 8560117989505461846028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 9298167937122211463254) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 909834883244310596) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 9002839851673342902292) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 105565196386356) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311917) (lf 105012756185100) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846266603) (lf 1099008059235991647) (lf 16846266603) (lf 16846266603)) (node (lf 3473693) (lf 1044946171204288548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 8707854095871248138296) (lf 4630683653)) (node (lf 129204227498123) (lf 138550008840236) (lf 129204227498123) (lf 129204227498123)) (node (lf 1495245658788495372) (lf 122608834625572) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16846332147) (lf 8560280116893024223240) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907479523460) (lf 8264843985735028801552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816485367955) (lf 9150512904345811009594) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733373595) (lf 909824987639660594) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 8560181039900245147660) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 7084387479601361141788) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 1004384089891045384) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852630117) (lf 1099000917779185732) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 9002902902068126203924) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 105565599039546) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 1004423672578670604) (lf 1564859) (lf 1564859)) (node (lf 110016824881924623630630956) (lf 6789068426640514777096) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309863) (lf 8707908129171172032550) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 1044950569250865212) (lf 11208302727)) (node (lf 59927477723173) (lf 9150512897748741242926) (lf 59927477723173) (lf 59927477723173)) (node (lf 16175079631) (lf 134153237332004) (lf 16175079631) (lf 16175079631)) (node (lf 13724936103172250566708) (lf 828739301008506892) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892706439) (lf 7600869285471334072336) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 8855419045659984740416) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389402717) (lf 891813887665029176) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558077) (lf 81367887282196) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 270357) (lf 119857237147676) (lf 270357) (lf 270357)) (node (lf 1116998273120780468) (lf 1004410478170505224) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7449927751) (lf 990902975072010314) (lf 7449927751) (lf 7449927751)) (node (lf 17248821441) (lf 882798990016725028) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826959) (lf 123159127523406) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 860280997248581652) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 1062924286098178056) (lf 7584211023) (lf 7584211023)) (node (lf 3309875) (lf 9002839868166017318962) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033271307) (lf 3375473) (lf 8560199086184591867974) (lf 5033271307)) (node (lf 16040452267) (lf 105565196386356) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 1004413778718703654) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 765688906493804556) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 138548129792016) (lf 1187981) (lf 1187981)) (node (lf 134702322573461) (lf 9150593980134220103758) (lf 134702322573461) (lf 134702322573461)) (node (lf 778331) (lf 122608834625596) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 801722101559345172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111123) (lf 105564659515436) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998078618) (lf 666609717040283660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1621361843598311524) (lf 1062972121699680338) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326217) (lf 1044936275599491108) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 138554572243056) (lf 15100813457) (lf 15100813457)) (node (lf 1908935) (lf 909832138022010900) (lf 1908935) (lf 1908935)) (node (lf 13577380161132323242088) (lf 8117369107938839773192) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375425) (lf 8560181060790966075442) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1098979471933276216) (lf 1204359)) (node (lf 1035927981531652230) (lf 105564659515436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128657491845258) (lf 105015306240036) (lf 128657491845258) (lf 128657491845258)) (node (lf 2105585) (lf 1098953083654209544) (lf 2105585) (lf 2105585))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131954281644176) (lf 9298023804341949300790) (lf 131954281644176) (lf 131954281644176)) (node (lf 8120967255) (lf 1098983323848310826) (lf 8120967255) (lf 8120967255)) (node (lf 136905775554745) (lf 909804095509331980) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9150666047623862812768) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 1004418178778546244) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 990873288056471572) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 119858847760436) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570810909) (lf 882782499154460684) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943787) (lf 6272523563778688778248) (lf 16040943787) (lf 16040943787)) (node (lf 3473695) (lf 1098999263142838308) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 909834881834975292) (lf 13221568645)) (node (lf 1053944579064430763) (lf 8855419034664868462636) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12322920488879339913230) (lf 115461539381284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 9003074032256896827400) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 100065222246416) (lf 3154239499) (lf 3154239499)) (node (lf 837769598330101906) (lf 8265105217603160948794) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 138003407790235) (lf 1062947375842844722) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 8707773006888699510796) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 105563585773596) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023607) (lf 860278797419986952) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564517) (lf 1004418178912763974) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 9002920916466635718676) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 123157785346106) (lf 1319063) (lf 1319063)) (node (lf 70922862567481) (lf 1062954524816015372) (lf 70922862567481) (lf 70922862567481)) (node (lf 139104396091621) (lf 8117233999950018412552) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244331) (lf 7231952432688632627242) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 1098999263142838332) (lf 11208417415)) (node (lf 11611234445) (lf 9150593962542034059310) (lf 11611234445) (lf 11611234445)) (node (lf 1843345) (lf 860285396503117862) (lf 1843345) (lf 1843345)) (node (lf 139104933028069) (lf 909804095509135372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 8264979093723850162192) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538930286629) (lf 9298239982621621616704) (lf 33538930286629) (lf 33538930286629)) (node (lf 12839492374438441861148) (lf 1044940129259290680) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 1062930883167944724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 466953) (lf 138548935098396) (lf 466953) (lf 466953)) (node (lf 136352328261812) (lf 1004413776705437704) (lf 136352328261812) (lf 136352328261812)) (node (lf 15638257863) (lf 1044957722653294666) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 828760191729549348) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 1835104) (lf 4362346525) (lf 4362346525)) (node (lf 1468229559387742214) (lf 801722103908155412) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16175194343) (lf 7231871349203642138632) (lf 16175194343) (lf 16175194343)) (node (lf 3506487) (lf 1044932977064640562) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597722763) (lf 3482023) (lf 8707854105766852788298) (lf 9597722763)) (node (lf 96218744414351) (lf 9150449850652492824628) (lf 96218744414351) (lf 96218744414351)) (node (lf 133055269986450) (lf 1004423674323501094) (lf 133055269986450) (lf 133055269986450)) (node (lf 16712130791) (lf 8117333081340843999244) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 9150593946049359642640) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 136353804124246) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827035) (lf 122609640030268) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975708) (lf 7748434233061047418900) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8043618171440365453450) (lf 119858310889516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 122604942032908) (lf 35738222026797) (lf 35738222026797)) (node (lf 16712016103) (lf 1044956066809110620) (lf 16712016103) (lf 16712016103)) (node (lf 3457297) (lf 111055640952868) (lf 3457297) (lf 3457297))) (node (node (lf 1315106070263595045) (lf 6862972516317008347180) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1613961) (lf 945837291984273428) (lf 1613961) (lf 1613961)) (node (lf 1657395039200723048) (lf 828737102253850632) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506497) (lf 8117513246216660074546) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 872488965) (lf 3359055) (lf 8117450199120411656248) (lf 872488965)) (node (lf 10994736881380318609451) (lf 113261241024556) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 5033730061) (lf 122607894986788) (lf 5033730061) (lf 5033730061)) (node (lf 7852679251) (lf 8707745983091911983112) (lf 7852679251) (lf 7852679251))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 63225878470707) (lf 136351656640566) (lf 63225878470707) (lf 63225878470707)) (node (lf 189124053827670) (lf 105015306321970) (lf 189124053827670) (lf 189124053827670)) (node (lf 136905641238713) (lf 1098955282677465100) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99516339626131) (lf 6715425576528734748700) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 122605479125012) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990887) (lf 1044942878508122180) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 7453367392674450538516) (lf 2023663) (lf 2023663))) (node (node (lf 8117288054694580748428) (lf 138550545711156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714816837451367415836) (lf 909832137485139980) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9224444023324234301610) (lf 7231754255613330292744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195173) (lf 8707664934791293583398) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882786900221427845) (lf 3391835) (lf 1098986069003108412) (lf 882786900221427845)) (node (lf 1417261) (lf 9298167914032467279916) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 120952655151140) (lf 13893197967) (lf 13893197967)) (node (lf 9224480056519836713138) (lf 7231790286609372577804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 123154966773776) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322962) (lf 113262583201856) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029609626) (lf 1098976173398679602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 8560280119092047478796) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 113260167282716) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 860288693024784392) (lf 8120639541) (lf 8120639541)) (node (lf 15638241477) (lf 1044957722384859206) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 8707854076080038838292) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 113262583201856) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705568800) (lf 1098955282677751820) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135039063399416036) (lf 765686706262540296) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391789) (lf 1044928579018129450) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3342691) (lf 8117477227315245695044) (lf 1122313)) (node (lf 129753983303820) (lf 8264961099116549947444) (lf 129753983303820) (lf 129753983303820)) (node (lf 63228026216531) (lf 105014501015590) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 6272640659568023879692) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784712) (lf 9150449830861283524624) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325255864357) (lf 136353267253326) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103322218653) (lf 1062972119954849848) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 9002758786880050085908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959644179) (lf 8855446047466539712540) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 1004423672310235144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781959) (lf 1098989372571549770) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 909824986230177828) (lf 3318163) (lf 3318163))) (node (node (lf 794657) (lf 123159664394326) (lf 794657) (lf 794657)) (node (lf 13893165191) (lf 1004403881905946644) (lf 13893165191) (lf 13893165191)) (node (lf 16040943791) (lf 8560054936911655288840) (lf 16040943791) (lf 16040943791)) (node (lf 3440955) (lf 7453367409167124955186) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11476787339) (lf 3195253) (lf 8560280157574954451026) (lf 11476787339)) (node (lf 12953444525) (lf 8265069185507607035956) (lf 12953444525) (lf 12953444525)) (node (lf 5839151175) (lf 1062972118746890278) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 7231925394598193938444) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 100066027552796) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (node (lf 6510321697) (lf 127558314950716) (lf 6510321697) (lf 6510321697)) (node (lf 1056879) (lf 9002812830075578630164) (lf 1056879) (lf 1056879))) (node (node (lf 33537319477261) (lf 138550008840236) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 860280996711710732) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117024664621465828) (lf 1098999263142862940) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424531) (lf 134148203708452) (lf 3424531) (lf 3424531))) (node (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1044940126843371540) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 7748461248061741924360) (lf 16175194349) (lf 16175194349)) (node (lf 3195205) (lf 8707854092572713254962) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p35963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470e0ce816b09c147063c288828b6f16c42db8522a37f05cc09651bd809e016c1fe427b8e5609ec0e851bb80b6158c1f451b98d7a1adc15f51b7819a032400d509782e2425a8dac6bb09ba1bda8d9c1d706f2056c0c551b18d7a0db28d7c23306d946b62eb85d50a4546ae1a091a78672268a6dbc0a1034936968d38da5030a061c6c94da59b6e06046d251a98ab215fa8d3cdb11b3a060c70851a5809e00d40334eb9883a10ac75c51a18c7a46828d1c167013a06728d0c11508ed467e1fe843b07d146762ce852286df0ebc1b7519b8b0a01b428a822110be1ef63f687bc9357272419a89aaa333042c23c5197a316463a8cac035024a464e00b8066a32305c41b8518f809e08528c6c4f709f211ca8c5c5610aba1caa8c4c22506d9461e0858476a30b1af41b751298e8244a21e2c7450789460e432876d90921db2849c7230e42424a8c0c559042145fe059826886e30ebc1b8517d875e1af41b8517b82d2068a760c59d010e08ea75bc52b0add3ace2f185df0a453a9e0368222952b0ff422083e894ef29dc54a8ea7083a3b0254aca77152a106c7554ea38a560f2254ac42114ef3adc75984271d45298654a8a7714b60d045304a77866a0ce453b51798e2e1c343555177875e18bc3198372a0d3108c20f9068a2eb01d411148039092200a3c2c8490f0945ce30986030e5545c640287878fda1e1a447c51d0a3e1b223e0c5190a361b223dbc563111d1eb629d8559015d1e4e38e87190e2e083419581c704f91dde1d6874f03e20f120acc7450df104ce0f1873909da17441d580b306b2212c427889b10ee1e4c3e088990eee21d4133826901ba037c2fa85f704321534021806d003e161429382230f761edc42488870eba216c3d6800d0a2a0824099867103661c2c0ac86af06e1099e2e883ab0166099a438c891112621c28b7c4ed0e72140237ec0a1013a1bf4029801aa2db14bc011911aa2d718841ad82a3217e087a8b4c5330b0a01b4885822122cf1ecc3ce5165815e1cfc395516389f613e41f451618d321a84395515f80ea08823e4c88b0f9145762d585a7147d3e267c485370a6641b27c4cf870a5e3e228adc5230ca216fa8acc11508f50c2e1d4830a8ed31da43ff512f874a44ba8abc05501a20fa28aac05b22a709cc1095151861e223a8a7c07d082545360b581670825452e27c85c9003605940e8514991361f028a3c4ed0a020624426878d91261e32409c813103d02be35c86b70a4502ae0558011015d451603e8414a287166420886bf0a4545061d683c4a27f14f434f857ea27b06bc06e513b8d76137437c513982ba129289bc07d082d44d629d85910b8544ce27681e5225e14043fb885190a62142898c74b0d6e194437a512f83ca0efa896c03921aa006a895c6b502c20d7a894c5d50e55449e27b83af0d8e1caa0d3c63d022a0aea0d2c1a5036a069a892c2d501ee0472891c52d03f544862a8804907ad447e0fc911d80c61e7c3b4c88d0ed1446e172824f03f94466019911781d2029a88ac1790942444e36584e6a2231ff41e446ad8d7a1caa354c6ad0e1e1aa2887c7550ff9443636a864ca21700a412881fca20300cc880510985ca09040fe510781e2019a882c0e900cd440e052818f032a0742880c0e9015121ae443886aa1ff0b9487ec6d70c9943ee3428141064d43e628d83cca1ef03e408e50f58a6e0ba40fe50f38d0a050424850f1823a1e8c3c1c86d0f0543be34a869b0e5504b635d84bc824f04b40098126a1db01ec05250eb8ab243a618a90e780ae0852872d0d50245438e2ce808708294386362836c8f6300143d850df80f609ac11c50d5820e04140e847a9a1aa1ea286ec4fb0bca111a847c2491ea51bf60c78195013a0744082908e8df71bec38686fca11f029c00d818f032a423a852c2ef21491ec631082a48ec31d843d850db8f5e203e424880e9027226c43748079116204a3aac755100d43660848128a1af201c86ac88b10c11ece44587b2a1a709247ba50d18a860f323afc80f0ade1d7c432482f901220523adc75b105d218e2a583d48eaf1d5c43150cf8ade144432250cd82160492865c0a72193006409247cd8eb61f32404c75710111eae44687aaa18f15141e650c5821204aa861c7ab111a1ed2860c88b0f5142fe3e590bd910e1eda85dc54d0add42e607090b7909e42d643b87768b9304ec09f801a8b8b172428c85c4a16704f409c801aa1631aec0b584bc911f016c10a47658fb6226c44743bd874a0ef23b1c5d10e7213bc05981e30a02212c42787650ec620f43bb8875094a037421285f4a15f01fc136823ca15b0bac334c1090575198e334851b0cc52a5619f833b06622a52854d0a9070e42ae1ba8a12a153285c853c37d1545429608490a38c660aea850c1b7037e068a84fd09f203e107c813509f884610a480d509d82ce05ac20b509ba13640a4215901aa137109420f9022a12b10ac81b50938322065c0e85031837207040d14f6da0620b947b65091a126425484850999cfa39441698e9ea12b42547bf82c51fb5425e38a870d04560dc2849d09305b60b0c16b8f66a12b0b2416f8f58a1234244849d093059e0b947ab50939ee60b2c7e750919ed23f2c1699016a11f015c0e8508d80760f32845c03902554226844908b003e008c71c508ba11236ac0148d92a1130084013802d1b29) (ReplayFast.packedGroup 6 0x43c0e852a5899e13444ab52a38e661ac42659222a5430ebc0b481d08ce705a41b84137826e19ca94fc2c1250e424294ec03d02511f763ee87f0a537164c11c51f383ca47ca94cc16923094a5e3198664a52b0754397809124c1495642b9254a27b07543bc8791227942de85b80dca52708941b8477f8efe0372948c043041148ae0ec922aa51f1ac43715281a502062a946c7170cfe1a148c384bca5170a6c895528985360d7a943c109056d4a160a08492949f02d40598a4ea3131cc48c4528382d20682339c6730615023e047914690531df441452818f221f8237fc5a90dfd43b601c90ec814b00e4052527f801a1eea93ec7570ffd49ee01d90d0a4f31b141168370a47f0ebc91f5277806a45a400d5275a2d2019a939c16b09b6068a938c5190a42199292ec22b24b9478e2e780b523c610d2937c53d0cc949b63f684a4a4d709c41945269877a0634933c7910fed499605a80dca4c7486c1e452618b4e48c292fc20b24bb0acc00d522982b648a292dc16502ce006a914c385245149660b581a2a4af18c48c350b583a20c6c13e477fa16a1dfa410c83f1041495643785f4a4a705a48be476382c21ad43b152518e1e1c5c37c524f8d7208f412f524d8e86492e35e86f8a4931ccc1bd920ca48f042c09452458cfa1caa921c4012483174c21a523f8d820dbc31bc6370e5548f60f4917aa47715bc91cc7570f3d48de2cd823ca46b1b141b852338d76136437c5231816617448a3522f82b60de40c65201872248028f1d1e301b948b610583290e3e09f2915c4d30e621402914c6b306c1489e2c98236a44b1ccc911c3bd0dc6488643687f0a43f07948b5520b8e76482a90ec1af2419486e3d38804a4331ad420084a4a42f08a42cf5215a1660ca221bc0bf086d484e36384c0813f07fc186409b813e026c00d521189d212fa8f8c5cf23e1483e01c80a6a41b0ef48fa80dca41747ec904d1e90be91e3e0c6878f01b9481e2ac9205809e084a8c4d1890a01480e2ac8212a4031ccc1de51ff82d612fa8fec5cf086947de35884a48dff1cbc8fb91de8bf305d436384be8be717e437f85f2a3f7075c8fc51f7909a213c436887523ed47e639d83bca3ef1b8c38185f4a3eb1de43fb51f38e7a0ef28b5c73d22d547c605a8434a3df21d42fb51ed82b606328f5c07d015947a63fc887aa3cf14048f2c85110f1478e40f8774a39f15648c7477b81be1dec2fb478fa16a1e3a8d7c75b10014626371886d109945fe8ef90b701bd45ae1de87f710a214028b4c04b009a07428afc53b0afd44f689e818ca17342e48ef515b8366216a8a3c0dd0bea1dee3bd887aa27300cc0529133802a019a894c5352395449629d91a8a2230f6c249510d8d62214a3f1c7e310a9442608a863d057904ae0078017025504ce1d781328dfb00e437e51038a6a444213dc3b304f543fe01c9102a1eb15048ad50cf8a52433a3b1c4c50ec541a60ec914693570b3c8b548a58046447a451c52f2219228629b90fe913f0e94899489d875e473a44dc3b3235d226621290689127009475148918d7244a2446c3ab22fd222e1d99188911346ac4d5488784a245a243bc58b22bd214e2779138909300b487a48418a6e44223fdc02f22490efe1d283be8a0313b4280430d87520c32134c3ab04d10eee1d283ba87730e941dc44a589de129221ac4f308691df63fd877c8ff31fec3fc47e38ff61f8a3e3c7fb0f8d1dee3fd877a8367214c0d9479190a61e4240ec8531039209e42988268fdb214c420477990a61de23d3c7ed0f4d1dbe3f6876e8fa31fb43e8400d9092003241dc84910751dce424877290632124418487590ee21d2412c87710491f0e43b87c282072224081475d91261d72436c893112120fe449883e8fbb224c3ee47bf91261efa42bc89b10ad20f644d883c903f226c40f47db91361f6a3e9c89b0fa5058e4368162910321b4440484590da211241cc86d10711fa643687e88fb321b43ec4817910e205a3f3c8870fcd1dc64438770906f223441b479991161e623a9c88b0ea520ae445882a8e172284385485f914a1c2a42ec89d0e15216e451870a90b3227c385485791321c2a28ac85b0a291e6e42c85148f33215c28a479790be14523c4c85d0a2906ce3cc81b28eff1e5c0d9477d8f3606ca0b1c78902c5040e3bf81028ebb1df4081400d8eba00323acc75900191d4e3a9800ca23714bc88d51e1807a0f321afc3a706bd0d861d38360887313cc21c443789e610da8dfc4f7237d46c61d791b0825b13dc09643c5875a0f128c2c3af230945462b19150a3bf078c8b7512f8e7a44ba8bac58b22e9456631e9158a21714cc885512b874e44aa87cc03b21f143861d790e0a1631374858427d876609f2223c4fb088d12e627b84b8864b0ec4192432987620ca2195c3b106550dce1d7837286db0ebc1b6436b875e0daa24ac4f90929124e27c8492892313e4248432387620c8a193c3b1064d123627c848c891f13e4247450789ea141a260c4f7098112f627b84bc897713dc25d44bf89ee12fa879c4f921e543ee1d890faa3bb00f486351db8a7a19828ecc7b7042a15641fe51558ac645528ebc4ab03a11e563ca81b2a3ab00bc1e451d3823a45c68b883c8a3a314f42bf851f0cc11f5644487d4a39f08941b551cd82d206728e5c64b23930f244018882a38f09b48e2c07f0471)) (q (ReplayFast.packedGroup 6 0x203291dc52d2476448a8d3c49b093a23c2479c8f3093223da88bc3b107660f34007820e99af00343d24c8187620ecc63ec56300b6085a63ccc790d261a446c34c7999ae1a346704c7587620ecc8c04c718afa1a8a631c591226d303e00a80a6979308fc14647d787660eb4307825d01de0a4a1fcc25d015902de1fc80b71792303c96a82c10fae31e49748c630a7200c40fe87a51006303c634c0312569317e21d90e28faf1f5c638856707f202dc5e48c0f25aa0b040e487150e46124462b8c6323ba320435183eb0d1a31a462dc47f15ed315e2968c568faf303c29683f9016e2f2496a82c10fae47846318c5780622cde93181fc9643200c1e448598a960f423ebc0b71792303c29683f925aa0b0428d91870fae318c01881fd0f4a200c60780310a5a0f223ebc1c90e460fac249430d894e44da05bcc5f166e4c54966879d0f921e8c44092d50582303c01687a50f0a04749768c7519021f5c63e92e70f4221ac1fc80b716420ebc1d183b306f20e442d7873b222e316c1768c57054218a43128131061a1f5452485d110b1445e05b83af07622de619a8a90966f4c54966879d0f921e8c44092d50582303c01687a50f0a04749768c75190205e405b83af0762317c1bc8181054e2de462b82ed0c66316c15f81510026006488b8b3698eb02dc96a82c1234e19341c88c5e8faf303c016931525aa0b043eb8c75259a1e943c2811d016e0ebc3788c5f25ff0de41c88ab4a5db303c29c852d18c60fd463c47d7a62a303c01692d505824b343eb87a4a59b303c96a82c107f24b32975c69f06a931b630485c48faf1e143eb811c9497067c0c18950816f02dc62f40bb8d1a192a05bd30d181e02ec63c852d25aa0b041fc8a4b005a07f43d28785262a04746368c81181e02ec63c852d25aa0b041fc8a4b005a07f43d28385016d4ac62a2908c98db303c05d8c790a5a4b5416083f9149600b40fe87a311021e943c28119075e0eb432091a705f64c4463890f7030219344508b79070a31f412e8a10949702ec38a872325aa2f2452582f107620eb4351835498ab1e8c440864694970ec41d68c5b23564c3496a8a4b05de315c1fc8c5f075a0d6c636865b12de315412b825916f24c0463e4c6d875a2722525c0bb18f2316c38a8723075a3204352868f13910fe69758c5e8177303c1d983ad017608fc1fc8c55048a31b463e43f9847e303c97a922725d902ee1fc80ba8faf061462f43f9981e14e41fa8c628177303c1fc802d25aa0b040fe87a525fe320498b80b78f0a4c54607802d25aa0b0459083af07460ec41d983ad023a074c5668aa314962a4c32c815b02622b2c95887d7036602ec05b800ca63318c432f5317981e4b5416083f9005a07f43d28785262a04741d783ad15460e1462f51a78c42469c62b531581f203dc638931118ad4bfe60792d505820fe401681fd0f46220497f931518ae188496a82c107620eb4325868906a94c5660792d505820fe401681fd0f4622043ce882b234e4c4463880f92627192c24d8466a6230ebc1d8930f822a18f415f53098b2216fa97fd2d50c820fe408c82fca34f0ebc1d886190c3e0afc08a8c7087f30fe45e44c6d8c120a3a1fccc0f25aa0b041d783b118be4bac6368c5705d60bbc0848c5b19020afc29b861907f207f43d18881234e192a1fccc0f004600c41fc8b36a34f0ec41d691a6a5cf161497f8c5498db317c97592e718d94c1e0018005044642fc15352eb981e08fc1278241260d31b66078b370046317c96a82c126124bac12b825d18aa31f41ad85330b0a07f43ce87a30f661f243f4917504460e6c1ce8c6d001605e436586db054e31d43158c71094e139a984cb7926124c361d783ad135d4c2662f835b18aa4c2463e930b84b2489a984c42b18c614fc980485f87660eb497247c78f8e217a975c3af075a284497592f5875e0ecc97a530798fa3154913c3af0766489a982c63305714c0e1bc8a6aa60310ac8f08c62a5ff0ebc1d985810b0608f40438c6ca5fb0d6c2c28ea6a5f7066c84552f9924624841bd892aa5ef1a344ce52f580f608d2979c54b008a0f5a96cc54b1d6d4b5e315810108cd4b561d892d925ae315c96a898aa5e307f4977c64b11021e8a96bcc0f07620eb496b92d90762262a976cc7d04a22de2975c35b18a94b6e96d834e87f30fe463152d987620eb41a692d8a5d314fc8f052d9a5b20eb49708c5aa5cf0ecc1d680f125cb185414a52e38c624662970c335131d4b7e1d892dd875a0d3296dc71507621c8c1d6834d0d494b5e16292d6a5b34b5462b8c0f0596317a96bc34d18b54b561d783b105724a1c3198bc919020ba460752d387620ecc968c04f041d4b3e2e885f48fa71f4c3f7520d8e760784906521ba43607e231bc63b0c6d1b8e35986e2a59b00b40fa418d812207540c652cb8b2616fa964c0bf24814b1e0f381a2a58b05d436384bca5871d2435340c18182030c00d52c18e924ae295fd1f5077d4af60ad86b306bd4aee341832aa57307ac28347df8faa1f7a95bc7a70f2d4ad629c83c8a567127424c8b12a55f42cc00d82ab064d45762e785f4a25b01ec8964a3ba55e457451d52b1867204c4337830ca55f45742d68b18a55b4ab48198691210d4ab6346869320694aae24d8af2a553050424a52a78d62462283bc1650339417e53b889920be10ac83b410f8226) (q (ReplayFast.packedGroup 6 0x1f443c290bd165604748ba8c37030a30c461e84a718c644dc5488a491892160410185310f2d2e9698b9369186210746244b2b900a20cc23484a116562e946248bdb8a620f225d2c4a10de2318c61e84a318612cae3c4842709ce30f2550c43b00fa2a7e253841294b7146452cc5210cbd247e1d783b1075a296452d8379123d29ae60b80b706020ebc1d883ad265a29745498a9106822a7c535865918420dec5504a6b982e4cb41d880b70602297419682f487f307849244333875e0ec41998ba5184a2dcc53582c107f2313c177863322062f0c15f9231002600645954b3184ba02a2595cbc3183600bc8b8811d02f2054405380e916612c861c28aa287f30ccc9888ba516e629ac1608c2507f24cf45e18c370c3e2c8499a864a964300bc8e4478984ba31221fcd311186e187c16085210a362f6c60a878918920fe4595864d10fa20ac23484a1226e30c42c58b2087f31e24624931126aa2f0c290851b186e187c16083f90c9a2cae3658b2a87f321f401c8bdb182a1c740e18b210b1630c403e8c63097a066c1fc4b21816e1e642a68c430c1209742e147898a422f6c60a9311186e187c2c28bff000a2c843c44bff8a422f6c60a8585262230dc30f878910622ffc2344a6ba6220ebc1d882b7250e0ae400980f5003218cc5354789816e1e242a8854d18560fbc6214bff8942107489b8c3094d7313c61b8c25178600bc30c8c2105ce2ffc5358b2b18912ffe38e87150d961bd4326825d110602b43c2817921ed29ae01783af075a0b9c36b90fd14d629e4441837925d92f268608206974b0ccc5d2853518492e9619983af0762313c31982b905de2f0c881815518350cce14c83330a7214dc9918d2b05da0bbc42fccc902aa2f92199cd1f1ae20ccc5d2931107660eb45ff885f1ace33841749313179133860188d87220633849934bc9979221229a5c01501514d0e0098019014d33861d783b105820b7415c863319c12ffe42f8bfea6430f248d78466974b35c45d280ef16d92e960aa8ba4a46303d49ab4ba59a3e00c46b8931101de2e945b68b892462440c5de523185d24d0a881c3af076218cc17682b89a3f35c419993110532347c5ca8d1317ca00b4918910326424d0e0fd93138c3e03e43ce87a310562204989532185324c8c69582ed199205440738b4aa4630b041749322a20748c4692910319cd48c61d983ad0c124daa881c02d2622344c1d783b1049e07f43d287a30f0a220487e8d2b0c660afc009801921ee05e405350fd8c3e43f26b8c333075e0ec4852933d250e186429082c11ae2347c5ca8ce717b6321412081f70f4a1e8c3d0876d110221ac9188b4b00464c8467382411a560ecc1d69103052609744508d24a20717a430491031a494c8605b804301aa018a10dc20304361e62918c0e717b632146738d2b07660eb49a5825d052a34942f491038dae16142d74d8d85824c9a6b8c3b1075e4a1c1608bf49657146c2908b2a97eb00c49934bdb875e0ecc9904b2b84ba171a2b5c5a7228d0cce1d783b10ad600c41998d71250d1f5e39a9230866715ac3eb8b6d006202dc2a683b1075a2fd4595804311261ff440287ff21821e9c3ab820922463adc19982c10d120d445ed4bf580620ebc1d88bf5181618cc15c8d71858235c25fad31117ea00c405b854d075e0ec41d9861f1b1a0b0415b82b90032148411e8bcf0792440c3ff87990eae16142b6936d18091f5e2b587d71b1b00c46b8d2632245357e12b92f4992f004c00c80ef014d1f5e2b58031016e153498883af07620ecc16082e9056e0ae407a80190c321484319823d177a325c6b88d5f03f209143eb8d8c9abf1e74415879908d216142c584a11b1a318c6af456b85320ebc1d8856b05824a1c99182e917c915ae9888d13172a02dc2a683af07620ecc2b582b7250e0ae407a801917ca1864290802d047a448c642879d10561e6423485850b1612846928c631a1915ae5ca856b03ee08fc97a9342a6db17a41d983ad01ce4dae12e82928ad72e542b587d71a494da61d783b30b264c822b5c0b70a9a1e7c3ab87a311022e549b4856b0bd203bc9b3536987620eb49b48d2b05da46ac6645369a622344c30f88a119cd4d9e1d99365875a0a529b1c25103f14d8603191830ad94d7e5bf9317173d4d762a5856ca66b1a2499a4c818c6211da63ac35b190902de05b8c7519014d6e3188522a6b3148411e535781f20ebc1d89311057e18cc6b8535581ee03e49a9cc17262230da9a8c06d00de321498b8d0c8ed300941e4876900c54d3e19c834114194d369a6852d0a5630929a6cd1f0a72310a9a5c3b3075a0a329a4c51d0b7d4d1e17e933d05e94d163ab856aa68732141208ce6a683126c1eb533f8a82197c88bc5210b7d320605b911719014cf61d783b12677042415f53398b22451299bc5410de2197a99ac3b1075a22241aa8c1aa667129c2394c8199024b4c1fe52e18e2a1c8c355498ba5c2262a998c68914c20d44664532f8a421982996c2c318414cae0079329802e04a2993d26303f54c9600b8216a6470ebc1d88d2b260a329a990c07b04794c7e28e8549228a10cc1ea531d8f4e07e298dc0ef05294c5e1d783b3262b1674043823ca22f02dc1d883b3222e145c108530d80460b4c8915301a47215b2976c78502394b9e1d883ad11114b5600783cca22f445c05b52cd8eb6) (ReplayFast.packedGroup 6 0x200c3d883c89c631ccc35892229c571d1c35546ad8e821ab2711c52b1bb71a4c2b74dc9821e11da479d1a711e502ee29480ba9b1b01241034d718ab22eaa624c2431bc130ae61582d305aa36aa615cdad05d2370258ec24d18551e0608e846910561e021e5c037007a0f2c6de861f006e00f458e8db0982f0b9412681fc963b00dc01e8dab0a6e0074172824d03fa1e8c44083f50c961a346dc43cb806e007407c8b1d1892187c1e58dc518621e044158c1698630b9c0c090f68f071aec25c43cb8c3e03e41e58037003a0ba429b8c311ae243dc3c087830f0a20ac3d1888308d22124326823f04861b2c2e385930b2237742518dda9ae330c401d8037007a3692618c01d1861359e3048d5f8b26170a618cc3105d214dc0fd4d1f84d64a6a618c53705d2187c07c8c30989300dc1fa8e351ba22c7407c801d00220fac711854b18921e7470b824d19c134663ce81f89893388c23f8c4899c314b40fc4c9f8c1e170a624c75510560f44232843308022f547154c2b85c6060487881fc97ab164420a4b1d87ea03e401b801d00222c7430f8bd51b9a373c2948c2b105a20ac3ab887d07d637242a5868d187b191461bc5a70ad130ae30f8c1788ce00dc1f5847f1b912f5630f80f905d214dc5ea8e3322161e743d287a310561e14440846921ee228c32684a102f2444c7174bd58a6e0ba430f80f917aa305c7188c2b18631e743d287a310561e14440846921ee44543264c2b85d2448a60bc2e90c3e03e40c190f70f021e0c41587a308d2212425084a3048638a46f08c158b3a105a5eac53717a92c7601b8b1d1c6d2cae91c81f8963b00dc6e880f9003a2c745954c0584d6084a07fc513080d01ae07f806b0ea52ffe270816b09d12fbe27084e917c305ac2604bd585d2187c88587a3110202ea5e7c54b008a0f525e1c58504963a9a5d5c30f04292e9635e86f496ff15349484b6d8a9615ba59bc9b306f22702595d10b0f4a1e1408e81811c2d2c761718e16952f0c3c15d4a938e2e1c3c526c65d0de9282e34292a893ef00c40fe47e783fa0e7c3f387a08f9b00a40118d9e8d9b040416582a70d9a07f20bec7cd0a1a07dc3ce87b30f9205f23e6c2a3260e1f343d181f4923f0bbc94b47cf803202b20b1cb8302c60b2c5c7416382c62e3a3e5c6310f2f129c8cc417d85460a84289800b0445058e018853902fa07f43ce80b7075e0ec43cb835b02c62a44178830117111e5e5bf935f083a4c2c5db46d1803202a2366c7c90f3918a620e8bb68c4b03bc0554307820218ac23440fd8f120ccc07e8c9f19ce2f84018853905a24c9a14fc6f1040715043334163816e0ebc1d883b314ba2994522829f043503f63c483330376070c0b18b9517062db40ce80310a720b2c07b817d03fa1e743d287a30f421e7c3d387c90f0a1fa44358757060e0bcc17d8203054e144430c80fd176e1894344869f1d6e2ec2312c541266e197c5d586cb030a0e7a07ec7c90f662c7407e841d26bd080e07b811d06b64d7c5bf80f707620ecc1d68185070a0de45d5841d176e1bc454b8a4d053e02dc1d783b304050c1e07b891f124e18941ad830716fd18961d7898c860f02dc1d783b3075a0a7c1bc8a430407080c10087970ea61604034823c82fb08fc120824f16fe489c5db41638f120ccc3e781630666329c16583af1abe1f2c642416397ca00b465382cb16460bcc17d8a9302c63494299824f03f61e743d187a10f661f24435862901fb1fa419680f7016e0e8c1ad858502fa0a9c150821f04461b443668625060e0994131807310b606cc0e980fc82c703dc01680b7075e0ec41d99369190a09041ad825d02c6282c4fb8d0d040201d493f917495272f941d781bb03861b2c5498d2526d21bc46428d19034209041ad818504ba244a549c02d05962c8c299824f03f61e743d187a10f661f243f4886b02fa18a66af8c8482fb03dc05b83a306b6161410f8223054e0e741cf82a10b5e099413180730c4a18a439d817d060e456a3e7c0310a7236343e7485780160a9a0b1c25d0a8216442e340fd86b61fa41cd81dd0e660efc3fb87ef0366215c07e80730d62058a3e7c3af15262f541658a6506b61f3a549c53900620ebc1d682e314ca29bc1bb8b3694d70dec4ff47cf979e4c5c9b48bef083a30123c4c333182e30945b98a6b0f122a4c5e18c21059a30941d78ba50f9d2a4e1998b731842305c1d883ad16562ffc14d837515252ffe610871d075e1c541d68aa307120e1c1c5893114262ad40cd825d0df12cae1d78c210666305c6128b7314d61e246af87cf982a1f2e1ad898c8f13305c3c48bc30f962e9460a47cb98360bc4627853500720b04610871d075e1c541ad87cb01ea1f3c092819b0dee2ad23e7c3af075a1b6461e819b12620e4455147cb86b6188415387cf0f961f2441890bd10fa193436586d70db2312461e819b165645d46188c630942129c2348c368f130b046108c1702320bec3c48179005e03dc08e87810f061f244008ba5182a0d6c153850d079129263e487e48fd7203c3f5478998420ebc1d6878925ea30541ad8a4912620e345514b2b875e0eb45958935071e24ba595c3af075a0e341cc8aaa94930ebc5094789949218643158c370f12109c20e8c3d186203bc253934308f1292661082c101ee08fc5d28c1506b600bc05b83af07620ecc15387cf0f96)))) (q (q (ReplayFast.packedGroup 6 0x313265ad1c116ce357465a80b9189a14b468c8d4700de1d4c07a8129007a107c69451c19aba00d465a9329239532d603792691ade02e41608cb505d6313465c8029176a04043ce87530082351c8e58b669a8f13e427d8045008633fe6a191bb18fd32d616092691ade02e40e5872119be32d41778d03189a0c9c65c852d00522ed4080862b0d9a1e743a9835b0f92010464a82a50602351c63f4cb599be0b049348d6f01723644294861f0d1e31349778bb48c97125c3258d03049a3132325c25304a2308a24bcafd09464dac24b864b005233fa325ccb5243649a461d80b926d64704611936d0792314c400861f11021a3432583950c89486e9b6824d196a02e49b591c10792341c05c87ff0eae13e427d868d25b233bc8dd8c610a9a3ada65ad36b19694706296852b185133fe0158c28892f128c57e849726d633fa6c5c5930475125e93484f509ee49fc01480b90a5a4dac24b8d2f12e3486c1e44497805202e42968971092e0f2440287a7176a348e1728d22892f02e4296897126d61c4c3908d111a2e35ac655862b05a62ed43ce87990b16322412c849692e34dac05c930b180625c412c8cff0a5a00a46c5879d0f4a200c1e48d111a5e345c6b58c890c3e162c3cc4d8b805233826c2c54d0a9635e660991bb185d25c69b5897119ff30a420f8c34980718cc177829e92e325c405c44978d4613e44ba84f512f2125c4be4971a6d600a429681f90f4a200c4b883c91a2125c627b897709f610044b84afd894606f40e2808b033a13d427b84e28947022c0de81c51806128c5fe819f15f9316e27c84fb0a9a152c5e691bb17d92bf660680b90e2613d439086a30d1a2bf458184c912a9128e6018cff0946108c05c8d631af21a3462d4d798e261c843514c5ba4d2352c27c83eb18b634ca414c829086935ae27c84fb0a9a152c6abcc672376342a6a3c26b041d128e67f8c0301721c4c39086a31a8e3444697868d15fa128c9348d1695fb13dc57e4d47885233fa641c4f909f6320c8dd8d469a7f042415e4d2385a6328a67fcd5119fe4dac6914cff884a35f2623cc77237634ea601cc0323ba311c67f8d23883e347267fc423188d32d6614824d19d5311e6a884291a21300e924808b037a071427b8bfd17e6067c5fc84a3129e2ff40c38be2976b14b45b1c02903f92c96319810905de0af257bd0a5197127de18790a48da714e44fb40bd89ee13ec8a740b9817a02e4691854523ba0f3401d86d295bf294427a84f915be2bda528c4f509f24aaa369cbb519fe13d427c81bd038a300c0ce818108c1120695884f5037a071427b91dd246102e624080b90062311a240c539188d11864a6849912a110e64e083351349073e024855107a902e61e48b6309ea13e427d8add017a49246b587fd09ee2bec57984610172120423f81cf087235e437893128873128c9768d56839f13d405e84fb09f234fc8dd8add09ee2bec9248d6b164a1c940e784eb160a1ac49938d790946355c99a827d14a2174c21c88250e161b4c67f4b6389321fee27c89d2817b13d427c84f71b162d8c69192ed0a6a02f46ab8d850836107c6bc8bb509c613840bc819b0d96300c01791c121ee35ac8ac918d196a18643fd50f78c3e4c1c87b4b6389ee13ec9b98bb5229e355c5b18d8508424dbc6bc5373a622355c2128d8516c74dac60183f702a62d8a9b8c03b21a24dba56fc49916052b6656f849b15b11d663ad8758a5571274955516380a2458a9b7c71b0e2613d427b86f509c147061748c468ff70b5427a84f724f613842718d230d9605e429a864d23821fea9b6c6f1264d4dae2a191e0a6d30354146535789f213dc27d8413082200649aac52108f54cd627b84fb010e167420c532d8c660af2993c4f509ee1382989c4f509ee13846c2871b0e2602f469193111aae10945da92b10de94c4627b84fb082610440088519079902f6976841d1aad02e605c80bd0ea54c2e27c84f722b14c1e8e0864ca2e307648b88500a5db13dc27d914f23922ed42158d84a5531cec2e781e1253721941df51ef8e72477c8b8d1e50bed2ade39d83b890cb47bc3fa46e1a4421b823c3cbb50a561e1c55b88650d124a6c1e488050f4e2ddc0fd9171170e0b2c5c951718a82247a432cbb50a5645c4432880325360f22948c04f239700d48834ab78f0e2ed429587130e422f04351868d156e0b0494891cb253700c45bb529189f213dc30c861f1752042c23d4ab7933a2e4c1728b768f0f2ed429587130e422dc401783c9100a20043c387a711022adc5e086a30d1a4a444ce82e717254a4634692970582193c08e8b9316ee0e644244ab796e22ed455b8689005e14ac1e487ff0eae45c255bcb71005e14ac1e487ff0eae45c45b8802f0a560f2440287a70f0e4a5c38d84f509f207143498b8d25220b04176811d17262ddc1b7849d093627dc1c18ab6a5232e4c9488b709517126c545529789f213dc07a80f901ee2ea45c3863d08f54a462a086630cca1bc43188633175e2ea45c3818501f20b3408e527f8de21382934c4f909ee11d2924c631231948c60ce84e288eb042c23a522385d207ea90ecb9d23762df28e4c4f709f6469e2c88410a2e314ac27c84fb25b22e748dd90bb16f944563a184df2571444e26a809103aa1cbc1c8921d24d138de363817506e1220e28483c88f6314d443e88830f92) (ReplayFast.packedGroup 6 0x316405e4c6f8ace125c5cc8419017a0f3c2b3921b07f92c7658e8cea8cc318cc3304c6b805a43c40fd4c6798ce30641718ca298cf0b441668c2298b3013c8824b7d85c60b746634b3980020f2205ecb3918ce02f46378c6b16fa316420d8c7698d72ce463380bd083e31ba62ccb3918ce14ac20c83cf0ace0ff45f984f509ee13ec074845b09c617a40cd8627005e0f243ff875714a215a259ccb3916fa316463b8c5da5624dc262ccb3916fa02f4637927b084231fa59cc5671672125a05ed311239231fc05e8b7d0856319a59cc3f702a62ce25e8c033006e2e625a9c84922ce21da4fbc80f0f49106620c845f89f213ec6bc44198ace3164313841924d231ca20cc56718b2125c64a845f16a6008c2968bf313ee320c30f8c5d18d610643cc879d19fd10662c0841917a234ca62ec9f7190631642b3862708be2d4c27c84fb237632346ab87a51006224c9b58c5c9aaf117c5a980230a5a33fe90e81fa991b27dc641861f0ace316424b8c9508be2d4c011852d17e631fc67f87990f3a32346704cff8b02160c20c8c6e93ef31642b3862713ee477462e49f798b2159c313845f16a6008c29688930f0e20143d381fb19c232344fb8cfe991b31fc1278cfe98bb13e427d8d5698b3117c0a98b5288bf0fc467783f1185e117c9188c9493ef0b2c16b8c5913ee317262dd30103f5117e62d851f0ace14b422f8c8d1a3300b458e4c8d89f213dc07a80f908f631ca5e8c58b0b0632345e88d42995b4bbc0fd4c5ba2c630bc62d8c591ad631748b191cb18b631646b5852d261631cc8b18bf30ace346464692ed1a164c1c64a80bd1a66162c65686272626320c30f87990f3a33bc12081f6a6271c4c39085450d56247a983cc5b18b235ac62e856702aa117a976c52d22c600c40fd879f0eae4bb464a841f085634cc8e48d42a5db14b45f9927f89ea13ec074845b0bd215b268ccc5b18b2458c635804f0ace32b424b8627192a00d4084807b003532b662d8c591ad6346262dd16318d6013c0e587210532316c193821498b7458c635918f240a30bc62d802d05a214b41308c6b246232541358c8d048601b40fe879d0f661f241108513195948c6635921b809e3346019910498b731ac2b384970c4e288464a4bf38a9215342a58c5b19a22d4c8b18bf3243649fc62c521b8a9215342a58cd116a6458c6b5921b18b935ae8b18d6a99a315342a592ed18d648c462c8c5b17e60b2c66852ed8a9a152c9188c5918b613e427d91bb17e649fe1658ceea463054c918527d861e0aec920c017175548c62a5854d0ace125c3138c95021200e42f68c5aa43b0b9467f4c5989f213ec62c521b98b6152c5f991cb85ae33ba656c2ff061e32b407b82a498b71c842b3871318b642e63518ade9ad731ac0278baa98b7152c2a68c5b249231ca62dc4f509f2316c6a3ca8509322a0262dcd6b1a8e152c2a6850905e22fcc62d80f9005a054c5a983ed006e31ac677804f163a019c0738c949ad735ac2848bf517e53ade1788d858336049a6a3c54d0a9631742b386930e421c4c35589da9a6f49a43134c59995a46ec62c4d1982aa3172639c4f909f631cc8dd8d3696a713e427d8b5323762ce267fccef19a313e427d91bb18c1317627c84fb19a246ec62e4c9589f213ec90e4c8985d6436261ad0c10ecd302601c812897e713e427d8d8497db01ec11c4bd184b6437a57ec82515f92dc65b882c505ae328a5b8ccc7059632723b7c76f10211e1e31384970f0e20948ee8b988f0f125c4128786963f13d427c8a8b893a2a2a57ec7871731288607391a48c4f125c5b886271812209627a84fb0c1e1c2a313cbc71442209460686270172316c296879b0eae125c5b880ef01722f1c2968c5b09ea13ec22d868d0bd215a2412c49716e2209428c854517d2106420e8bf2883313dc27d807d083128862c1858517e64cd45e84825892e2dc4412908d17d1209620e80bd17e51f0e27d84f50e1703bc22d462789f213dc30f86210c472fe48ac8bd889d7078c85c4497892e4724275845f092e4c442158c288b47168c2b445eba4fa3ada275cc4d08bf125c05c8afd1912117c60485eb09d649a46b745eb89f213ec2a6854b19fd13ae2f59335186a14b427b84fb09d6160420845ed858204a22f5d335186a00a42968d1889d71ecc3cc8ea70c56187c1ac8cb9164a364222fcc89092e4cd457e8c35017232546a391cb09f613e41ff8b1f18b62fe422f8bcd23762fb4036802909d6161429681f90f3a1e7c3d987550f321d5c11086270c4615b42f585ed0e161f0c41282692592011c1ea445f8b0a01b4014852d09f213ac27b84fb03f21e743cf87b30f321d5c11086270c4615b413182650bda1c2c41292411446117c51051cba66a358e045825e914b010c4524d47a6ae125a64acc89092e02e427b84fb26ae104428c842b23c200a42968d6b1a2e32543ce9362992b16143d98799178618ac30f835919562c946974c89892e4cd457e8bd1192a4cd427b84fb082214648f0842b191132d60279106986b09441218c9495fb472424b464b8f920a8a251d3450ffd125e2518afd092e192c65a8425186933ce01a9193025130d66a38cb5186a33cc21584811a2133ce05c8d6319e649a46a5861f0a4e1b5c88d82e50f46220432651c18a9a010c1034d478052007c0158c2907ee2cd265accb50052)) (q (ReplayFast.packedGroup 6 0x48e40fb538182d24e041b754238caa0ab417a53a38e4e1c9408693a2a84308ac044541fa0663a3c2159020a83b020ca0a4b119622127424d8b0ca837156c1f45419883e3c92a0bc023223a07d2a0ac5970479504e00c82bc83df07bc28340c3818604f402e540b8a2e502aa08c2cd1f9d503e80b8f0105aa3f2a336c66d02c124d61ba8389071624d2a06c1d312712a5654a855b07f9502e28c85e6a813165420a540780f201dc0e85405801e004406954038b2e08e2a00c08303a14ffe154918527fb06fc19353fb801e005405653f982824f6419553f7893a2b229fac597046d4fce08d892ca7e30ac49bf446d88da18fa41fce3709c51ad628f85210bcd058627981610d6a20fa9f7ca1f080228a29f6c33b13392926524839e9227244c488837913f9244e1c4837512254fae1938325027a084a9f4c17104714e969d28a2aa7cf0f6c24653e58b1a170242ec7190e221bd241fc83f10b94f8e2a9857ea5034af41c2815b25014f862c685c2a7bf008c88e930698ff178463f5379a0964de481e53dd872e24529edc03902494f6631e8522a7af0fa402c832aa7ab172424953d382d611e24acc09512b14f4606981d0a79f190c4ee53b189264ec424653cd82c2208490c53cb8c86264a9e4c341067e27fa9e3c0f918d54f161c88918a78713748ff53c1855243ea9dfc14106554ef6388871f0d45245e48b811b14054eee1a486a4a773077c0ed88be9ba30114979876f8ede018a615cc2b1ba14ede3d78a32a76b046c4aa53b385520bea063c1e7018d4ec609d8478a75f0aa48c251ed83b20e0c8f653ad897e12e40b78476a757152c91d4af589322bd29d4d0d502854e9e39387250e3e0cac1b181d0a74b127451653a3822207429d0d09b1d223a2420e8e8aa73f38cc71384251b4d4e762a883d8a73705d40b68478a733008c983804522394e5e0a0832897932f243ce4d8d804600a46d44a338aa23632518ca3114654e5683c8ec3083e41aa615cc2b1b7a0b446fa4b17805a07e2526c7190e222932588cb1709322c424d4c9c7066a26a29c9d10906553e467c38e5d083e3e429c6c04d092927864f6849b13c12c1e9c68b06a72305d41b95383a7063e447c3841b1f294e3e02d82128f5315348e087a90ad937466158dd0a71b1274580538b867625ba861c33f12d128c624e849b146128ce51e84991465081e86182068f5f1ebc4079120a713109421a5387879e0ff28c1d18300c54e164bc849912e94e0e9c18f8308423e029c1c41d084e3e329c0c2eb03394dfe0b4836e942b4dfc1c5837514294dfe508838114394df674b841d1d294dee9bd8f81084a394a9bdc42b083a395a9bcc41f1d394dde03d80a8a6eb41b483e841f1d8d30d60128043238230d40315373806602a29b8c1e703394dbe4bd89ef8b5a27ba9b1c43d22894d5e31080f7054d4d164e5839912054cd64bf88f9072225ba994c01504712eae28d8517061e2eac00b82be963b1ccc58e46cd8c561b328cdc24b2335058e1998162a5a714ac5fa50fd85ce43f2953c4c7254d465e9699196a1ef154c87b489f83c6227a993c02926c54c8629591d48d5b0ebc35652fd85e24b7a711c54d1c4530c60138c30a487092497e5219817e490a0b0c161243145ae0f1916aa5df092c9775313871a47ea983c02319c11f3601887cca57b0e1495e520183ae4802939c1eb24e5226e362889aa1bf095c86f50b189ee42c2977c06d0b0a0882976c53507914a8e2538416a51f00d409452858a5600c40fd526d8d0a4a12918c5530aaa1caa917c63305da1992602c559180948761128e36a397006400980ed0332029a8b1c16b097943de2c6853b0a4543c6393871f09f204fc2498d7980aa07426b5c3470421058e0b18b949aaf18dc15e40c789f6031c0e84cff8ac602ba65accb5084e10748234cb5a072108481b4c95926e046c5374c8d86ea0de44944c838b3a021c26e841698ff1774291489f816642dc8ef473d8e7a227a63bc5a90e5e17d2639c1f10e9e141a637c085095e105a62cc07b04752f4639f86a2975313148ef4b1d89961ac494792a3112a06a49364a2183d245024acc1d7245d17ae01682e921ed100e3aa879908062f3a20cc2e905aa3062023c419008e159c24091dd0c4e054c1fb8b5e883310642f5804709ea13e40de81c509ee130c510847f23ba067c4ac84d1099a2c2a4acc4f509f213dc4ac84c512b528862f580472492159c5d4849707ee054c5ad45eba562011a05ec25b0151011e2f58567008e189c9348497163a14ac20c80bd170e2ea45bb862b020211fc0189320817b159c0238627083202f41e78a2107f9292e23f92d68bd7159c02386270832125c58e80bd079e429418783fd243614ac5f98b77171a00c434985eb0791053e17682ba808f02f45e884f909ee011c318847b002632d2023cbd1163a14ac01783c90ffe1d5c5f98047093615a42f484f509f603c422d404794962c7420c852b005e0f243ff8757029e1ff43aa8bf307a20f5c023852b17e613d427c84f714a22bc457985690e72173c280884b103e100421a4a4b97a22c74295802f0792200441c84f909ee2944525849f098a2bc2525c4c3023202f420c84f5037a071424c847f2436292c5d44bd188320f3c2b383fc963b10641e7856707fa2c749248d16963b31bc07c8c290a5a00b458e8bd11732) (q (ReplayFast.packedGroup 6 0x285c85390ab1405429e1c3837714c9285e50b90a714dd528e2e78b02a943173c904549f8a2e14742e0549d83820682535c9fd14d62822a4dc1b9038202849b8942702420302a4cc599082152462c785c0a727050493690f3271a4e4aa43c35721f551f62bc8575015d1f1641387c4808f011c05c52098e7648241dc54798a7614742c791610afd51ce66b81f4a8e309646af51718e7245c2a37c1af086924061bd8900a8db2ffc9b884e8a8cf150c2df4b2192062c844e5546180420f222f5c5370bd543f629790fca32308ac8c8545f8bfa5242a1fc539290d50ae0cd947ca7ff1684a2f48a983b622a221bc5d3086d4fe601292eca7e3008c89153278a664c9a9e1c6c127e14e5e35d93c2a71f1a149cb538d8ac64e3a9b1c59526c520a62798828a16b0ecc85a522980a24e32905c6f105f9479e1288f4a9d3b121c23d4e6f9d3a39367268e6e9f9316542084f4d9f323f247614e4d84a609241278e4c9cdf3d3472882451cdd3d361288f4ca3af4fe487950d181060d8c08881768aa7154c2f34f7787b649b257acaf5160139c6564893709922b1a6e4c03721a1293626684d115f50e9607883a493db5264120824d1ce11ec67bb8e508c9b18843d8864c93bf090c5a943a58c0a115c1d2483f82ba056c4da455d8aba0842336d1d728a917d639c91e70be90e9641f80ef074a097c38c87110dea165c52682810cb24f8c37c84c30cda0a24a1f83cd002208f4a15888924510e9641f85bd0cda51a49f1844d0b1a168414480ef0e4e1c6439287110b961c7c14080e501e6179c35a918b13be1bc4a3089ed11120ca49cb93ff037e42846e4940d097a0e949fb920b098a27521d2c3a5292e1a4c4ed54618b1a0a042d085cb287e4dac0d2940d160e4fdc4f4d49b28a9277e2c6883f0cda51a42de93e305020bf49b5943e8cdb20fc38c87110cda154c89f86f50b1a0a0422685e68cdb1c7ca3a944e874b27144f389e9139e26dc4ef89e5074a1cd4336520b9216482c4f3544f93b612744eb520ba8ee482a914d3f70e7a275a88ec52d008a447272fc4c30df130d67028fa5204630d4819483f9cbe525441f9229051d3df67b88e9104863ee272fcf7d107e115c38c871128c220fca2d84c3065a397ca27828528ce505a72fc71f28ea03bc72f91e92749397e077871f28ea51cc06a93a50582397c7a68e5104923932a33c5ab138e1cf44f34e5f84a2397a7bec83f1efa09bca274f7d907e1c643888f7d28c3154c89f86f49efb03bc41f845728e60b0406a871f28ea3df49d28c4928da51841f59466a8db39741238f54a8cf41ac126946ca8c35194a38946ea89f1c64388944e9e9b092c1298f4ca89f165c9fa946127d147a68f49466a82f25bc39e8978a3d3092c1288dbe9efb3a747d48f7d1c2a010ca0b44418ab611042f351d7a3d2513a581d49b23f127b64f68341138d20fe38c871108ae11349f0851b0cba502c2a1853b018a03cca39826f0dee2c0c17a883f07fa1c7c194939729392c0e9f0865d089a502ca39871f0a762f44142854316060bac1fe871f06aa51e402c814115292c0e19687190e224f8432e86f709861134a0580f30a761c7c5e88285018a146c22b82fb06aa0c448eb849127ee1cf4581549d80b22a52a4dd1e928a552667a782471ca5525e39c91e70be1365e1208d969eef3dd420f8f76a88b46fc5ea483fa88a494c41f4dc98e4e1c946e4549583da0f12a49c2471b7d52462a193e0a8e71574a39827303da0a3aa47c6d3291b14e40189262a91352241aa545185fa514417a543f87fa1134a1f548b85fa522618782faa90f14c42958f98a0d714b4299853920d5454e2ae9152a90b153491d5483804a44a2a32d4652239475e3938725021e11e48eb8476a90303dc07c8deca8ff1884326547d807243323e7c0130f9d51ee30f864ca8f30bd41958354a8ef27144858379136d51d632c8bd0a8e709cc1478211068a0f12a33cd97048a365272fd467048a397aa38c52d1f93090c7e4546f9cba14b47614c499b5231246e7546d9cba39aca35c0432239519e021946696074aac58154698e221c7ca2454678a664476011911d03f53f0e7c38fc3048240f2a32c04500863eaaa31c02f2251518617686f491bf18f446f545f8a623e22a2ec5970bcd50360ee940ca8b71c6438886f890cb1cec43291faa8b3138c37c545783ba0d04a2a540d83be50327e0ce9b04a23dea74ece9d1f82090c7be51d78e4e1c94879814123ad515639d83bea8a71cec2fa51e5a3ca17caa28c10902494fde9fb8acaa89f1cec2f8544d82a63c02a25c6590d49512632c86a6a7d346c49f49184a88f08943395445a7460afaa0ec2bf05f548a638c87110dea293432a8eb28fc748ac3f19228a0c71c4428384d920bf165421e841094ef1c9c3928597047a507403f81d0913329dc82f8899085a10a4831420980920822a21c5a70dc551060db8506a87f156c2f3543d8caa0beaa1dc37f070224f28ffc4db23fd50e68049015083a4032a1bc033014d50d626a84cd15fd22a60ee81d3115150ce2c685bea8633c047e582d11ed150be2de8522a85b21b436e48df822a11e2379c4d90de52336466833b067e237a466c99d06822332a15c7190e3e4ff615493fd06dd4e76024939c94ab126452a4a53893a126c5294c0f801e303aa14c1b70651509e08f819ca84b) (ReplayFast.packedGroup 6 0x4d4414e82c1043608fc05b8b23074633240fa879d0f4a1e8c3d987730fd20874111826504c616241508201060a0c0c006806b01ea0afc3198d2b054605fc0d9885b076e1b3c1ce42a3873e025c1cd86cf03c2456a150c3af076226820bec29d0582086c11f8c25016e0a841518cc9060207dc285817c85470a8414e821b047e30941d983ad054621a4184802900462e5407e8b4b04ba039c1788d25052a34ac2c285e90b5d0c2614e82c1043608fc61283b1075a07f4420934d25d634aa151c29d0582086c11f8c250f920c24285851303fa001415342a1853a0b0410d823f184a02dc3ce87c905420a8c66442a18602192c00282a085471e7415183098f921ecc14e82c1043608fc753822301fa002c1788b5f054d0a8e3ce87c9053a0b0405b85130b0e16242c282a306120eb41d789af1a4a2c8c1d183370c1e26e219bc73b24a90a7661283af053a0cdc67382cb13190cde14e821b075e0ecc673835b058b321498a825904ae34346208d24853b086c11f8c25075e0ec41d68ca726460ccc94382b900522f9430c82e926623cfa10dcc25076233ec659821b066e4d4401482c517ca0a74653932305d2259c4fd429d816e0ec41688647053a27ea162cc25066e00a49a88cb3043633ec05b83af07624a1c6538647053a27ec16982c51a564bf4664429d853a0a6c10094728c8f0ec41d989f3053627d219bccfb172a0ccc97a8c75194d086e10d8ca719ce33ec1ad8c85244e311c692421b858233ec61280b7075e0ecc1d68333005225ac5f282eb267a0bbc6648ce70c32148469582370a6e07d4642879d0f4622045068337043627e219bc37b066e191a506c2c107620eb4506837b269e191a4b5c3b1058225ac4b3c3b1075e4c3c6898c25016e0ccc014935101f20ecc0fa879d0ea608044b34cfb875e25b4659cce7184a093c1208d25244e321263acc7519cd311e1d78ec125ea3434620c42517292ff61d783b1056e0bbc99e8d2b0c32535a5d7c3af07620bac15b4b5f8c4234aa3e1c07d22010fb60368752800331045d780b900021f0c68e8cfb09ea13ec1fb845b16be035462393de80030004299852d1afa182405c40018bd21f0c68e95210f86347467d8bf30ada218443387550f4e07e49838001005a2d7c5fe83ed24d234ec6b2847f07ad2ebe3e183f51a391f0e5d787c3196613dc27d914f1aa2181c20e8d7c99671f0c2f48cb316be14e467d80b917e64c0498347c38f862eba659c53900622ebc67d83fb01722fcc0fc879f0eae49fa5d7ccb316be2ebc1fb8d1c975f2ebc20f8d510856547a659cbaf005233eca928d810a6e54646598d5103f21e94401952707923472a93ccfb005207e43ce84f709f610442c0879907ea2fcc05c551fa39235f2659d5251b0214dc5d7806f188e00a467d81f9083e1e7468e87531966547a623c4f909f6010c0228c46aa4b2ebca928d51083e34748ee815317f954968e48d7d08564c4468e552388fe4bcaa90c3f50171547e1fa8496aa3b03c41484cfb99f609341278baf104a35f2a8dc53b0c121702659c0f901ee32caa8cc6210c3e32ce659930b1ac952b639985a9295a4822234c0f90c3e11a2a8bc5432611545601d80a6840f01b4a8a850b0a12081c110551583f22f243ce850f0f66088291cc52d260e48e45b64bc9979207e2a89c1e903415446059877eaa1f19e4246550d869645022f1c3b30bc61caa933c1e70142068a0b9c17324cd532e01994caaa17020420a4897912e1b7aa84d4f129ca12faa83d0fb11be43caa82c11b1509540e2a085beaa030d2451054ffa9e2148c20484bea9fb0d143bb54fb82ea1b1c1b74897912e1fe41de54f98cf24442a72c54129c9499e0b7801a8777499c1dd54f7a8fa1caaa7ac0352199484e0ba9212a9e750ac6a454f18d7e1b0c29154d18a6a5342864c011219153be2d38d26a9db13cc2768adca9d709ac9c654e985024e32a73c85916a15326a6494cea9cb164429145ff8bfe1caa2c5c4f309de01d42c58406a9c714742e154e18e8e19e435154df802e0492a6ecd6d2856301aa6dd16d19d1536643b82610521535e3488f3e966301f401c8b30a9ab0ba49f854d3894e006423c40a583360292a68c3c9235e533e27784f1299b187c23154cb80fa006aa64c82b1069531e41c880c90b313cc2788858a98b13bc27880f908c9530e085801aa98301141e9415f8f6601cc111815f0ea5447e00f8062815b008c05680a7047e035488f54bd8f3a52f2a5fc8110eaa1e9ca5ec861260e16ac9ae45af8dae14bc2d74269817e09a2325c30103ea05f43ce85130c9552ee328865718fd30561d8867b0e5515e60438c148aeb15e42ba85228da3004c36854b98d02124a978c63705713cfe29b92f09e4b3cfc792841b1e6952de31c86350e551d962ac821486c31d941b054b58c5e18b439554b3871e0ef2047c1d5011d52c608f8121236d52be33b86750a4552b638186dea85f16d4a1754ab8e960d2c51045b78e8e16dc33a86510d49037e0f080de8ef7078405a873b0b9e1dea95fc57d1c55037e95f80dea94f15dca5354a98d761adc38b8bd10cae4ec41f080aea94f15ec05754a58ca22f429e7c679092511c623884c0a157157c39547c5a79e276a2e9c38107162a8a134c5d325921f1413447c789e60eac2e987c704d1429e95f80dc94b3150452c85c0942f))))) (q (q (q (ReplayFast.packedGroup 6 0x43bc8d445698856035c079842d1fc614142128fdf0ad23f741f883ef18be10ec6f38fe51f62116c293824b0bd234ea2b4c1ff07aa005421580d701e610b47f18505037206dc2128fdf079e154402e83fb1fca149c2b488110eaa1d844308ddb1f9a0f043ae844b14651d7622d84130bd2129c3ae8fe08ad344840e7847f08662a7c7f043d581ae10ac3cd8de707e23f742b48f9d00920fec7f2854b0a4e03cc6b2843308960f5440887550ec221846ed8fcd078228ce51982949acb035c21585691f3a1e6c6f383fb1fca0fc47ee80f3085a3f8c282806b195610947ef845b0bd2181430b875d1fc2129ca5b94d308251d76293847f22421d54430935c8ad3035c21580f300d632ac2168fe3084a3f7c2b48dad0426112c30b851d231612b4208456981ae10ac3cd8de707e23f741fd8fe50a96149c079842d1fc614142128fdf04c209ac6928fb10f761ed43d9919b101e1d5c3ce86191aca10cc22d85e9050e15a434486931f9a1d741ab4d658a960f4423e847f26663f823cdc42b01ae03cc2168fe30a0a10947ef8d6508b610cc21d8fdd008a35f400880130f363e746d68d250f76203c1e9847d08fe3f842539355254536b66d6820e8f37035c21584251fbe03cc2168fe30a0a116c21d8fdd08661e6c0e74d8187820a5a6bec0d7085610947ef80f3085a3f8c2828d6508b610ec7ee84331afa073c4088761146603cc0ab8fcd07820a52519c261146535f606b842b084a3f7c079842d1fc614146b2845b08763f7402284331f3a35f410782151a4a15243dd880f07a935f606b842b084a3f7c079842d1fc614146b2845b08763f747ce8045036e35f46c08dad836e084c14a856107820c9a6c0c0d7085610947ef843b1fba011421e8433003e01ac655826b1a4a3ec43dd806d101e00345e783d301ea3f9400d840b08fe3f8423d851b296e18d48d486a1064d35f606b842b084a3f7c079842d1fc6141422d843b1fba10cc23e90fb07a60f0440882950f7a34926b2c05f0856035c0358cab085a3f8c2128fdf0bd21854302844b0c2e3f9487185271f62092c6a88fdd1a763e748dd91d90d0a43cc39584a7293134ee2a68d3b0ad9354606b861500be4e1a69dc8670f4e34ae9838f5a9a3b109421580d71fbe10cc13490e31a39349606b842b04c209ac68ed2ef1f61344e212842b01ae3f7c00a808704263ec413092ee9a1b16642568416987b0dbc98a4c37a96e11e2615c081087e104a3cdc8110f4e1e6a5e9ca2105291e6e06b842b0f2b4c9c7ad475d8582442c7ad45a3895a526209ac4af0322138a06bcc3d185610941fa83f701ae3bd47f98deb23ba3fd47af868d04a248e206bc3f707ea30f461585a31df636b429380d71dee548ca5f8eca81af30f4022801f0a4e30ac2168ef917ae2f4c22e84a70af23b2c770825100da16149cc94bd297e1d4c06c80d702be4bcc09a875d0f29168e1fb83f5187a0f3c212842d23ba00f42d190011bde3ff429784671fee042c1e6851b186d168e8ee83f5187a478429285190a361e5c2d18d0d1eca344c8028029008a11fc30f879b0f3a1e047eb479b8eaa20ac1e984630866128420845a387ee30f468e84671ece37d4a5f952288cf11fc2a5868d0c3e119c00483d7101a1d54404888110c21e6c2d186449a3b3d846f6825124721a347fd4c3d985630f429383f707d637a477991dd1fe23d743468251260e1e8c3cf88810eae15cc2d390ce987b0fd41f58fee88cf187c2a5852f08fe1a34233882d10561d5c43e8c3c9a270fdc6f84d0d87ea3fe267dc5450ccd30de293847708fa30dc6648cfb1ec530de2938f5f186e3faa67dcfed186f52fc9794c2b82a604641fb8dc107ea0fac6f88de90a9630ac8638013085a37bc29984251bd6339c6f680f91a323792615cdc10a6630ac6fa910b0d1a1e8c3cf88810eae30dc3274ce78c6233262538478996714f429f8fe8994f0b4c17282e91ddd321664282d105c63f6a642cf1d05963bfa06dd1f501b531d619a89e8988f1cfc30094f698831464290866698634be449a943b125d309628d91e0982f490c16587b30f3a442a5fec52108f12f9614d8fca972b13e49224b738c6e0afa2b5c72f0ad52d7e28d85be969709c41094b3189160fa23c0c537182d06ae07c8d1905c614343c040e1806a530a06dc0db03560382591c1bf06dd2c7605a920c941b527c8af49f98e5e510a4fac74b03da45024f7c74b2a1926e6021852b0ed1268628b851f0ccd25ae108820f0a3a4ca24b3c74b144121a68f291de90bf1d2ca80484190264862367c16b272e137489d81a11662068a325c23500fe5002323c3490b1319ec35545878a3a148415e93ea876f4f2c4cf43a3a81650ca1cec591082d058e0b18b7287374ea40e843379cba090473d430984a6393a182c5390a5a4082181c65f0a3e15fa162c53b053a16fa151c40116390a862d589ee853b147428c857e8437463c13e4201a1e61eda0d9d26d271a4e3a0bfc67b064d05f692d819c80d7339c10d83af07660b141d7806b06b6329c0be8d2b22062c9442f417d843601ac1ad8ca70666309401483b1075e4c3c689829d058208fc42087a50f0a30c45f282eb02122ff4664406b853a30941d783b102fa329c98783331a2600a403582eb22060c245f28d2b0f4a1e14618406b87620ebc0be8ca7261e344c61283330052) (ReplayFast.packedGroup 6 0x1cfca244fe3a8524502104c55104113f8638b86f49fbf13149e64fdd83c642dc2804ca78ba217d2642cca719093e567ca819c9f630c5c10a4f9d836a45027cac169057d3e460f483c49f0f0d2c3bb4d979b3a365c6ca4821a3fa208442944eb812213aa7b2c1bf036e06827b0cf6120aa3ef41228f789ec33d848478f949ec309041278fc69ebf034486e4f5d855205fa7adc3490cf60ec41938325039604f48a9872a9df315f4a704ef78b4e17d277ad37b1f213bce1c88c30926b30c449a93029de30d1c9e04ee18a82170a753c6bb08f13a7674e82e519093a7674e8ed9059e3b2a74ec2cd05ce3d9a73dc6ef0dd21caa6f8c65b0d5137b621d8bd482e305c4a1046e386f61b8a6f5c4c5132d37a626284d1129d3566215841f1ab1376e26981d923113536214841f1a99370626789dc9b5b260c21b89be93470cec19889a29afb0f849ad85f09acb16342c7872a9aa3501c9e84d3b867e263a3f5c5390fd534ae34291d69a4b18c43334d1d85e20d5a689c67b19671cfc3554ca5893a276a5fec65b0a8d2fd628c932e9557040c54fc11521e528ce16e840e92e304ec2f848718c6211e242bc07f0102167a418c71f0e221aaa414d06b287e3e1c2938f849047194432b8522901f13048d0817e8fd700c44b846478e96191a3efc39715551eee09d84908f2b19e434283528ee31d145d2476b847208d43b0c59b06dd1d762af867907d117c633c84908ad305041f444898c625392241c09d219111ee1ad88570445103e29c8bf487ab1bc498443738de2540a132c73f0dea1c5c5e842638b5613442fa415f8b26096c62c41378dba21c42f841038d0a4efa07dc4a711bd036611686c506e5035e1c0829b25161f7c09b400d84c6057c06b842b01b2379c1f88fdd01f63f8423f800d1fca152c2128fdf082a10cc08183d082bf035c21580d91bce00347f283f11fba03ec7f0847f0a9610947ef851d0b3a3ec40af84a104ca3e74902826125de1eec407883107ae00242324265884a10ac06b8fdf02be103c20485990b2a148428c80d91bce00347f2852707e23f7407d8fe108ce3fa423f854b00d632ac2168fe322421d5407888610eba376c28184d91f9a1cac34b865e82bf109421580d71fbe057c2098263802210ac06b806b07aa03646f38cab04c645a4883415f81ae10ac2128fdf0b3a3ec406c8de707e23f7407d8fe108fe00347f2854b0b42022c0af426381ae10ac06c8de7001a3f941f88fdd01f63f8423f854b085a3f8c2128fdf0b42022c25780850af2104c7d8815f8866112c226848307a103ee21580d707aa01ac655842d1fc610947ef84a71856043c07d8bfd18dd03ee06b842b084a3f7c2168fe3195601ac1ea84a701b2379c8b480fb082e1044008844d00cd03ee21580d700d60f5406c8de7195610947ef842d1fc6129c61581d1021e417c2bc83f10b42022c28e85210b3211ec9368489231e1cac13e80f10c2e05ea06cc00d07aa10ac06b806b195610b47f184251fbe017c06c8fe1094e30ac08783fd0876104c20880850a423a740e840d981ae003402f83fd01ae10ac22e801f001a3f9465284251fbe317c21d8fb10402092c03685851f3a010c2b487b302be1d4c97780fb04ca098c7ad89cd27be036441445698f3a34aa100c2012375003606b842b07f6379c1f78fdd084a3f7c2168fe3001a167404392a31fc2438c219804508fe0f4c081c8110f4e1e52006c0d708560fbc7ee83fb1bce01141ea806b195610b47f184251fbe3ec4125861502060354048800d1f3a15442b484a720be30ac13e810f052a339c7f4876b076a01ac65583c3296e3f448cc847b0dae3bc423e82e707ae1fac1d0456981ae10ac1f78fdd1f6200347ce85510206035430a83fb1bce01142d0808b1fc211fc1eb848390221ef4977826102f7097c148400d8856035c30a806d07de3f741fd8de7008a007c1ea806b195610b47f184251fbe05ec3dd880f1062003407a848304e615a425084a7095a3f843b0847f299915a62ac861507de3f741fd8de7008a15a48ec90e7002a104c20b84330a420a741e993cf08fe11ec7f04569995601ac30a848304e609c41fd8de70ad243ac3b5c1571f9915a60e8808518de343414e916102fd120e2ac91810426005402b80531a1a07442578c6f20be0a7460a86a102fd05ee2ac810301aa10ac06b861507aa01ac655842d1fc610947ef8bc31a4a344c1ac82952302084c00b805700a607442578c6f02ee217c14e41038b0a01b412580d708560fbc7ee83fb1bce011400f8ca5085a3f8c2128fdf153e1d9c3b587b30eaa057c3a9877125de2f0c07a809704c20d640bc81031f3a34742ac91810ad20f4c93693eb08fe19fc5198fe08207073c890826304ca4b24241847f1052208c0bd81028ad30f5421580d700d632ac2168fe3084a3f7c2ac90eb1a2615a41094a9f8856035c1f78fdd07f6379c3cdc045223d15a602981d1095e05da1eac42b01ae0f542b48f9d00b6013c1fe879b07aa035c21585691f3a013c02d83fd01e610b47f185051fba379c6a8845b0866005c02081b7084a3f7c3d987551a4a0f4c14a918108fa11fc1e083271fc218d4519c4a708f51e6e21580d7084a3f7c2168fe307aa005468685691f3a016c7ee804f1bce3544079850508b610f43b0801f0f3a3f443c08f5a8ec301ac6558fe91966)) (q (ReplayFast.packedGroup 6 0x348c0238b71179a473c3a98157165d1d4e691804716e22f348e7832d0ea52f365e682dd1825348e1968b7d065a1c840e581ff06522dc4688cd1118a60b6c6114d1185be0b5c6834b71865a42945b88c190586308a5efd1bd04292df66888b7d17be0b5c5f14d11983e2f1c16c8c22997313e427d855707d12fe623f8405259a4b5a5ecc03502452e766918d07059633025abc60922bd101623f9120880713dc27c840322b210145fc4b438a6e0b4ca3f48258c3e18844128c3a95fb13e427b8cb922b235ba412d30b1831206e07782908ecf003ca6f475382a605545a1470b816a173c2d491468bc300b491d44198d4e513a202cd7505d230ea201c403181a2f1c1698bd88807106466082d118a5018e290851b0b85008603185e100422d5a031c41b0842108c0108d29104a2e62010c3f50bc2206c211870b15fa1c2c2f0881b084600841f588251739008638585e11036108c01083f7104a2ca2010c70b0bc2206c21180b9080634443c38021008a13d427d845b01aa018c3b38755179e10143a98825252d344638984f50e422e8e351944e8e171c2c2f0d1c90bc1206e40d8b57a0ca34446ae8429104a2e8a40dc70b07ee2d5c4128ba302a6125a385c40309ea13ec385881a8e4b150c2e1440389ee13ec2f487250822100c30a80b90c1e3574832852707d60fdc6998b5701722fcc2b688610eaa548c0a98d371a95100e3078421083634a41f58d4307ee2d9c30a85e9017231345f9852d080615b430c88610eaa548c8c68d6e880714b42b6840310c11c963078724a623003c9a54f9d8c3e188468b930b19551c96392871b0bc2167c40d8f9d20ca357420d8d28a0cb109c2108d109f3b00ec22c8bbb84ae4dda40dc81b1776108c6ae481b885a10845d145e189ee13ec8a793110bc234a42168b988bc3109c2148bba894b11e431886b70ded10be0ae8401085e206c40f883d086a1c0c25245dd8e3e1c442f085dd2a5e1a9a306c3451f3a4ff4193870d20c917fe30685feaa670d2ca4a5133802244caa98c03324e954be32d86530a4554b69c6926caa5704241778128aa5338dc15f546fa8de04ec24750cf90021ffc4408757219d549e2e88ef6aa4b133c90f55218e5e169c967551f882e111aa8cc0b303c554562d389e8aa1b1a7c937515389a2454a89ec53d0ccd35e602c8d788dbf15ec2bb85228c87024489e433d8e5e190c19e86df24422adaa80c1750d8e4b148d0836ea9ef133c8b754d7a092108482954d3810e167411c54cd98c6105c2cc86f8a987173c2d58b02a65315f499454bf83fe462c2ac8046a97b3dfc16a8f58a94b033c00d54a3871a487aa4ec0a3013a17228bfc631273646120f1c1e322fd525e7c88292817b01ec05e54738a7a18c434f82f10cc951be246926d0cfa0aeaa29d1450a324232229c07d007602a42a1859108a6170aa25c5590aae017400d54498d761bd23f6c4cb0b9e1fb2131c1d904c5510e38f87110d4950fe16b81f69def133c77b50ab807a491a3d7c7af041115ce2ac853d0d3643bca5a859b0a4515c62b985090ae122562ad90aa8dbb132c2e785a70e5e1ac43f688950db950ee26d8c72a85b2a2c4ce54298afa509e33c8e2aa207070c88152618e5e4982886c4cb22191b8e39986e2a84300d485f4935876a24d27adc74b1eb53fbe0188fee9ebb0d1c7ae4b318abe2cc23c0c0290f01500603e95149a3f096468f447182de11c29e8c67529492ebe0848baea7830dd4a1d53bf82ca509a7f3cfe7001a39fa9d4c4dd24cd4e1e04985ab228d48ce3a19232a6f706dc195537583b245ba0d4c6b30e661b8c0d4922497cb0dd41978be4a6b703bc12f525983d2496206fc0b501bd4d560f09454811f1cd40475351838e09f29a7c1e129452086200882083cb173c0f28b029fab415c7bc82d31fa94cf635d86f6a667134490f53318c2a15fa997c5df04f94ca663886a90cf60d32991c34514413e7638b870f1f3a0dba5f6c36f06d6166c5f6530383ca4c062e791fca5f309ac14752f583364b2603e920ea57b17f430594b4a56f1534296856ea53719dc2b2528183725272370c7330dc20ee293fc4d30e794916019825ea4871b043628574a44f0e1453c5219898212ec35d84e8a41b48341c5838912ad48365448391124d06ae0c081aaa3fb1cec94d51f78a7616fa638c74718e121062e8884128a547d637885c6a3d31cfca255065836e4502624d1e91891415638c86f6a09719ec1944eb98d7a1d0c26f929903d605a437b891f03413ab684f8e8c874f1c5c37b4361a6ea3ae483284251d5906a60d4836082c30e9c39a8160a07b0de41de4e979d2a106c74b4cb5996a412c81e841b20a947960ee945482c3173c0b051df905621f4a3d474d8e9a28823f6c8270fda1004a3791f6a3b350b442651d78d7a1bda8cdc391243d3fee3158ffaa3131ccc06f517584ce086412f515b8b9e525a826c41f20991f4e3e9830aa2a7024444f510d880244320c5c1d702ba062a88fc1d525011f763ee92bca207071439550dd85e2048a85fc2f1025142de3078296a11f19ec192506ba18208227fdc10106b60a9c85f91749ff305a41b54ff785ae1b4a235c4f109de11aa7f9c5330b064adc0fe4ef38c1e16fa49acef31269081e014820696470aa419283230e2e2c8a7f7c53903f13fb688783c89fd71c5c38686a69fcb) (q (ReplayFast.packedGroup 6 0x46234b1f80024bc257ec0011aa12bde0008d6495bf000461b4a8b800239ea1cdc0010735192e000864a950300045b945e38002178a528c0011aad25d6000940691230004a5b4825800252d23fdc00128f11e1e0008c148ea70004918472b800245ca356c0010d5918de00086368e5300049504721800244b2087c001021d1c4e00092768dfb000485a4627800248fa2f0c00122d109ee000827a89f3000487f44f78002224227ac0012315125e00091968903000437e441980024582201c00122c90fce00090ee877700048724205800243520e8c0010e55072e00081d0837b075c1bc83bb236502e64eb849913a50296a5786a6808f00040c790e4804300a40138ecc8003011c1fd80210e261c843fd847f217249240008c3a804300841f88046804330bc000c41900021c4c27a872117460fec0234001808e0fec27c84f50e52072c6148021000206f45cc8eb717d200b49248d17014a02e45f9852d0bc207ec545879d09360bb441592d71955072e27a944f0396008400084f509ee1d4a0e5c047014a1c4c3908b1f133a0fec35541bd8e5213d41028be9092e513c39492491a2e011c1f98d0b08fe1a7c666869f0e2606f48a080a5039613e43908a81158a0bbc19a832715310816394820515be1a7c0aa8ccc840b13d4a27872901722fcc05286890bc230a2023c04708060294102840f169d081601080010902081220cc0a5081d011e0ab80468807011c0ab8b34840b011c1968418838b1e7c3ab935c808f1e1c10281c516d62b7c59a80a50d121a7c05c804717e64adc91d85e110ce00c459787a70c4e2d3a0e2c71309ea13e43908641289e4aac35184030c42187c0e244038c820fd42014627966a0294010800118ba4dac594910b16cd100e59a8b4f0062100a153c62b054d081610287868c4709ac12f4205840a2b7a118c51b0afd08161188205104a188430f862702a613e427b86228c4f49a41758cb0840b08c4389872102a6189c17886a318a60fd410246278c4e1a7c60648258d121c4c39086410d460fd405294831852008c29b8cac84631a2405282310d3e209401183f5040a14dc4ba8f9d195925d6344869f0afa081429b8023014a4ad4a479129100208fc310861f1102193c3658975049e171457e497599ee4c2c6514205814a34bca4782051a0d20960528c53104a25d45e3948325d230a24bac825014a518c1fa8c2884631a2405280b917e608c4011923a8f0f307c38984f50e42513c35386ab198e0fd466680a500420004a47824f26da337a20cc71309ea1c8420c47538cb2138238dd1a9065517b690182832351117e28f8664880702945a7912916d5071627c84f7167a45645ad40a588be2dc41608021000202942f681c508061c6c1718627092e5084084812703362e1a38dc0a5038a011c05c84030a5a13d427c8753005a1ca467583c90ffe1d5c95592b6880702942f68b71183218cc16081c5173a100c023802100020a7c38d872980421204000471b87e230ec6178c4d18521014298802f1fd917b6052845f16e20b0401080010bda2d2459a8b3d05c618cc597810925f62ca4a8684968bdb071416085ed04632e7408c82308bdb071405c80a5008e2fcc5b882c10a5a08c408c89750f0e29442b7886110ce43043d38b7f260e0bfc1278af68463054c31341c5814a2f3422f40a5814a314c68381c5040a1fac1fa8d2e840b08fc12782411b22326c29d8d66838b0b8c5b88cc1181a042416080210002125c97d8bc0814b17b45b88ca318460ba45f1810905824a3c2f68b77014a0fd467540a58bda308c5a493f90ffa430429b8b711946117c27a80a505fe0c3c6308043040a1faca27876904c208fc1a49368814b17b461182e917c62ddc5a493f9100a200444087a70e522dc465181090a6e187c22f82c10e424a1c15d8353069a147c29086890c8a1b2c052821118c2010c3f58769047e03546388290814b1c6c0e2837100420004118827f050a546c0528d03264e2e4a5bbcb711946308c1748be302120b040108001092e4bec5c945ed96e20b04010800105ca0b9c60c8bc7021217b424b92fb16ed17b61728b7d18520b9c5e38b711832117c63387fd0eaa2e346098d71001e17b2633c53516e23064160802100024fe459a8035218a066c5bb802b07912e3617287290bda003c65c8405185d17b617282e7178e2dc460c81090bd92df617282e7178e00840008c5d16ee4ba424b4729880630ec6ba82e519ed100e22e924924d2100a22fc45f0e52339466382e5183d247e00c823a8e53117c5b88c9d03961c84394804703fe0ca48528b7c8e532df429e845f16e2327431982c100420004394871b03961c4c27a84f9038a1c848528109164a300c19492fb06e2337c60f891f0cce52fc5c68251104608b49c24b7188be0b045b882cf059a0b2c6298c1f173a2f3634f8ade973b00840008627092e36145bb4b718532319c14c8753173a308a3a9c2c10ea625d65f180210002125c6c28b928ea7117c66382c10d3e14f427dd26f0a3e4cc222fcd11065a117c08c8b7c88bf348c023832d0e42072c3a983290ab214f419386330a460084000924905821c6c27c81c509f630ec5e3845f02122c94601847f18464bec1b88c4d16ee08b4129897489f713e427d832d0e42072c3a9832923760b5c92484f919de33dc23f89d28ea7) (ReplayFast.packedGroup 6 0x13d26becd7d279d31d62e88c7488cf14a423354ad871e52b20d4c37b035106ae01681aaa2e313448b853938d0a4e4a3fdc58d0ff554b60cc819316694a9695294df12a14f6687d820d27b1548e17182e51e1d0ad60b682b49ec70b941678f62aa37147400a8212aa1b276c1a089c09fbf2b341cb89368c7b18f49cd910894e3461c2604a439486298c5388a731fbe29b297fc67d0919409e20e9026856b0ad41b84c8d8222072a158c2b106d92c866e08b04954b37e42158e0492032c84480493392663234539837f15493236646838914cd24ce49c8c8d12652c8697f8b209203243c4808902a9bf135458254c7855e0daaa5fcb0515660dec56453c18df6512427142b5845a0ad41b75227a44e298a3efd3c10fbd41068208e10a8fb17242485219a35a48629eed47d249138a67148da1083a36a2714c42b083e38a28ecc083047941068298f7924724102398c10f15bd140639891d90a014f26a368db6a78b133c5665297899e2b825cac6791965286e9e493ed143529ae5ca81d094134e5c51a4911941224444ff4a15942a29aa50ec7410d7a492437c82ed252e461239bc73727ba28729d1d3a3056d28669e28a18a97b52bc8c586e503a152de44c94b5810a104aa41cb990425246e0b5891aa8ff12a42705479904a49ba488c391122151be35e9248a8c71aec0e845b78b6e355a9e2d3c5147d510e08f812100352cbe027929a9237070c8818169165d1cde1c5838912350ee639b83b88b6f16dc33b91e88baf17542eb952f288551360ff821109eb02dc27a54218e8e180c34c8bf2a83354b40815407848637627a9ce59048e3d4a73bc24d048239da9ffc1bf011242ca9ddc93d12460e3c49543838706248a985c4cf26154e4634b936092430ddc1c68920a6fb3a1c7b482431f693ef61b8816d18260db274ccfbd1d32090c7bc536d8a82197a0b1c16301f94da62a093248f8f00645ea40bf817e1f1a7cacf9505f54d8657b952ea697271419a89a693c7278c24c89eaa68b0814092533189a2241a992c8250cbd4c2e26a890a9ea300bc71c46818d023d4297dc3af03954aae41186f49bc3373c9558de0a5e33ed47b4824520294b3628e83e89b7f4b346df82491b894b36122824f1bb14af610293da9eab0b043314e6fa1660d5219bce6f066e091c1268f54a56b145c28f865ea557090470a52a185be103a94bc17509c53ee67dc824120294a1e1268e90a4ef093c1288e86a4eb42549be4f4d9c9a3d3284ac4252129479e80a8e87085640227becf7d24ea092c8f352759c9e0914736526980ba496a924c7410de9490e412863705f524f61c38393072a24f291fc679028548c633f8326a44719fc19552198b3e148a8fac0830475475636286c10dbd473e29d85c294af294c52b4f9b8ab22e6469145358a6a14e49ff8f9aa39301f422351b38e3e1c443534a9f953e43ea8cbc5572971463639181c90925462ea5786a2a2e72bdc2e05169821a304a8b2c6c727212cbe57b86c88ccf15045978666a2c315045fa85c0a25b00041f450ff912211da5b9c74b16e543be5cc820ea1cb31844ba8176a1ab2dac44c50cfa64a0aea85dc67f03a142e633d834723d142d639f8786916f0cd445b5085866a26b283ec4f5042941b618b81d0a0d707cc1aa83150395069e0d3946ea0cb2b1c2628ac8822f045c00d4fc58b1e1b042914b95972a1a042914fb18a4208ea7cecac509322b227a8c3e10ac93cd624381ca88db53c42364eb18d1a3a3a721d4191e691a0e71f8e47083a390a33fc6830cfe148a73dc173097d39ce2f188229cbb16640e84e55972a46726d5c6970d3a07426c8d06d20fa106c8424d798b26148a6bac637215934de0ab8d369acf359c349869120b535bea5786a49acf405c34690129acb2bdc54585c69abb1a1c5454d579a521c5c8f44d5180f62fb411a4d4b8ac23ec26a1ccc70b8134de0aa8db09a6751346fb4d2fa432138a229c453267134a632c8d258e7e1bd2691c21524b642cc0e54d178e2e1c343524d118332064c0e54d0b8d5a449c2704d07a9120d5a681d345071a0e3c4874cf7855e006a677c5e926b933ae01d937699cb15048fa4cdf85d2103a666d01705d23c0215ac2b50a45331ea57840299831bac4124cb9888e116a658c68d219e4fe2656c0430a9a4d82655c6b521ed328e1708f7e993b25d40544c9b80fa02a2633ce2b0d521504a574c6181d6038c0e54c5d8a8a3492629c8d1023622b2626cc4d1cba149c72d4c4d8a5a14cc76144bd82e612f2623d4af074a100a61dc089003530de17f906a985f04340a14c298a6e00b49114c238a6614dc7a24c1fa98e127a60cc839093d30561b1825e982718dc15d4be997d2304c75882431f89304e12282511ce512d625a9102981b53c425f436986d208f25f9c3af248607425f4ce551f16092c7a84be3810a105a5e6c53b26112f1e71b88de97833214a5e8ece8c1b0aa43064ba3a36e09f25cec26b29a52e6602b805303952e4e29490ba80cb0134032804b09f12e3629a91d4970f00640944b7d831e072a5bbc08303952dce33d93ba96e307a48e64b6b882a104c2cc84bc96cf14ec3d6949096b719e43554b4f87e2124a5a4cb4902ae054c7664b499b8605546d54001800235e259ec00124e92cd600095308ae700042b94895800222522ffc0010bfd2cbe00092bc9653)))) (q (q (ReplayFast.packedGroup 6 0x51d410d874908aa1a8c14a865b2b6613de9a49390843703c40d4867907f60fc4936834d22664f5401a8493037e123410d80f1035219e41fd83f124da0d34a3a913327aa00cc01a8493036e06fc2468efb0d3a196c329819d276213a427b860505064b44ac144f78ca6196c07883f11df60fec14a845b2b664d24a7f421b9df2550c14a9293261e0bea0d4c0f107e244cc1fd821b03524f44370834d0cf62f4432b87af052a181435684f72b1a491459747af8cf64a8a370c6592a8634a20d4c21b01e20fdc77d913307f648640d48c81017225f437092c12b4d1b860788455052a44cc1fd897d069a0bfc77d928f07e20fdc28288ed0d063bd42618c410c820cb412f826d04d609bc11295ad1b56248435789010dc21ebc16890951cf9248626d91cd0d3a2094ace48eda26600cca9680a6835303c477d928f07f60cb49de956726520a5457a8f9d03ba51543f8886d13f223b410c8257044a06940d4892108c127e626184e10e7a4874a5f8b0513f22aca90cc0f124324654ad092c10171486607883f707f6086c5fe83f11df64864ad982952b6b115405c44c78932131a90cc347043603c477d83fb065a4ef417d9219052a23b410c8257044a2a043a48af51f3a06a42618921034a11820d4c73d160a2acc2d381a8a4330bec8d083fb01e2550c9de83f717fa0d1c77d91330896115430b8c712a5255749218a810cee54041168413243156ce3298eb31b5623b42cd826b2b5f4a6ca9748ed91da097a10dc0f107f6183c14a821b0b6a16f4ab5421b81e2183c14a825907e23bec10d834d251e56bc22480d11ebe10f49f6827d061e2f046a355af8436183c07883fb27da559c22d421b81e2183c14a825907e20d1cad895af01a23d7c21e9349043556c60788efb07f600d417891a5236e4ef413e55af868e03c4307829504b23bec1fd934908b64e448c78749277a550c17d827d150207041b84fc19f824162951ceb325454bfe29092feab5b0bb40a7932d062230540e55045a3721bda3d7d0451f52414423f87aeab571504759865f0b6a5662476c03324362e8a473c8e7093623b262dc52d0a9a316a06fc05f13c2273406f88bcab5350bc7598564ab4f50dc44c55299df644cc27484e108961afc87195288d7f2f8490986bf057d569657b91f6ab474654ad0c035032e064459e4e4d8cf20e9439f86c103a129365268950959705c400d4ac5958a126c56543379c9a0cdaacfc755039d4a8e95184029e7f523c79f903e8dc32a243708a6eab3b1b246d55551aaaa156ca5e53358b6a55425e0ce9d1781246e48d819c9a07340c99a559b93ba2704a9289d69cb339647bd543d855a50f2accc6eb0dca42eaacbc75115ed095604a8254898f2be42638af09d4f06fc75355958b2231ba0b9c1730981564e0199133015156460ef9526ab1f1aa433c950f19663172ac6d5690479562e17186d2ab131c8c38a86a2a3a719cc15f4c8d805e474a086c10d1919561e7c685c4ab0b1a0405755838d022b7cac0d4f103a155fe1028128a13f1d243a186628b131d242c44f9f86ae0d343a48ead8cf61a8a745c6bd0ea5390e84f8ead1f3e106c74546838d06390c212842b1e3d4a8e106929a9993169c5824731a546148466444b5896a1cc2851d0a30c664bee088810d25f60ae2abecb5b017155ee72e8416a1870dcc3788bf492fb0d341d884490d86559a06fc73b01bd1666861897c8b2b16542cc8419053955e639f86a4aaef150432886df18fe52f2a31c74528c555d635a88249cbb165472e513fa27e1d143728752aaa75024aa9557397ea540a95bc1e723992cae95b852d16554fb6620950284f7178c874827a9a7734ec1a093ec9a7734ec4e45571a16a0d32ab7c6e72a8555b63c3907caad74f4475994bc8cdb17443364a7987320e3453c55698b36165c6d55567a77a1d2435495432acb1e1c1a65563876219ec57b53498a2e4d22ab0c5c50e7e3e34351555f8b8a1cfc65986a3069a0ec47c64f9fa13e3a2271fc0311c7d3986730800d1f3d55765fe918aa44b1c0c9124d6f8e7e35baaadc73f0ded46368c68a6aa1770ec485d5559a4b630eaaabc9f7224155569e8942eaaa7450c0e855518b7a52f2361d409082a104c3618daaaa53105420985212a51553e496893712a624f448e554d8b6a19fcaa5c3a51515552626e81a4aa8f1fec8e75085a10a272a9acc36326b20afaaa2c67b255d3d460158f509c7f00a40168e3eaa871c5c38686a2aa83124c246813b19cd54fe38f87190c7e31fa118c51f046154f64d989c106f62772a9dc9c113ba0e444835539a3420bca597c067165e148aa9bd4e52a6b3d7c22d54bd8e7e52f2a71c1bb03394e4634e9390a5ff146c2e051938cbe4c6497f4f8d8a821bac57b85c2911f223c27a4f838a2e538a7c0d0f311be50625afc52116bd3bee00991929cb3396417182cb1df539667eb82d11e31128e29584a30791395e72b8e591f06108c7294e598836107c72c4e579cae3e042148f8ca9bf0aa41b64ea7836e06725f9c74717e5019600a806498eb1adc753493d83ba31d2103c243040d248626894de922724844894737927a1cda490c387124145a60e49168995717ec65554a98c6654a2360d4a729510ac636082b0829f18cc0a751d78e8a475a598c059166111c635f8470aa63129c28c84170032146c23c44f583fe) (q (ReplayFast.packedGroup 6 0xb2477755bd9e3a0b1c7ed46278c4e56f4a8d55db8812138aaecc0af0de9575e00081cb00fe006aaeac63705e92dde03f8b76aa37189ca8d55d382122942ae8c633211d573e8189268ab9b034c08655c1a26e406a461c43f039522ee4e2838b13d5225e39988969173230c45d837b11711b261b286c8a7ff53ec2704de19b7e37825f9c74717e6294245bc8b711754bc672e9136a39301dc8e4520f8336483a453c8bb114e0e44461502f838e4ffa040c08103953d2e4b48f4b133d40a6ae09029085210ac81750299d22109c74650278ce638dca4c4eeda2fa38dca5a42cf859e0b9c776501ba052406c2139026a3231c5c2b25029a04640bc20d90289cab4c5c72a4f4b873223f25a7cb4f1e964bc267bd19119ee0db2ae5c283271957269a1908a8f770afc98787baab8f1b0c3a386150d5611548e155c5920e27044eb95c389a21cf280dd01f0842406a053c975014d5706811901f085a3a22adfd08f2b05560633c93cf27620724ac049d393a6126c4ed55bd845a148a99dc2f526760bf2addc11f090156e603e822f0b3d540600b9500ab6f25ecad9c5a712fd56c637885c4ab5f03bcace4331866256b63bb8920ab57115405591150b891b262cd86c8ab4f13d4a414ec781263b1a4a6c49b129956760cd80aaab1b043415d5583934a27041978992aafb3bc4a9794b6aacf0f8c02e45e783a21d4c2f3553587de54d2198c33112e53f7e3a985228c9f3f7c327555f8a7e46a2aaec5930e4954de6af93e104f954ce04a8093114d54b62f2952981a209f2a8dd2350a451836135896b0436183411b951b04690cc6a2783312a52470c71555298c2a0cc24b5c26b12d544be89783fcaa0300540bb8b98a9ff19fc19254f7a7d64602a56d55b0b893d2e124824f1e9550a60778ceaa77300940178daea50f1cf49fb527783724cba910c53d0afd3ee636f8ef18b2e166c1f94b4f9f723dc2184c309169e4a1c7b84eb1848e3d2a075c10d057d038e07180eb04092c8614b8b210435306671b867309c52c86072827c963720043468c1886132d3c93b830890f72c6c24d8b0e8c9f03bc14b464981de0cda2eec64f0a1a1922198d44f0662177459086a9017219e4355874b0cb227740ab8155087221ec4e04b2193b20cc459091c31fc92c862ee8331058216ac2e283f502ae387c2078dce90f73bc487d838f164a36c22eec3310bba1aa432086590172276433c86ab0e9621eca5689dc90f727644f589c503ba4884a2a45dd8ace0cc41f78eb101aa116c2ee887b13b216ac43484cf164121ee06a856713ce4ee404985ab0be621e443d87790ff203749aa80b1138a111c3a58a21226a02ac7484eb186623ac44ec81df066216ac2f9887910a245bca7b8b21817219e47f28b209d63279c45f85ab0be621ec3fc91e5138a1d2c51095331216171407780951d213a4e7588e92a6df46ec1fe53039f220a5a897c44d07d10cc6a27899312e60cc4a1480b8986b08cc10d4331866252e461a8a9f1efb0cec4e04c35a25e27641989303186a16a44ee4c358d5238140a9821b052e3c3413080d51efa477461a53038d524bfc101512f86622a7e3a5957c934701ec4c5c26f28050cc68978331134626644c5849926de26524d1c9a306764dbc7ce433193261d2c1d6912f29fe02e454f8331134944be4c9912f0afa275ca809529017227642b389c12606529c4e694bb29f207241f955298afa27644eb9501225e25cc4ee8641295b52b44e05501875a44bc34d869512e615dc2bd95291f22049c483882308062d2408d8af70b2e54047715529a25e4f6405c5501848a3c32897d12f0e9653fa897d12f0e7e53fe8e186a6a25f25cc2be89d713b227042be8567260644bc4e8844d052d45c62e89170a7b344f431883ef2a1d161e90180170b0d4dbe1f7926c953f15ec9c781b321f62a7c87993d9265a177c8ea83f2a25f44bc3fa887526dd52de34d8695296d3df697c844d01de47747be83fd237a1d74aaf4561a1e61edc246848f0ac2439aa56d12f24434884a5654b9a38632caa5bc403104a44f29c5c3ad0766086a9b7c5a90be54a8e0d9820f271a084409f94b8a48b370c6fb824f1c0948660888370a38719e405c4ccd999a3da284ac10d05793f7e4fa8967015539f69c58968969f3a1c7b4825120292cbe2d5936e94cf25f427449f995020afc28d943292fb470c0d2492188ae23b622a82969137039cac947af94ce0dec547428fa3aa0db2146d20d1fbe29ba10dc28d08b20a3a06fc0df07620d341aa821b05e2196432980f1076644cc77d829507ee06ec22a81c903861c8c07e808b033a13a45a7844b0c1e11dc86a421b81be0ec41aa80f10e460ecc638829481bf03c406f829704361b0e22a944e84370fec07883f101be0a5c30283f70896115430791332202086c30b88250d861ebc1a6926d0d861a5c9c283372ad208ec68588988f5f36ac34b828d0f5e0cdc9c2848d276212a444c47af84d655a4ad7421b81e2037c14b93290c1e0fecaa18d2918e219d41fb86172aba18143c394e12266440422a844b051a3bec23b821b05f6226c8ca95b11d82568444c421b9df62a04a949501046652dc1b841a98c1e4d24a9b829481bf06a410d844908aa037a356d5ab0caa4cfa06fc3f106aa49b419680f101be2b1210dd44f035303c41f88efb07f606a433c926d069a) (ReplayFast.packedGroup 6 0x43a43db903f29152cde447829507660ac406b895504b216f42da86e90dde445459b875316ae1a648594b3787fa3f4479a488f81ae115c19684c313ae1cf44e047cd8b6a16f444a8a6b285e0fa43b395e48563035c12c85a1056213a42738457089238dc4808e25111d0ac616080d712aa096412e823f0b420cb42de85b50dd21bbc8f28295076634ac3a98b57285e331c34486190562172c1398f350a0a418c59b87b10f9a3cfa59bc8d5166e254a695c32d01ae479414a83b30dde1ba42da85bd12aa0ff4ab58fd1112a34aca17495392a624dc0f089e891ab236c456837911a934ae1aa943d1a5640da8f2c4572b8942ce8598f34a1ff0ec42de954ca1774d2498484c0a07f13a45ff8197207d42ce0ff80b72a962a2c1398294a07f37bc0e54c3b88b60f7c221843b187540de1aa8767152a42ea7e8c7b722aa42ea79ad555052937bea4d94b1052937762a68bc896131d4c8af44b5896a1c7c24290fe896b2bdc22090ff096a3cd2566cf751fa20b4c81f4a5f8c7619ca4cbca7314be291c49e8a8c90832a245378a6506f621021b3c1cb06ce42524c8c953126e22b49a7893e923b42cc19548ef924e133454147dd889250d43ee488f959a2c24570934f11dd1eb648092a51bb907be38c958481af035c0f78c73222a24747cf80d703de4ae43879115123a4b04639825d03d6068c85081a505d6048492d8355237a0caa36ec99d133e266c4c8899727961b723c9c88f042507be06b825918e61e4c48e87430dee1eb428381ef0e3237ba48ec2c50e921a6428381bb2b491e4e06b8c730f263e7a420ca6f150e528453d479381ae255412c825d0f260bac01f891d18e609643a483472a861a8cac493bd0a0e07bcaad8677036a06e414a8371108209f248ecc7306aa0ee418782ab0e861bdc0f7871912391e4e17d80d718e609643b387930e92550cac493bd0a0e07bcab68def837213fa3c9c25901ae3fec639832d06aa1e4c22b89011bdd3fee1b6836b0e1a38b60da85069bdf31cc2d084491bde38964e089d9120e444c45e4def959a2c24a508ae08f2731cc12c85bd0e861bdc0f780af0f260a526f4c9dd120e0e5c4c9491d97460a52420d24113f11f76420891c87730a641968355055227044ee953b120e276c4d987dd0771210649b8953127e21044a74ddd9ef21fac81c4ab59c5a37bc7088ddd1ff6389238dc67f0e3529362118429206d174e2e98acd06ea2ad23ddca8509a2249a27fc27d0529062e6f48a4c81af062c3dd92a5289e02e412e90a10316035c2d0832d0cf2275c27f93c5099e2c244f491110b9e4a5a3ddc5b50b7a4e6a252c70f2a21062e06b8259065a062c1a683570cf606f47b18fd50622124405c41bd94de1cf4542418b81ae096412e823f0582062c0d282eb1ff206f4a9e95f8837b062c12e81a5023e428406b832d0b7a16d43dd91e50e7e52bc25284910379479619692868f7716d42de80d70b420cb45648b01289e479439f94af0fea1a8c43a85670be5062e11f82c12bf2035c0c5953b065a16f42da95fb28ee513caad8347295e1adc3dd81bcabf71af4154955b06a9062e12c818b120218e41b6836b0e2e06fc2488f9d13c60e4423055f99ef2523c81c418b8b6a16f41968259281a0bec08c818b289e57e4aad9543295e02bc2ab848d037b1cf47ce418b95922c044a894550e761fdc0de8791156638dc8d88afb160a0e440c544a5a36a1292afcc2fb0216513c39f955b0d76129231cce3711be18e29cdd44f295e556ca538bd08c730db41b586392735102e205845aabef0a54ade845aabeb1af458f5555aa5a116a06bd55501ad537ea6f83fcaa231c5c38f8a6aa9bf0f7422d4fd59faa237a263c1a522f634fa06bd44f13260d241e183ad04b2097419680d70d325694a5386f681af0eb43519543277a19d433c955b1f7a0ae45e08f6301ae496409340d793c6131c06b4fd59c6e44227b1cf631fa9445e1d5951092ab25542a094df01be0f041e1920d0a0e4cdc3789116a41b0eb434b8c7315ee0dca2b5c5cf0ad538c6537892715122a0c0eb920d1c6157ce46f921d221157c671e841f1e2957bead186e92bde0ae435a8b1eabdf0dc47de81c10d6a5632ad1cb5f09ce38dc15c495581be568c1f8926d0692274a4a6c94d12a9568e06f827f07860a241d694df04b2097463983fb07e21124ad18efb01be0eb4af595e305f657945e395e9057e45f40df95ed891e274aaf5c3ad06a6327664e8992abd30eb44fc8b712bcf38dc27355e58d6a490a86dd0db0411578e1a580deabc31fec8fb4f639ec63e5c1659000abbf1c5c38f872314d52f8e2c88be2a5f74bec15d54df81be537caeec349289d573e1a280deab7b54b43db8f5ea9bf037c07894df232a33cca55944ea9bf537caaac34b289d2f1e5e3930ea9bf0d4c13f83c307820eb41fd80f104ba3bec22d94df0d46327433b955512fa4a565448a45124e2a1c94a88d0a9bf1a5c9f68af72aed41e644a8522993b4ef46098bc081af2a745798ab301ae2bea56ac41f085641e2362c6c529bd28664ce834114d9247e0ca8c9c91fb263447e8379131d1f162cd8365123e2a02260d4f109810ede3e283b7133924e600a8d8a8f5309843d4491992722862464c8c90122246249cd5bd15aa0e6449c55bd871e0e344b04eef8436181413e42e1ab9e068a164d5bd05c2))) (q (ReplayFast.packedGroup 6 0x248c8dc8b0913b6241c45e80911d2527864a68923111125361dc87431a760a544c9909104b216f42da95f3129a577c4aa8491037e06dc0e3916922fa4e8a4a6c127199a2b141c4894c92ab278487d4923877216f42da867f04b2508ca1782951d6608349a88328911f0d04491442f885e1dda396c10d056d10be1a983b9206e035c1a2944f0e8a0bec2a183cd002646e437b84d909860f1c224890713aa273445e8091016a10ba1dcc955077207ac12e80d70a861cb43a4911523c2519c5af95630fbb26141a6472d92aa0ee412e825901ae150c9b581a509be16fc1ab8c3129124cbc14a43b98fba035c2a185bf0772255439687492ac60d3240ec70324111f7606b854312aa16d439683f51d3d1cb61dc83568863455c8dd827c877f004c01e941c8773035c2a18aaf0b7e09648f083cd00260ee41df8639246a06fc1f5848e877f0bec5af8963057d0ee606b854323c22abc2df895504b20f1c2d0832d077238dc9d9923509ce06d40e085070e5a1d24a44932f158a07741df87f7103a553c3ee888f08610ee606b8543079a004c8f082fb155e2d7c15f834707712abe06b8c0d07d60fd406b854323c2035c2a18295155e0d524aac0d712aa545c1f5845b1ebe0a52044c1670111411e81c82b8a07f163c1d790e11f7a40e61d8831315ed2f1e27484e1178e2f824aac955052940de9b580d692ab0ecc2da825901ae150c1fa956b26d62552606c5430b6a1cfc55ec3f523152abe2da867f291650f4ad44aa9ab2e16fa4b1c3eb24d923665578aa9157a4d3c46c48b1916224ec4b1934f12912cde1f58b3708b511d623a816b181909de13b820e99730fac65c4fd587624b6a7e9c029263931561d782b6896b043c25a41f798aa07da7e8cb071f3e4fda52bd343299529561b295d294a7295c5298a549f3f07744f44f95a96230c279fc7030be93cd681c841f208d2436486809111813a7e3a4918a9d2b140c57b85be843b0d6c10e4e51a6924e4499f4e25813a028c00d463f8dca1bac32a863e9a9b07fc05b95ba81c7422c07195c8995729bc551837f126d30368c384750a3e3032618c1c1037206725c3c44307f924f649e83fc86cf0c4418983672206072a0b0c66f02c12b367bd948f207524d6224936e8fbf2b3461889350fbd2b3649a922718611ec63d89099159a107c5c382d31fa52cde0658446930b4efc7ca495586ae0d54a458f348197032ca52493d95ee11040e8491b8e22415227bc28906ad11ce0868a8088e339443f58e94874f1c3c1d340d789ee035c238869f12aa4fb41fe854104ba16d437886e50ca2208caa883e107ba01ac0b184730f8e353227bc4710696035c32c82f105da096412e891b052a0ecc27b491b847e115ca8193c928da43843d647c7a88a469a238c0d70a8211c433282310cc616d44aa8357075a09fc660844107f911c606b84710f8d204e378933e88e3115c99f86f118e611c41aa47c781ae25543e383ad05120f0c99f86e50caa50bc3a994de8f8f035c99f85410b6a204c1d2959906a911ce23984770f8e4eb2461c5d10b9e2612409c2590dca19543758f350c7f13d4a1744718d5a0a521efcc6f11850ac62e892088377577c24840d790260ac406b827f0699035e0dd88130562035c4aa84570a06112414a83ad07be4454af083fd06a61a8c3ae800f002e04a4af543df8376115c14a83ad01ae1414224850310260ac412c95ef127a049c5e08b37277a4cd494a41bb927a035c12e83df0a761a841f786990aee11c431f95e1179a13845af943303761c745f09581230e246a31fc471127a0f7c2bb869907de1a8429d80d704ba16d437484dd285e32ac0e181bb0e4e06748c68baf08ea18fa655c93d07be035c37485670986168420c8cab089a275c4ec8869117934ae7fa841f1d092e1e8268e9e88e324f41ef857701ae204c158825909d2138c374942f1c6e11c496e841888e332ac21e8471056e049c4a9cbc113250f7e06b893d10260ac44aa825d07fa4ef4ac49335069a0f0414483de927b204c158835291d7065c0c881ca9027204c140827f0562035c12c832d11d6112449e8567170d235646a895307120dfc5514b879382273445e92a913b124f606b82590562204c13f82811f3e23ae1d884c3065a116c79a80d10bca0c3c18b8315151613a45ff81cb032e2f040de481387620ac406b895504b2204c1a4867b052a24f422b844d01e623ac59bc53b0ff615dcaf08cab198d23ae1fe8bd126922ffc896481381ae2554475934922be0ff4a2784491025299e08189e19faa43ca409c3cf102524f69c9863921e523ae1d889550b7a16d437486ef0cfe074422093e307f9232e0088b868f9b469c4658bd485630ac41a583ad01ae1f3429d915f27c657842aa8a8a8f9b035c158834b068a09fc1e1828907820eb44aa825d07fa0f3c3e683df0892204a469c34505d6234c00b95e8902727644c389dd139a10dc409952091a70d141d682eb2bd20064ae643df875a0f7c53348cba4e643221efc45b17fe0f7c1ed844307351f36374944f0b6a110422491150f99223e04888db11d6234c49e88ca85630ac406b895504b209742d0888f052a0ecc59b8b5f269257841fe8d2b03d6112426d93bf08f208044f08347277a3e540908ba293c30804196835521e6455c13e85cb11ce2b140f089e913c134ae14a83b31e6a) (q (ReplayFast.packedGroup 6 0x52bc4074841a7da1b72407d3ed052a16d43728e728dbb183c36e46fd91a6333416d82d71f2d1b7636e86fd0e96203c2da85bd0149203e36e86fd0e9645040dc877716be1aa42bd930915511bf636e86fd0b6a16f439f80a48dfb097437e898f034a2d7c14a83b304c21b7412c86a923663fac2bd86df261254d43a495631f7a560c4ef46fd8dba1aa45e68feb16be0a5412e8259131e203c37e888b1081203e7f5867b12aa4b0c27484e117fe3a9c407484188e221024c7c6dd1fd62d7c14a8127288e34fc84888418d522f345af86df0b420fbc7af845b0e92558cac18840931b26344cf837b131d04b686490cd025a0e7282ac52d284a15ba817d02f20952ad60d287ac864f0c9c850818b1c86055c55a4a7189c213a45ff8be114e254e2826d5f11e2140de0d29031023e5562813c03d28a12bfe26284cf15fd011e0e180468e171cbc3855017a53e11c252bcc0f14ad3fee87190269ddb438c7764fc581064d627dac16b27513d4e1a3954484ef014c13b4eb98e922d6a758c3ad28c53a6639994b29d2709743124e7781424ada13cc59704f139d626188989bd702849e44a71a9e229c2076c0ed21c91e3e0ea878e808f06d40234ca380fa533219ec38b067930362a0950897c71cfc9554bd3931625f24efc7df13bd11d623a851b230d19fea058bd286533f1433942ad855a19fc1948eb326a1137e26f8f531d312f4e48d93e4830b060c0c381851c75297ea498dc4872f0e5c1c9897e940f496c0d1492f8726244c1be892e8dfb0aec90c82b883073c0480881831d0d0ade084866914be0ada047ca0726f900de01b85a10dfa513c224808e955343dc6064a07849a3ac24f6c24d13da090420d8e74918b0244462408f92e6273448388bd13b2276c05a85cf011d122e24581ca93ff116c7af829092fb1f140e8490d87660a4a3e6d48706a1044615d82b9022245f21c1c91314c60e0c4ff47c18e86136499e427984f24712040cbe301020e723a7cdeb15091bf601b8f6d0b89137e73b8e98842712745034119a606171201bc25d023240dc01b86dd034a0ee40f48345130a3fec5af411984ba046410980370dba0bd417e81eb277e1ddc12c8def052a0ecc37e85bd1d721d0c26f891b15011bf617e812126922d7c99d86730e521c648738ba28427097401b81190dba0bf410982f4881740c485092690345084e09081eb277e1ddc12c8def052a084c3e68591213a179437e4213a05e0224916801a823300dc08c8f910e9e1b74090825924a60bd4109890d26764c3c28f90b12bee469c1ce85e51551084e74981198e9e1b7401b936b023e04849a48b5f0816288413f870f0e1a096412e8673058a4cec08c902f065246f4109411983d20eb42c8909d167a0462205cb5f0e9e1b7401b811f0242096412e897d052a1f0420593088f834284818808900361f04916933a8f830bd415495f6881714648508b5f268e0bd43a89349024242745e9933b0f824a34194820b08164aba3e0d1a70f821794a94831d03a12f4e15486731c6e409c38c839d1553328ca94497d84ba09645af86dd268e1d3c01b936b023e04840c884e11c6e4cec4be853b2b4204624becb5f26924c2455494f10d0a29c23a7c2fd0dbb00dc7da8bd301ae150c2df85930b1e19cc1dc9517206e2d7c4be874f23fe411c5e086dc92fb00dc7da8bd3077207a481b825d12f912060ff80b709013de63bb944e8dbb112436e4bd397a6264a7b9cb990429328e00a821497a700dc7da8b5f1946424469f81690cd2096433987170e322f4ca2781eb0dfa071c9354bd39f6a2d7c65190911a7e00dc12c86730e1a2f4a666cf7905be415a651c99308e333342388f7319463b3a7b9c2db05b23b62666cccd2a463dcc1738ecc9ff7137ca274fb5806e3db688a944e9d3f1c3caef4e93806e3e4414a4c3b978250b201bc037289d303622d8aaf87de111a486c2ab055a2432536c2fd132513ae26884ea93c3089469f49239ed2523c804490d8b7a50bc759820d04b22e8a469cf6d202111c616e82d705be3c72217d15b14d9046661d83fc806f10bc01b874f0eee035c81b85430b7e04641a9903912a504663a7877703e2097412c827f206e0bec639844911a500de491890d1a7610bc08c83b908e244cc77d943704b20a544a98b5f057a48741ce89e10a8600dca19925f174527862738e4288e310bc08c890d052a098412e8259124634ec1dc84712a2e0a344efcf691d0e3c047da901713be4032238c2c526920ff423883e313a5248e486842f02320ee44a9829504ba096469d8b5f05760ae4ad180190222487491a839d0b7e150c721490d82320ee417e42c98592503a46cc32506461c3ca20447192aa22c215ad0bb09cd05c615d82b5057104661dc842f058a04640b895c91a7611c408490c517b2004401e83fd1bda390a238c3b9212209644ce8ffb124505c61dc842f047e097417a817105520b149b589011ace2434238417184b210bc5af83b9267638dc08c825d02e20e74444936b1c85046608c812691630ff422483e88233130c21782c502320ee42d0844904b20bd414c810913c20aa44808d67116223644f8911f1181278617a8b5f2bce0afa0b8d0971c6e141c0dc8449234e05c2491c7df1acd10be491877701ae0fac217894da4da274a491c94d0e86278414a83b307720bd417e810904ba) (ReplayFast.packedGroup 6 0xc5c1084a5f9b2e297c12694069d73183c06b418983aa02440c44be98b5a2fa2597cb991a9526de59795b6931326dc4e78989279a2792739c457289d29ce0ef81dd14e5398611c82350b364dfa72cc59b0471367e0f381a3023e04846cf4e518e865762716c4e9113138a639f885d2bea34926f9c095023638f26efd3a512264e12326cddf081e3d643268f7e9bbf3dd47d3946b1c11329e2a180d69893054c76a4be98b562b5a325cea70c963a9c39449f3862227cc0e54b5383be329a497cbe91e9a374462449159bbe37347138db916a638d2489c67917a10e0e489892f122a0e0a364c6370d9207426ccc4b702a61a0a343cd99001a37ca31ac459089a0ff47c183e88abf12142af86350d0d387e8c1856e9c3708c49374defa5324ffa6cfc0c111d5357626084e0978f0a045e34ccd80c63e0c6ae4761a38a1d843254c9d94ea0b5c9d04c678d7a31563a186f498271cb4334863b0a4208e41b84bffa27a1b9c1f94bdf8aee517420c49f993f229d477a82cb1cc127e677a88a5096f38a44fc4085810a12dc88143698d7a3492041c0832206166c1b44bc7a3b2097a17cd1a105f114d629a8f8895ab20fc483405b80b6006a129c2531b8912de25b841688bf145c22f4acd84e641b24f9c08306c63ec484a49c78a8a48ba495ce9f09291ad608686b49223396456647378e6e2442194c329125524464f989108d6b563435a899e90cb219490f8903130645c44e3488f911e3d2a257c4af2969284656a842520c12456508837f12292a3e00a92cc951b29d41b082e51de929d693a9378925f24bc1c146458a521912495c92b09a22a3a4f3ca750e7a2a32432c90b1312271443289e695cb094c72d4abd8a8651c212ac5ad04a919163468644956b072c0868fc490cb174443248dd83ba076c46e4aa99992279a0bac3af02ea575c8b249bd86fa0e544de4397872e23e254fd127062653ea53cc2451f7529c60ed911694b312cc2094a0d8dea4644aec4a05884e107479849f99c3e386c2128d9e834f49b40d341bd8e9e06f2486c3ad121927ce53c93ba933f3154609491f940227cc50293cd13f9234e0558039123d1b7636e88d30afa06a414b86dd11a606a41d6857d2a8d234e469899f0dba06a485b93d10dca1a5c34e8541075a2bdc6d5956b235a0a424efcaf720f1267e0d486dd11a642dc34b869d0a820eb41a5866722e5263e22a85c491a71b744aa873f1d5a234c96f898f1df633cc64e498f8dba25545e886770e7e3ab4469867925be263c88a88b1024e005c64e498f8dba25548e18bd092ab183c46ac1a90b89234e30786dd035222ee1a582968317062c26f488f872e0e5448746dd8dba06a485b46dd91761b743788c730352183c14883ad111e0d4c2a0845b1abe3e3418b952c911f22ec36e86f118e606a4307888f0a820a441a2865511a62f7c6bc955491a706a47c148bb8352183c52c86dc911f0eb489f8a0c911713b427884f315c9178e41194af0bc5210632986de822f496c08b480fa1e64f5a356c8bb133118fe95a931909810ca626784d512510c9e0e8856529e10ad6447899c835306a415a828b07860c9c194933f0de216ce639944e86530eb41a58697241a4fb457b957708b50c9e0d482b50516035c2a183c3006e0c9c2da8abc864f0ad4145803703520f0c5af82590696035c2a194330b7e40fc823936b12a50ad60d482b5064e183c14a83570d5a0d52193c2b50352183c34b869f0d3a0a5440783b328ea394215ac1a90c1e0ee20d4c1a90c120ad401b82c516ae1b9437585550bc64d9458442b5835216cc2bb82b5075a1d2c19482b50e9645040db81b50b6652ac13f83ad035215dc29d860904b20bf417a87670212480c82583272866546c4fc42b5835215dc30485b3052a0ecc15a869b06531a549b042b58352182414a83b30aee14ec2d982b5064f16d4a348cc6856b16cc17e82f5021206a43048295076615dc29d8259261254d42df87492ac627e471b92350652139c71641a98c1e06a442085410b66096499f86f10dd618fc32a944f0eee0a54759827d0372141a0d4c60f0b66210432c854104ba0964a81858f064e222c1d982b511a60f3400781a90e92141c2c4907d24ed06a646988410b66222c13f86590ca60fac0d448d384b209742d98841064e222c15a86592a064d2446987490a0e16240dc8bdf265d234e12e85b3064e08fc12c8841111609fc15a86590a82540c98495f70d8a2ad215ac65907660bcca81858f2692194c2a082b5079a004c46987490b1227e4a54832909cd234e1799309269229c44b18bc6856b0bcc2c793092692234c75c858923422f7c99781c118620ad2469c4e914e23a9ca7c845a9117222c14a4327864e222e3bb8a9e864f16cc42086592a06096417791dd0b1e150498493490ca60b0412e823f11a619ec2c490fb02fe423c4459187037e4694606832691a70a545ef95f7265e3ae40668def232a22c2445c58921f629c2420c6a90dbb183c01b45cbaa7a566a2d9c5b30d863de42d986dd0a8209642d090c32ae60a5437583b310824ae428381b522fa049c95c8d3b0cca18cc41285cb13262354a184841852a0ecc2d986dd2ae61bac69d85410b42199441285cb1fa116ce36e85410b6621041d6874b27da16d43728823295e1d4c65945b38b66182463348418dba150442085b50dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc437290f50346070c3a9405d8e7e017412f855704520a046ac86590ca24cac4658c05127a0ebc11686bd1fbd24f634f8b25047a334c5c48ef08aaf3e4413f94ab0d3e232c69287710d7208f2114c61526ce08a412f40a595322f94558405d927a017405280f10352097c6ac869f0aad029602e873f034a0fd430a8a050b6a3dfc1b980a4940b0fd401f805d0e7e24f47538c3104be28140f393711cee468c83b8bc728963bc4aec4a0580ba281412f805d127a155a502c69f1ab1155e30a8f9104530a54114826f0aee331a02ec1a5127a3a9c618954907ea185488a857f23524f8c2aa85571516097c1fd8579007e111c02e925b26e2116a49ec1c329c524e637686e70cb21d4c2bf480fa94e34a23d8c6ed0dce20947ef46f781460f32342c1c102ca512a33fc25f19064e82334c8cb047915d67928a051e42108478f455f97460a42149ceb3052514d622b81a8897f041463044b5847608d428e85970766100a218c71f0e4e246c7c6945a8777173c7dd435189ba1aec3a286f682e715d4aa140c18a86030436e817282eb124c247870f0e2e12fc56f41738c1e150429d86a9006e030607883310c1e150429d85c508ae030408ccbd1289d030630785c5271605cc08c80c11c9a1a141aa40c18c1e171407980e52716113407885430a760ff459881cb08ae05cc10d8119074a03042a085190a2e44bc218800f002e47d41b183a702ea138a0b9c543023203c429d83310c1e171407784b501ca0a14226940b07fa0d141a581ed075a15041a886e92a963334598855f07c6072c1dd959502e512d629a803e8777183c2e28541018204640788331050a1134a0580e506a2115c27143518e8a0d140f683ad23ae11cc71682fa823303c429d85410232183c2e286ef063e08141dd8353018203940798351050a0eb4374854308ae24f4342831318750eee18f853b0a82046430785c50dde08141d695610cf20e7622b80b886a30eb429a83ba840b0d5c0decead0699046618f81190a761504aa1860f295904662a185410232146c29d860f075a07b41a983c3050a03940788517089a0ff42e2867f271a12d41d38367101d046607782050c1e14ec18f8357069a19ecab040c18c1e17140de80c1034a06f40608a450232183c2a0853b0a320d440b491f501e242741d3891b17a20cc410d835706aa2c84090820b206d0d460de80c1258e046218fc0f1066108162a185410a760ec4035958914c20d4466a41bd81de0462060c11901de0464072860f0b8a137408c81bd26e20304465839d0a76150488a851b142e1ba452281e70a86072c1028a8b17a2262c60c8d3f0cd1081629d8541222a137428d8a17040a232c1ce932b0dd21bbc2a1871f208e0c7c334d3f71326377c1c387b0863f0c7c33440c18c1e171408c81bd26e2047c09080c10a76150488a8a17148a03c449c4a17ab12513a49cc5c5074a4dc408f86e90dde079caa58d9f12724e0419849398c9a0bd418c8b2f06aa2c8449c90468c9b0c7c23941bd8c1e171426e91150d96291408c81e701aa150c2a0853b0a3614940e081c30322059c0b4816501e200fc00d81bd2a96482c17d8313130906f650b9095178246f40de8a6f066a1932522c11903ce183c2a0851b0b420eb407790790986171488a82850e8a039483e819102d2425c84a8bc1150a2a1c5a98a44a12f4c8c4c2507d9f2238b49b85079823203c41988e2d034904662a186dd0c1e0462836c121007d0d9e1b392faa0c7146c28b927ca0231bc49b445fb8e8214f437285b10bf633047ef500da01a404420d9008a0af181c8e750478f0e48fa822c4010eea207c8f84fd18e5e169c8ae4fc58b9e54527ddc0b503b60d04a2b877993d21fdc3bc882727120372770c5911dc138b6716834b1ce538b61d6853503da38b27d8c19b01c538b609480e5040928c629a81ed075a55fa31ad115024d14d62268635006a00f41fe8535146118d6144863512e5304e72c81d08c6b004401c803d006a0a241f78285001e115c2268c1307d218d428e8239066d304e14483c300720a141d684591c5a0cdc6099561289d38b600894031cb20744609c679289d29663fd8d428a6b00e401a8289050a00f400883ad08b2115c1fe95470a6a0a7411c89f9866e4e9229ac289007200d422c83ad007a0ff4aa3800f050a480c22681c7037e0f0c00881ed06960d242bb857b1f621a7c34c8c132aa60cdc29a80d513f2280a518c28900720a1400883ad08b2115caa38a59069249b414e8239066e28c252cc28908b20eb4aa381ed01ca072c22b8039007a00447dd93cf232e124c24783530afe2a4c52c81211c593eee1448459075a551c22b8039050a00447dd83371f62513a7ddc28927093ec611c859b17bd3d4619286330a45179e72e85e69ab3529c6924cdb8b0a088a669d5bf1a752e7e71f8f508c5335643148b9e83ef14dc0fb4b899712336c98b842519a533565c4842919a93e9e0878ce69f2f136c95c4b1f83a20c4c58f4e8b805207e24aac5231d16316216ac2d526ad24364aa81a90c1e24327c4c3f50db93dd61a28f749eff16ec06b4f75a08a0bea7a6cdc90db93b5602580d292ab3d340d48ed50a82255437586e50dba517c1e681d1001e352c307829108b60344a9b4f4d83523b5430782970696204c6394f31a22a263a76ac1a90c1e42dc1a580369b2f) (ReplayFast.packedGroup 6 0x21600390050c2a32f40238273000e40142ac8073028a401c0428595029902160238271000e401403990eb197a09cc2ac8145200e003474281870d421a640a5853f1fd2021420e8ff4830f32f46308d810395052e0398007200a32f4023827308321a8434c8559028a401ca78800d1d0a001c802814b029b3fd420e8a98829732f497841458c1214ec52c8b5680e3017c198400780e2001c039c04704d63ecc7b38fdb05ea4244120896880e3011c140814d009e37d4023826b1f66098411f8f67260e1e743d9827f000e161410f83591fb60bd4848898d14da23f2003cf67009e37d4023826b1f66098465f8cbb028a08fc141828104fe4c1c1dc879d200e1ecc2c288d70442001c039807127be076c0a5877e828b011c1358fb31ece0ce40c38f67009e37d4023826b1f660984983879d0f661d5443b81451fe207149cc8bcf03b6478a0a2cf67009e37d4023826b1f660984983879d0f6621dc7fa81871d0a01f41388cbd197e32ec2b190e90fae401c2c28221000e01cc03893df01aa076c27c8eff028a1dfa3ebc07d1bd9061e7b3804f1bea008c296804704d63ecc1398261197a2c1c1218e8b0f3a1e943cf87b30ee61d5c46b8221200e143c2b7856d0d1217a43ec85c51fe21edc18b8a8b1fb640040c3809701aa00da027cf67008e09ac7d98261009e486c7428b5325dd013e80386272122401c31382f5008e09ac7d9804f1ece25a419cc2411fb5013e0238281009e05360d49006809f011c140804f04d63ecc13083391f9e019c7b38033006a3a1477f82dd110d011e0239005029a206c6fa92052436152474287d7047e3d9c29686271f9e3f6c17a943f0f3e1d5c0d4856f051227ee3448d3a9037053411f8047200a3d9c40d87d9a60e17063ce87552472126c97943398c4e401c90d800d1d09071629681c5260d084e29681c5162d053619c814d1d0a011c1098df525a2086c2e08b730b323f3c31387d68427011c8028f67271a3fc42e0930727321e7c06a82128b8305345228e8486730bec0a68e85067237d40279205234a083c10d85170a3a1164ae794950b821f5e006900686730b0402390051ece1f5c06a83388faf0b0402390051ece4fc43cf82138eae084a19cd11d1035084e02390051ece14b49c68ff119de0a420a6c625197a05348488bc1032a063c10d8e2d21de0c54469414d808e40147b3921b1bea3f6c65e93f10f461f640a68195031e35445f68fb304821f5c7e782f5042631f44fd8ff1067248e2109c2ff0426286c50a83438cf655e2109c3b50eee084c1a147d7843625a41a290ee829b486c6fa8047200a3d9c9f8879f0eae3f6c045852d1dfe0bec0a6938d130225a47f8824f223a4d743eb8b6c90374e347f840478ab20844023881b04360d1417a481b808e2e247429203002e0bec095cd4d27b5011e7b38b891d0a2e8c803920300a6015c00b800f240e37d42ac8211008e1854aaf829d1fd2437c7d9824510362f1c240812a978f3d9c5e0948e808f05fc1a4804726520a52023ccbd18c2011c0a98efe97471564108825d0c122d5c5b38f5b04352e269018057001e15641088cbd001a401c3048b570a7605fcaa383cd01ad2d4e3d9879d264d235e130826b11ad2c1e037806d1fea2e747d94ab183520a441398d4295330fd47f44a458cfe3d9a46bd2ef1f651ee665e800d084e3a147d890008d4f129c2bc467f849a3f6a313c0f11e990e16095804b001e011c0ca85e082e31acc1c28dda81b71ee43f4839e814b29b450286a71f22070c08c805d222a19fc04580a101460274052949d172a189c26184dd24e2264c9fb913728720dd40b887231a22571c583845b07b62e1c0d3805f25321cf406d88d682e3445488881708c4f49449ea947d0c4e11bc93895c08c4f0f8c00d40a5a22a19fc05080a502e3571c22d40a595321c3c38f8a6d222a070c928944f0cae19fc0c986770c4e1c5c31686a7216a05c4a578a05023202840458f9100ba029412b859e814b3e742258a4515ea017c6a380db014a12644744a9980ba4454659944e81b7036c9aa467f940a070c08c9029140a070c08c867e94db070c02e9115127a55e4a2742cf859e50447874a05940a1a9c7c89582948b10ec1fe4a178d72485a502c05d1a261a9c7c88d3a8def571c14a46a7838601746ab8f6c8b77527475341c38b76046406b85b50352070c6db837305c311c453641c3835203c40d480a103ce16ec08c80d71f2216d42de82810d4e1bc437586e52142499c8bd844d038642745929575246250bca26889505c20484ac18e428d4f16ec08c805d01ae16d42de91151ade513a08cc11926d604640d485b50b7a16ec02e91151b6e0dcc377918b289d046608c86a70a8a1bda3d8ceb328291a9e08c86a70a8a0f3400983eb1d4e5524438848f222a02e2353d1dd023324f402e911502311a1664e8ef480bb017412e805d0d0a185405080a30d4e4d9c88a819b28b61ec4502853d2352386c1788f9108b6032c27f4a05823e386a342c61500ba02843539367222a1a143d8c6950e7e116ca5394bb03a11a1630a805d0142028c35393670a7a027414e93e30afe46a43d88f6507f61a140d081b903d213fe12b84fe927b1c3c7f046a79ab23db22abc2711f3508a61ab93af06a901767b6857b1eda01740d4805d0b6a52bc1fa8f7f0e7e18540f386a70e7e)) (q (ReplayFast.packedGroup 6 0x87c3d9879d03fa0b044fe9063178127f62ac857f23aa10620a2c26b1dd609cc1308c0b14c2001c4fe826b1dd63924139855918163c7454581451e8a305c76c4a8b84d60a04536c1a904bd27f61fd8dbd1db2008c78e82fb190a09044fe825d1e8a308c2c281fd22ce087a530c30f1ae22eac00b8a810d42184c8d44a5986b63c72527cf451846285c7a180230f4a200c1fa8a4587923c9a50bc9bb0b83008c2e081f8941353ac775938d04c227c46de8a091e86090c03693070c1e1e743d982210b02285606085c29413302c1fd860916ce44948aa8419066127c65048ed907f63d0c1e380f1142a3d1436e89f110ce1e9c238928493e30fec7a183c701e228547a286dd1e1e1a4c96c89f0942b03c4215841d1c9226e479b4a0987ee3c9a4f8c3f11e5d2726304853b0ab22ac489249b98066326a460cedf118226e43f583eb1e4d26e62a68043004633843ce87551e5e4d0491c48c1847e3b7c46089b91c921c747a289bb849e3c7238ec60f0e3926e62968023012632b2460c23f0bd216ac7a2871d1c921c9e1268f1c8e3b17140778e93008e1b74981467d8dba3c3a0ffc1ff016e303c02980571a2111b633e846c8e2b54fc2234175803600042e490f102e9177e0cd86fa87f3177c50b41cd81de4d9c30a87150e3a4e2c12e81cd0dea0eb41d783b10e461a8c1fc87271faa298480b898d19851c9e38a87230d460ec41d6835505e90fe638a8723039a4e2c12e86a30e3a1bd41d983ad08b20ebc0458baf18f226ec46089c913e2112c52783f8839b4e2c97e8a09016e07fc39381cd075a26e2504d38b142a291497392fd14121c8c8f482c101aa02dc1d783ad0142240407391dd18422d149a6946a948b282497e80d5271608fc8ee80e7101d28569c580a1024d28261d883ad25d6282407880d5016e022c198823f014247740358789148a2cfc50a92e6948b14e44524a15875e0ec41d6958302ae19644808b4494130ecc1d68a090d3e1bda504ca09142a0c8a504ca09142b0eb468e4a09816e07fc39381cd075a0cc44dcd5c709fd167693d86dc86474654033c03501e2019c191938b00ca2822191c3230352097c0cd8195031e2cd438a93670a0e1c8c1fd8e2b289d0c8e12b83f7137203c4899859d0646095c91e827f04790c8e12b825907ee26e407891330b3a0c8c14a844b14290c8e12b825907ee26e42ce822501e244cc11e826f137242848d28b2506460fc481883fb07ee2914223857914da495ca7c8a5894db458c8bc8a59911240a2522c9b901e244cc1fb8a15882a22622cec25704b2167444c4a09806a03c48998efb234a26e481883f70abe282410d8a450b2608cc50a4a45a062157c5048297089608ec0b4952b29f64b8c30790d4941348f4504823a8abf2914510874d0e22157a522ceef052d285676088989413148428c8f9112ce197a4dcc9b901e24d9cad049b988b244ccad083b30e460ebc9c581a9014a097c11e85190a424afc32f499f83520a424cdd115141126060d391a091fb034414a48e991d2487c46d48d7898a132c4f5488780fe09e472c8418856f05a415b836a906309bc2a9481b9036370c7b78f6b13723d1a40dc3050fd637e44528fa2901f02dc60d8b3f269a2292245c48b03a11f666a58b208f730e94aea477f96420e941ab41bb83760724535467f874a490a31bc679218e1a8a1b3c63706cd19363268251049e3992326cfa9049a39aa313c8312979158e2c887248aaf072c1b8864d03a113e6238899c894b241c246c11b1325114e38b870f09ea365a1dcc8b51332266c44f898086731c3c189899e85bf0a040d4425b8cb24f72103c80f0dc1061e39f93c082bf09ac12b94d2829b1294246414b85020cc2042c58f07e501ce29b802305be07ea027c54129224f946d59160800f001c8038f67009e3fa4018853324c601ca027c085009d001e0038dc91bea02160428f6707d60fd47f887d92009011e307825d1d26171401d84530da2517c88a8b36800f183c003814b1d0a03bc12e8e930b8a011c88a845b0dba54b4a4b414b9fd2053406a814a829b053480283fb1bea01cc3d2876d0f360fbc7f8414b800e3e847f4814b1f663d9c0a6900507f637d4021820704c2183c0af8fcf01ae0a420afc14d200a0fec0ab8df4829b01cc3cf87570f4a200c0038fa1112637d43138e231f9d052e04580730f3a43040038fa104b20534802814b1f9e189c6fa91c11a560984a69414b84b23d9c196814b1fb60bd41268968829b164c12c905682970cb4848407380e640147b3814b1fde2a620a5cf67029619fc742414b80e640147b383f51fd205347f7407380e6052c742814d9fb603bc7b3824f0482401c7d9860f008d052e5228072810b08fc7b380851d0a090c1288fb3200e183caae4085847e3d9c0778ceb1f66091493d900680e73d9c7f793071fd2013e1fb8df4808f096c0af80ab25321712006c0330179001e0398007200a011c14081a9200e013c6fa8f67004614cc11f800d0f661e740fe82c117821ee49748fe8801b01cc0039005008e0a040d49007001a3a141358fb30b0a08fc1308cbd10ee08847fa8069010a2f1c54c408580724b240ca818f0aad01ce023826b1f663d9c65e8273000e40142ac8073028a401c12290eb04e2003474280850296557c7f480ef030e01e465e84f9178d052e00386152009) (q (ReplayFast.packedGroup 6 0x4960ba841d00ea01ac4338125042e064c0cc85e12209085e0748c0f220904960ba841d00ea01ac10b83b5024a3c8a1dac175083a01d40e2421782ea107403a8e1d10ce066c0a98f22838b054c70e407590ce4ac403a8d8707ee38d4958815310a2071205fc10727b501d61fb80ef10b6219c03a83eb042e21243d188810f3a1d5417484bf00764ac41d086d711421774288861d0c361a2c0a9849b1c422eec89083d1017e24521d0c1531c25085e42d823f048a093c0778ceb1f7d02b62d6947a80eb0fac43384bf00ea0fdc6dc407590b6219c25f8f2b007605d402280ad01ea008c0778bbb1dce3c6403a8cd722d902b643390f910b614cc25f8f2b008a055c95881750b0602b40bc8f19049e45b417286d70f3a1e8c3d0875511021fa4435947b07420e7c2d78f39076a0d6423b847908fa49b426d83d7261e153c17d8a7323f902b6433908d0a2e43e442d8533097e3cac01d81750b06100423e926d0c4a08fc022802303f202b43ce8069002a01ec3d987551dce08848908261042e3b72200c04510b6008c0ba84771e72187c23f84010f3a446c78c44bf807612fa433c1750842216c20e9067084a3afc01d853310ce477484183f71c5e055c81694d722da0b9436b87a3110251ec83f924705d62d0c7fe44818076042c1e685170a3643a48c3876324da1204607821490cf05d420e842120ce3cf41fb81531c5d216e0ba842110b63e4a200c75510560f4c200846290b705d420e8f8510b60fdc6e6485b82ea109472d803b189212fe0e684be90a725c487982ba82eb05d475a842d20ea16845088d5310a600f48ee91e107ee0fac83d85170a4a146c7c78e27209241bc36b916d05ca1e743d18755110251ec83990cd230e06440cb847d12c644847b98fac90a716840ba8eb514223ccc1fb81531c4d05d60ba9061084e41d44298f3320923e3c171824f291d214e6a98851807212fe0cd8125824a041e08384bf268520c60778bba82eb00ec1e683f71f1e151471380ef1062054c83d90750daa354c2d08f332196063c0ca86fb20920b94127916d151228bc3d1811f013a22040ba85dd09362be2418c0ef02a63ccc0cd90c9241d1fee5d78d748f6b165c4184385839a0e123d5c723165d1d8e0e688d284ab0e6412a47278e1a1c9a032c1cd00c91c860e68720886b1d0c21a43398e3e0ce2006c0e90019014e0298b4a8ce30cb450245f7878e2e7a0b6c16d298d16e60ef88dc817b145405e45a58b72329a28ac4590cd9078e5d4884b2292099c262889f109e21d439c92cf0ec62f0c85e85a50ba217dc293888d0a9a1ed43d580b303c62dfc1d584ed10a2216c33885148f8b06540e68b7c8f1714f4a5b45878b0e46022c6c58d207d147e1d78fbc81c70734071446d8a3e11b2393c7190f891c7629e957c8de71504acc45358a6a263a0e7d0db039d10d635d86f2831302d40ae840103121e2c40f883d086a1c0c429467daa66231447c466d84b206160609470830706140c18e8d03023c222f1d38b2a8d14fe37285e2843b15dc6234145834a340a087c257238d011e18684a70a4230ac23c91cb021d001e76c80071e8a011c79389bb0fd5001e0238145043a03c46de800701ae055c7874007843a03c40a28c0b000e473c3fd8330800f08740778e4901e236f476c8f4302ae001a10fc25d0e39087610e821f065a06a4198421f808e19f210ec1a913e1011e1fa804707ee36f2023cf43008e39240e28f4502ae3b64003cf0f118214b410f823f04b24c1c78e8eeb0f3a01b43d980070b823cba003d38d22a2098410e8006843f14b44608a091e5e1c9c2e041c59e863b643368527142d011e7a18ed90a5a011c12e8f4507d6285c79740479db200ec0a280ef193633ac0238f371dd63d1412293070f3a1ecca6c41459db2183c7a281c51dd6087c79385310a7e36f42f482451fde1e7c30a87571e864d740a288c0838b183c7a2853f1b7a17a430a8f431db22304a758f2f1376071210fc21f0c1e3d144e48e4910ce3bac76c82510a7e36f42f488c1038a53ac79749c988b2219c775803b1775219e3078f450a7e36f42f486151e863b644608245038a051679795cb028a4e32336c3eb1e5d14fe1f88f2f07ee3b64793803107f63d0c29685e926ba219c3d38ce1047e27c20a2c5e9050e27c46de826b1dd63c7412081451e86071479787b7291625a45e0830f08e105160a28f0f05fa39f210fc6151e8505160a28615043d05162ac92030422005418780070a7e3d143048d1f028a2964775453f8ab2084418780072406005478e8615028a2a2c522835b0a3208f4775421f828a0d64605826b04e63bac5308a59000d0516605821f1e8a14ec3fd89c908ae14fc13989fd028914fe89285590ace0cb490182111ad6005418783491a3e2f041478a6914c629cc3368a40843f15642d0821f271a480c1088f2f002a0c3c76c8a451516146429f823d1e4e3bac1228ed907f636f45278bc10da52a2e2ac82110afe0d2414a83f51e4e03bc2158e48948b1564108830f15161c64522857f1eb60a54901801501de11347249409084a3cda522c53f1e4e168476c8c2307f636f40118a449517168476c8c2307f636f4011855904220c3c60589fd0a7e3c9c522ca45100a1e9c78e824f1d3a1b4a10fc5a107f636f4605826104d609cc0a28eeb0b0a3b640118c23048a) (ReplayFast.packedGroup 6 0x9b43b040c781fa0d3c06380fd04de18a2063c04301fa0d3c08482eb067218dc3da86a10c420d8c0da81b707820a54063812686c7010c07e834f02120bac19c86370f6a165c3508621088211140d38363156a0bac9958c2e869f010c35082eb0832574c35e834e86c70c4418793a714ed0d3e02182eb02120ce43fd95d3153e1b2207ec04305d6042419c868b069e0c4407e83b30c421a3c118829d1a7e0d941b181d1039611142a9468f8086180c52a872a87670bac08483390d160d3c07e84f70c260f0c11889e105290d3e17583b307860d3a07ec043062227cc5bb91c704da03f4309829c8d170f041ab46378086180c5f9462980860bac10d888706920f04518872d28420a42310c043044a09bcae943b3a15a1fec3018230876316942df43338a5a3772111c6550cba148a027c04301ae013a001c35b059614cc36d8585073e1f943f487b30f46088c00181fc848b0b8c01687e6810b010c378853d0109057e1658b6280d701c478883b31d9e057c6d8802300e23c44199806b1e36188471e803b17763b9412283b119c11886767806b1e364c9c1d8c79f0eae1e743aa8ecf02be36c40358f1b0a6601c41d88f10893700ec64d415f80e20fdc788407180e236c4199806b1e363b3c2158e3d00662eec31040719d9e01ac78d87eb048a3b9411f80711e3210ac71e8531083a16ac78a815f29a61ea476d407180d63c6c038849b0c433b9412287ea80e3192c038449b8c2a192c199806b1e360a4414b826d04de0f041e1842b1c7a126c30fc2c1081d126e021836709362f04207449b808614f434f91d1104a0a744aa4477808651e21d9c3f51e310cce06a806b1e3603c40778db11c7a10ac78883eb1e260ccc78c8ecf04a24e62199c06b1e3603bc71e842b07ea3c42035c06b1b62372410f8333209a0ebe060840080d701ac10f8e3c80d73b3c1d78f190a5a0ecc3078abd1dca01ac3ce879f0eaa1d5c1d843b39e220ecc2148f168767183c1d78f191e220cccad880070b8a1b2c6584333875e3c6411f8ecf066636c498387a510060ecc4498f1087670ebc78c8ecf047e0ccc6d893070f3e1d5c3ce87550a5a0ec61d883eb1e250ec6979849b16d90ebe1fd83f51e220ebc767853904ba17dc71e823f1b6207e43d2876d03520fbc06a879b1e250ebe1fd83f5075e0cc2162c273240502161b982c5286602121d7c6dd08b2035c1d780ef20990ebe22c83ad8b22285216bc21b03da0a42161c2d705860b6476541cf9cae137c4f684771d2d07362668820814f010c01d80a683934c6c12f41638602073a07ec04304f2304a05bc1e9069901ae29682431d15010e391804307d6072424983b3075a02e422b84550529010e30f934d039a03f40b1938b01aa08fc1d7805f016e01ac1d883ad008646ac40743af816e4e2c11f80d5114a310a07ec0fd0c1e035c9c541cd81fa07349c58eb9167e0cce07881a8839b0cb430f92e125cd058e1d983ad0ded010e02180250a56153470f40fda71601ac07e83af0c6e058a07ec23f0c3e01ac05b862906661e2407e8031039a2e3c5d88b83176e2ef412f82e50a9a188410c8ff326bd18a603583af875e0ecc0458d63262a18a230fc61f03921c8cae3936707de115c24980b88c3f01ac347802b0d160ec41d692df06aa0b04344869f189e44a430f862126a51a3e3c4868b80d64e2c325c23f0fd518de0e680fc8c3b1564a7b461b8d1e2db22eec5dd049e090477445dd9dae0924764420984123f0a2d7c63319f5160e06f83c116790b5636b824905a9154621d914485ab0d6c16a454f88aa08c228bd31f0afd0b5652482d48a1f3f640c08e82897f07a40ce449988aa4e9223dc051220d11de5268f348803164464f431581e244ca142c31521dd09a6618864a841308241278a788413434c7a741ed851211640f685c5292a0eb41448457041207b422c85c50e8a116406085c315ee1e5405c41ed81de0394104828901e211dc1988a3104d20a140f683ad093225cc19b864b080211ec4b1835288f70fac14480f1066208243ca8493037e0f0c1fa844d01ca0a140f68459075a0d2435a863700221daa200c9090802265223bc289050a03bc0e280e5041228c40788d9929a60cdc4b94269851203c4198820908ae03940778289146226644bc8269121610061c98df284d3115c07780e504120f0c518844d050a07b413481a5033a130c0b5898887af086471b4209841239ca129cd9504a6373a1dacec3049a3e62134ca211c5a2dc2104c34b13e907160788289066105d629180af15ee1be2034c0691cb50496a9883cd0022004c39840ad8a6620cc41587a710fa02b40fe406980ea0494722820900d247741da8ec480d30fac757853307ee01a40228da680d30fac757817507fe0fdc8f08da70a32008c0fe879d0f661d541e9912107ae10cc28790e3082a39e40348269044105d623e847f1d7630948c3407582ea109442d8075038a08261278e9a838b05d420e842500ea3aa442d85330b06049472291dd23c20fdc1f58ec50a2e146c6d38eaf0046055c74781c50f3a1e8c3d990c10f9222041da82091d0218843cc85511cd23a6c36b847b28f639e475d918712c609ac108420982120bac8568a9705fe082473443b585ca3a6a0e2d11b1d3504961fb81531b4d01d60ba841d00ea049401c8f230066071210bc2570155)))) (q (q (ReplayFast.packedGroup 6 0xac526883700560d4400692ed0ffa1d542158d831a820fec47bca4f16c920de1a883ef106e10ac6c14837801a19160158a4c875b35a41fd8b5886a300341a8899b0c8a0eb430787590dba2e2c27884ed018206142e18b810d22164424f8ba1106a201c2c543ad933620dc1d6887f89e613b422c8a250896115404988e4906f003432288f7083e00ac67892ed100a1e9c3c08c328c8b150c4cd8351001a0fac1fa8645080228f2322c3f507d6150c27984ef09e213b45318b9b1a7a01bc346849f106a20dc403887f0b16101c6458513069e1b2c3224a6387ee13cc2788a6310b229a61e9804516c1298e406880b1072205c2c58a631922183c0c24a6389e213b452c4a3d89e213b46aa8d31144f1a3460f885891ef266c27984f1018223dc1fd83ef169a342402283d31016205c3038d5f226a2526643858b1a1d23de1a88b97133600342798d210d1a23dc22b84491e621b743548a27012a252247bc99b09da298c36e86a9147a024c47b4a63933613cc2768459089a1714445891315dd298630586ef0b8917f62fe93e0949b13c42768a4c94b31a3424f444f89e613bc2768a23089e28d252ad2ed14a3443c42c4a4d96364bb24cdc759035120be3d388468faf11641ab835505f60c4c81c88c50ea11d6627984ed08ae11344e7435184ba03bc1a8466d89de13b44cd43518c1e0d4404585a11d2617141d7c70909de06b40d8870109da44549cb8b15228e23d21a8c60f18c617140558351052d07e6307866c817b531407c8758801b07e46c7800d1ac202f45b480f103520eba05ec00d1ac231440fc8d8f017a351462f87d707d632645df8d2d04861faa05ec0bd1b123144011852d03f2363c27888591ba21d5406a886116da4d7434485e9006d02f60068d6103f2363c1fd83f50c0e44d45b480d702ae338a006c1f91b1e00346c483fb07de14ec3038b691a8a293c405881728e2162c64c400d949a2efc0fc8d8f017a2da41f8800d1a8a326442c882f0b1502f662880bd1932162c40c87a7260e090468240bd94a229345df81f91b1e145405e86dd0072338c0a8800694a329345df81f924f6363a526cc5103f2363c2788029083e34b46e483eb07ea2da46a28d8910b2374440887a701264c1a512c4f309da116422a844b035228920fccc51149a34b4a4681f8949f13cc27894c083f3293c011853303f1293652780230a6629443ce81f9949a07e2528c3f51b1213cc3aa8bcf07d63512527cb69149e2efc1fb842b1a5927de2a584f309e201240fc89f707b1293e52783f71a59293e0748a4d083a358403e84271afe483c0238d05000e35ccac5879d10565312526c24f1a0903ae17d82fd068e03aa524c44d0351291636880ab1f2e1c4a520c2830e5528c6ac1817f1a7528866ca8dc70856373a4f0c42b1ee126364f086628ba7174c4c64a1783c2429a508d1150cc528261c9806a8feb42341fe43ff87fe17e225ec28103c91146a82895086ef0794140898683cb27f44b9845113ae07944ee84bd070e0e341bb8993120e26cc35e92530a2a34a465244bd83ba11644ec94c3097907964eb845913b20e3c2d481e5097b11344e6445193fa077422c89d912e612f43fa88751412277422c89d908a231dc2e789cc9413077422c89d9222a241c1c694c308a2273225ece992626277488a890688df006c23784bc8c7b050408190f3068e18f40e54a0586760cd452e49fd83da27024f9c5a90be927c622489cc8edf2f3c022876e93db241c4eb89c124fe27724f2c64d1c95278670d874108ed05d6928856502e92346184818311f10d7e895835f02b6253a142c8d1150e29bc58e8a7a8087010c1424175808605d210ec0430439011e02180468b07010c2c141078086041a075c04301d5155e02185568f73010c3dc448b8086122a4efc0432afd272602193448c4f010c313467f808619fa4ddc043202117ee02185fa9273010c49c414d808605322f3c0430bcd09a602182689333010c714499580862c7a4c7c04313e50d9e02183669313010c7d3497d80864af24bac04317fd25560218bde922b010c56649098086277a475c04329050c9e021832691bb010c5e940818086020246bc04312f9234e0218b08918b010c74a48c1808623aa239c04308e50f7e02183de914b010c99a489580864bc2448c0431a211c9e0218726911b010cad3478b80861e2a443c043212921ae02195008e3b010c38e4867808655ea086c0430219216e0218e4c8b2b010c2ca4851808655a2412c0431cb920860219574901f010cac346678086199a3f3c04314d51f9602194bc8f53010c99247a180864e42076c04301d91e6e021906a8f33010c6d54795808633023c4c04317311de60218d648edb010c691476180863182000c04300011d4e0218b348ae7010c2b94731808622522ffc0430bfd1cb60218b288e57010c57e472380862bda389c04315bd0e6e021839a8def010c54046c98086294235ac04312e91a3e02188908c6f010c412462980861d4a310c0430e55178602187128b8f010c2f044038086100a2cbc04322950fce02183f283a3010c0e841cb8086072a2a9c26d28091116021818f28860654000444180863ee220cc04316ee08f21d9c1e10b9e02d43bc9354827b04f499d436395fe235c4f2434f8b2614540d485c6817f010c05f4339a26650da07ec0430382) (q (ReplayFast.packedGroup 6 0xf3428d918712c60fac1fa8351001a293c6a08d3d09e213b442c8c2d0d1a01cc3d2883b093d0c3601883f707ea13c45ac8d6925e60fac69a40fb80620fdc1a8800d0f3a03ec5ac8d6d187245b467a40fb90c21e7401883f707ea00ec1a8800d079a0fac292851b230e258c05680fb00e6360c6a080ff8d1a2db207dc03100760f3429283eb07ea00346228c2d0d1a186c5c98c1d09023042056cb610a522d42039c07322da331467e90ad261a3282018c0ff015a0d4418680fb006211a421a84270bc2106c6ad45e180720d4400684ef09da326c964823f02f2340436c82e509ae20bc3694435815a0c3407d80ff006211a401c8351001a35ec20e8d4f193608fc67c82e5291d00c6056830d0062054c21a446986a230fc2138c4a886b0d441eccbfb084e301a186c0ff015a007c1a8800d09de13b45cb8d271a361b542108d0f07b21e7442184d702f24b240558be7047e0c321ecc01f172e00341a88d27015a346c2108d0f0daa03fc27784ed086a135c0bc92c901562f9c1ec823f0bd6221221ac00d06a2349c01888470f4e11a21ecc00d0eaa0d4469380ad1a36108468786d5006213cc27784ed17ce0f64684843b15ba2b6c21a8ae087b313cc278804507b2144445182e9184d00c607f80ad003e0d4400684ef09da00c45cb8d271a362d3436a84211a1e26e452b823f02f2178426b8be7108e17ae3d3830c8bc313bc2768179031e065426b85c71086201c41581ff299e038468a4115809a012c3e24031822a03fc0568351001a00c46bd8b5d0bd62fec61f841d1a9e01f4964818f032a1bec67c85e10dae0b9408f8a888bd702b4006802f07e234e452a83fb1aed00c61a8800d084e2d946258031149a0fec6c14115815a03ea07fc0ad003e03fc08a4469a9b6309a08ac0ef172d03fe07780fb803e0d445dc8427175902b605680fb022a2f9c07f80e905a903fe07d8c2701fe02b4055823f001a03ec08a8be710921e7440381ff286e0b560a98b4c83ff01f403d8948822b0454a1580ac822b00341a880fb1a4e14bc0568d15299e20ac43e811517ce33a436b947b0582361208ac00d01f63454a67882b10fa0d4469390fd19d103fe07d800d06a2349c29780ad09de066c5f38ce90dae0b9c07f8d1523be11a207fc0fb001a02b4674819b17ce0d4469382e702f218e407f8c8705aa32a4051809d0142064c0cc8047022a343c00d858b03fe000440a8c651a12202441a40ff85ce1b5c27984ef184e00b488d85eb0f3a1e943d18d15100e1e1444086a7023a2284687800b01fd18e6006835101f6349c67486d70c7209243478c868c7318e488a8a2e8d1f02b4077800d06a203ec6938ce90dae066c5f3817900f6262c613824f0bd618e468a8503148918e627784ed146a137451f459584ae1892186c849184d048e0cd80be81f703ec056800d024618e41868039033650ac6c282c10b2a47ac11f868f291e2cca347c02529a2523c61c459596aa352401294d0861b18e42ca830d16aa054c5f84595804a00bc596430d88b2003427884ed149a534497688011072127c348868f02a629dc5fb8bdd0b2a0c32091c0fb015a18e40918b5525ea1a3e596800d005e29345b084f109da2e34a68880116b220e4253830d093e453c3488b4108961652091c00d004a4fe40a987fd29a21d5452781230d1e2fc45508bf68d1f4bd4a794639801a0d4431c802502a61074a6894dc8c730d4420e8b64824734c497a8bea81f702b40748033001a03ec0cd959d020e048c11f82c107f60fc4a478c2d0a52311207dc0fb001a0fc45f5852907f6300207dc00d015a0d4401794d1149a0fec6c18d69083a011c6aa40ad803e00345cb80ad16de00bc5268bb302a60fec59340ad803e0d445dc8b75015a2e9c07d841d174102b6018801f06a22ee400694cf015a0b945c840fb803e2e4427784ed094e1a9c07d879720be2e0431c8b850d1e0d6c2818ab8906f039c52b483589e613c49ce4645884a10ac687401f86a2007c11f8645106a349c01588371a820d440068a4d25da360c3fe83fb0eaa23da41ac351001a0fac1fa83f71a82360c5b2868d2472312a322c00d09e213b432283eb07ea0fdc51e8a230d1a127c41a875510b210942168a26944713cc2788d3d16c201141e988110f4e10942168a22947b13cc2788a3d101a29645348d3c94b313c4276868d10b2127ca648d34947b13c4276875b1072533c24f868d1ad1289e69881251a71288e5118d7714c630fa511c1251aaa298c6194645801a14bc00f823f09e613c432283fb07de10ac5a68d09008a0f4c40887a71d16309a322c64508563482322c00d0c8a003427884ed14462d341f88a271a11288e006875f14c6309a3afc4f109da1e9441d8a58803f28f41a8800d003e349c1f583f51a82360c294c8590a521a343af401f947a003427984f1144629ac00f83f507ee34f45b0804507a620343ad84251aaa0fd4a678d69024a10b46bb4a7782a6300200fca6b09e613c46848d2107f62d3402283d310221e9c00f8c27223633a2535c3eb07de3482511ca6b07d6003451e868d09e613bc27884ed093e20d44158425299e343c68a843b18be321c216824b1a36129c5114a6b801a28f434684f109da29ac684849f106a20ac21294cf1a6234d4092842d1a7129ae346852f10b21d7e2a5875e94c709449834a3d801a) (ReplayFast.packedGroup 6 0x13b4279844b12890d6e09b801f06b6116422584f309da251404888e486b70d6c11f800d08d23b84186435b86b61134a76435b826e007c27688c903520c3209bc12d034a53b40068481026d0d3e378854108b2182c2ec86090cce1ea44869426826f13bc2768afb29da112c22681bb09ba53b422584c3003e01bc21d842b025a01bc00686410e121c1438084ed180e35040568b01026e2c12096c06f003e003427984ed025a117420f842b08d2356c60185410de232bc2748def19e21224556834f06b6323a244c12d08d2003400f806f083e10ac6ad84818de2113422588d488d70f6c223446980de007c20f84291a9d1176096845508ae06ee037801f001a107c21584291ab6057c6a7419fa13e4ae4093412d833e0c34006859106e615040cf81bb0c62461c97184b109661f9c21e91ad28124f84a198011038604b20ddc00d033e06ec225842394923b821b9c5410dd6182c2df41bb8b2215043e38ef2833f0dcc22484f109da2bcc1b9843b087a00343e5819f00de007caa0950f0e1e1c5c4dd842b087a003427784ed084614f40dd840915f50dce0cf800d0f9611741b990e309e65504a87862d266e0cdc12f8a1e88bb0034037801f07de10ac21186f10b2221fca814423803e01bc0158d6d196e360c07d91af1d450dce00f84f309de13c4571888b09b60dca0cfc00d09e213b485282ef164a067c3e590d90022108c21d844914162bca211c4af082a438c91a419f801a4294592952b00220bbc0cf89811bda0c36037801f085610a46bd419f89de13c427692c5033e10ec2248a0b1615067e27984ef09e243cc571414d812223d2037c00d029a108c226844b08ba057c0378d2682bf1bc446a406f803e0534037815f061a067c211844b08ba13bc2768afb16021374664445d829a057c00f806f034a0c32211d4ed033f007c037814d02be0c3427984ef0892115488a85351a4e067c57485a715d50c365f384230892115c22a84f309de0c344558943128e024c47c81a91a4e10b42d38d1b09b2252a211c4f309da108c186894488471134225800d09de13b4186895d115e257c04988f91492349c21686450b4e346c21e8409095a258437681d10fce33a45498c2705c624a20afc01f09e213b40af837312b6222c226809111e10dce27984f108ae11244a0809111c5057e0a684f309de13c40af83730892136c571437389de13c42768b0b11161374226844b161e2354a778b0c82bf0534037815f1a35067e26d816b03d6067a186c18119d1057e26181a4829b01bc186800d0a8a0dcc1fa90c707d6003c0088423029a057c22484db0825057e03784f109da3a9c2478af2829b13bc27884ed029a4e5c88a8ea7091e2c2a0a6c00d09e613bc278845d0cbe296c317814d17de2f840af445d89e613bc278950f08ba057c270445daa1e003426d816b17c2130444587170e3245e42b289a11ebe0d1c1074423801a431c00983eb0a8a21c464081250956137431f8ea7279d0dce0d2830d803e0fd41f583f709e642241868b2d17d630045e2852d0ede0354a9985c0861b007c0a983f507d60fdc5b08b3316a2216440887a7168e0b2e12682e31769057e2248ae280df007c03783eb07e22d341a882cb02be309c1268ce882bf0fac1f88b4d02be29aa165c3eb184e00341f5879d100e0c34687843b06e61ecc62f8c870486108c1658bc31a4e0f562a08a2507a90b2e0068359164a32a41658ce888470fac3ce8807061a343c62f8c870486346c211842d1a4d108e21d800d0a8237b45129309234e46fc37286eb24ae18c4242890886e713cc27784ed14fe29f422b88cf0126024450089250352136c693842d1a350d4600682f102ae332a037c00d00de0c1e8ee8d0880df003418383510a7a10d440887a70846349c03786071a1e164498483730dca1bac314848929ca1f1c21e8794886b293c1fd8b4c88470c1c9938c2682bf4c1c613406f801a202c40b88110f4e13cc277806f080e108c28585811a36300c6728c2719d232a411f815e86a30c1c69088591016205c006830d1a1e0d4407884351a4e06a443f8ee0886b34842938c27005209444fb929118c90d4618383fc861b00342c584250846321c6938d1b0a821bc41a74307a3ba0032018c859149e2d8200fc00d003e2dbc01891dd172d00c60188b9b061a2e9c00f8b6f001a13bc27884ed07de0fc45d98b2711261ff4400882b10720c1c24f8b850d120bbc3318f6d024d0c36186861f16e90c36006801f16de00c45cd84ef09e213b49238127003a05e45ba853907921ff4400880710722114186849f175a1a2426b86cb0cc500c61a887550ffa00c21a8c01f16de20d45278b7b25222c9a186c01f16de003492b863125c612143cb84a9174210742c58bb91702150437889090c164b2a07dc62b020211aa00fc01f172e054c59383f117360fec5d980ad94a24c82039c5a30a060742018cc6916e9007e1fb8153164d0036006801f006201cc0568b6f07ea0fdc5ba8bb3164e1d7ca6a40ad8062007c03980ad07ee2c9a056c01f00e600c49748bb3001a0d445dc852f07d61a345cd8b6d21ae293a039c07300620fd400683f707d603ec0a980ac81f730042948bea80e703bc01883f507ee01cc00680fb08ba28f207dc3eb006101ce01883f707ea03ec3aa83eb00e6539c5b04073806203ec3aa830d0076))) (q (ReplayFast.packedGroup 6 0x240058be707d62faa005c009003e002c0ca90c9003e065402d80248017002400f808b001a13bc0d6802b00fa01e403d90c903360264005809d0976477461381ff1a1e321c674881904821ef4227866d118e28e451b926110ed00ae012802b00b70fac006801f007243340378d1505820bbc1788ca91996009400f8039020218ac07d88330fa20a94180810700b63192037c0e3003d00ae012801f0072003427984ed033611144ef8443033e2b72012c005060e0032005c00d0c62461c002801f0d6a121c1834009803e00240058039004a00ac037801f001a18c48c3810b0072006c995802b2856433428384450e1e4f52037c01f001a18c48c3800500fa1ad4243942b1a72106c698402b83d64332012c01f007200ac0128195219900ae00f810b0072032ca764025803e00e4012818f2199009600f800d0c62461c01c800509da072c09f84870b921c846168483191633b41208a2a8017007c0778009003e002c0128c070056130c20e812c8057007c00583d9004b06a4ad5400b80162cb41e3802b180e1b74012402ba9da00145f5843b083a2fc2005c00507e22faa004c00500122fac1f88009000a2fac00583ef1801002e0048b2d17ee002c012c15717b9002e00684ef09e2224c3fe90c11056119407d80f517ae053c17f830f00dd002600f80ef001202340ab8025000a13c42768c690ffa2004403882b1072211424f868900160fbc69a400b800a13cc27784f108ca118c00580f50a261864203802b07de333a015c01f0072003427784ed05e23adc84591db02f21b2c02e84d71936353a004c08d02ae0094004801f001a13bc2788d6919b20bc463487fd105600ac232408d80120014046809507e234f204ac3fb011b0024020c00516c20fbc5a840258012001462283ef185900260048025000a0fc461640258012007c006802505820bc462b823f01ce019c89c40258012007c01c8385220a007a004c01f001a13bc278800916b22ccc63487fd1056119407d80f516760bbc60440098a5600941e487fd1056055c004801f001a13bc2788c39183a1194178802b81ea3022004c52b004a0f243ff8757100a1e9c3fe882b0e1213bc0d681b10e0213c4983802b08ca118c00485110ed24e1c2b6402b847e007c01c80ef193633d4127808c800b025401583cf07fa025400283cf001a13cc27880ad022a35a46008631230e49b4070883507a60f4463d80410a920852070c095022a311407480e0822b038442c87550ffa001408a8c691871045642c880d107202b408a813709e213b460e8693093d04de00f8033001a2f1408590be822b038442c80e98eaa1ff463440ad81c202540568c4501c202b404a801f18d21ff43aa8835243631ea070c02b000a345400f80e1169a054c5f3803906a2491a070c02b012a348442c880b102e007c0ff80051a2a03a4a1b813717ce04540704137805602546908859003e202c40b81ff026e3194880823f184e14b401689f6826f486c00f4095829a025401583fb026e2d946938a4f10221e9c18681bb047e0034a398cdd18963fdc680430d803e03bc0158d27149e1d543fe880b102e007c1868d5b0b16324c9bb80391896301c29c9460861b007c64d80390377054c6034137812a007c0458609026e266c6368759075e02aa0a6c095000a35b4304808d026f007c0068423267102561fd8094825b007c5f8804717f50256006853d0056001400f80951a2a2d343188a4f1016205c0968d1b008e343c2c58c8708824c643328615127104b6015801f149e202c40b81ff000a34542d084c302a610845f38d0f26c60034318853d079e007c01c918725c612c41f9931924a24f5204ac005083a04b42138094825b14c40128fed149d025600f8b5916ba011c5aa408d803e03bc0458d6d1d26183c1d788d48063093cac5402b801a1514846801e800b0014015882d101202340188be702a62d3442c83fb1a4100c6015882d10120fd41fb8030811b20b44048005001a477442c84351a4100ae00284ef09e2531407d846501ea00aa037cb7f179500ae00f800d005600e409482ef23ba32a2015c01f001a4ac45f3400589e613bc278802b08ca118c002812c805713cc278882d0eb6202440083d107a6142459c401f811a0c3409b801f00de00ac27984ef09e202542328463025b00242868fed07a50256037830d026e007c01584f309e220b43ad88091002220c1e8408d861a04dc0068095029a023428281bb025a01bc5fb8153015a0eb2186c00d011a053422a845702be04b4037801f061a10ac603430d801a02340a6845508ae057c1f8806f003e054c2158b648377129c6158988826f01bc04a808d003e003422a8457026e10ac6a0414d812a0234006845508ae0c3409bc1a91dc10256234806f003e107c037801f012a10ac6ad4095811a025426c8534812b0234037801f001a13cc27784f1083e10ac6ad85410de22bc456d834f267e19e4462408d89de13b409b808d12ba13cc573801f089a0532046c01f011a0254037842b06b604b40dd83d5180e060468043d587aa00320ddc01f00de107c0968bf1030233c205ec6f109d1023609b84f309da2514046844d115d023600f806f09da04dc21584f3128a13c44ad835b025a00ac00680d5011a11740dd815f07b6129c6038d6d1a8202f405680451b060fec5b2445d826e) (q (ReplayFast.packedGroup 6 0xcc7668bbb169e1faa152c1e9250508e6320847105fa08e2149c24f1e01096e6d7825104b30fac1fa8f050b823c2a11cc6411e161aa497b42298d2a20940044217867e2b020ffc32d1f223db40ff8209042e1cb433d9582842f0cb47b6805b03fe08247c883432b0508262db860904b507fe0ff832d0ce20c7a0ffc32d1f2219c414b41c1a4a202b41d341bd8dce1bb40e841bb8e8206c68da80ad227506b6a7d8981242504de112829681771a3401682e9185248ec3d18511110202ea05bc4f521d101de9b1813680b3543c31893b080371d1c02c80770c2a0a2cae381bd2b8e01dc145861500364ac406f83fc80ef18543a381ad08b21b44055931100b2006c0d8833107fa01c401d8ead0d46550c054925b016e01dc82381ca83631164ac941ad803618049de889b00e30ff42a287f480b3571c30a834b01be006c02c865b0fe9016630a94e12b69009622a944f0037116400d80390896009460793430eba31c486e92be804b112c00d8039032a063c071800118e24afc1788025038e277a012c45914821d8a00dc01b08b21b440128013177605b430786150dc20a2c22a85ca804b116400b86d105161d1c30a95cb2b8e0d3475680251556268422583e880370fc40d88059035a183c1f58e25003601c44b941b188b202ac02c81ad0036112c3ae8c71257e00944d083e90516572c533834c8037116410b807b00361d1c051844b0eba31c495f80251882268462c823907d2176c143826b069a07441b28102835b01643a383ef089611543ae8e2b0d4651d4196834b0ca6196c8d68799035a1384a7883e1017106b605c83e129e21c4c2f88f6513d9016622c874700b20154607889125720f8c05c419f904a15420a7cda91b2a093c6ce414d82ee072a09bc1d129e2219a096ce391dae109476941298cae194475990b4822b237c8bf410f8e7e016c8da410782360e2403540c385da263c851404183da0bb41ab82ed018618cc32b8697020e010422c80d726b5030e17686330cae1a5c083834d061e0a0402d81270e7e010406f885104ae148c01f810f265a1af492e87310185043e00c82b30479041e39f8107061e086c75980c50f0e09f435e94130969041e15d811100322372020c2ed01d2271c39f8041069903a634f835680830c3c22b89c7008206d40e0863d017101064e38457061e0c4418982ed0a8a18cc3b0810703a23acc10d804104b20dc407440418c66151463f805b05da516c12f80410ab626048718d2e820f151431987190dce1b941f5817481fb03c41fe80f301ca11340008569039503eea8e833081d30af407980e50219034e02d863301d2146429e865d0a8a03ec88482bd2162006406980fd014a08ec20b86d1066e286c9d040fd81d214f432e854501f6034c02d835681a718cc15c82bd02ca005c00c8013164a07a43a291410342221c18985830dce074413a8b8701a503ee07d80fd214a494c07485450cba14f402d868b06221ca41368109251e04a45c3940481fb05a435e925301d2197428c805b01f608a41a9815916e20c44087889081f73e4405295c7052d03a6074805b245e571a074c05b0c6619941768f91014a0a5a015cb210056086a056c1c30de2042c2a0860f28e2016c88a8ee1274a087c0e7405b8cae02b4372805b0b6252bc2ff405b815a1b9437886510cae196439f911501d2016c3cc81d10f0e3e445ca8677114a35e4a729253272e03f408580fb020d042e93d936b0349041e9c280ef09bd03f639f8659015a1b94074805b0f32229498140fb8e9e4194854900d065e2a742628a9a81d302b432b81c327c1038e000875c81c309bc9fa40ad815a494c35e80e104ae01ec880898b0f320cc2070c73f227602b494c88df0cb2194442992530d7a195c07090a521b24cac8f090b5235a00d4a5d87b515290386056865102d21af432b911526e203843cc94bb235a116a070c0ad02d24dc425f873f0cb2194492592530d7a195c05280e3196630d4a5740ad815a0294070833081c71a54310829312e9038607180ad0cb23e4407080e91d4e069405284c3222a3bec9968a310612505a071c0ad01e2038a074c0fb01c21cfc89d80e90cb2232c39f91dd10ce2262074c0e10cae03ec0748659119612d419b80ad0e7e44ec32884c30dce478443381d129763acc342891e81f703a4592873f2276195c32c87170e3e19e4a5792510cf606440cb932b0736071c07e8c2b0b3d03a605680a481c3038490d80ad01c5038605680e101c7029419840e181c202b405280e70066440436880770abd0386056825700f6440419840719bc208240a985dd00e102b688a80b90d2e1cfc89d86510cae1964056834d01c252ec75991ad05ae4454144845a81c31cfc34b86c103a102b69d88141272643cc75988df03a233fc19540958dca1bac2fd88d2800b0014538408d800a495203cc0050ef901be32a865d18fd016e1f98476808321445f1402f8f120852015c91506a9009632b8651235a571c3cc84550d8202e200fc34d272656d2006c6a51a2e19ec8e9400b86ce2f02004c53d0c6e148a002c00502a60022002c00b000a0102005c0050012002c017801f1d4620140a987a71666087c5b28031168d00161f880050012002c00f8c2d18d220143d3821f19da00c46a0400b800a007c006800b25623422005c3eb00120fc416a4009800a) (ReplayFast.packedGroup 6 0x96e304802a84b3049c64a80968473245c093809684630b6c16c8006842b183c02941398a66408a06cc0d90472015c8758559042a0c6c17b8231132503661fa80570eca015c162853d04b2015c06c869b0bd9036606c813904b208e402b8e251d4d036629e8559064207440578009037e0c6c12c80d9047e08e4118805721d6480c13f82f30fbe248a12cd0eb048d08e687592910662015c9018c05020a071c0db82810352097c712897c80e7112403942318582015c9018273043a156410a831b21d6424210ec5590f162632108d143296a104c7e488570395080e093806a833b039c3a9417f8972458ca00411382264f4a005c2c1001611c2086c2fd05f6043418882be82bf37044eb413d807e0fc41984085807e0c7a029c03f07d6158c0c289ff010a014c01f87250b1e1714a2f81ed021755c41ab408580a6243401f81e480a700fc6e48330807f00ac0c281a901e2014c05e8085021604f401f854307ea0fac35491790fea47741e681a5002602e49e7950f037e4844438413d8b224c248fb8df0807f06a4042805316be00ac0c2803f014236dc93390a102d646642f880b8807f021408580c1017a014c9a4823f0056061416f803f0cf64fac15487ac807f00fc0d48a4900a60b7c07280f304ba0614060940d017a00ac2d089c900222f549528e4313524d2c46185f4807f06a4524805305be0e8c12e818501825034042810b017a4d245af851501e200ac2d082fd007e540ca72858f07e60ff49c689d9254a40bc4618e430bea4d2a085c085017a014c5af810b04061aa2085c02b00a606a45af9349017a0304042810b0a2a06142d091f721ee163c14083f301e6039409e88871c6e4a9437e8e30827b159c14790910fbe0ca4432410b835203c4524823f03ce02841408db724ce131c850914d146205fc108810b07ea390a085c0d50d52477440d40c183da06a205ec1a903da035c196802b030a042cae24053835206142de82890b6a014c06b83f507d602f43f283a5069a49b405c40bd80a6035c0d4936b07d60fd4144802b017a0d5c1aa83a71236341ca1e8565285d02f602981a90b6a0a2427b8355074a1bca029c1a9030a070c144940d1492168406080bd0ace014c23882fd0f762a14543915b14f5014e05e83f50b6a06a4029942f104608c2060c0bd0b6a06a40e185bd030a049c10e944e817b16f42da8627010b0614a27405381e20dcc37280b68057057c078802b00a6021405e936b01821bbc37486f1016e049c3dc942e818300ac0c284e8817b00ac0c280bd010a0b8205bc6290e620ff2042c0530056057c0c280d707ea4dac2d2851509d2138c1e682890dde1bc471b820521fe19fc1df40538056057c28a8185018256c453080630b86138c2c88e3700a607b42f18205010a0bec81c82bf261e05bc697408580a6057c0f680c10bfa29843bc802b0a2a1d9c3ec4053863e057a015c15f01e200ac198805302be00ac0f680a526922d7c14080a103ce113428a81850b4203940428feb0d5219cc2b38bcd011251b42618191118223ac05b888719a6424484789e714e6265c39e842e816f04f4a21408582be039401580a526922d7c07880a103ce14540c294e5010a0224a3691dd03220ff40009443053d014e01580a516be4db40c2802b02be02940f6844d05024d24050823f03ce130c8af80531cee067423882fd02d6267469d8a431ace1cf43d7405383ce03c406a936b032203f44758889103500ae0af844d0056169406b81c326d60ec4029881305121f5a029c1c30762163c5af82810746035c9b581e70142473419684c3030a16843cc828900a60d1c618819d110e05ac5e08a4313ce1cf43d782b1148d014e05081e70fb900ae0f38515018256c453085c51f06018c2e185fd03da1ba439185e300562c8410f8053040a19ec05b90931309057e0c281a908b6057c11c80c10b8617f42c882590dba32e4068829084b31aa4123c3fb066106160c2824388ae3d3422b81a90eee23b20c2c45703520cc422b81a9018214d43078f83015e1d0c2e185fd030a1b74486858d132a0a5c639936b2b62254a11cc15f006d060e4358214812f025c78181831e1608e478682b924f6183c55e8daf1c763b8c78082471d9a14b412c42399d9a060c04b8f03048638ec9588239000d090e7858527012e3c0c1fb825a8307025c1fa8f02812f025c1218f0d052638ec15986071d9a060c0428471291d0ace785852b052638ec1218f0d057236bc44988050f4e3b340c18e8a8527090c10f8f0c84870acc9dc82431e162f6c40287a71d9a0a4c6704243848638ec04b8f011d9a093c30a841d1e0e01f4686936305664ee46d783ef17b6523c78287fd08e201143aa853d07e6145a159c5a10565090e1e382e883073b3412882431e19025e15e8e3b05fe3c3418081a90a2a3b8c03680d5047e0b546d780211d9a3c240c180970ee610a43d28f03260e0fd4785430185aa0cc217fc2d51b5e3b3415e8e3b04a214cc12c8e3b05d310ac78142d585720fdc81482bd857a3c0c78482d5084e3c3216ac2b904ba0cc215ec2bd1e0e3c2493d84211e190af61f58f0500fa0fd4785803b07ee36bc02280ef015208fca29843310c620443d393071d990ae66e482b91e05090e12181f91dc50ae607881a90182087c2008e3b083e3c1a159c3f71e0603c4786842b1c76))))) (q (q (q (ReplayFast.packedGroup 6 0x47a029c0530189060e1c186bd0e6d0026309800882ff016c02e826482fb049c6298096826f04dca9640db8b4e036c66d416f82ce081a03fc07f010e111a0b3c04f035105960b2811f094905964ec811f051601ac7a5888f072d047e4ec801b13b20a2c42f874d03d21d1c143817d023e25cc1348164823f047c11a897302cb183c19b415f83d20a94000917a823f0adca0187fb1cc1043e4de897f070225b2076c00121d903ae051809d1ea5005600780150416485206bc0af0e8a1bd2062c04f0db902f664082f881134ab4042c6a913b5018e69b8d32809f02140f680bd0112145406b804f023e018c06284591f0603c4075936b0ece0bac1fe830f020612f49c640eba17203b2062c3570e7e3ab2044c459023e3e0c03180bd0a2a0d341aa83a501121af435d80f303062c82044c0bd08b2013c015955a80c7013c08f80bd03da086c062845900c6145492981e701ae0224076873f01d60812076c45901d9022605e9115289e047c02781e703da000422680bd0436031422c8f830a2a445406b873f021e469c0448205074a048442d827d069e4e140c8800b09bd03b6683877e817b047c22c85c4809f116405e8515009e0104372836d0de202b406b80f108b211340298f83101e3b841fe8b3102be4fec07683e9090a1e0a0afc0f108b2014c06b83fd009e1bc4770880f00c63e0c0af8c0d0f0605bc2428c8082bf116402786e50de210c43cc8457015a14540af40ed8f9e03b20afc18b2749013e2a08459009e047ca4f92ff0f42197a08fc4590179013e22c8053009d035e22c8053010a116406b85e2821315dc3c5406980d23b0a082c109253902a611882c880ef0a84ad9400b898601dc05481051f221d140f481c101c605fc0c2800b000248f40d1816710ce047c0e78d8b1ce9047e8ee936b0df5002e2618077015244540af8077015204140f484c3034205949408f9101c61d14056891b00163dd408f418582fe130c03b80a9020a3e44071911512ee13144bc417f898601dc05481051f22445408c8f7f02bf1bec02d944e823f01dc05491150e9d041603b80a9222a130c4eb84c513aa1aec08291150386029437d945b0f32513a082c1bb1f6a0b1a067c449019d02a6082807702be02a426189c1117a4b04a86845513b20ecc4f84105820a01dc0af84c301c61dda082c9dd09962752071c1e902d6496400081a0819f0ecc4e840a988ae057a03bc077120e13544ee4077a662275c48384cd13aa06149194039853a1c6a012c1c100b62f42000c0ef000200940cd8195007202a403b8c730a0e0d5c1aa870f1912353448e4077a89e000603b8025032a063c0ce819b0072022c960801b0002116c1fe80e323ba02a438b871f038219d433d87ab215a033c189827f295642ac0bf8104819f066c01c808b0196033c21f80d1023e39ec082c3631ec60ee2071c195031e067403b819b2582006c000845b004a00e41fe91dd01524ef4351874b11fa0bfc1894001804a063c0ca8039088a00046448c0913be491c082844312e20fa410080e325760d343a586a300b6268204ccf5f05ad01de04c86a10d321a7c00d819b25820fd401280391f120fbc2bd85771ab24f546448af508b601dc9c18cb508ea1c544f180cb0b4e047c6c882e51a8d02660cd85b3004a06540c7803906ae39bc08f81cb236e4b92012c1950d6a0094875809900f602740cd861506e60d6c22d40258132009400d809d1176232a012c09d0132065403d818f033a066c1b28371004a0ff48ee859d0bbe0d449d24373aa5a0b5a1b8c09906ca116c03d807d013a232c1b883452b7a0b5a1b8c099013a0a5a1b2c09d03360d6e639892086a3057c7b0434f84e21e243b6434387120e1c47c427b8f5609ea15ec37f0579021622c8084859f04fcab34043837e010a118c231059d0ce60739138804f17dc013432f815a034a194c5b507f10c7e28d846c863719cc0b4863b06d50c4e27f8296861f03c4897430da08e074213dc27b11190626266818886130cb46694307aa424984437808b229245d2180d225160508ee137823b0d7207420ddc1bb052d0bfe0518d4d032a277a0ecc39903b2134c2d489f30e06376a17bc16905522272174c459143a51bc069929884a719e477c87470d824f4432b91ad03a1052e078814a829f053c1298251049a3852170c0e706710206040857904bd0b7e19d893a85b72de44d742d98c3a423a004c60300110b560788efa8043025c010802d1c9d009e71f8e53004e3b420bec011002a232c0be42c7897a086a162c67b05522c8c9fe82810c3a45e2121c411151e104a120c60f0486116a047c08f1cda393c1208e86857b056c94442b385fa0aca15cd56f1a490ace6b386a909f10ac631b8cfa853f01aca1882dd058e3d62149cfc1076a093c572413d83521ddc1588291052600dc2a085c30b2204f47af429383520a443bb82b10e8a0a4c2c985912ac656f2149c1a905221d1414985410a7d0a4e35483c5037214ec0d482b305260a7a159c3c5037206a429d82910bca100455742b183da116a14fd53705210a4e0f6829f133e09fc7c1918f05261d1448a83490dca00da14fc745053e146439182b11a964b5436e42b1933e09fc198429f933e09fc2e185430dba0a4e3bb845a851f292c8d78c6884b7024404988f8807f183c01f86f104b61aa4307831f006d) (ReplayFast.packedGroup 6 0x3bc8ee845728da03bc8ee81a4840b27642d38aa90e7a272a100c5890cf6008c96141fb80ea4e520f8c1dd1f8906a62d38300804b06a401241e382020a9a0e2c5270b8101ee03d81c4839f14cc0fe41c584ae268c10d8e59078607420e1c1dd060106e622c89d881b701b406d41b388b225ec4b2838d15ad068667b8e3702da52645654163842e28620a5ce631f4a10ac7d14139a052059c09c860f11aa42dc0058f910cfa3a3209cc04f205103660789029048240a4721859102ce112c50a40c19efa264a04ad25723420bd203fc26f11ad018613f83c10e55001e093800680730ad419f82de8047002429e80390c2a46a403f8061271e22240a580c10c3e052c160806108fa03041fa809507f600e430a83ef0a7a46a400480d902723e8c80c80232aae07ea0a5c53d007213ea030c0390c2a386c03f8039158a04ac30a89d911ce0b0406083f507f600e430a83ef0a7a46a42b3806102aa055c3bd840f02c60bbc6d9406181820fd404a83fb007218541f7853d235200242b380d902724aa403081fb081e1e747d1959f203104ae01c8e728183030409583f5012a0fec00480bf1442055c074cf6b1ee210ac72740c18a7a002401c861523520fbc04a83f50256513c88a8457089203a40e193190296066c0c788d9018202745b59382829744549398a5b08223bd2095c3fb00122d22074d115232501fe03f80e881831b4498881430ec501fe01c81a1007214f430a857f00120f142aa93e31d6204ac3bb81b9029603041f7845b239201fc12f414b8072185414e853d27c60fbca8f845a825700240e241118b4e133c43440fb834a234204ac167012903a60048246812b185401c8b57012a527a01cc61500710326093806280731a6c01c8009228206dc3bb869501720fbc2494039807203242bb87190e3a03a2064c00900720a5407880c901b203ec8ee820081f700e407d82950192059c34a869b001203bc22685e72741042607793a0819300e406495830ca61104074c0fb02ce0722064c03901f61a5434d80090aee4fac31984410dbe1c8c06481c90d2a002434d80e91fc503ee00480fa81d31a5434d8009240a161c1989141036a49e2064c69b0d2a002401c857727d618cc36f8825088206cc29e86590d8a0aac17780bd019227d44b39141052206d40db8a6d0982412c6078792819300e434a80090aee4fac34d86330dbe1c8c22081c9043500e61fa853d0012032401c8eb304e6574201cc0c90256002434a801519a20cc413f869b0a7a15dc01c814b01d20fcc08894f1021203ac2738901196904ae06483fb0255052eab191f682570024198812b02ce18cc220825e8257002419881670d2a0c94139857304bd03a634a869b001214f4114882504e63d42064c0090a7a03248ea83f304ea3acc139826f03c645dc0b4812701d209fc12340e9ab060fec0e740c987f600240a5869b0662032413985730eca18dc00b82bf043a29b409582f2819315dc07480cd019209b413a878b0012052c1988a6d04fe10e400480d90402510c05f40e980120cc413f853d0d2a15dc01c81e30f16560c98280d903e21794074941b265608060a9809681d3002489e863107ea174c07441f18a7a1a542bb803927b2078e329884108824cba0e7c009012e054c06c41c385de1982074d00f1f964024805828f1ed100e63288eb30805002634f853d001200e434f853d01d219940e18c7308aa24e2074c69f289e1a7c2a740398d3e14f40e184550606070c22a869f0a7a48bc3a180e906aa24e4a20803883871a7ca2741bb847e02ac0a741a18a7a002695a8a5b001215fa0b1cdd71c32058c6f341919042197a06cc33102ce38141fa83ef1bf22a946fd8427083a366c7008dfd00fa4d8c68683f3008e37fc06c847f032201cc0e886110dda2c442d38b13093a2c3a0c8c33102ce0fd45528d9b1c0a37e420e8dfd26c6109c700807d1a1a0fcc2aa95c724410366198816707ea37e45528d9b1c0a109c700841d1bfa011c6ff936300fa34341f78dfb0a7a550438785551caa123c0df81b7038e03646e98bf90aae378a0a6c3cb1bfd04e629c8138821b0bec08682ab0d6a0532088d1d522f101de08881a1069622f40c880770e9627640dd86790386261c13f82470d55070e33c85d11fca1aac2b392a523dd06ee03b80b8834301dc4eb8191120e22f44ec81a122a6261a0d0c19104fe049c4b984a51412264a0c8c8bd13b204440c881a08353016c6ac82b8834327640ed94ab0e96259c42f805312e6264c0d089dd0b520e5437f92a70986038c4ea41a19326269402d8ba5133226cc1be829b0b563f620c8c1db03d21d2c13f81a9130e549c4ee805b0d9e34944ea86af03c504464eb8077822227744ec80770eee09fc0298987117a076c1834077917a27643978191022201dc0d084492876287c51487ed10f245720d0c1db01261c2c4f841919f0e241c2468127022237a4035411183e2276488a89ef024e06440298349034225cc898923304fe261c2528111117a0244483411180d622f40ed80b301ba1dd48a48267043204448d881bb02622b5400241bb925a2a441bf8a5c83430644029911503e227bc09389d9047e54cc2d580ab094a391a0c8c1f10789062e69286fb1ab255ba0c2c0b3231102b62e280ad0155047e0a98da4800f0edc252800680a7183c02940c58696)) (q (ReplayFast.packedGroup 6 0x3f204dc1e5050203cc07280ef009e00940e5832b182a4d6c69f852108310226027808101121aa403184570136276a040c1e5016e03bc027804101e21134050935b21c6031c04040a1804a07b4050834d2b0611340f2804f26b6438c08440a187de0794012828108ae49b40509091285a19ec16c40a1809e07b40128357089a079405b828101de116446580a104bd02de07980ef00c607b4012845913b20ddc06085d113fa077408580b723f9042e2e991cd051902de4fe856708b227641bb85d103da00940608063008203c49048ab70fee209c22683fd079e169c21b8ae080c70794012810b09ee0794140810b00c61a5c39f81e5009e0104078811f104a208c05b86f90d7a4c549ad40b78dce02da08fc06300b60094093810b065a07b422b811f098605bc228873d1929047e027804101de2262085c02503da042c69d81e5014a07b40128457027e096439e84c30241042e0318457025652e2031c04f00c607fc08f4063889a05140f281ed009e009403186fb10ba130c2d1810b014a1cf412c406383da0094084804f06ae07941b4873f08ae051402080ef0502018c39e9449151a290a084c04f008204220a2c02508ae051409f81ed08ae00940a2804f06ae0da44998451040505be027804101de1a0a0a2c1e5009e0094052817f09ed04fe0938451012d04ee0f6802508ae116435689c513d6002c0e189d880b30cf41c5881c804b016401286591ce5048602080ef0271009606a805300b2009408fc457030e39ca06ac0f1066203bc027825f089a438c027804101e202060408157096d020602093a080c701040778e7480b3009402c81ed010206e40318281121e115ca06952711f5016602c81ed1396009408f890101a9047e08f81ed00b2272c04080632b860cb4162908480b30204269919b010248ac4278875109620f440f81ed03721ce4031804101e211344df85cf221a169c2f789c302e2159c4d7921d00b20ff208fcca501010356040802508ae4a9490f40a1827e2552040c1ed08ae271422b89eb08ae009448583910372503422c8aa9004a115c952830080c7009422b845900c602044bd8b1912be0e640e981ed15a61ccc1de87f70fe21e443df844d15da28ec15184d504aa256458a82191c6e2aea040c063004a07b422b8919281a116451d89c513d64c2c180406383da020408f802508ae1164a0680a103b20e6491584d301aa2134a518aa70f7e018c953825507ae2b3a050c0a11205020601281ed010204844ab408188b2020456b412183da047c22684d104c6528c2e78ac2823f25fc01288f9245621543fc920103da25ba06ac171245621343c684d323da092c3f1408188b225ec04080a1871e5492040c45912ca06cc999406388b22fa2012c1e5004a115c03180f1008202840f3802526e205ac75380530102366202ed08506f60b6a02cc3cf1b59009607880a10082115c0128059009e29d405c844d07fa3fec090405980ba009402080a108ae013c1f7805921421384a2780b92a1e129c53a402581aa0fbc027811f004a39ca08fc0d503da047a06ac44d009e03c402080a120da03940f681e7277e0a0422b84590276008c02e81c921c60e749369181059e102c2cb84e101aa08bc0a282f5261e1afa0a2c2eb06aa0c7c36f413fa3aa48da09dc0f100820ff2090c04f01e20104050906d03da526c0f3828108ae11641f783e307c2496c50381cb090e072498a8e7310b62ff46ae411f81421134a4d84571bd604841ce83e3288654f406ac22b0341018e0528dea808339cc08f844d08ae07b40dc804100c60a044e589c511860512031c44d08ae272c4e289bf12de002c0ef85cf13e501061fa804f0082018c09f896307d6047c0f681b9089a1aa41a6847d065a035409d828111863e7a09dc457027625fa06ac0ef05821a24078845901aa08fc16b82610c9225ac0b78d8d0306421c719853728c9060e9d594851f5505be7c593b71e9104fe1fa8041023e1aa40f6832d027d05160ef8ef6827f113422b845913b23e744f1813b80161cf40f889ce823f010402783f504ca39ca031c45700c6513a04dc459093a2aa2031c04107ea115c22c86a9277a550c4ec809b0b56169c9c2806313c5026e02083f50d520cb4aa193bd07d6115c22c93cf122606fc0db813f02760c344db874b0136081426181a325490466959887a80c70a240b7810a80b302e49e7944e808339cc077804f00c6097c863801100b204641f583f508ae05bc08f873f0502013c0208851047a1af4a7d9458823f563c05c406380c6016402d8e7280c701640f683eb089a013c22b80631ce6196439f818307061be477681ad09c5018e0f691dd08ae03c40a2811f0986018c1969416823f051447c80ef23ba03c408f806a828b03bc8ee804f01e201ac0a9814e80b3115c10384e9032203bc0f691dd01e201640a2806280b303bc8ee80f121120cb40c8820703da15141f5804f07ea115c95284e900b2317433187372a1e085a02cc45700b20d1ca27405983da086c077845701e2116406a83550d121a5c34e86531d661e6405c847d00b21b1c193890125f224bc8204191850207b422b82070a8a113422c81910d1208fc1f5844d009e0fd422b80f108b24a9427481c92082438c48080b90bf219e402c421783da115ca06845913b2278c7ce8205060106463a88190840f) (q (ReplayFast.packedGroup 6 0x431c00883eb1c16013c224801b1b3a371401485a1018200ac9d5868900ce10947064067882a104c9198a5a809f371401b8e0900ce17a400d8d9d018200ac012845b07d610cc705854b00f6013c88584250f3a38343aa812507a211fc707404f806e38248ee806b0a8a0b0416e82d11bee3794027922e80f700dc70483eb1c16371400d8d9d018200ac70b80d5015a0b4c16080c480cf006c2d0814f1b8a00dc70480c1005636742128e0d07d604947058e0f08ce385c8ee821300d500de6e2801b0fd6053c0fc8a5e803700dc704803b018200ac00d89db0d1a431c70b4037806e08fc3f58dc4806f021401280ab0da200dc70a8067033601ac0568e1700f626da056cdc5018202ec015407b89ba066c0358179006e03040158dc50a5a009495880d310e238246f2948105a23232033ce11006e385403384271c11019e01b8e15004a126c2108e0c806f006c012860f04ba02b401b401b80f601ac033801a80f7371400d80531c2a1a24060802b004a00b4061823f00f637846ea8ceb0a9a38242d584a281870304015801b00a6385429386891b8a2c5c3cf875716da382c0168b2b0ade375406194eb1bb1030e060802b0036014c70a85270d12371458b879f0eae2db4705879d0f6615346ea80bb271a1edc70b82610cf61a7443b80e4803703043548dc50186006c11f864e815b009405640c39bee030406191dd0fd63822060c0c107ea38240048e1700a638540708dc5004a337c3f5806b047e03b46df40c187ea03046e240e187ea371407380c19bee038406040e79b3a0fd4704805308563852072c19f1c1903869508e0881b3009414b407b80a6053c03d8dbe81ab0944014853303fa1e7c3ab80ff1c2d020e1358453052a0d141e083c304ee157404140c580d604146f240c380d60cb40618a331c11030e95882b28183008c70b40a98bd202a4062812702c9018e14580a90662116405491331df60f140da82870182008c1458f91010a183c06186510cb2191c5ec82bb00c61dac19b896881873de4054c28b0182183c14380d5078202a404283370186431c22a801105d208d2061c0c1010a183c30a828701aa0f0405482f1004e0cdc30694d305260b0430785e91dea316c32640a98c1e021419b80c30e8202a48e3823706ce4fa2061c5d501c209e406193e881ab185424c845504a64e12063c5990471030630792490d6e1ae40b986c2817b0ce419840a58a8e2832042c4550036513a03ec24f049a3aaa00cc23d00324324a0e4047a04e0bf2022c19b05c100ae023802b2026014c82c80c100fa011c045802b2026014c022407d80fa01aa023c0250056404c74d8085017a01ac023807d87ee0e82023ce9b004a00ac8098085017a01ac1d080250056404c74d8085017a01ac02990592076109c82980c720b6011c82780f926c601f468687990a6250dc9b980a5047e034c48840c7804a00ac8098e9b010a02f4035903b19be3dea05ec00125910216015901300a601d482c4067800202fa015c02b02aa01aa015c32d0056416402280672076048c213905280cf4774042402b80560cb40b38330805700ac82c806707ee40ec21582e11d3500ae01a860f0056059c05e905280cf0cb4033808480cb00d40329106817b0fdc81d842908363a6c82480e7193502166b38084808b3a6c7bd9059264e1e743aa8075017a3efc02280c1885640ea022c3f707d6438c7099043086601141e9847f085a413c0929052817b4c9c3ce8029085640ec1fb803d07d6384c821804502ae0fb4809842d20a604948278c8902023f5a054c85124e101ee135845300f502960bc8f55191900863a6802108b244cc9b980a508aa183c22583f72742036487184c3011e505a052c0bd0c2a181430b874d018d008601080bd07f603541fb83f108960294145845508b2017c89982831daa03040d380e5082a2fd44c98cf30151039630793a1203652744484021817a0fec06a83f7047e183c34482831c561aa400d8677240a019c010941f01d22cac0a540d58516181430b80c79a76560c8bc8786817b1b0c05e874d08aa11643078747041215f42258b5b00360fdc35486410b724e144f18f9d018e0e3c7fd8a74818f278c7ce85ad071e549444b86b3156502f605e84590c1e4a44141921b22660bcc90292d104be1474154823c817b02f403386c30afa1aa205ec3f705fa0bcc319802308b23bec05284550c1e1b0c3a38b5b0036175c5fe9179017a097c0d283f1253646745f740c191e64fdc08c818514a502de45c88e8813706540c7819c8113024493240838086020c0e5408183ae40f2031c29f0586025c17182cd1ead013e02794bb0b5d013e34b869d0a8a06f431b8c411342148a020c295004b010407980e5011205ac0e581ed004a03541a68141073901060f2828103da009405b804125464e3cac1809a808302dc040812b03ca03bc03181ed009e0094020845701e211341fe824329d2026c69d830922f245645f78898816f0cb404d40a19e7e140204dc1e50502018c0f6845708b227641b1820502761cf44c195911395022602781e526b6020409580ef00c607b4012804101e20a341fe8c5f14e902060f2828103da013c01280b7010202241ab834d2a8619ec060809b037e0c441b7935b0142147433440c183ca53a4078804101020ff2050c1ed004a02241a680810082) (ReplayFast.packedGroup 6 0x2d42b5408180b6028c0c5406386761cf202dc0b30cb2018c04080890196195c39f81d1295e19e433b83f30f321e1c057805b01762814064908d0c4a0384adc94392232467a064d1e707ee032205dc13d020e0d0a059c0810e7e02243cc878700c6196402d958304b1022605180810e7e397c03186510cae3acc8d689d9130e022405d80b313ae454c08540b38176022403186510cae3acc8d689d9130e31fc06980ab157e075405980d501ba1e3c3ba815b02ba207c5518ac723e213641ff40d580c6034c05580910175034e044865900b6034c09380ed00d5034e05d80890ca2195c8d689d923f6190c3fb40bb8112018c3288657235a276463f805b017624dc49f810503c21cec1de8b1d0fee209c21291f08113194432b91ad13b231fc057806300b6022405d8937127e0cec1d9408980c6194432b8eb3235a27644c3865918fe028c057805b07120e4c65580ab157e022406989d6811302ac9198089158d02be04080630ca2195c32c805b0e7e249c0618a6f015e0e341bc8a0314ca041c63f91ad014629ec4ec86f9098603549198a830113411404441078f0e074428f822d295d035654280c31d6646b44c389d901a704cc9ba40af80c6196453780c301021cfc05780a3150a397c8b540af8cb2016c493806308aa030c0488449027d0206031865900b61af435d80af124e030c5328a6f01a62a1422a89d90e7602043fb879111de0de40ad818c81a7018c32c80af14de016c49386bd14ca0de435d8a83018613248b540af8d7a018c32c805b015e04f465540af80c6016c05780d30fc21aec06a80ab1ce2190c49b40d5815e1f6c3f780d323e6275a069c0af0fb61fbc35e80630cb2016c22a812101a6276409e91f8815f195c05786b90d761af437386af00c6196402d873f020e050409380d3027a01ac08d812906be0a6422a93f30a0e06dc06a922280c7018c03b41078d7a196402d810701a7049c06941078cb2016c09384fd020e016c36084608237046c4984141959225440938106827b0dd41c4893082530af4945894e8103249c0408a648113075404440d78146035a021c1b70085046612b89a2807f014c01f41178c1e4d22089c5910421040e372924e81df0ab4a7f40038492000a072c0e502ad023e0fc808e81c73a847338e7f17f23a92065c60f0195035610680408197059c06c40a38c1e04640b3860f00a604f406c409da0d206bc7ee4083847608d203cd39f07ee07ea037c3ab016601e2030c4e1226e020c2714055a8b605d200bc055222a0b8402a844900aa445400b80e10e864ac432c8009010a0cb41fe88b10e621b9c639802a80ab1964a27401781aa026403792b10caa19740048085002e036416b874503d23acc02a80e301a2064c373848b07f90156042816e802f01bc04c82ed0caa197417880530b76028c04e825700c242c408b8017019601541f283e71122453c057852328b6167a065d0b11256125435c871f0382167c44880cb229d0186037809d0146021404c80530cb2195432e82f102260184940945b2a2601041aa8109041a082c057852308de0ca47bb914e80c3026432a806f09ba11e400b82ed0dce044c376819904f6040c17885bb1122002406a92b10cb20d545c3806081ab01bc04c82ed0caa0bc444d8033062a16ec06a8113023d035601981172452012c44881c0800b02b44838987107e0012037c0530132189432a8c9700de48cc23c808b0cb204a48798355015a26944d9890704fe04c40ad8005130d01be03780990c4a04a464b82ed0cb2195432e808500820564081814101aa09c410686b501de148c0bb81710651056603780990cb20d52037c09900a618942ca80e10cba00241a2827f041e05cc03781ef02b101be04281bd00de019a0b9c053010a1c5c38f92511d3e138c2cf81718812019a094c09905da04a204cc0990252052c64b86330576189412b8e3710e243ca094c6bd06da4a642ca4099810a04a404c804081a73254655806a813304a404c80d3192e4cb4042941900ee0d4a094c129069a09fc04c41298132034c64b932d04fe05043e685f118ea04a2069c05300b6034c0b8827f0f9905c602d835300a6034ca0c4099810a189488a817109ba020c89b806707b602620b8c17101c7014ca2d862500024a042358625010a03641e180e3194505c6042862502df4454033408380b649c2015c02b01e10096012808282d7009419140b7804a02da0b2c02503750186012806080ef009403b4137804a04da0b1c02502f5055e012817c827b009409e414b804a0cba069c02501a505160128a6c827f0094142413b804a154a095c0250cf9048601288a8814f0094053411f804a160a08cc02511a9042e01288e8821300941894105804a2642080c025116d03f6012931081e7009445340f1804a239a077c0250f3503b60128c5281cf009436840e5804a2332070c025181d035601281f2818b009445940c3804a22d2060c02511c102ee01288ac815b009445e40ab804a236a03dc025117d019e012845a809f286419d8162806f513c01286c30892239c7bc802b958a27641d98ad8803700dc704801b042a385200dc01b1b3a00ac2168e108057006c6ce8dc5005216840a780371c120304015807b23ba1514863806b0026013c16082dd05a237dc6f28633152e48bc6ea86891655013e01b8e0900f6)))) (q (q (ReplayFast.packedGroup 6 0x1514926802306b6040c12f80871131011605186fb008a1d0c37c924d00460d6c00b810304be004404390c71131015602280a30df601461788634808b1ddc020802386b6008c0b392328047008c0b3835a804701143a191150df61be435c80510cba088c0118055192e02fc17991b9041a03ba02ac02304be0d6a011c6fb00a219743a186f90d6e0d6c2bc8257004609ac02a83eb1131014602885790df602043a186f90d6e19942a2835b04ae2262028c6fb01021d0c37c86b70cca151492880450eee0d6c12f88951a76406a022c0530df60d6c040827f008a097c00b8356808b0d6c13f874300a61bec928808104d60d5c176850726f60d5201ad3b5133900c60048e471dae3cec7a08f2d1b76422423f852d0b82024c6e84021a9fa1ddc13f80450033006413f8354800701dc0108051006a028c1fd8e9100be000c63488050f4e025c81982cb2029008602f800300a231a401a8097100a1e9c01883c7014600848f3405180be01440108e4e80a3017c00180a313c100d602f80a300fa00d402f800308561fac11f824f00ca3a1a01ac16b00be000c0518f7118d220143d387fd0eaa00d481a9291220e3e940289025010a1014890902b08fa0252042c035220e40541c287811d2101f600183c7004203a203bc05f0041009611f804a803f007c012402b803e00aa038c01f00ed01b600f813680cf007c4ec4061803e25ea026c01f136d012600f8aa8805f007c378803d005e012426c8579185609f40b1804909b211248a7404980b6513a020c01f0081011612f8043803e0b5a017c01f0dda1b9c27a802f044600f431b86f1037a2a4c8ce805b0086052c88a8067081a012417980170089012609a81970191010e37686e709ea00bc11180430092007c28284d900b600bc378803d037a2a4c8d486ed0dce13d41118413022600441908b31218e463c1fe40498dda1b9c27a802f04461124021c01f2bb6019a017c01f0dda01240d8804300ce10ec02d803d08ee00bc41b8070805f1bb402d803d24e231bc37384f50c6e06f4378802f028a188c61e831d219d00be37680490362016c01e86e709ea49c463781bd0de22e7419b804b018e0c5c1e0802e8097007c06c40498086016c37880610af2011612f89f88087016c938803d037a1bb437384f50a0a02ec19090e6807b007c21e905f09b2019a019c03300a6151c3a186f5222a0b8467f87c10e86014c37a86b7127a4ec449a403380a61bec00f80530a8e21744ec80330e8644549198c551ca2029435780ad120e275405783dd139900ce029854710ba00f401982e10326047a01ec01f07fa00f422183dd01ae042201ec067003f11543618615003e538405c401f8d86181401e82832b8e007c30a80850c1e196c3cc825f0b3602e4a978d7d00861a0201ec9730c1e185400f95c70d860d2c10d82612bc61a2419680850bd2053c14983370ae2002c3068861007a430404991c113c9007e22a801f2b8e01140548352808b007caee95c6803f571c1a683570e8e1854756805b008a007c2ed82b0808b185400f84552b8e0d5c3a385db00920d34756805b008a02143078899017251fc879401fab8e0d341ab867b0e8e007c22a86051a160214022860f1132571c1a683570e8e1854756845500b6317487980b8803f007cae340458896438c042860f04be01144b94049aaca0d5a022c0850c1e0cdc22590e2807b02ac39e807a805b36542128dca80533bd403e8a74804300ec01080290076019c0198315243620c488c952d0082259ca27402980760c54668921b2232013402581eb0eee224408487110a0d000e00183fb0075000e01e803b000600a47448033011e3dac810806508f6025c80c802d24363e8c024833304c20b5c010c02105c100a6014803d0146426a014c003007a00ec0148fb7008a1f0c744808f00da096c062406d80420b5a022c0a3204616143e18e8900da3dac047826116a60882014c03d1ed600ec00187c31d1200a4047830520422e74a698fa304c215345e4804907e24062001c03d0076000c0bc82e11d1201140658096808b00f401d800302f23dac182808f05c23a249488fa31d161e743aa94f507e240742029018800700f401d8f6b060a034c74490090006011417080970332064c17185c71c4a03d46354003a012095c7db80a32046023c7b58305203e1b6c0018fcd24363e8c1f8901905c2026c04b82e3048a4f1c58b8359203a1e7461b930e81a700f401d808b0272022c051825f0146023c7b583052042426c1f890e30d4e4064219901d0a9611fc1e88fd31021023e069821f011d034e7b59023049e4022065c181201100f61fb803b819637e401d82151c0900ee6e185a1248a032c6fc803d1b3600ec06a8e03218e381c346801b05ca1b5c0fb851120a900f606a8e030a66032c6fc93270f3e1d5c01e90c71c0e1a345b683eb1bf500f606a8e0301a6032c6fc803d012e022c29985a10036097c171818101f610946fe8125278e37fa06ac0cb07ea37e2069c0cb1bf2006c06a8d9b01a6004c01e8097084a37f42bc84a1085a380406e81250299037667381ab1bfd034e6cd80d30196431c6fc40d5819637e401d883081a7032c6fc83eb1bf64c9c3cf87570a6603fc70340cb9b86192c19840c98f12510a05dcc6f07be542c0e540b580b61aa2059c091011102be05a81cc8113) (q (ReplayFast.packedGroup 6 0x14042b386410019007e4e0800303ba006c00e800b0026264c01280b7018a040417b8040803b019c005916f10aa1fe4a2a89c08037004c4c989c103ba00940018067009227ac03d89790016444c0208301121652fc0b482f7044a0dac9a589a7053227a49aa81310e0e1f4a009c9c103ba000c03382c10016004c02489eb0d5a0c02009c0631381000e00180128033002402040138102513a008c9c126960174a929084801f003c7e84001800205a4312400180020cc400881e90339004605e80018c4a004c4c98019000207a403883530036263c5e08011289d006e136804280270064021826d0032010c119815f11220d1400080130116039c07e8143003653ec1b782fb0e2e21c49f38067015a27344ee81db0111006e073834501fa050ca1481190786010c097832d01460a64393807f05da1f9c3358547009a159c03385f310e61f5418589a4803300647fc816d068a19cc02187190e2e0c6c71b815f00e203f423c801b038e12444e9401b912209f42b08c2e803301c418d8e3701ce11e401c8352802f054404e40138d7a1d1405186f50c4a052c94c40118006198a007c7ed10f100260f58169113a4a4c17b8225055e1c64004872904fa015c8738e25022e097a004c0cd1c4a3e52003c0710006198c0034005a2de212c8a488550ba217d444f951904ce036c1ae814900dd000e88a8003001e00643a180230dea1adc35c8017127a1364040863500264324091800909860014a7e80210086020cade8054800b008c00880030e861364007800501020cb41aa90f3089200aa00cc00300a2004200bc00f0006008c26c8743222a24f486488668027003c63340118006445431a801123ba011a008c00f0006008c01e80810eee048ca8693a0801f00fc01140098146000c0048051047e56b2004c023000608fcad783370e864454633893d2192020a002d19925c61adc37a40038046136488a80350582000c029801900b600bc004801705da001408a9185037e003c0098011047e0a4c89187a51006006c1fb83eb02ca123c0a9806480373a8c0144011804600d40018019002e004c007800509b204541768359001200bc02982c10d96004400d852d003a01ac79d86cd1df900760fe87a50f0a1e743e4801d1d7a41440c08244803b03e40f1850f0239006e03c81531e81004601a80030032005c0088013803a431c0134011801e00d416081cf0f461fa43ce87c90046000c00c800509b204541ac82ed002e00bc02986cb002229d4341839f291e06047f381e31d4900461769185037e04541f5848f00b6274a007c023006a000c00c800509b204541769185037e005c017805b00a63bd41f595ec800b001401a800300320bb4011801700121b9c0178053058213643a19115001e3bd40fd8d992b9e125c16a83f110e204ac96980e2801f001400180350046006400b8009005e014c26c911507ee0fac224802d001e014c0358011025601a46268e4700c23902008cd931b6a10946dd400f82a6006c0b288f903024fbc6d04005806a000c00c82ed0046005c32a865d001200bc02982c109b2141488a823f04be007c00283f7218e004400984490f6221c40bb813b037a072c18c800f005b04b401b81530059003e00b83eb05da0024029800f00ea3ebc838900317f24202007c013001e42241f582ed00a60b0429681fd0f3a20ac01d8031008a00ca01dc52d0076011623e81428077054c00d868729024b5c68c8da2800b08fc0298829004e3bd453a868303f607f43d28803028e3a8c7f380f71a32366406f827f000900de0a98dce806707d43ce8755006610946da81c51e5100ce6c992f31c81006601180330006014c01a85050e86445417d8c6710ba006464b80a706221bda00cc00300a61d0c37a86b70d72319c01a82fb010200dc01184d90a0a4454025801904bd00de01180350006014c26c850509861d0c88a834b29fa1dc417d86f510ba46e423986b90d6e325c8578021066e112402a40338006014c01a802309b214143a19115006653f43b882fb0dea21748dc8473192e0b546158d988067445401184d9000600d40298c6700961d0c37a86b70d72217417d80810242019c19685050032097c0458c970dee04340208033016203442b389c10e764c0450b80c08033006486890af0622072a001c03505fa016c001803702aa00ea001c03b0eee008c26c80032a0e016c444403b804600d43bb809700b6136417988df111200e687989d2806b008c01a83f5014613643a191150072002401d8771009e217422480730089013e004893c807700e40408356807300ec04b8777010234ea01ad11500be02d43bb803900d600d464a8341000500e688a877701ca112401184d900ee267401a80970072013c1c4818915a101de3bb803b13f6025a01dd1150949000e00181530075017e02f80810146445401e807701c20b84019845f013222c203bc0a3094a1a0a032c06b025a03c412d8c4d00d239046c98e4700c3093c2e0405f87d602044a6835280ab01845078a1f145a284c0b08a28808b1bd4357885d00ce015464b86c91782011201ec023005e00f449e807280ab1a0c53a80670dea0d8435782e7008b249c0618a83015e29ea011c0a30e861be40118081008a1bec35b86650a8a015488a923324a2225425285748047028c37d80810e861be435b80450cca) (ReplayFast.packedGroup 4 0x4212009c0cf00cd003605689c103ba000c033800d23f21fdc00a8013121d00564e081dd001a002e033800b035100360208009138207740018067051a24046818225001a00541c888ff0b4e0cd409889e928aa3f1438387f3120a1f5404f806c802b0024001828d1202340c0208225001a02b400289c100ce421406740138016190a004c0ad0082005400b80130986276c02589c100ce515c3f8886d0682001400185a70dc601644c980091365005e03380051382276c00a804b00064ae438684490082511c00b83bb13a1005e4e0806728ae1fc4436800b0776169c37189b0802b000c4e0800513b6019c00a83bb0892274200ac9c1000a276c00a911300cd005603383bb08922412009c00313b900361548f5d037e0daa002c01b0026264c05189c103ba019c39d80250006002c8b7884b2292007419a921f0096001448080f3001a38dc02084e504c2005400b890f11fe169c77b80a1055217344d58ffe802f024400b84ea802b002c05180671f8e00462d389dc801b08641128267130d001601289c103ba006c0bc800b000600741a0921f0026019c00f8005130e264c196833513b60034008867b002a03ac051802104d6089c82594431d4d008633d801501d6097a006c00b00ce4f0c0b482f7044a511c44e89ad02da1abc38685a70222))) (q (ReplayFast.packedGroup 2 0x1c000827f287601c43bb83531f02274a000c005000e01c400183b71422264c3bb8053009a417408780ad00023b1c4b9400593820774009800b0026003400280090e922704033837b1f2e112400a89b5001e26c200ac003000a003402589c100260e2c00c89928027002400280ad1382000c009832d0402) (q (ReplayFast.packedGroup 1 0x24a7e806700e2276c39a890713ba2694a1d83a90cde2754358808d0b9e27c2004c00303a627740568067089202cc4e64007800600440334001800a) (ReplayFast.packedGroup 0 0x89d7000a127403889da800300140018001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35963 : (runProg 6 (evenMask 217) (s35963,get4 s35963 0) p35963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4225 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4226 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4227 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4228 u20 20) u42 42) u84 84) u106 106)
  have u12 := (R (R (R (R (R Z4930 u20 20) u42 42) u76 76) u84 84) u106 106)
  have u38 := (R (R (R (R (R Z5278 u20 20) u42 42) u84 84) u102 102) u106 106)
  have good : Claims4 f s35963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z7629,(R u1 Z3 1)⟩,⟨Z934,Z5332,Z934,Z934⟩,⟨(R u38 Z1873 38),Z6159,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u104 Z2891 104),Z6825,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,Z7840,(R u65 Z233 65)⟩,⟨(R u88 Z1211 88),(R (R Z5566 u42 42) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 Z2192 44),Z6290,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3061 127),Z6968,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5061 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5847 u42 42) u106 106),Z1343,Z1343⟩,⟨(R Z2478 u40 40),(R Z6527 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3235 63),(R Z7107 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,(R (R Z5208 u20 20) u84 84),Z688,Z688⟩,⟨Z1507,Z6043,Z1507,Z1507⟩,⟨Z2700,Z6700,Z2700,Z2700⟩,⟨Z3412,(R Z7249 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,Z7649,(R u1 Z37 1)⟩,⟨(R Z1046 u17 17),Z5391,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u38 Z1932 38),(R (R Z6190 u82 82) u94 94),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2921 49),Z6853,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z287,Z3884,Z287,Z287⟩,⟨(R Z1256 u17 17),(R (R Z5637 u42 42) u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2295,(R Z6407 u94 94),Z2295,Z2295⟩,⟨Z3115,Z6992,Z3115,Z3115⟩⟩,⟨⟨Z502,Z5103,Z502,Z502⟩,⟨Z1387,Z5891,Z1387,Z1387⟩,⟨(R u113 Z2534 113),Z6559,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z7133,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5235 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1526,Z6071,Z1526,Z1526⟩,⟨Z2753,Z6723,Z2753,Z2753⟩,⟨Z3491,Z7331,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7701 u94 94),Z88⟩,⟨Z1081,Z5419,Z1081,Z1081⟩,⟨(R u104 Z2009 104),(R Z6220 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,Z6892,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4782 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,Z5730,Z1288,Z1288⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z7032,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5166,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u12 Z1413 12),Z5983,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2572 113),Z6595,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),Z7170,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5261 u20 20) u42 42) u84 84) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1649 88),Z6100,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2801,(R Z6751 u82 82),Z2801,Z2801⟩,⟨Z3536,(R Z7442 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3793,Z7745,(R u12 Z152 12)⟩,⟨Z1129,Z5519,Z1129,Z1129⟩,⟨Z2096,(R Z6252 u94 94),Z2096,Z2096⟩,⟨Z3013,Z6919,Z3013,Z3013⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4876 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,(R (R Z5822 u42 42) u106 106),Z1304,Z1304⟩,⟨(R (R Z2395 u102 102) u106 106),Z6490,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3200,Z7069,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),Z5189,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,Z6019,Z1471,Z1471⟩,⟨(R u113 Z2635 113),Z6627,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3328,(R Z7221 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5300 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),(R Z6126 u94 94),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2849 127),Z6791,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3595,Z7591,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R Z7633 u94 94),(R u1 Z9 1)⟩,⟨(R (R Z941 u17 17) u20 20),Z5339,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1911,Z6164,Z1911,Z1911⟩,⟨(R u88 Z2898 88),(R Z6829 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨(R u88 Z1222 88),(R (R Z5571 u42 42) u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2231,Z6312,Z2231,Z2231⟩,⟨Z3071,Z6972,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5067 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z5851 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u49 Z2509 49),Z6535,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),Z7114,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z693,(R (R Z5218 u20 20) u84 84),Z693,Z693⟩,⟨Z1512,Z6054,Z1512,Z1512⟩,⟨(R u49 Z2718 49),Z6707,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3446,(R Z7256 u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,Z7665,(R u1 Z41 1)⟩,⟨Z1053,(R (R Z5398 u42 42) u106 106),Z1053,Z1053⟩,⟨(R u38 Z1942 38),(R Z6196 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2930 49),Z6861,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4757,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1262,Z5661,Z1262,Z1262⟩,⟨Z2327,Z6411,Z2327,Z2327⟩,⟨(R Z3121 u108 108),Z6998,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5111,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1392,Z5956,Z1392,Z1392⟩,⟨(R u49 Z2543 49),Z6564,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3262 127),Z7137,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5244 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6080,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2768,Z6729,Z2768,Z2768⟩,⟨Z3498,(R Z7351 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7709 u94 94),(R u1 Z104 1)⟩,⟨Z1085,(R (R Z5447 u42 42) u106 106),Z1085,Z1085⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6226 u82 82),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2988 u42 42),Z6900,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z4795,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,(R (R Z5734 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2352,Z6454,Z2352,Z2352⟩,⟨Z3175,(R Z7038 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u12 Z573 12),Z5170,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1427,(R Z5988 u94 94),Z1427,Z1427⟩,⟨Z2594,Z6607,Z2594,Z2594⟩,⟨(R u127 Z3296 127),(R Z7186 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5266 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z6106,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R Z2805 u102 102),(R Z6755 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3553,Z7486,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3810,Z7764,Z194⟩,⟨(R Z1154 u24 24),Z5529,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6258,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R Z3017 u106 106),Z6929,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4885 u42 42) u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1308,Z5829,Z1308,Z1308⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6495 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3211,Z7080,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5194 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1493,Z6027,Z1493,Z1493⟩,⟨(R Z2668 u36 36),Z6663,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3352,(R (R Z7227 u82 82) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5308 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1817 u97 97),Z6132,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2859,Z6809,Z2859,Z2859⟩,⟨Z3602,Z7596,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7639 u94 94),(R u65 Z20 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5352,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6171 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u104 Z2902 104),(R Z6835 u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u38 Z262 38),Z3874,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5591 u42 42) u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2238 u108 108),Z6339,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3087 44),Z6980,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z449 65),Z5074,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,Z5860,Z1370,Z1370⟩,⟨(R u49 Z2515 49),Z6540,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z7118 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R (R Z5227 u20 20) u84 84),Z704,Z704⟩,⟨Z1516,(R Z6059 u94 94),Z1516,Z1516⟩,⟨(R u113 Z2732 113),Z6712,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3456,(R Z7270 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,Z7684,(R u1 Z45 1)⟩,⟨Z1063,Z5404,Z1063,Z1063⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6202 u82 82),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2946 113),Z6879,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z4766,Z300,Z300⟩,⟨Z1268,(R (R Z5687 u42 42) u106 106),Z1268,Z1268⟩,⟨Z2338,Z6428,Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z7007,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5131 u42 42) u106 106),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1397 12),(R Z5962 u82 82),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u49 Z2547 49),Z6571,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),Z7148,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5250 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6090,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2781,(R Z6737 u94 94),Z2781,Z2781⟩,⟨Z3506,Z7413,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7721 u94 94),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z5490 u42 42) u106 106),Z1095,Z1095⟩,⟨(R u104 Z2065 104),(R Z6231 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2992,(R (R Z6906 u82 82) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4819 u42 42) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1296,Z5745,Z1296,Z1296⟩,⟨(R u38 Z2363 38),Z6460,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3192,(R Z7043 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5174 u42 42) u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1443 u76 76),Z5995,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2610 49),Z6616,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3316,(R Z7193 u82 82),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5291 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6112,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u63 Z2815 63),(R Z6763 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3561,(R Z7578 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3827,Z7794,(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),Z5537,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2128,Z6270,Z2128,Z2128⟩,⟨(R u63 Z3031 63),Z6936,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4890,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1330,(R (R Z5838 u42 42) u106 106),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6503 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3220,Z7097,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5200 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1497 u94 94),Z6032,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6670,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3375,(R Z7236 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5312 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6139,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2881 u24 24),Z6815,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3615,Z7604,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,Z7643,(R u65 Z28 65)⟩,⟨Z1023,Z5369,Z1023,Z1023⟩,⟨(R Z1923 u97 97),(R Z6184 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2912,Z6839,Z2912,Z2912⟩⟩,⟨⟨Z275,Z3880,Z275,Z275⟩,⟨Z1235,(R (R Z5632 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6347,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3106,(R Z6988 u94 94),Z3106,Z3106⟩⟩,⟨⟨Z459,Z5084,Z459,Z459⟩,⟨Z1377,Z5870,Z1377,Z1377⟩,⟨(R u113 Z2526 113),Z6554,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z7125 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,(R (R Z5231 u20 20) u84 84),Z712,Z712⟩,⟨Z1520,Z6064,Z1520,Z1520⟩,⟨(R u113 Z2743 113),Z6718,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3465,(R Z7290 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R Z7693 u94 94),(R u65 Z66 65)⟩,⟨(R Z1072 u81 81),Z5411,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2003,(R Z6211 u82 82),Z2003,Z2003⟩,⟨(R u113 Z2955 113),(R Z6884 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4772 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1283 u81 81),Z5698,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2342,Z6444,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z7015,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5144,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u12 Z1404 12),Z5968,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2551 49),Z6587,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),Z7160,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5255 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),Z6095,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2792,Z6745,Z2792,Z2792⟩,⟨Z3522,Z7432,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R Z7730 u94 94),(R u65 Z129 65)⟩,⟨(R u88 Z1106 88),Z5509,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6244,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3004,(R Z6913 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z364,Z4847,Z364,Z364⟩,⟨Z1300,(R (R Z5817 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2377,Z6483,Z2377,Z2377⟩,⟨Z3196,(R Z7052 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨Z1447,Z6007,Z1447,Z1447⟩,⟨(R u113 Z2624 113),Z6622,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3323,(R (R Z7216 u82 82) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5295 u20 20) u42 42) u84 84) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1791 u33 33),Z6120,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u127 Z2840 127),(R Z6782 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3585,(R Z7586 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3831,Z7815,(R u65 Z225 65)⟩,⟨Z1171,Z5541,Z1171,Z1171⟩,⟨(R (R Z2134 u97 97) u106 106),Z6282,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3050 127),Z6943,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5057 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1338 u82 82),(R (R Z5842 u42 42) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6519 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3227 u94 94),Z7103,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z671,(R (R Z5204 u20 20) u84 84),Z671,Z671⟩,⟨Z1503,Z6038,Z1503,Z1503⟩,⟨Z2684,Z6692,Z2684,Z2684⟩,⟨Z3397,(R (R Z7244 u82 82) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R (R Z887 u17 17) u20 20),Z5316,(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨(R u100 Z1860 100),Z6148,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6819,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3619,Z7620,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7630,(R u1 Z4 1)⟩,⟨Z935,(R (R Z5333 u42 42) u106 106),Z935,Z935⟩,⟨(R u38 Z1874 38),Z6160,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u88 Z2892 88),Z6826,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3848,Z7850,(R u65 Z237 65)⟩,⟨(R u88 Z1212 88),(R (R Z5567 u42 42) u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 Z2198 44),Z6292,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3062 127),Z6969,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z429,(R (R Z5062 u20 20) u84 84),Z429,Z429⟩,⟨Z1349,(R (R Z5848 u42 42) u106 106),Z1349,Z1349⟩,⟨(R u104 Z2494 104),(R Z6528 u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3238 63),Z7108,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,(R (R Z5211 u20 20) u84 84),Z689,Z689⟩,⟨Z1508,Z6050,Z1508,Z1508⟩,⟨(R u49 Z2706 49),Z6703,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3417,(R Z7253 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,Z7650,(R u1 Z38 1)⟩,⟨(R Z1048 u17 17),Z5392,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u38 Z1933 38),(R (R Z6192 u82 82) u94 94),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2926 49),Z6855,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,⟨(R Z1257 u17 17),(R (R Z5656 u42 42) u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2300,(R Z6408 u94 94),Z2300,Z2300⟩,⟨(R Z3118 u108 108),Z6993,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z506 u76 76),Z5104,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,Z5915,Z1388,Z1388⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6560,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3259 127),Z7134,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5236 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1553,Z6072,Z1553,Z1553⟩,⟨Z2755,Z6725,Z2755,Z2755⟩,⟨Z3493,Z7333,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R Z7702 u94 94),(R u1 Z91 1)⟩,⟨Z1082,Z5420,Z1082,Z1082⟩,⟨(R u104 Z2010 104),(R Z6222 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2978,Z6893,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4783 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,Z5731,Z1289,Z1289⟩,⟨Z2348,(R Z6450 u94 94),Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z7034,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),Z5167,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1416 u20 20),Z5984,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2573 113),Z6596,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3293 127),Z7171,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5263 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1650 88),(R Z6102 u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2802 u102 102),(R Z6752 u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3540,Z7451,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3794,Z7746,(R (R Z164 u20 20) u36 36)⟩,⟨Z1141,Z5521,Z1141,Z1141⟩,⟨(R (R Z2104 u33 33) u42 42),Z6254,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R Z3014 u106 106),Z6920,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),Z4877,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1305,Z5823,Z1305,Z1305⟩,⟨(R (R Z2396 u102 102) u106 106),Z6491,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3201,Z7070,Z3201,Z3201⟩⟩,⟨⟨Z643,Z5190,Z643,Z643⟩,⟨Z1490,Z6020,Z1490,Z1490⟩,⟨(R u113 Z2636 113),Z6628,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3335,(R Z7223 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5302 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1800 100),(R Z6128 u94 94),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2850 127),Z6806,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3596,Z7593,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R Z7634 u94 94),(R u1 Z12 1)⟩,⟨Z960,Z5340,Z960,Z960⟩,⟨Z1912,Z6166,Z1912,Z1912⟩,⟨(R u104 Z2899 104),(R Z6830 u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u88 Z1223 88),Z5573,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2235,Z6315,Z2235,Z2235⟩,⟨(R u44 Z3083 44),Z6974,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5069 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,Z5853,Z1364,Z1364⟩,⟨(R u49 Z2510 49),Z6536,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),Z7115,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R (R Z5222 u20 20) u84 84),Z694,Z694⟩,⟨Z1513,Z6055,Z1513,Z1513⟩,⟨(R u49 Z2719 49),Z6708,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3451,(R Z7263 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,Z7676,(R u1 Z42 1)⟩,⟨Z1057,(R (R Z5399 u42 42) u106 106),Z1057,Z1057⟩,⟨(R u38 Z1943 38),(R Z6198 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2932 49),Z6862,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4760,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1264,Z5662,Z1264,Z1264⟩,⟨Z2328,Z6412,Z2328,Z2328⟩,⟨(R Z3122 u108 108),Z6999,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z510 u106 106),Z5114,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1393,Z5958,Z1393,Z1393⟩,⟨(R u49 Z2544 49),Z6566,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),Z7142,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5245 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6086,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2769 38),(R Z6731 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3500,Z7368,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7710 u94 94),(R u65 Z115 65)⟩,⟨Z1086,(R (R Z5457 u42 42) u106 106),Z1086,Z1086⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6227 u82 82),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2989 u42 42),(R Z6901 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4806 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1293,(R (R Z5736 u42 42) u106 106),Z1293,Z1293⟩,⟨(R u38 Z2356 38),Z6455,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3177,(R Z7040 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5171,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1433,Z5990,Z1433,Z1433⟩,⟨(R u49 Z2597 49),Z6608,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),(R Z7190 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5267 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1754 100),Z6107,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2806,(R Z6756 u82 82),Z2806,Z2806⟩,⟨Z3557,(R Z7567 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3813,Z7766,(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),Z5531,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2109 u33 33),Z6260,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z3018,Z6930,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4886 u42 42) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1317,Z5831,Z1317,Z1317⟩,⟨Z2401,(R Z6496 u94 94),Z2401,Z2401⟩,⟨Z3214,Z7081,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5195 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1494 u94 94),Z6028,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2669 u20 20),Z6664,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3353,(R Z7228 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5309 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6135,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2860,Z6810,Z2860,Z2860⟩,⟨Z3603,Z7597,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7640 u94 94),(R u65 Z21 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5356 u42 42) u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6172 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u88 Z2903 88),(R Z6836 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u38 Z263 38),Z3875,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u88 Z1232 88),(R (R Z5601 u42 42) u106 106),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2240 u108 108),Z6343,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3091 44),Z6981,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z450 65),Z5076,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,Z5862,Z1371,Z1371⟩,⟨(R u49 Z2518 49),Z6546,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R Z7119 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,(R (R (R (R Z5228 u20 20) u42 42) u84 84) u106 106),Z706,Z706⟩,⟨Z1517,(R Z6060 u94 94),Z1517,Z1517⟩,⟨(R u113 Z2733 113),Z6713,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3460,(R Z7287 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3706,Z7685,(R u65 Z62 65)⟩,⟨Z1064,Z5406,Z1064,Z1064⟩,⟨Z1977,(R Z6203 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6881,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4768 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,(R (R Z5689 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2339,Z6436,Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z7012,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z524 15),Z5134,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1398,(R Z5963 u82 82),Z1398,Z1398⟩,⟨(R u49 Z2548 49),Z6572,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3268 63),Z7149,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5251 u20 20) u42 42) u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6091,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2783,Z6738,Z2783,Z2783⟩,⟨Z3517,Z7422,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R Z7727 u94 94),(R u65 Z126 65)⟩,⟨Z1096,Z5495,Z1096,Z1096⟩,⟨(R u104 Z2066 104),(R Z6232 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2995,(R Z6907 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z349,(R (R Z4831 u42 42) u106 106),Z349,Z349⟩,⟨Z1297,Z5747,Z1297,Z1297⟩,⟨Z2364,Z6462,Z2364,Z2364⟩,⟨Z3193,(R Z7045 u82 82),Z3193,Z3193⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5175 u42 42) u106 106),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5996,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2621 113),Z6618,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,(R Z7198 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R (R (R Z5292 u20 20) u42 42) u84 84) u106 106),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6117,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3572,(R Z7580 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3828,Z7805,(R u1 Z211 1)⟩,⟨(R u88 Z1162 88),Z5538,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6272,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u63 Z3037 63),Z6937,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4892,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5839 u42 42) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6504 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z7098,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5201 u20 20) u42 42) u84 84) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,(R Z6034 u82 82),Z1499,Z1499⟩,⟨(R (R Z2673 u20 20) u36 36),Z6671,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3378,(R Z7237 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z810 u76 76),Z5313,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1854 100),Z6140,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6816,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3616,Z7609,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3671,Z7644,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1038,Z5371,Z1038,Z1038⟩,⟨(R u38 Z1929 38),(R Z6186 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2914 49),Z6840,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨Z1236,(R (R Z5633 u42 42) u106 106),Z1236,Z1236⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6348,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3108,(R Z6989 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u12 Z471 12),Z5087,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1381,Z5871,Z1381,Z1381⟩,⟨(R u113 Z2527 113),Z6555,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R Z7126 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,(R (R Z5232 u20 20) u84 84),Z715,Z715⟩,⟨Z1521,Z6067,Z1521,Z1521⟩,⟨(R u113 Z2744 113),Z6719,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3467,(R Z7292 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3730,(R Z7694 u94 94),(R u65 Z68 65)⟩,⟨(R Z1074 u81 81),Z5412,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 Z2004 104),(R Z6212 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6889,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4773 u20 20) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1285 u81 81),Z5702,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2343,Z6445,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z7024,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5146,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u12 Z1406 12),Z5979,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u113 Z2568 113),Z6588,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3273 63),Z7161,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5256 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,Z6096,Z1629,Z1629⟩,⟨Z2794,Z6746,Z2794,Z2794⟩,⟨Z3524,(R Z7434 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R Z7731 u94 94),(R u65 Z130 65)⟩,⟨Z1112,Z5510,Z1112,Z1112⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6246,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3006,(R Z6914 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4852 u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1301,(R (R Z5818 u42 42) u106 106),Z1301,Z1301⟩,⟨Z2378,Z6486,Z2378,Z2378⟩,⟨Z3197,(R Z7057 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),Z5179,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z6008,Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z6623,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,(R Z7217 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R (R (R Z5296 u20 20) u42 42) u84 84) u106 106),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u100 Z1796 100),Z6122,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2841 127),Z6785,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3589,(R Z7587 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3832,Z7816,(R u65 Z226 65)⟩,⟨Z1174,(R (R Z5559 u42 42) u106 106),Z1174,Z1174⟩,⟨(R Z2135 u97 97),Z6283,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3051 127),Z6944,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5058 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5843 u42 42) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6520 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3228 u94 94),Z7104,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z682,(R (R Z5205 u20 20) u84 84),Z682,Z682⟩,⟨Z1504,Z6039,Z1504,Z1504⟩,⟨(R u100 Z2687 100),Z6695,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3399,(R (R Z7245 u82 82) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R (R Z888 u17 17) u20 20),Z5327,(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6155,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2886,Z6820,Z2886,Z2886⟩,⟨Z3620,Z7622,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7631,(R u1 Z5 1)⟩,⟨(R (R Z938 u17 17) u20 20),Z5335,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u38 Z1875 38),Z6162,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6827,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3849,Z7851,(R u65 Z238 65)⟩,⟨(R u88 Z1216 88),(R (R Z5568 u42 42) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2229,Z6310,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6970,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5065 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R Z5849 u42 42) u106 106),Z1350,Z1350⟩,⟨(R u104 Z2495 104),(R Z6531 u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3239 63),Z7109,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,(R (R Z5214 u20 20) u84 84),Z690,Z690⟩,⟨Z1510,Z6051,Z1510,Z1510⟩,⟨(R u49 Z2707 49),Z6704,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3418,(R Z7254 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,Z7658,(R u1 Z39 1)⟩,⟨Z1051,Z5393,Z1051,Z1051⟩,⟨(R u38 Z1934 38),(R Z6194 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2927 49),Z6859,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z294,Z3886,Z294,Z294⟩,⟨(R Z1259 u17 17),Z5659,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2319,Z6409,Z2319,Z2319⟩,⟨Z3119,Z6995,Z3119,Z3119⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5107,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1389,Z5942,Z1389,Z1389⟩,⟨Z2541,Z6562,Z2541,Z2541⟩,⟨(R u127 Z3260 127),Z7135,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R (R Z5240 u20 20) u42 42) u84 84) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6078,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2756 38),Z6727,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3495,Z7341,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R Z7703 u94 94),(R u1 Z92 1)⟩,⟨Z1083,(R (R Z5424 u42 42) u106 106),Z1083,Z1083⟩,⟨(R u104 Z2013 104),(R Z6223 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2986 u42 42),Z6898,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4792 u42 42) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1290,(R (R Z5732 u42 42) u106 106),Z1290,Z1290⟩,⟨(R u38 Z2350 38),(R Z6451 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3165 127),Z7035,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u12 Z567 12),Z5168,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1421,(R Z5986 u94 94),Z1421,Z1421⟩,⟨(R u113 Z2575 113),Z6599,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3294 127),Z7172,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5264 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1655 u94 94),(R Z6103 u82 82),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2803 u102 102),(R (R Z6753 u82 82) u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3542,Z7459,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3799,Z7747,(R u100 Z174 100)⟩,⟨Z1142,(R (R Z5525 u42 42) u106 106),Z1142,Z1142⟩,⟨(R (R Z2105 u33 33) u42 42),Z6255,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R Z3015 u106 106),(R Z6921 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4879,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1306,Z5824,Z1306,Z1306⟩,⟨(R Z2398 u102 102),Z6492,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3208,(R Z7071 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),Z5191,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,Z6023,Z1491,Z1491⟩,⟨Z2645,Z6660,Z2645,Z2645⟩,⟨Z3341,(R Z7224 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5303 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,Z6130,Z1809,Z1809⟩,⟨(R u127 Z2852 127),(R Z6807 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3598,Z7594,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3647,(R Z7635 u94 94),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z961,Z5341,Z961,Z961⟩,⟨Z1913,Z6168,Z1913,Z1913⟩,⟨(R u88 Z2900 88),(R Z6831 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u38 Z251 38),Z3868,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5581,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2236 u108 108),Z6316,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3085 44),Z6978,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5071 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,Z5857,Z1366,Z1366⟩,⟨(R u49 Z2511 49),Z6538,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),Z7116,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,(R (R Z5223 u20 20) u84 84),Z695,Z695⟩,⟨Z1514,Z6056,Z1514,Z1514⟩,⟨(R u113 Z2727 113),Z6710,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3452,(R Z7268 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,Z7682,(R u1 Z43 1)⟩,⟨Z1058,(R (R Z5401 u42 42) u106 106),Z1058,Z1058⟩,⟨(R u38 Z1944 38),(R Z6199 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2940 113),Z6870,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4761 u42 42) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1265,Z5683,Z1265,Z1265⟩,⟨Z2329,Z6416,Z2329,Z2329⟩,⟨(R Z3123 u108 108),Z7000,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5120 u42 42) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1394,Z5959,Z1394,Z1394⟩,⟨(R u49 Z2545 49),Z6567,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,Z7143,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5246 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6087,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u38 Z2773 38),Z6735,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3501,Z7374,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7711 u94 94),(R u65 Z116 65)⟩,⟨Z1093,Z5463,Z1093,Z1093⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6228 u82 82),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2990 u42 42),(R Z6902 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z4815,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,(R (R Z5737 u42 42) u106 106),Z1294,Z1294⟩,⟨(R u38 Z2357 38),Z6456,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3186,(R Z7041 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z5172 u42 42) u106 106),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5991,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2598 49),Z6614,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5285 u20 20) u42 42) u84 84) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z6108,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R u63 Z2808 63),(R Z6761 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3559,Z7568,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3823,Z7768,(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z5534,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,Z6262,Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z6934,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4887 u42 42) u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1318,Z5832,Z1318,Z1318⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6499 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,Z7095,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5196 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1495 u94 94),Z6030,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6667,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3357,(R Z7234 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5310 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1848 100),Z6136,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2870,Z6812,Z2870,Z2870⟩,⟨Z3613,Z7601,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R Z7641 u94 94),(R u65 Z24 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5362,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6174 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6837 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u38 Z267 38),Z3878,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5606,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2241,Z6344,Z2241,Z2241⟩,⟨Z3099,(R Z6982 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),Z5077,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,Z5863,Z1375,Z1375⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6547,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3252 127),(R Z7120 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,(R (R Z5229 u20 20) u84 84),Z708,Z708⟩,⟨Z1518,Z6062,Z1518,Z1518⟩,⟨(R u113 Z2738 113),(R Z6714 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3462,(R Z7288 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,Z7687,(R u65 Z63 65)⟩,⟨(R Z1070 u81 81),Z5408,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2001 u40 40),(R Z6204 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),Z6882,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4770 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,(R (R Z5692 u42 42) u106 106),Z1280,Z1280⟩,⟨Z2340,Z6440,Z2340,Z2340⟩,⟨(R u63 Z3140 63),Z7013,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z525 15),Z5137,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u12 Z1400 12),(R Z5964 u82 82),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2549 49),Z6579,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),Z7150,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5253 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨Z2788,Z6740,Z2788,Z2788⟩,⟨Z3519,(R Z7423 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R Z7728 u94 94),(R u65 Z127 65)⟩,⟨(R Z1100 u24 24),Z5497,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6234,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2998,(R Z6908 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z353,(R (R Z4842 u42 42) u106 106),Z353,Z353⟩,⟨Z1298,Z5749,Z1298,Z1298⟩,⟨(R u38 Z2368 38),Z6478,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3194,(R Z7050 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z5176 u42 42) u106 106),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5999,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2622 113),Z6619,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3318,(R Z7200 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5293 u20 20) u42 42) u84 84) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6118,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u127 Z2834 127),(R Z6768 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3575,(R Z7584 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3829,Z7812,(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),Z5539,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6278,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3045 127),Z6938,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,Z4894,Z406,Z406⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5840 u42 42) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6511 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3225 u94 94),Z7099,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5202 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1501,(R Z6035 u82 82),Z1501,Z1501⟩,⟨Z2678,Z6672,Z2678,Z2678⟩,⟨Z3392,(R (R Z7238 u82 82) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R (R Z885 u17 17) u20 20),Z5314,(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6146,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6817,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3617,Z7611,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3677,Z7646,Z35⟩,⟨(R Z1044 u17 17),Z5372,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u38 Z1930 38),(R Z6187 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2917 49),Z6845,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1247,(R (R Z5634 u42 42) u106 106),Z1247,Z1247⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6404,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3110,(R Z6990 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5095 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1382,Z5879,Z1382,Z1382⟩,⟨(R u113 Z2530 113),Z6556,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),(R Z7127 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5233 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1522,Z6068,Z1522,Z1522⟩,⟨(R u113 Z2745 113),(R Z6720 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3488,Z7322,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R Z7695 u94 94),(R u65 Z70 65)⟩,⟨(R Z1075 u81 81),Z5413,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2006 104),(R Z6218 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),(R Z6890 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R (R Z4777 u20 20) u42 42) u84 84) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1286 u81 81),Z5705,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2344,Z6446,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z7025,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5147,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,Z5980,Z1407,Z1407⟩,⟨(R u113 Z2569 113),Z6591,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3274 63),Z7167,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5257 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1630 u24 24),Z6098,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2797,Z6747,Z2797,Z2797⟩,⟨Z3525,(R Z7440 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R Z7732 u94 94),Z139⟩,⟨(R u88 Z1118 88),(R (R Z5514 u42 42) u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2083,Z6248,Z2083,Z2083⟩,⟨Z3009,(R Z6915 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4855,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1302,(R (R Z5819 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2384,Z6487,Z2384,Z2384⟩,⟨Z3198,Z7065,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),Z5183,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1455,Z6015,Z1455,Z1455⟩,⟨(R u113 Z2633 113),Z6624,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,(R Z7218 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R (R (R Z5297 u20 20) u42 42) u84 84) u106 106),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u100 Z1797 100),Z6123,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2846 127),Z6789,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3591,Z7588,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3842,Z7817,(R u65 Z227 65)⟩,⟨Z1181,Z5561,Z1181,Z1181⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6960 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5059 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5845 u42 42) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2454,(R Z6523 u94 94),Z2454,Z2454⟩,⟨(R Z3229 u94 94),Z7105,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z683,(R (R Z5206 u20 20) u84 84),Z683,Z683⟩,⟨Z1505,Z6040,Z1505,Z1505⟩,⟨(R u100 Z2690 100),Z6696,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3403,(R (R Z7246 u82 82) u94 94),Z3403,Z3403⟩⟩,⟨⟨(R Z889 u17 17),Z5328,(R Z889 u17 17),(R Z889 u17 17)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6156,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u104 Z2888 104),Z6821,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3632,Z7627,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,Z7632,(R u1 Z8 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z5336,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1897 u33 33),Z6163,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u104 Z2897 104),Z6828,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,Z7852,(R u65 Z239 65)⟩,⟨(R u88 Z1217 88),(R (R Z5569 u42 42) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2230,Z6311,Z2230,Z2230⟩,⟨Z3068,(R Z6971 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5066 u20 20) u42 42) u84 84) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R Z5850 u42 42) u106 106),Z1355,Z1355⟩,⟨(R Z2503 u108 108),(R Z6532 u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3241 63),Z7110,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,(R (R (R (R Z5215 u20 20) u42 42) u84 84) u106 106),Z691,Z691⟩,⟨Z1511,Z6052,Z1511,Z1511⟩,⟨(R u49 Z2713 49),Z6706,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3420,(R Z7255 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,Z7663,(R u1 Z40 1)⟩,⟨Z1052,Z5395,Z1052,Z1052⟩,⟨(R u38 Z1941 38),(R Z6195 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2929 49),Z6860,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4751 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1260 u17 17),Z5660,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2326,Z6410,Z2326,Z2326⟩,⟨(R Z3120 u108 108),Z6997,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5108 u42 42) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1390,Z5955,Z1390,Z1390⟩,⟨(R u49 Z2542 49),Z6563,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3261 127),Z7136,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5243 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6079,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2767 38),Z6728,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3496,(R Z7343 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3749,(R Z7708 u94 94),(R u1 Z101 1)⟩,⟨Z1084,Z5427,Z1084,Z1084⟩,⟨Z2029,(R Z6224 u82 82),Z2029,Z2029⟩,⟨Z2987,Z6899,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z335 79),Z4794,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R (R Z5733 u42 42) u106 106),Z1291,Z1291⟩,⟨Z2351,(R Z6452 u94 94),Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z7036,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5169,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1424,(R Z5987 u94 94),Z1424,Z1424⟩,⟨(R Z2593 u82 82),Z6600,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3295 127),(R Z7176 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5265 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R Z6104 u82 82),Z1712,Z1712⟩,⟨(R Z2804 u102 102),(R Z6754 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3543,Z7484,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3800,Z7763,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),Z5528,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6256,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R Z3016 u106 106),Z6922,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4883 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1307,Z5828,Z1307,Z1307⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6494 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3209,Z7079,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5193 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,Z6024,Z1492,Z1492⟩,⟨Z2647,Z6662,Z2647,Z2647⟩,⟨Z3351,(R Z7226 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5307 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1811,Z6131,Z1811,Z1811⟩,⟨Z2855,Z6808,Z2855,Z2855⟩,⟨Z3601,Z7595,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7637 u94 94),(R u65 Z19 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5345 u42 42) u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1917,(R Z6170 u82 82),Z1917,Z1917⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6833 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5583,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2237 u108 108),Z6319,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z6979,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5072 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5859,Z1369,Z1369⟩,⟨(R u49 Z2514 49),Z6539,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z7117,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R (R Z5224 u20 20) u84 84),Z702,Z702⟩,⟨Z1515,(R Z6058 u94 94),Z1515,Z1515⟩,⟨(R u113 Z2731 113),Z6711,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3455,(R Z7269 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,Z7683,(R u1 Z44 1)⟩,⟨Z1059,(R (R Z5402 u42 42) u106 106),Z1059,Z1059⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6200 u82 82),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u113 Z2943 113),Z6878,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4764,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1267,Z5685,Z1267,Z1267⟩,⟨Z2330,Z6419,Z2330,Z2330⟩,⟨Z3124,Z7006,Z3124,Z3124⟩⟩,⟨⟨Z512,Z5127,Z512,Z512⟩,⟨Z1395,Z5960,Z1395,Z1395⟩,⟨(R u49 Z2546 49),Z6568,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z7144,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5247 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6088,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2775,Z6736,Z2775,Z2775⟩,⟨Z3505,Z7395,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z7720 u94 94),(R u65 Z117 65)⟩,⟨Z1094,Z5486,Z1094,Z1094⟩,⟨(R u104 Z2064 104),(R Z6230 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2991 u42 42),(R Z6905 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4818,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,Z5744,Z1295,Z1295⟩,⟨(R u38 Z2362 38),Z6459,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3190,(R (R Z7042 u82 82) u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),(R (R Z5173 u42 42) u106 106),(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,⟨(R Z1442 u84 84),Z5992,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2606 49),Z6615,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3300 127),(R Z7192 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5288 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z6762 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3560,Z7577,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3826,Z7773,(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R (R Z5535 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,Z6264,Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R Z6935 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4888 u42 42) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1324,Z5833,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6500 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,(R Z7096 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5197 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1496 u94 94),Z6031,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6668,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3359,(R Z7235 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5311 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6138,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2880 u40 40),Z6814,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3614,Z7602,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7642 u94 94),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),(R (R Z5366 u42 42) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6182 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6838 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z268,Z3879,Z268,Z268⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5607,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u44 Z2248 44),Z6346,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3101,(R Z6984 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z455,(R (R Z5081 u42 42) u106 106),Z455,Z455⟩,⟨Z1376,Z5869,Z1376,Z1376⟩,⟨(R u113 Z2525 113),Z6548,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z7124 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,(R (R Z5230 u20 20) u84 84),Z710,Z710⟩,⟨Z1519,Z6063,Z1519,Z1519⟩,⟨(R u113 Z2739 113),Z6716,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3464,(R Z7289 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R Z7689 u94 94),(R u65 Z65 65)⟩,⟨(R Z1071 u81 81),Z5409,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2002 u40 40),(R Z6210 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),Z6883,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4771 u20 20) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1282 u81 81),Z5694,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2341,Z6443,Z2341,Z2341⟩,⟨(R u127 Z3151 127),Z7014,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5141 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,Z5966,Z1401,Z1401⟩,⟨(R u49 Z2550 49),Z6580,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),Z7151,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5254 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1619,Z6094,Z1619,Z1619⟩,⟨Z2790,Z6744,Z2790,Z2790⟩,⟨Z3521,Z7424,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7729 u94 94),(R u65 Z128 65)⟩,⟨(R u88 Z1105 88),Z5504,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6242,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3002,(R Z6909 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z354,Z4845,Z354,Z354⟩,⟨Z1299,Z5751,Z1299,Z1299⟩,⟨(R Z2371 u42 42),Z6482,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3195,(R Z7051 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5177 u42 42) u106 106),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6000,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2623 113),Z6620,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,(R Z7215 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z5294 u20 20) u42 42) u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6119,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u127 Z2837 127),Z6769,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3578,(R Z7585 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3830,Z7813,(R u65 Z221 65)⟩,⟨Z1167,Z5540,Z1167,Z1167⟩,⟨(R (R Z2133 u97 97) u106 106),Z6280,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3049 127),Z6942,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4899,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1337 u94 94),(R (R Z5841 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6512 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u94 94),Z7101,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z669,(R (R Z5203 u20 20) u84 84),Z669,Z669⟩,⟨Z1502,(R Z6036 u82 82),Z1502,Z1502⟩,⟨(R u100 Z2681 100),Z6691,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3395,(R (R Z7240 u82 82) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R (R Z886 u17 17) u20 20),Z5315,(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6147,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6818 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3618,Z7619,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3680,Z7648,(R u1 Z36 1)⟩,⟨(R Z1045 u17 17),(R (R Z5390 u42 42) u106 106),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u38 Z1931 38),(R Z6188 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2920 49),Z6846,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨Z1248,(R (R Z5636 u42 42) u106 106),Z1248,Z1248⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z6406 u94 94),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3112,(R Z6991 u94 94),Z3112,Z3112⟩⟩,⟨⟨Z491,Z5102,Z491,Z491⟩,⟨Z1383,Z5882,Z1383,Z1383⟩,⟨(R u113 Z2531 113),Z6558,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z7129,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z719,(R (R Z5234 u20 20) u84 84),Z719,Z719⟩,⟨Z1525,Z6070,Z1525,Z1525⟩,⟨Z2750,Z6721,Z2750,Z2750⟩,⟨Z3489,Z7330,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3735,(R Z7696 u94 94),(R Z87 u82 82)⟩,⟨Z1076,Z5414,Z1076,Z1076⟩,⟨(R u104 Z2007 104),(R Z6219 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2961,Z6891,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4780 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),(R (R Z5725 u42 42) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2345,Z6447,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z7031,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5165 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u12 Z1410 12),Z5982,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u113 Z2570 113),Z6592,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3291 127),Z7168,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5260 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1631 u24 24),Z6099,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2800 u102 102),(R Z6749 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3528,(R Z7441 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z7744,Z141⟩,⟨(R (R Z1127 u82 82) u94 94),Z5517,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2095,(R Z6250 u94 94),Z2095,Z2095⟩,⟨(R Z3012 u106 106),Z6917,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4857,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1303,(R (R Z5821 u42 42) u106 106),Z1303,Z1303⟩,⟨Z2390,Z6488,Z2390,Z2390⟩,⟨Z3199,Z7067,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z630 15),Z5187,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1470,Z6016,Z1470,Z1470⟩,⟨(R u113 Z2634 113),Z6626,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,(R Z7219 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5299 u20 20) u84 84),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u100 Z1798 100),Z6124,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2847 127),Z6790,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3593,Z7589,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3843,Z7837,(R u65 Z232 65)⟩,⟨(R u88 Z1210 88),Z5562,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u44 Z2191 44),Z6288,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3057 127),Z6961,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5060 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R (R Z5846 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u44 Z2467 44),(R Z6524 u94 94),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3234 63),Z7106,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z685,(R (R Z5207 u20 20) u84 84),Z685,Z685⟩,⟨Z1506,Z6042,Z1506,Z1506⟩,⟨(R Z2695 u84 84),Z6699,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3405,(R (R Z7247 u82 82) u94 94),Z3405,Z3405⟩⟩,⟨⟨Z917,Z5329,Z917,Z917⟩,⟨Z1871,Z6158,Z1871,Z1871⟩,⟨(R u88 Z2889 88),Z6823,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3633,Z7628,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35963 ok35963)

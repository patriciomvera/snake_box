import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s38944 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 1044957721713770556) (lf 90117)) (node (lf 6510092321) (lf 1080959579020197934) (lf 7305658340891777351716) (lf 6510092321)) (node (lf 1663171) (lf 8855446047466539712540) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1008926169741606976) (lf 1892581) (lf 1892581))) (node (node (lf 9731907717) (lf 3227973) (lf 1098993770618060882) (lf 9731907717)) (node (lf 11342749833) (lf 1080977173353726030) (lf 882796792335859750) (lf 11342749833)) (node (lf 1810629) (lf 8855446054063609479208) (lf 1810629) (lf 1810629)) (node (lf 1925323) (lf 107764958093380) (lf 1925323) (lf 1925323))) (node (node (lf 79724190736521) (lf 3391869) (lf 8560136001704948105224) (lf 79724190736521)) (node (lf 7583686697) (lf 9297933711458680799248) (lf 8117459208518689669180) (lf 7583686697)) (node (lf 51133264076821) (lf 8855446056262632734764) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329169461) (lf 1098955282677751820) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537361547) (lf 1080971123422527516) (lf 891789697402585100) (lf 10537361547)) (node (lf 67623924949035) (lf 9298239956233342550032) (lf 990907372917162066) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 1117005965339246644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050675216444) (lf 1004411579695415334) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597575) (lf 3490077) (lf 990899676335603775) (lf 1597575)) (node (lf 29140078370853) (lf 131952334995508) (lf 7231925407792333471780) (lf 29140078370853)) (node (lf 1035945575865442498) (lf 9150359772062875484200) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852597349) (lf 8265105228598277226574) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3490127) (lf 1099005865245966440) (lf 13624500363)) (node (lf 102816082649227) (lf 1117010366271782998) (lf 7305757423382114566186) (lf 102816082649227)) (node (lf 1071978770998051014) (lf 837764092583641132) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974445) (lf 1004410478170505224) (lf 1974445) (lf 1974445))) (node (node (lf 12013707411) (lf 756694357259911184) (lf 74772696924168) (lf 12013707411)) (node (lf 1466419) (lf 963849490866274320) (lf 9003002003250161090620) (lf 1466419)) (node (lf 121510330671253) (lf 8264961095818015064110) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982748884) (lf 1004413777510744084) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 85837127663781805736280076) (lf 954870334661230632) (lf 738671708655091732) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 8264916049926136627228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1135030259721961524) (lf 15101305051) (lf 15101305051)) (node (lf 1056887) (lf 860290894329774122) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 1004423676470984774) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 927848738104918074) (lf 882795692287361060) (lf 88859811120685952419553314)) (node (lf 7047094341) (lf 963862685005807656) (lf 7047094341) (lf 7047094341)) (node (lf 1892455) (lf 8265123246295321624660) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3375457) (lf 7231790284410349322248) (lf 95117487743109)) (node (lf 33538124849165) (lf 1135039060579942512) (lf 846774591849726002) (lf 33538124849165)) (node (lf 50033618231379) (lf 7822257251347178405932) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 1098953083654496264) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 954852740864573456) (lf 9002677717688710758412) (lf 10537312403)) (node (lf 33538661834773) (lf 954842291477413904) (lf 9002956971651933814852) (lf 33538661834773)) (node (lf 103367511432038939215151126) (lf 8855364992568851546158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 860278799299035172) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8117414157133615939732) (lf 878301994438541356) (lf 8560090972305744085012) (lf 8117414157133615939732)) (node (lf 68723839311917) (lf 1008892084880834588) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053717661) (lf 963872580610555962) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023663) (lf 1098983323848310826) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 1099000918181838922) (lf 4765048839)) (node (lf 2751782949) (lf 119857706909760) (lf 990882084149723172) (lf 2751782949)) (node (lf 12175256455500754599946) (lf 7896134297435675148328) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584161833) (lf 9298167937122211463254) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956871) (lf 3482023) (lf 7231871349203642138632) (lf 9731956871)) (node (lf 61026049810471) (lf 7822176171160722800656) (lf 8560235103986494619698) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 9150512896649229615148) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1004410478438940684) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 774708756574732316) (lf 765688907835981836) (lf 12282159239)) (node (lf 11437512784544503578646) (lf 8265096187314162008080) (lf 9002956972751445442630) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 102258876825652) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599027) (lf 1004418176631062564) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826977) (lf 1135014320024813612) (lf 9002902902068126203924) (lf 1826977)) (node (lf 138551150084252) (lf 1134992876326354972) (lf 138551150084252) (lf 138551150084252)) (node (lf 106390194929471084095537184) (lf 963883575726948416) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969217) (lf 1044957721042681906) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155655) (lf 3293453) (lf 891820484734795844) (lf 155655)) (node (lf 1319057) (lf 1135002774548742190) (lf 8117315080136474017828) (lf 1319057)) (node (lf 15369674949) (lf 9298275991627431346204) (lf 15369674949) (lf 15369674949)) (node (lf 1876131) (lf 1080987063388209216) (lf 1876131) (lf 1876131))) (node (node (lf 756683911430455428) (lf 3375433) (lf 122610311200856) (lf 756683911430455428)) (node (lf 1044928033423917192) (lf 981901277938794580) (lf 91265371340838) (lf 1044928033423917192)) (node (lf 120959836651660) (lf 783720896652492844) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846250155) (lf 1004379691844468744) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724123619464) (lf 3506557) (lf 7748515291257270468616) (lf 79724123619464)) (node (lf 4362444841) (lf 783705504295010320) (lf 8117477222917199183932) (lf 4362444841)) (node (lf 64327672045637) (lf 9298239971626505338924) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676543674628493180980) (lf 860278798225293332) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 76971720179724) (lf 14698111123)) (node (lf 103916399648939) (lf 756690502795198492) (lf 1044956066809086040) (lf 103916399648939)) (node (lf 68725987057755) (lf 1008922871206674484) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598973) (lf 945860936248999974) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1044942878508122180) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 100066497396790) (lf 801730899531415588) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 783718698434543656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564517) (lf 8265123242996786741326) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 6051162634893771505672) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 1008926176385433690) (lf 9002857878166480322602) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 1008900880973856812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072749) (lf 909832137216704520) (lf 2072749) (lf 2072749))) (node (node (lf 12013756563) (lf 783715955024183312) (lf 945830694444744712) (lf 12013756563)) (node (lf 92487031301390908245950482) (lf 1116971880478572560) (lf 891820484265033796) (lf 92487031301390908245950482)) (node (lf 990909030104334484) (lf 7896044228741662457902) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1004418175557320724) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186389) (lf 963877533915988008) (lf 6936723450620822208532) (lf 103914386186389)) (node (lf 35738222026781) (lf 783712100559470620) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 837769590544482358) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007711) (lf 891817740988891178) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 1098987168514957382) (lf 11074084997)) (node (lf 127005338443943) (lf 1008913531397734458) (lf 891802891542118436) (lf 127005338443943)) (node (lf 7046995977) (lf 1134999473396023336) (lf 7046995977) (lf 7046995977)) (node (lf 16040927463) (lf 8855446078252865290324) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611021453) (lf 3490145) (lf 6125057697579801018376) (lf 11611021453)) (node (lf 103915460059277) (lf 702640710196887568) (lf 9002857882564526833714) (lf 103915460059277)) (node (lf 102158438020455122562727954) (lf 927836086473326636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 860277698176778252) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295474325) (lf 981874338628845584) (lf 6936714439023520940044) (lf 14295474325)) (node (lf 64324987412501) (lf 1080943082922835984) (lf 9003002007648207601732) (lf 64324987412501)) (node (lf 1108007568553951430) (lf 8855392014166615818286) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259417176) (lf 1004400584444756004) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 270363) (lf 107213926957100) (lf 846758099175309332) (lf 270363)) (node (lf 68723570810909) (lf 819740898383806492) (lf 68723570810909) (lf 68723570810909)) (node (lf 794719) (lf 1135009369000771642) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 1004406082942500914) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 14965997648) (lf 13355786375)) (node (lf 7046766631) (lf 131952334995520) (lf 9003001990056021557284) (lf 7046766631)) (node (lf 15772278987) (lf 9298086847040151207976) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 8855446081551400173658) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892706443) (lf 3309941) (lf 6936741458422261956616) (lf 13892706443)) (node (lf 131403384938639) (lf 9150341744470226436112) (lf 8560280139982768406578) (lf 131403384938639)) (node (lf 51133264076883) (lf 8265096202707324796972) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880275) (lf 105012756348940) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237141) (lf 107212853116956) (lf 7305712370893166362636) (lf 1237141)) (node (lf 16577388723) (lf 8043744265628499492880) (lf 9003056051943247773766) (lf 16577388723)) (node (lf 67626206978123) (lf 113254932676660) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 1004423674189283364) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826971) (lf 878301994572759086) (lf 990873288056635412) (lf 1826971)) (node (lf 516143) (lf 8043735265026314502172) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 1117005965339246656) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050849) (lf 1004410481660166204) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 107764957970500) (lf 1106053)) (node (lf 319523) (lf 13086752820) (lf 7231889378995314442276) (lf 319523)) (node (lf 5839118407) (lf 6862963506918730334248) (lf 5839118407) (lf 5839118407)) (node (lf 1892515) (lf 1135039055815114816) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 3162443) (lf 134148203995224) (lf 5033517067)) (node (lf 90068884532267570048622626) (lf 1080980471888609364) (lf 8560235097389424853030) (lf 90068884532267570048622626)) (node (lf 61028197556295) (lf 7600842279266732589100) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175161517) (lf 860278797419986952) (lf 16175161517) (lf 16175161517))) (node (node (lf 1204243) (lf 3408255) (lf 891787498379329544) (lf 1204243)) (node (lf 7583834157) (lf 8264925050528321617936) (lf 990895278289190972) (lf 7583834157)) (node (lf 102762974726248130400518164) (lf 927837185984856110) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028069) (lf 860285395295158292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8043618171440365453450) (lf 878297596123529256) (lf 990868890010189836) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 8855193845887406506012) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 1008923970718318644) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050813) (lf 990896932522786854) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 872488965) (lf 3227941) (lf 1098986069003329604) (lf 872488965)) (node (lf 8412490009117514285188) (lf 963877534855512118) (lf 7231970443788607258660) (lf 8412490009117514285188)) (node (lf 4765294601) (lf 8264925063722461151272) (lf 4765294601) (lf 4765294601)) (node (lf 15638241477) (lf 9150593980134220103758) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652997285959254020) (lf 3473751) (lf 7305541231908302716936) (lf 9887652997285959254020)) (node (lf 4094009387) (lf 1135026965952036954) (lf 8560172049193664806954) (lf 4094009387)) (node (lf 62128917192783) (lf 819749694476828716) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 1004418174752014344) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 819744752043212816) (lf 1044909887320686600) (lf 1220629)) (node (lf 133602945163411) (lf 8264961079325340647440) (lf 909834882774548548) (lf 133602945163411)) (node (lf 1098999269653250196) (lf 927837185984954414) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130743) (lf 990896931314827284) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682645) (lf 1080956280485314600) (lf 8560036929110215540756) (lf 121506840682645)) (node (lf 68723570860085) (lf 8264925057125391384604) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305045) (lf 1080963973643763766) (lf 15101305045) (lf 15101305045)) (node (lf 2105591) (lf 105014769614890) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 1004418179181199434) (lf 13221601413)) (node (lf 127005875364007) (lf 1135009371618508858) (lf 9002902910864219226148) (lf 127005875364007)) (node (lf 7047159817) (lf 927833887450071080) (lf 7047159817) (lf 7047159817)) (node (lf 16040911047) (lf 9298239993616737894484) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 3228003) (lf 7231862342004387381256) (lf 6346382602072256233604)) (node (lf 12684992677) (lf 8264843985735028801552) (lf 8560172053591711318066) (lf 12684992677)) (node (lf 133605361361107) (lf 1008900880973955116) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323209296) (lf 860280996711710732) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1237015) (lf 1080953530431176720) (lf 738667310608580620) (lf 1237015)) (node (lf 64324987297813) (lf 7896134284241535614992) (lf 9002920943954426413126) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 8855419035764380090414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 1004410480049553444) (lf 17249018101) (lf 17249018101))) (node (node (lf 221207) (lf 981891932693938220) (lf 8560136008302017871892) (lf 221207)) (node (lf 139100906021037) (lf 8855274910680699322396) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843423) (lf 9298113878533520130106) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 1004413779524010034) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 127558314950736) (lf 13355901063)) (node (lf 57727112224777) (lf 138549404860480) (lf 7231970444888118886438) (lf 57727112224777)) (node (lf 129207314800843) (lf 8855392010868080934952) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 9298239996915272777818) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 765686709349597192) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 6715389541134645952528) (lf 882808886426894396) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 8043744281021662281772) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 105012756414476) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220745) (lf 107212853215260) (lf 846753701128798220) (lf 1220745)) (node (lf 1499305) (lf 8265123208911926280208) (lf 9002956974950468698186) (lf 1499305)) (node (lf 104576584825608357357895706) (lf 123151745286196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1098968476817285156) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 927848737299611694) (lf 990873288056700948) (lf 1564815)) (node (lf 11806492703664705601568) (lf 9298113862040845713436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 140752589668512) (lf 1080980466318344256) (lf 140752589668512) (lf 140752589668512)) (node (lf 1157563659344281824) (lf 105015977574460) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1004418178778546244) (lf 1597573)) (node (lf 1368227) (lf 119857706909748) (lf 765702102512386084) (lf 1368227)) (node (lf 56630687948871) (lf 7895981175048344272936) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990851) (lf 8265096221399022469198) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3342667) (lf 1044957723861254236) (lf 13624254603)) (node (lf 96218878664843) (lf 1008923975214694486) (lf 8560280133385698639910) (lf 96218878664843)) (node (lf 100949364644900102929432590) (lf 8855220876281263800364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974501) (lf 1004400582565707784) (lf 1974501) (lf 1974501))) (node (node (lf 5570256915) (lf 116561319460899) (lf 8560181037701221892104) (lf 5570256915)) (node (lf 7583637521) (lf 837748699420852240) (lf 990895278289256508) (lf 7583637521)) (node (lf 134704470319301) (lf 1116988373152989230) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863588) (lf 1004406080929234964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 51131384569877) (lf 837761900606865448) (lf 6936714443421567451156) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 774704902110019612) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 1080983764853276724) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 1098983323579875366) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 122608834707526) (lf 1409392645)) (node (lf 30239724216359) (lf 1116999922186387510) (lf 8117414159328276348964) (lf 30239724216359)) (node (lf 7047159879) (lf 819747494782468136) (lf 7047159879) (lf 7047159879)) (node (lf 1876133) (lf 8043744303011894837332) (lf 1876133) (lf 1876133))) (node (node (lf 9731940491) (lf 3490139) (lf 8559919828922833928200) (lf 9731940491)) (node (lf 33538124898317) (lf 1117015865977405536) (lf 990885382684540970) (lf 33538124898317)) (node (lf 6510223377) (lf 8855256905078282829868) (lf 6510223377) (lf 6510223377)) (node (lf 16175194343) (lf 1004423672310235144) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981059645553156114) (lf 89619861864464) (lf 6051198665889813790732) (lf 10182981059645553156114)) (node (lf 1089971177395601554) (lf 7896044212248988041232) (lf 1044942872669454404) (lf 1089971177395601554)) (node (lf 48934106587159) (lf 1080959575597252654) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 1044957719029415956) (lf 16577781943) (lf 16577781943))) (node (node (lf 121508719730837) (lf 783720904101576748) (lf 7231925398996240449556) (lf 121508719730837)) (node (lf 35738221977645) (lf 837755296490618908) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101304989) (lf 9298113876334496874550) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 990896932791222314) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 1004423676739420234) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 116559171977280) (lf 1044925280483409956) (lf 8486285992611741450374)) (node (lf 12101532535098593280008) (lf 1008898681950699560) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 15503777959) (lf 9150566962934502342742) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723147) (lf 3285391) (lf 8560027915313891016712) (lf 5301723147)) (node (lf 1433647) (lf 6420223621556246741008) (lf 9002902918560800620594) (lf 1433647)) (node (lf 120410953375891) (lf 7822347323339725979692) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 860290892316508172) (lf 1990771) (lf 1990771))) (node (node (lf 1499287) (lf 1134996725959720976) (lf 8560036924712169029644) (lf 1499287)) (node (lf 30239992635415) (lf 9150512881256066826256) (lf 1044943972181082182) (lf 30239992635415)) (node (lf 6510288983) (lf 9298239972726016966702) (lf 6510288983) (lf 6510288983)) (node (lf 2056315) (lf 1004413778584485924) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 1080971124496269356) (lf 8117450179329202356244) (lf 1319067)) (node (lf 138551150198956) (lf 963856087936139292) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843297) (lf 9298140900131284402234) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 122607492595762) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740061023700435124228) (lf 3506497) (lf 122609640079442) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 981897981551394894) (lf 8117414160427787976742) (lf 128104447402149)) (node (lf 13624713357) (lf 8855401018067335692328) (lf 13624713357) (lf 13624713357)) (node (lf 1925227) (lf 9298276029010826690656) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 3539321) (lf 7305757404690416893960) (lf 5435957261)) (node (lf 3154485265) (lf 7895981161854204739600) (lf 9002893916859104002108) (lf 3154485265)) (node (lf 46734814781461) (lf 9298122878036193493036) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867109) (lf 1004423672578670604) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 7305793435686459179020) (lf 3959660571)) (node (lf 16644489384) (lf 8855446040869469945872) (lf 134148203937872) (lf 16644489384)) (node (lf 121510733439131) (lf 954876376337989684) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619420) (lf 1004400584578973734) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 4362346525) (lf 981880387217866798) (lf 9003001981259928535060) (lf 4362346525)) (node (lf 614467) (lf 8265123215508996046876) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1008923970718318656) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 122608163684412) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 1098983325056270396) (lf 155653)) (node (lf 1319069) (lf 1080971124630487086) (lf 747687703466000420) (lf 1319069)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1080983764853276736) (lf 1925349) (lf 1925349))) (node (node (lf 92918464454789) (lf 3260741) (lf 1099000918718709842) (lf 92918464454789)) (node (lf 15637749925) (lf 1117005970372755534) (lf 8560172046994641551398) (lf 15637749925)) (node (lf 14832672909) (lf 9150593959243499175976) (lf 14832672909) (lf 14832672909)) (node (lf 1925291) (lf 12818571352) (lf 1925291) (lf 1925291))) (node (node (lf 88520417976457) (lf 3416479) (lf 9002857859474782650376) (lf 88520417976457)) (node (lf 4362461201) (lf 783705503489703952) (lf 8560181066288524214332) (lf 4362461201)) (node (lf 64327403610181) (lf 9150593961442522431532) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187077582389332) (lf 1099000914021089292) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550643867) (lf 1116982328255512604) (lf 891789697939456012) (lf 12550643867)) (node (lf 94905178124558541550665770) (lf 9298275985030361579536) (lf 1044950569250914386) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 1135020364117164084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824769596) (lf 909832139229970470) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1204363) (lf 3522845) (lf 990899682979577924) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 131954482479156) (lf 7305712384087305895972) (lf 88253503491431971867082756)) (node (lf 963883583311200390) (lf 9297933724652820332584) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258181) (lf 8855401038958056620110) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3162451) (lf 1099005860212703327) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 1117010368419266646) (lf 846770193803214890) (lf 6862972516324592599178)) (node (lf 999912930287337614) (lf 94562295382060) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2072805) (lf 891817738707189768) (lf 2072805) (lf 2072805))) (node (node (lf 14161191059) (lf 878294295977984016) (lf 990866690986868744) (lf 14161191059)) (node (lf 32439284441139) (lf 981863889644191760) (lf 9003056046445689634876) (lf 32439284441139)) (node (lf 134705007206549) (lf 8855256906177794457646) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 105013293219860) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663780156267462668) (lf 963862685005709347) (lf 8117306064141126238228) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 8855211860285916020764) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 1117024657037197364) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 1004406082405629994) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 1044943978019749958) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 954870335869190202) (lf 882795692824231972) (lf 88859811084653856798556166)) (node (lf 5436383241) (lf 1008898681950601256) (lf 5436383241) (lf 5436383241)) (node (lf 7047274567) (lf 8855419056655101018196) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940485) (lf 3408225) (lf 7748299118475156291592) (lf 9731940485)) (node (lf 103915460059301) (lf 1135043458626453624) (lf 846774592386596914) (lf 103915460059301)) (node (lf 63228026216531) (lf 8264979109117012951084) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911055) (lf 1099000913752653832) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 954870333050617872) (lf 6125057699778824273932) (lf 14295408787)) (node (lf 64325524299827) (lf 963849490866372624) (lf 990899676335767620) (lf 64325524299827)) (node (lf 103367511432038939215052822) (lf 9150512897748741242926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259515496) (lf 1004393987374891044) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8117414157133615939724) (lf 837764099630121004) (lf 9002812830075578630164) (lf 8117414157133615939724)) (node (lf 68723839311901) (lf 1080949679992504348) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 981886979388473402) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 1099000916034355242) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 115461539381328) (lf 9597689991)) (node (lf 22542605918217) (lf 119859854393408) (lf 1044925280483475492) (lf 22542605918217)) (node (lf 12175328513094792527882) (lf 8043708250025619996712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121032745) (lf 9150666042126304673878) (lf 8121032745) (lf 8121032745))) (node (node (lf 11745239183) (lf 3506545) (lf 747672310303211528) (lf 11745239183)) (node (lf 96218744414351) (lf 7895963147455695224848) (lf 990889780731117618) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 9298086849239174463532) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 891817738975625228) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 878296495806578716) (lf 765688908372852748) (lf 14429642887)) (node (lf 11437512784544503480342) (lf 8855391997673941401616) (lf 990900775847395398) (lf 11437512784544503480342)) (node (lf 8120901717) (lf 954865381221548084) (lf 8120901717) (lf 8120901717)) (node (lf 16980599019) (lf 105014367027236) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269911) (lf 95668450787374) (lf 9002920916466635718676) (lf 1269911)) (node (lf 532543) (lf 8043708243428550230044) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 981897974504865856) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 1098983324385181746) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155659) (lf 3326221) (lf 1004411581708681284) (lf 155659)) (node (lf 1843361) (lf 1135014320159031342) (lf 8560036937906308562980) (lf 1843361)) (node (lf 14295801989) (lf 6420241649148895789096) (lf 14295801989) (lf 14295801989)) (node (lf 1925351) (lf 1117015860944044096) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3424585) (lf 127550328922200) (lf 1138699)) (node (lf 1400875) (lf 981901280086278228) (lf 990883183661285414) (lf 1400875)) (node (lf 1695823) (lf 6715398563727063498796) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 1004384089891045384) (lf 15772246187) (lf 15772246187))) (node (node (lf 87970662170764) (lf 3539325) (lf 882780299661443080) (lf 87970662170764)) (node (lf 3020234769) (lf 7600842263873569800208) (lf 9002920938456868274236) (lf 3020234769)) (node (lf 51132995510293) (lf 9298276000423524368428) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028083) (lf 1004393986301149204) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627467) (lf 774711505823563816) (lf 990868890010124300) (lf 12550627467)) (node (lf 103916399648923) (lf 756690503600504860) (lf 1098999263142838360) (lf 103916399648923)) (node (lf 53332555816989) (lf 1080980466318344244) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050869) (lf 1004418176765280294) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1597587) (lf 3522847) (lf 1044942872669577284) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 107214598045750) (lf 8117369123332002562084) (lf 88255274414894044026257412)) (node (lf 5436399685) (lf 7600842277067709333544) (lf 5436399685) (lf 5436399685)) (node (lf 6778560549) (lf 9150566958536455831630) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887580933094851559428) (lf 3359063) (lf 6272523563778688778248) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 1080983768276009050) (lf 7305793452179133595690) (lf 8633913991695749628042)) (node (lf 6510223439) (lf 1080958476085526572) (lf 6510223439) (lf 6510223439)) (node (lf 1135039063198040236) (lf 1004413776705437704) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 14161240211) (lf 878297594512916496) (lf 8560235080896750436360) (lf 14161240211)) (node (lf 92487031319405306755432466) (lf 1134986279256490000) (lf 8117459212916736180292) (lf 92487031319405306755432466)) (node (lf 1098999269653364884) (lf 8264979110216524578862) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130803) (lf 105013293285396) (lf 16712130803) (lf 16712130803))) (node (node (lf 121506572230805) (lf 981877088682983464) (lf 7231871355800711905300) (lf 121506572230805)) (node (lf 68723839311931) (lf 6715398554930970476572) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353243) (lf 954863182198341686) (lf 16980353243) (lf 16980353243)) (node (lf 974943) (lf 1004411579963850794) (lf 974943) (lf 974943)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 1099000917913403462) (lf 13221568645)) (node (lf 100616656707719) (lf 1080966176089964602) (lf 891802892078989348) (lf 100616656707719)) (node (lf 7047159889) (lf 8855256902879259574312) (lf 7047159889) (lf 7047159889)) (node (lf 16577798375) (lf 9150593983432754987092) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3514795) (lf 6272631650169745866760) (lf 95118293049477)) (node (lf 12684992683) (lf 6862891436130552741904) (lf 7305793456577180106802) (lf 12684992683)) (node (lf 120410953392339) (lf 954857684640202796) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 1004392886252634124) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 981891930814890000) (lf 7231862344203410636812) (lf 14295408773)) (node (lf 33538661720085) (lf 1116971880478670864) (lf 9003056050843736145988) (lf 33538661720085)) (node (lf 999917328870719638) (lf 8265105211006091182126) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710125199448) (lf 860290893927120932) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 270359) (lf 927848737165393964) (lf 7748479269057321205780) (lf 270359)) (node (lf 68723570745373) (lf 837755296893321244) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 8265069188806141919290) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 882810542271004722) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 120959097602128) (lf 11208351879)) (node (lf 57727112241161) (lf 131954482479168) (lf 9003056033251550101540) (lf 57727112241161)) (node (lf 13893197963) (lf 7896161319033439420456) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 9150593986731289870426) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222791) (lf 3342709) (lf 7231889363602151653384) (lf 11745222791)) (node (lf 855780147877691534) (lf 9297915697060171284496) (lf 9003001997752602951730) (lf 855780147877691534)) (node (lf 48933972369477) (lf 8855392013067104190508) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 122604942393356) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237129) (lf 878301993364799516) (lf 7231970430594467725324) (lf 1237129)) (node (lf 12282290327) (lf 8265105194513416765456) (lf 111056580640842) (lf 12282290327)) (node (lf 51133398212635) (lf 116553870213172) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 1044940127917113380) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237135) (lf 837765199141748782) (lf 1098959680724140052) (lf 1237135)) (node (lf 1564859) (lf 8265096193911231774748) (lf 1564859) (lf 1564859)) (node (lf 123709958095008) (lf 963886874261880896) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249018097) (lf 1004411581171810364) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 122608700489796) (lf 1138821)) (node (lf 352291) (lf 113262784528436) (lf 7305676355290286866468) (lf 352291)) (node (lf 5302181895) (lf 774711499179786280) (lf 5302181895) (lf 5302181895)) (node (lf 1990891) (lf 1135043453861691456) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3244363) (lf 134155384815704) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 1117009268907638868) (lf 9002956955159259398182) (lf 90068884478223274941366282)) (node (lf 43435743043599) (lf 7822203208151649861676) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072811) (lf 1004393985495842824) (lf 2072811) (lf 2072811))) (node (node (lf 3422724115) (lf 3441023) (lf 7748524298456525225992) (lf 3422724115)) (node (lf 7583670289) (lf 8855220860888101011472) (lf 1044938474622943292) (lf 7583670289)) (node (lf 121510330785989) (lf 954858784151732270) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 1004400583371014164) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 92369915904040) (lf 1044912086343942156) (lf 1286173)) (node (lf 138001260109995) (lf 6420241642551826022428) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 1080981565829988404) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 1004423674323501094) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 1099000917779185732) (lf 1409359877)) (node (lf 1026913085091496068) (lf 981891933365026870) (lf 7305757420083579682852) (lf 1026913085091496068)) (node (lf 5973352519) (lf 8855220874082240544808) (lf 5973352519) (lf 5973352519)) (node (lf 15638241445) (lf 9298167932724164952142) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652997286160605188) (lf 3490135) (lf 630578719991365640) (lf 9887652997286160605188)) (node (lf 3020251149) (lf 1080987066810892384) (lf 891806190077001770) (lf 3020251149)) (node (lf 53331750412305) (lf 7822239236948668891180) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927759) (lf 105012487979016) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801187861) (lf 878301992559493136) (lf 1098953083654438920) (lf 46732801187861)) (node (lf 133603213598867) (lf 8855256889685120040976) (lf 9002920942854914785348) (lf 133603213598867)) (node (lf 1761367) (lf 954858784151830574) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1004423673115541524) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914654638221) (lf 1080971124227833896) (lf 9002758786880050085908) (lf 103914654638221)) (node (lf 33539064438813) (lf 8855220867485170778140) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 1135007169977516086) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105583) (lf 945860936517435434) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 111063492919370) (lf 11074183301)) (node (lf 127005338427527) (lf 1135014320964337722) (lf 909817290588504100) (lf 127005338427527)) (node (lf 12101532535098593296452) (lf 954855485616947240) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16040911015) (lf 9298276022413756923988) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3260771) (lf 7305649318299359805448) (lf 1171471)) (node (lf 11611185293) (lf 8855139796094808195088) (lf 9002893911361545863218) (lf 11611185293)) (node (lf 120410819158163) (lf 1080958476085624876) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194345) (lf 1004396184787566604) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838921751) (lf 1080971122617221136) (lf 8560027917512914272268) (lf 5838921751)) (node (lf 11363464594523139899412) (lf 8043708236831480463376) (lf 945864778902536262) (lf 11363464594523139899412)) (node (lf 53332287348821) (lf 8855446057362144362542) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114409) (lf 891817740586237988) (lf 16712114409) (lf 16712114409))) (node (node (lf 778267) (lf 1008900885470511148) (lf 9002857866071852417044) (lf 778267)) (node (lf 139100906021021) (lf 9297996768450533867548) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 8043744288718243676218) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 945860937054306354) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 134155384815696) (lf 13356032135)) (node (lf 7046766601) (lf 138551552344128) (lf 7305757421183091310630) (lf 7046766601)) (node (lf 8634058124478159274122) (lf 9150539916047970631720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425576) (lf 9298276025712291807322) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1187857) (lf 3449251) (lf 8560054936911655288840) (lf 1187857)) (node (lf 8781505959233624260750) (lf 774698305040252944) (lf 7748515319844572790844) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 8265105209906579554348) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 76972190007308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319049) (lf 927848736091652124) (lf 846753701665669132) (lf 1319049)) (node (lf 16711606441) (lf 8855419019271705673744) (lf 1098993765584617552) (lf 16711606441)) (node (lf 104576584825607806998102042) (lf 131948912050228) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 1099000915631702052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826959) (lf 954870335063883822) (lf 1044916484390453268) (lf 1826959)) (node (lf 1597507) (lf 8043744272225569259548) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1117009263874179136) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 122608163618876) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 107764958036036) (lf 1138823)) (node (lf 1400995) (lf 119859854393396) (lf 8560054952304818077732) (lf 1400995)) (node (lf 127008023109831) (lf 8043555127638289121320) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 8855392031758801862734) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3359055) (lf 1098999268176199772) (lf 11476787339)) (node (lf 129204361732267) (lf 1008923977362178134) (lf 9003056034351061729318) (lf 129204361732267)) (node (lf 131405532717255) (lf 9150368781461153497132) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175112365) (lf 1004406080123928584) (lf 16175112365) (lf 16175112365))) (node (node (lf 5570453523) (lf 123158389325859) (lf 9002902895471056437256) (lf 5570453523)) (node (lf 7583834129) (lf 79169132593168) (lf 1044938474623008828) (lf 7583834129)) (node (lf 117112149942421) (lf 1135002771930906670) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982863572) (lf 882810540257738772) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 51131384569869) (lf 92369916002344) (lf 7231862348601457147924) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 7822194192156302082076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406669852) (lf 1135026961187029044) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980353213) (lf 1099000915765919782) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 1004418178912763974) (lf 2483134469)) (node (lf 30239724199943) (lf 1135014320695902262) (lf 8560136017098110894116) (lf 30239724199943)) (node (lf 5973270537) (lf 837761893560385576) (lf 5973270537) (lf 5973270537)) (node (lf 16443547845) (lf 8265105231896812109908) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 3178845) (lf 6051198663690790535176) (lf 95118293049483)) (node (lf 4094009381) (lf 1135030264486920288) (lf 1044928579018293290) (lf 4094009381)) (node (lf 7583965201) (lf 9150404810258172526636) (lf 7583965201) (lf 7583965201)) (node (lf 16175194319) (lf 1044940126038065160) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981059645083369476) (lf 107212047908880) (lf 6936642381429482881036) (lf 10182981059645083369476)) (node (lf 1089973376418857106) (lf 8264979093723850162192) (lf 1098986069003206724) (lf 1089973376418857106)) (node (lf 65426915254343) (lf 1116988373153087534) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 1098983322371915796) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730829) (lf 878297596391964716) (lf 7305712375291212873748) (lf 121508719730829)) (node (lf 35738221977629) (lf 85766202359836) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 8265105215404137693238) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 1004423674591936554) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3408183) (lf 1044946177043005514) (lf 1105927)) (node (lf 8486322021408760414342) (lf 116561319460928) (lf 1098968476817162276) (lf 8486322021408760414342)) (node (lf 1663051) (lf 1080956277062369320) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 9298140915524447191126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301723143) (lf 3375473) (lf 9002749773083725561864) (lf 5301723143)) (node (lf 3154468903) (lf 756683905725431824) (lf 97862441107506) (lf 3154468903)) (node (lf 133605092909203) (lf 8043708252224643252268) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 846753702135431180) (lf 7852679251) (lf 7852679251))) (node (node (lf 1761431) (lf 1135014318145765392) (lf 6936741460621285212172) (lf 1761431)) (node (lf 65424633258023) (lf 9298086833846011674640) (lf 1098987168514834502) (lf 65424633258023)) (node (lf 66526963769431) (lf 837769590141796404) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 105014366961700) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319063) (lf 1116987276527599660) (lf 8560172037099036901396) (lf 1319063)) (node (lf 138551150198940) (lf 981870486714056732) (lf 138551150198940) (lf 138551150198940)) (node (lf 53332555800657) (lf 9298167921729048674362) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034785) (lf 990896933328093234) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9731907719) (lf 3522881) (lf 1004423677276291154) (lf 9731907719)) (node (lf 11342766217) (lf 1008919577168183374) (lf 8560136018197622521894) (lf 11342766217)) (node (lf 1810635) (lf 9150548923247225389096) (lf 1810635) (lf 1810635)) (node (lf 7181262891) (lf 9298276037806919712880) (lf 7181262891) (lf 7181262891))) (node (node (lf 5435957257) (lf 3187075) (lf 846751502105542664) (lf 5435957257)) (node (lf 7583686701) (lf 8264916043329066860560) (lf 7453376421863937851452) (lf 7583686701)) (node (lf 64327135158293) (lf 8265123224305089069100) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 1044940126306500620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 882782498147827724) (lf 6107144219)) (node (lf 1531963) (lf 9150593946049359642640) (lf 1044956066809086032) (lf 1531963)) (node (lf 9224371956933029675210) (lf 981897974504865844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619388) (lf 860290894061338662) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6509830173) (lf 981891932828155950) (lf 9003056024455457079316) (lf 6509830173)) (node (lf 680003) (lf 8855419025868775440412) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1080981565829988416) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 990896933999181884) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 1099000917242314812) (lf 286725)) (node (lf 10805813393) (lf 1116988376039227438) (lf 7748380198661611896868) (lf 10805813393)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1117012562409111616) (lf 1990885) (lf 1990885))) (node (node (lf 11342520453) (lf 3293509) (lf 120959097602136) (lf 11342520453)) (node (lf 128104447385737) (lf 1135020368882270286) (lf 9002893904764476096550) (lf 128104447385737)) (node (lf 1613965) (lf 9150666016837537234984) (lf 1613965) (lf 1613965)) (node (lf 16040943787) (lf 127558314950719) (lf 16040943787) (lf 16040943787))) (node (node (lf 720655664502898824) (lf 3441021) (lf 7305793433487435923464) (lf 720655664502898824)) (node (lf 7583834159) (lf 6715398548333900709904) (lf 909830484191166524) (lf 7583834159)) (node (lf 48933972254741) (lf 9298167914032467279916) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582389300) (lf 860277698713649172) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14698127515) (lf 1116999920441557020) (lf 8560181039900245147660) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 6346436651858344083484) (lf 1098993765584666706) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 963886874261880884) (lf 1810525) (lf 1810525)) (node (lf 16980599029) (lf 1004413778718703654) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1335435) (lf 3359007) (lf 990899676537126980) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 138549404860468) (lf 801730898994544676) (lf 88255274414894044227608610)) (node (lf 1035941177349128326) (lf 783718697629237288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258149) (lf 9150548944137946316878) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3227987) (lf 1099005867393450088) (lf 1155085)) (node (lf 8633913991695816810658) (lf 1135024766928781398) (lf 8117414162626811232298) (lf 8633913991695816810658)) (node (lf 1071978770998050958) (lf 927836086473228332) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980418733) (lf 891787499385962504) (lf 16980418733) (lf 16980418733))) (node (node (lf 12013723795) (lf 774708755769425936) (lf 1044909887320621064) (lf 12013723795)) (node (lf 32439284424723) (lf 1008885487811067920) (lf 891820483728162884) (lf 32439284424723)) (node (lf 134704470204565) (lf 837765192497971246) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147479) (lf 122605479264276) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736230924) (lf 963862690173468712) (lf 8560027921910960783380) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 9150359765465805717532) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853205) (lf 1135039055815114804) (lf 14832853205) (lf 14832853205)) (node (lf 1056863) (lf 882810541734133802) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 1044943972181205062) (lf 9463472261)) (node (lf 100617059377319) (lf 963877535123947578) (lf 8560172045895129923620) (lf 100617059377319)) (node (lf 7047159877) (lf 1080956277062271016) (lf 7047159877) (lf 7047159877)) (node (lf 7047274535) (lf 9150566961834990714964) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293082253) (lf 3440993) (lf 666607517547266056) (lf 95118293082253)) (node (lf 95119232770189) (lf 6198808649475800924176) (lf 8117414167024857743410) (lf 95119232770189)) (node (lf 102158438020456222141603906) (lf 9150422824656682041388) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 860268902083624972) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 963859940119330832) (lf 6272631652368769122316) (lf 117108525670547)) (node (lf 29140480991253) (lf 981863889644290064) (lf 1044942872669519940) (lf 29140480991253)) (node (lf 135804116164807) (lf 9298086850338686091310) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515480) (lf 860280998322323492) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 8117414155484147122316) (lf 878304193461829676) (lf 7231970434992514236436) (lf 8117414155484147122316)) (node (lf 33538661785629) (lf 1116978477548339228) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344028) (lf 1008908577555349562) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023615) (lf 860290894866645042) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 122609640030288) (lf 10134560903)) (node (lf 57727112241189) (lf 123156241842240) (lf 1098968476817227812) (lf 57727112241189)) (node (lf 12175328519691862294538) (lf 8265069178910537269288) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905372803303) (lf 9298239994716249522262) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892722831) (lf 3178869) (lf 747672310840082440) (lf 13892722831)) (node (lf 131403384971431) (lf 8264898028930557345808) (lf 1044932977064869938) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 7896161321232462676012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 1004411577950584844) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 783715955829489692) (lf 8560054939110678544396) (lf 14429905047)) (node (lf 12282388647) (lf 9150539902853831098384) (lf 1044943972181147718) (lf 12282388647)) (node (lf 8120967257) (lf 1116994970222805044) (lf 8120967257) (lf 8120967257)) (node (lf 16980599003) (lf 122606553071652) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269903) (lf 107214061076526) (lf 945837291111841812) (lf 1269903)) (node (lf 516155) (lf 8265069172313467502620) (lf 516155) (lf 516155)) (node (lf 106390194929471083827036192) (lf 1008919572671742016) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050873) (lf 1099000916571226162) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 286739) (lf 3457297) (lf 909834889686761540) (lf 286739)) (node (lf 15100813457) (lf 107214597963828) (lf 9002758795676143108132) (lf 15100813457)) (node (lf 1026937276495052932) (lf 774711498374479912) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 1135030259721961536) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3457353) (lf 127558314950744) (lf 2885787659)) (node (lf 32438747504683) (lf 1008922875703066708) (lf 1044926379995037734) (lf 32438747504683)) (node (lf 44535523139655) (lf 6862972516317008347180) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980517099) (lf 860277697908342792) (lf 16980517099) (lf 16980517099))) (node (node (lf 87970662170760) (lf 3359103) (lf 8560172030501967134728) (lf 87970662170760)) (node (lf 7583670313) (lf 7822203192758487072784) (lf 945859281344397372) (lf 7583670313)) (node (lf 64327672045589) (lf 837765192095268910) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320661) (lf 860280997248581652) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14698111115) (lf 878296496611885096) (lf 1044912086343876620) (lf 14698111115)) (node (lf 138001394393267) (lf 7822176177757792567324) (lf 1099005860212703320) (lf 138001394393267)) (node (lf 68725718605909) (lf 1135023662652096564) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 105014501244966) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 1044957722250641476) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 927848737836482614) (lf 8560090981101837107236) (lf 774711505958748292)) (node (lf 5973270597) (lf 7822203205952626606120) (lf 5973270597) (lf 5973270597)) (node (lf 1908965) (lf 9298140911126400680014) (lf 1908965) (lf 1908965))) (node (node (lf 9887652990688889487364) (lf 3408215) (lf 6936606350433440595976) (lf 9887652990688889487364)) (node (lf 1417261) (lf 1080983770423492698) (lf 882798990822244394) (lf 1417261)) (node (lf 7583965263) (lf 1116987273641361452) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 105012487913480) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 89619861766160) (lf 9002956938666584981512) (lf 14161436819)) (node (lf 102816619585683) (lf 819734301314039824) (lf 8560181070686570725444) (lf 102816619585683)) (node (lf 1098995421161226388) (lf 8855274920576303972398) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 81370236518420) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386186381) (lf 1008898686447255592) (lf 7748380189865518874644) (lf 103914386186381)) (node (lf 33539064504365) (lf 6862972507520915324956) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853149) (lf 963870381587300406) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 909832139498405930) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 111063492853834) (lf 10000375941)) (node (lf 127005875314855) (lf 1080971125435793466) (lf 8117459195324550135844) (lf 127005875314855)) (node (lf 5973352457) (lf 837761893963087912) (lf 5973352457) (lf 5973352457)) (node (lf 15638257863) (lf 9298167936022699835476) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 3539297) (lf 6567779555349635563528) (lf 10537246853)) (node (lf 11611234445) (lf 702640711002193936) (lf 7748515314347014651954) (lf 11611234445)) (node (lf 133605092925651) (lf 963864884029161516) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211049) (lf 860278797688422412) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108525670533) (lf 1008895936393117712) (lf 7305649320498383061004) (lf 117108525670533)) (node (lf 64325524299813) (lf 1134986279256588304) (lf 7748542346939895201862) (lf 64325524299813)) (node (lf 1108007568553951382) (lf 8855401021365870575662) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130805) (lf 1004406082002976804) (lf 16712130805) (lf 16712130805))) (node (node (lf 270351) (lf 954870334929666092) (lf 846758099712180244) (lf 270351)) (node (lf 95509714816837451367415836) (lf 7822257242551085383708) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 778327) (lf 8043735281518988918842) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 1004410480989077554) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 122610311200848) (lf 13355835527)) (node (lf 2751766537) (lf 136350381572160) (lf 6936741474914936373286) (lf 2751766537)) (node (lf 15772377291) (lf 8043735271623384268840) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621465828) (lf 9298167939321234718810) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892706439) (lf 3252619) (lf 7305676339897124077576) (lf 13892706439)) (node (lf 1071961176664260774) (lf 6420241635954756255760) (lf 9003056040948131495986) (lf 1071961176664260774)) (node (lf 64327403610195) (lf 9150539918246993887276) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 945860934504169484) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805747849) (lf 837759151358033948) (lf 7305757406889440149516) (lf 10805747849)) (node (lf 16577388711) (lf 8855401004873196158992) (lf 990902974870585418) (lf 16577388711)) (node (lf 67626072694859) (lf 117653516058676) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1044957720103157796) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564823) (lf 95668450885678) (lf 945837291514511380) (lf 1564823)) (node (lf 1564855) (lf 8855392004271011168284) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 981901273039798336) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 909832140706365500) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 945863686705791044) (lf 1204357)) (node (lf 417827) (lf 116561319460916) (lf 7453250307880231714852) (lf 417827)) (node (lf 6912925767) (lf 7600833269868454576168) (lf 6912925767) (lf 6912925767)) (node (lf 1925315) (lf 7896161339924160348238) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3260747) (lf 1044956072647655516) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 1135023667417153620) (lf 1044926379995103270) (lf 90068884532266470469812234)) (node (lf 61028197556239) (lf 7895990184446622285868) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925293) (lf 860280996443275272) (lf 1925293) (lf 1925293))) (node (node (lf 5570207763) (lf 3506559) (lf 891787498916200456) (lf 5570207763)) (node (lf 4362412049) (lf 9150368766067990708240) (lf 1098981670956695612) (lf 4362412049)) (node (lf 134705007206611) (lf 1008901980485484590) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 860290892853379092) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 33537050976269) (lf 819747502097350696) (lf 1098955282677694476) (lf 33537050976269)) (node (lf 138001260109979) (lf 774704901304713244) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555767837) (lf 1135024762163740724) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549853) (lf 1044940128051331110) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 1004413780866187334) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1008913531129298998) (lf 846766895268331556) (lf 1026915284114751620)) (node (lf 7047094343) (lf 9150368779262130241576) (lf 7047094343) (lf 7047094343)) (node (lf 2007269) (lf 9150666037728258162766) (lf 2007269) (lf 2007269))) (node (node (lf 86321394720907) (lf 3359067) (lf 630578720528236552) (lf 86321394720907)) (node (lf 33538124898341) (lf 1080987068958376032) (lf 8560181056392919564330) (lf 33538124898341)) (node (lf 62127843434513) (lf 7896026213243641315372) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 74773166751752) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931262867980292) (lf 837759150552727568) (lf 9003001974662858768392) (lf 10182836931262867980292)) (node (lf 837769598262853778) (lf 837748699823554576) (lf 945863679390908484) (lf 837769598262853778)) (node (lf 48934106587207) (lf 963865983540789294) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 1044940126843371540) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386137229) (lf 1116999921246863400) (lf 6936741465019331723284) (lf 103914386137229)) (node (lf 68723570860077) (lf 9297942725255005323292) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928797) (lf 8043735279319965663286) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105567) (lf 105014769680426) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 111057050468426) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 113260637044800) (lf 90165859713060) (lf 6715398561535624495238)) (node (lf 12101532535097922191368) (lf 963862685005905960) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16577781959) (lf 8265123247394833252438) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154255887) (lf 3309923) (lf 738665111048454152) (lf 3154255887)) (node (lf 12684992653) (lf 9297861653864642740240) (lf 7748524321546269409330) (lf 12684992653)) (node (lf 133604958691475) (lf 1116987273641459756) (lf 133604958691475) (lf 133604958691475)) (node (lf 17248952553) (lf 860285394758287372) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237139) (lf 1116982327450206224) (lf 9002749775282748817420) (lf 1237139)) (node (lf 11363716799950764785684) (lf 8265069165716397735952) (lf 108857557385286) (lf 11363716799950764785684)) (node (lf 5973401685) (lf 9298167915131978907694) (lf 5973401685) (lf 5973401685)) (node (lf 17249018089) (lf 1004411579561197604) (lf 17249018089) (lf 17249018089))) (node (node (lf 188431) (lf 1008913530458210348) (lf 7748515297854340235284) (lf 188431)) (node (lf 139100905906333) (lf 927827290380304412) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827031) (lf 8265105217603160948794) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 1004418177570586674) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 115461539430482) (lf 7305658333200028598407)) (node (lf 11342766245) (lf 954876383787122766) (lf 7453331373773036159014) (lf 11342766245)) (node (lf 14832722117) (lf 8043744278822639026216) (lf 14832722117) (lf 14832722117)) (node (lf 1117024664621465768) (lf 9150666047623862812768) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1140957193) (lf 3473785) (lf 9002812823478508863496) (lf 1140957193)) (node (lf 3154485289) (lf 7600833256674315042832) (lf 882808886963765308) (lf 3154485289)) (node (lf 51132995624981) (lf 8855401020266358947884) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 122604942458892) (lf 2007157) (lf 2007157))) (node (node (lf 87970997764232) (lf 954870333855924252) (lf 8560136003903971360780) (lf 87970997764232)) (node (lf 2039991) (lf 9150566924451595370512) (lf 120952453791824) (lf 2039991)) (node (lf 121510733439179) (lf 136347495432244) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 860280998456541222) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627507527822) (lf 963865988708352046) (lf 1098959680724205588) (lf 8191210140627507527822)) (node (lf 565315) (lf 8265105201110486532124) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1135023662652096576) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 1004418178241675324) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 107758515585092) (lf 1204359)) (node (lf 1466531) (lf 123156241842228) (lf 9002776810074652622884) (lf 1466531)) (node (lf 118211393151111) (lf 8264916056523206393896) (lf 118211393151111) (lf 118211393151111)) (node (lf 8929278100447367282850) (lf 9298113889528636407886) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3440975) (lf 1098999263142862940) (lf 11476885643)) (node (lf 102815948431499) (lf 1080981569252753494) (lf 6936777505910978658346) (lf 102815948431499)) (node (lf 113813078204559) (lf 9297942734051098345516) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072817) (lf 882810539452432392) (lf 2072817) (lf 2072817))) (node (node (lf 10134659219) (lf 734172510832263184) (lf 909801897425715208) (lf 10134659219)) (node (lf 11215908652483279650832) (lf 927820693310439440) (lf 1098981670956761148) (lf 11215908652483279650832)) (node (lf 134704470319253) (lf 6863008546213539004462) (lf 134704470319253) (lf 134704470319253)) (node (lf 1117027414004498644) (lf 1004410478975811604) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 85835946946058649289785356) (lf 107213658521640) (lf 7305649324896429572116) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 7895981168451274506268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788973043740) (lf 1080987063388209204) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345000124) (lf 860285396771553322) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 108858027212870) (lf 4630618117)) (node (lf 56628540203047) (lf 102265520652346) (lf 9002857874867945439268) (lf 56628540203047)) (node (lf 7047012361) (lf 92363272126504) (lf 7047012361) (lf 7047012361)) (node (lf 16443547813) (lf 9150548947436481200212) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246859) (lf 3277149) (lf 6567707497755597504520) (lf 10537246859)) (node (lf 3020201997) (lf 1117024662070427760) (lf 1098971775352045610) (lf 3020201997)) (node (lf 62128917192721) (lf 9297978762848117375020) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 1044909887320743944) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840616371454885892) (lf 927831143100301328) (lf 666609716033650700) (lf 83418980840616371454885892)) (node (lf 8929061901273685835922) (lf 8855274904083629555728) (lf 945863679793578052) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 1135002771931004974) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 1098959680724262932) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 94568939159596) (lf 801722102901522452) (lf 6936696433977169445004)) (node (lf 68723839311925) (lf 954848888547082268) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353237) (lf 8265123229802647207990) (lf 16980353237) (lf 16980353237)) (node (lf 2056415) (lf 1044940128319766570) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 1044957722653294666) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 117658683621440) (lf 945846087607533604) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 1116985074618204200) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 8855446079352376918102) (lf 1908841) (lf 1908841))) (node (node (lf 5301985295) (lf 3441009) (lf 6567788562548890320904) (lf 5301985295)) (node (lf 7449468971) (lf 756683906530738192) (lf 990889780731052082) (lf 7449468971)) (node (lf 8929206034056162730178) (lf 8265069181109560524844) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 1004406080392364044) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 756694358065217564) (lf 7231889365801174908940) (lf 12282159251)) (node (lf 11437260579116744491030) (lf 7896161305839299887120) (lf 945864779305205830) (lf 11437260579116744491030)) (node (lf 8120901719) (lf 100059853537332) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 122606553006116) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319055) (lf 1116999921515298860) (lf 9002893894868871446548) (lf 1319055)) (node (lf 1135011022429847708) (lf 1008892084880932892) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106390194929471084095537232) (lf 9298239979323086733370) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034753) (lf 1004423675128807474) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 1044950569250971730) (lf 92918464454791)) (node (lf 15637749927) (lf 1008919579315667022) (lf 9002857875967457067046) (lf 15637749927)) (node (lf 14832722061) (lf 8265123222106065813544) (lf 14832722061) (lf 14832722061)) (node (lf 1958123) (lf 105013293342740) (lf 1958123) (lf 1958123))) (node (node (lf 5436088337) (lf 3219847) (lf 846751502642413576) (lf 5436088337)) (node (lf 4362461225) (lf 8855211853688846254096) (lf 891816085681651772) (lf 4362461225)) (node (lf 51133264076869) (lf 8855419034664868462636) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867061) (lf 1044957718492545036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107389979) (lf 1008895937198424092) (lf 882782498684698636) (lf 6107389979)) (node (lf 33539064487979) (lf 9298167898639304491024) (lf 1098999263142838352) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 1008919572671742004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 882810541465698342) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346513) (lf 1008901984982138926) (lf 6936723459416915230756) (lf 4362346513)) (node (lf 1614019) (lf 9150566931048665137180) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1117010363385823296) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 1004423675799896124) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3260685) (lf 891820491177246788) (lf 548869)) (node (lf 15100813469) (lf 1116999921649516590) (lf 747687704002871332) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 9298239962830412316700) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 1135026961187029056) (lf 1876163) (lf 1876163))) (node (node (lf 11342585993) (lf 3342661) (lf 120952655151192) (lf 11342585993)) (node (lf 15637749897) (lf 963886881576763476) (lf 8560181054193896308774) (lf 15637749897)) (node (lf 1810573) (lf 9298239969427482083368) (lf 1810573) (lf 1810573)) (node (lf 16846250187) (lf 860264503768612872) (lf 16846250187) (lf 16846250187))) (node (node (lf 720655664502898824) (lf 3473789) (lf 882780299124572168) (lf 720655664502898824)) (node (lf 7583686673) (lf 6862972500923845558288) (lf 7748542341442337062972) (lf 7583686673)) (node (lf 64327403610133) (lf 9150666019036560490540) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434528969722038816768052) (lf 1004392886789505044) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12550627475) (lf 1134996726765027356) (lf 945832893065330700) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 6420223628153316507676) (lf 9003002015344788996178) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 981901273039798324) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599005) (lf 122606687223846) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1004423676336767044) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 138551552344116) (lf 7748434241857140441124) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 6862972514117985091624) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 9298122896727891165262) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3277139) (lf 5460866824533992112136) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 1008926174237950042) (lf 8560136020396645777450) (lf 8633859947400709554314)) (node (lf 1071978770998018190) (lf 954857684640104492) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1876141) (lf 1004411577682149384) (lf 1876141) (lf 1876141))) (node (node (lf 14161207443) (lf 878296495001272336) (lf 1098953083654373384) (lf 14161207443)) (node (lf 63225878470707) (lf 1080943082922737680) (lf 7748524331441874059332) (lf 63225878470707)) (node (lf 1098999269653364932) (lf 7822257252446690033710) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147447) (lf 945860935041040404) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 963862685005930536) (lf 9002749779680795328532) (lf 86322065875085)) (node (lf 35738222026797) (lf 9297933718055750565916) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766869) (lf 1135043453861691444) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 1004410480452206634) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 1044957722384859206) (lf 10000343173)) (node (lf 96218610196615) (lf 981891933633462330) (lf 9002893903664964468772) (lf 96218610196615)) (node (lf 5973254153) (lf 1116985074618105896) (lf 5973254153) (lf 5973254153)) (node (lf 6912794663) (lf 9298140914424935563348) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537279629) (lf 3473761) (lf 9002677715489687502856) (lf 10537279629)) (node (lf 11611234469) (lf 6346382602065745772560) (lf 8560136024794692288562) (lf 11611234469)) (node (lf 102158438002440724053245970) (lf 9297996777246626889772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 1004384090159480844) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537312389) (lf 963877532305375248) (lf 6567779557548658819084) (lf 10537312389)) (node (lf 64324987412517) (lf 1008885487811166224) (lf 1098986069003272260) (lf 64324987412517)) (node (lf 118211661586583) (lf 8043735274921919152174) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 860285396368900132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8117414157133615890572) (lf 94568939257900) (lf 7453331363877431509012) (lf 8117414157133615890572)) (node (lf 68723570810925) (lf 1134992876326256668) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 1080966172667019322) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 846774592856358962) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 12818514000) (lf 11208302727)) (node (lf 2751782921) (lf 123158389325888) (lf 8560280132286187012132) (lf 2751782921)) (node (lf 14698537163) (lf 8855364989270316662824) (lf 14698537163) (lf 14698537163)) (node (lf 132506789404841) (lf 9298276023513268551766) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222795) (lf 3277173) (lf 8560036922513145774088) (lf 11745222795)) (node (lf 131403384971407) (lf 8855193839290336739344) (lf 1098976173398622258) (lf 131403384971407)) (node (lf 1744981) (lf 8043735273822407524396) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 909832137485139980) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659209) (lf 89620667072540) (lf 9002776796880513089548) (lf 10134659209)) (node (lf 12282388631) (lf 9298113855443775946768) (lf 1098987168514900038) (lf 12282388631)) (node (lf 51133398278219) (lf 1135009369000722484) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 990896932388569124) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564827) (lf 819750800632234030) (lf 81369766690836) (lf 1564827)) (node (lf 516151) (lf 8855364982673246896156) (lf 516151) (lf 516151)) (node (lf 141302345474209) (lf 1080977167783411776) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050865) (lf 882810542942093372) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 1004413780731969604) (lf 77978150488493595035746308)) (node (lf 303139) (lf 10939269172) (lf 6936741473815424745508) (lf 303139)) (node (lf 1630279) (lf 6715389554328785485864) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1117024657037197376) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3490121) (lf 134153237332056) (lf 5033271307)) (node (lf 90067113590792198824411146) (lf 1008922877850550356) (lf 945847187119161382) (lf 90067113590792198824411146)) (node (lf 61028331806791) (lf 783720897457799212) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974507) (lf 1004392885984198664) (lf 1974507) (lf 1974507))) (node (node (lf 87970662154376) (lf 3383707) (lf 9002893888271801679880) (lf 87970662154376)) (node (lf 4362444817) (lf 7895990169053459496976) (lf 103359999246396) (lf 4362444817)) (node (lf 64327135043605) (lf 95661807009838) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 1004396185324437524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698373275) (lf 783718705078321192) (lf 1098955282677628940) (lf 14698373275)) (node (lf 103916399583387) (lf 8043537106642709839900) (lf 9003056064037875679324) (lf 103916399583387)) (node (lf 51133398294557) (lf 981902372551442484) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050845) (lf 122606687289382) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1098986074036666436) (lf 1089541)) (node (lf 1026915284316102818) (lf 954870335600754742) (lf 9002812838871671652388) (lf 1026915284316102818)) (node (lf 7047012421) (lf 7895990182247599030312) (lf 7047012421) (lf 7047012421)) (node (lf 16443580645) (lf 8855446074954330406990) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997286160605194) (lf 3424599) (lf 7231754255613330292744) (lf 9887652997286160605194)) (node (lf 3020251173) (lf 1117012567442522202) (lf 882798991359115306) (lf 3020251173)) (node (lf 5436465169) (lf 1135001672419278892) (lf 5436465169) (lf 5436465169)) (node (lf 7584211023) (lf 122604673957896) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 107212047810576) (lf 990866690986934280) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 7896026197850478526480) (lf 9002902928456405270596) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 9297996778346138517550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 122605479329812) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914654638229) (lf 1008913530189774888) (lf 747678907909849108) (lf 103914654638229)) (node (lf 33539064504349) (lf 783712101364776988) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 1008906378532094006) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 1004413778987139114) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 122609103142986) (lf 11074117765)) (node (lf 100617059360903) (lf 1116999922454822970) (lf 8560181053094384680996) (lf 100617059360903)) (node (lf 7047094281) (lf 8855274917277769089064) (lf 7047094281) (lf 7047094281)) (node (lf 15638257831) (lf 9150666041026793046100) (lf 15638257831) (lf 15638257831))) (node (node (lf 11611119757) (lf 3162467) (lf 6936714436824497684488) (lf 11611119757)) (node (lf 103915460010125) (lf 7822122127965194256400) (lf 882803389405626418) (lf 103915460010125)) (node (lf 118211795902611) (lf 981879282807078956) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584161873) (lf 1004393985764278284) (lf 7584161873) (lf 7584161873))) (node (node (lf 954848892909928580) (lf 1008913528579162128) (lf 738667310071709708) (lf 954848892909928580)) (node (lf 64325524299797) (lf 7822347307946563190800) (lf 909835982286176326) (lf 64325524299797)) (node (lf 1108007568553853078) (lf 8265123225404600696878) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130793) (lf 882810541331480612) (lf 16712130793) (lf 16712130793))) (node (node (lf 778273) (lf 963877534184423468) (lf 8117414150532183326740) (lf 778273)) (node (lf 103916399599773) (lf 8043618171436002656284) (lf 103916399599773) (lf 103916399599773)) (node (lf 778319) (lf 8265096210403906191418) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 1004411580500721714) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 127556167467088) (lf 11208417415)) (node (lf 7046766629) (lf 136352529055808) (lf 6936777503711955402790) (lf 7046766629)) (node (lf 14698504331) (lf 8265096200508301541416) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579048063144) (lf 9150666044325327929434) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13892968591) (lf 3375481) (lf 765686708812726280) (lf 13892968591)) (node (lf 1071961176664260750) (lf 774698304234946576) (lf 7305793462074738245692) (lf 1071961176664260750)) (node (lf 48933972369429) (lf 9298113870836938735660) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315699) (lf 1004418175020449804) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319061) (lf 89620667170844) (lf 7453331359479384997900) (lf 1319061)) (node (lf 9076653868811560468630) (lf 9150548910053085855760) (lf 1098989367538090058) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 119852807749684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 1098983323445657636) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826967) (lf 107214061174830) (lf 9002956945263654748180) (lf 1826967)) (node (lf 1564847) (lf 9150539909450900865052) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 1008922871206674496) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 1004413780195098684) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 945863680263340100) (lf 1335429)) (node (lf 1351843) (lf 117660831105076) (lf 765702101975515172) (lf 1351843)) (node (lf 5839052807) (lf 7822194198753371848744) (lf 5839052807) (lf 5839052807)) (node (lf 1925283) (lf 8043735292514105196622) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3293515) (lf 1044956066809110620) (lf 11476770955)) (node (lf 102816082665643) (lf 981902379597906006) (lf 1098969576328855590) (lf 102816082665643)) (node (lf 100949364644900102929465358) (lf 8264925065921484406828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517093) (lf 1004396184519131144) (lf 16980517093) (lf 16980517093))) (node (node (lf 5570224147) (lf 3539327) (lf 8117459179931387346952) (lf 5570224147)) (node (lf 7583834153) (lf 9297942718657935556624) (lf 9002956967253887303740) (lf 7583834153)) (node (lf 121510330785941) (lf 1080959575597154350) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 846758100181942292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51129237020685) (lf 878301994170105896) (lf 6567779561946705330196) (lf 51129237020685)) (node (lf 138001260044443) (lf 6715389547731715719196) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057693) (lf 1008926169741606964) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549821) (lf 1044957720237375526) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 108864469598278) (lf 4630585349)) (node (lf 1368103) (lf 1080963977066709046) (lf 846766895805202468) (lf 1368103)) (node (lf 5436399625) (lf 9297942731852075089960) (lf 5436399625) (lf 5436399625)) (node (lf 1876165) (lf 9298239990318203011150) (lf 1876165) (lf 1876165))) (node (node (lf 95117487743115) (lf 3391835) (lf 8117197971152999383048) (lf 95117487743115)) (node (lf 24741897609229) (lf 1117015863829921888) (lf 93464394596394) (lf 24741897609229)) (node (lf 7584096337) (lf 8264961094718503436332) (lf 7584096337) (lf 7584096337)) (node (lf 16175194347) (lf 122604674023432) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981046450943836164) (lf 878304191582781456) (lf 9003056017858387312648) (lf 10182981046450943836164)) (node (lf 1089973376620322978) (lf 7822257235954015617040) (lf 107758045757508) (lf 1089973376620322978)) (node (lf 65426915254355) (lf 1008901980485582894) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781975) (lf 1044916484390510612) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 1134999476013858856) (lf 6936777493816350752788) (lf 121506572181645)) (node (lf 68723570860061) (lf 819740897712701468) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 8265096208204882935862) (lf 16980386013) (lf 16980386013)) (node (lf 2105535) (lf 122606955724842) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 122609103208522) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 113262784528448) (lf 990882084149657636) (lf 8486322024707362447522)) (node (lf 12101532535098593296392) (lf 981877083783823400) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16577781927) (lf 8855419057754612645974) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301739535) (lf 3342691) (lf 738665111585325064) (lf 5301739535)) (node (lf 846771849111306380) (lf 6346436645261274316816) (lf 8560181060790966075442) (lf 846771849111306380)) (node (lf 133605361377491) (lf 1135001672419377196) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541480) (lf 1004400582834143244) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1237127) (lf 1116999919636250640) (lf 6936723446222775697420) (lf 1237127)) (node (lf 1499191) (lf 8855364976076177129488) (lf 990900775847329862) (lf 1499191)) (node (lf 66526426882133) (lf 9150666020136072118318) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284712) (lf 909832139095752740) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86441664369572614215221262) (lf 1080958479508570156) (lf 882786896731209748) (lf 86441664369572614215221262)) (node (lf 103916332482716) (lf 954848888547180572) (lf 103916332482716) (lf 103916332482716)) (node (lf 1827023) (lf 8265123232001670463546) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 105015306551346) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122313) (lf 3473729) (lf 115455096979538) (lf 1122313)) (node (lf 92919941079177) (lf 963883583041880142) (lf 846767994779959334) (lf 92919941079177)) (node (lf 1663173) (lf 8265105207707556298792) (lf 1663173) (lf 1663173)) (node (lf 1117024664621449384) (lf 9298240000213807661152) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 44531361882121) (lf 3506553) (lf 7231970428395444469768) (lf 44531361882121)) (node (lf 4362461229) (lf 7822194185559232315408) (lf 8560172059089269456956) (lf 4362461229)) (node (lf 64327135158341) (lf 9150548925446248644652) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 990868890211549196) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 963877533110681628) (lf 9002857861673805905932) (lf 1269787)) (node (lf 2039977) (lf 9298140877041540218896) (lf 127550328864848) (lf 2039977)) (node (lf 138003542139091) (lf 138546787123252) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 860285396503117862) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214830097) (lf 963877534318641198) (lf 8560280123490093989908) (lf 2214830097)) (node (lf 581699) (lf 9150548916650155622428) (lf 581699) (lf 581699)) (node (lf 942181) (lf 981902372551442496) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 105015977639996) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 122608700555332) (lf 1335431)) (node (lf 1351717) (lf 123158389325876) (lf 6936777502612443775012) (lf 1351717)) (node (lf 127007486173319) (lf 8855211866882985787432) (lf 127007486173319) (lf 127007486173319)) (node (lf 1876069) (lf 8043744299713359953998) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3457359) (lf 1099000919389798492) (lf 13624369291)) (node (lf 129205167038635) (lf 1080981571400237142) (lf 7231970447087142141994) (lf 129205167038635)) (node (lf 131405532684431) (lf 819749693805723692) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980517037) (lf 882780300131205128) (lf 16980517037) (lf 16980517037))) (node (node (lf 10403094675) (lf 878287698908119056) (lf 945830694042075144) (lf 10403094675)) (node (lf 11216124825265393434640) (lf 954842291477315600) (lf 8560280145480326545468) (lf 11216124825265393434640)) (node (lf 134705007206597) (lf 819750793988456494) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980628) (lf 1004411578487455764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663781805736280084) (lf 927848736896958504) (lf 738671708118220820) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 8043555121041219354652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 1117015860944044084) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056891) (lf 1004400584847409194) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 122608834773062) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 107214866481210) (lf 7305793448880598712356) (lf 88858040197222780681601030)) (node (lf 5973352517) (lf 927833887449972776) (lf 5973352517) (lf 5973352517)) (node (lf 15369543845) (lf 9298122900026426048596) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720901) (lf 3318163) (lf 6936642379230459625480) (lf 86321394720901)) (node (lf 4094009357) (lf 1135039058432458864) (lf 9003001993354556440618) (lf 4094009357)) (node (lf 1728595) (lf 837764092986343468) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 1044957718224109576) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981059645553156100) (lf 927848735286345744) (lf 666609716570521612) (lf 10182981059645553156100)) (node (lf 33538661834789) (lf 927820693310537744) (lf 8117513256112264724548) (lf 33538661834789)) (node (lf 47834326425623) (lf 8265069182209072152622) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 1099000914557960212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117288054694580748428) (lf 819749701120606252) (lf 801722103438393364) (lf 8117288054694580748428)) (node (lf 35738221912093) (lf 981870486713958428) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832803997) (lf 954865381221597242) (lf 14832803997) (lf 14832803997)) (node (lf 2056383) (lf 1044957720505810986) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 1098989367538212938) (lf 4764803079)) (node (lf 1384489) (lf 117660831105088) (lf 8560235096289913225252) (lf 1384489)) (node (lf 58829979607051) (lf 1134999473396121640) (lf 58829979607051) (lf 58829979607051)) (node (lf 8121098345) (lf 9150593984532266614870) (lf 8121098345) (lf 8121098345))) (node (node (lf 9731956875) (lf 3457393) (lf 6936723444023752441864) (lf 9731956875)) (node (lf 3154436111) (lf 7600815242275805528080) (lf 1098976173398556722) (lf 3154436111)) (node (lf 8043744303020015894674) (lf 8855364991469339918380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7718199347) (lf 882810539720867852) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 878294296783290396) (lf 7305676342096147333132) (lf 14429642899)) (node (lf 11437512784544503578662) (lf 8043735258429244735504) (lf 8560235114981610897478) (lf 11437512784544503578662)) (node (lf 6510288981) (lf 1135007169977434164) (lf 6510288981) (lf 6510288981)) (node (lf 8255135803) (lf 945860936114782244) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564833) (lf 1135001675037114412) (lf 891794095985967124) (lf 1564833)) (node (lf 1135011022429847708) (lf 1080949679992602652) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106389051217826615441096736) (lf 954876376337989696) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657969249) (lf 1044940128856637490) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11342520455) (lf 3178821) (lf 1044957723190165586) (lf 11342520455)) (node (lf 128104447402121) (lf 1080977171206242382) (lf 7748515307749944885286) (lf 128104447402121)) (node (lf 1663117) (lf 8855419032465845207080) (lf 1663117) (lf 1663117)) (node (lf 2056427) (lf 122608163479612) (lf 2056427) (lf 2056427))) (node (node (lf 82209907356971112272592904) (lf 3375485) (lf 8117414143935113560072) (lf 82209907356971112272592904)) (node (lf 3154452497) (lf 9150359758868735950864) (lf 891816086218522684) (lf 3154452497)) (node (lf 64327672078421) (lf 9298140892434703007788) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305913909) (lf 1098983321835044876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 8560172032700990390284) (lf 10537361555)) (node (lf 32439015923739) (lf 9150666003643397701648) (lf 1099005860212703312) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 1080977167783411764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227422780) (lf 1004410480183771174) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6509830161) (lf 1008913530592428078) (lf 7231871364596804927524) (lf 6509830161)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1135024762163740736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 1044940129527726140) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p38944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9610d82a48af7174c2bd4473880211ca390c21d0e41128e2eb84a28943175c25044a78bae129a1b7c3ed06dd137620184dc87430fac1d0439b87d60e6a1ccc3eb0731096e10c825a84af086412b425d84320972154c21b05510cd610e83348673087419c44e58806139226fc40309bd095610c8254884f0ffc21345518baa15422a7c5d50a9d15362ea854c867b087419e4337843a0cda19dc21d06750aae10d82aa88530ffc214442587fe1092210c3ff0841108e1ff842289c7100c27145498baa15222a5c5d50a95160e2e985828aff174c2bf457d8ba615f22c0c5d30b0117ae2e885ea8bd317442f445ef8ba217baa49c3ff292551b631c946ca8c7100ca31544f8436513aa56c63d282150d610b9434a7b717549ed53f1843a4fc29e6c219279952ae35e86d6a9530434a53c06b04b10bbe12a825b0ca60bba413c82703ad5296317866f2947183438c54a190be22ce46588b290bb23cc42e549f80d607d2a4ed3c706514a169428706a93708240865499830606f2942c88511d146ae8d59284a92f205447454958d1a1a5c30e549380e61964214549181d6039c016548f8c1e008412c527f8b921f8c2f051d586160c345a451ada35a13b4283850323a946b68d684fb09ee475a8d6d1ed0a1e4cf2270c40309c146ae8d591ad0a1e49fa8d5c4fb09ee46aaa46c3ef01c64f4aa45c1f9075205e40cf5489831a037c0fa48ad8fb61734a4184c1116a22dc4878903118222b4a1081cb0a81521e3168672a90b07ec466819f104721f4411548382fa1d7c260856ea9031d9c1cd45e58b921792206c04b081951fe3278672a8fb1ae435b861ca8f717243ed94210e8251e646288f191e623c2a3bc5c903f616542f04e039be237ec2608e02a85318fca145475a3ba4d1c2779340a8e747e49a484f9270d138637884e0a8e3100c1fe852ca527060405d81bca50b46cc94984f9250951be79f908309f240ca97cd1d3262e13e497c44e1825a1382a36c04f05a608c21cec3eb0739211e4378846a8d7080c0f181c0a8d3048c2715467a8c25196033825aa8c7174c2ea84dca8c3195c32987cc86530854194545f860e34eaa2ec76707394fde3f393f6a8b7100c270545987fe19342125457a65e4ccc246933aa8ab08643278256873f0fac1cf545387d61d9c1cf54518306070aa27c68b01420aa2a26c7d10dfa1df2a25c205018a042a178c3ef05e108d610b863d0469510ea219444851f084c046828ea8930bb4a23c6c50d821872a22c213011a0a52a21c83f100551063e9877ca87f056c2a6543d87d61b8c37383a0908b0fe433d8845287150ee0ec81e302e950e61098091052950de10b82cf2859221645f8884a86b18fc02b8232a867045401f835109f64f74a18d3d50275205645f8814a85f013c116542d809e08d2a15c6350f2e1c629f7c3f5032e4f8c9f78887102f21bc40b542980ae08c2a13c60b0c1a1dca9d7c659275d5096099819ea84718b43278760a84315842f044a58ba20394252541f81c6042aa0ec7d707e1506e2e487df097a178aa0cc83f1059505e3b087e50f9950561ff85d70baa10a29ffc20d27fd504e3a787550f9921360488292821f23ec4264109821e07740845411842e014c119540f86020c5c584540d84120394083540b825a13921b0c3e706c150263198230a80f0d949d75405809e08c2a01c1df03e2041aa00c90310351d863b187610c394ffe071810c8463085c1184259843209629d7c219275d4ff631787530cdd4f162eb80ef27894fee43c88c9919623229fcc75f02fa0e129fbc6b70f9917b62e885b50bd94fd62e983eb0ee21f329f9c7130f394fc6378812d0671071e370861d0e5a1c720e2c1c503b2071a9f7c3490a1e044c09e53ed8c4a08a29f5c09d0c22183c30582ab030e00b2400c82f11fa20029f4c7670f994f9e13782af27451ff644287fd106a4f9613793a2844f065c058416d807a084c15b862b044d059e0b6816703e94f8e31380410a1e101a9f0c6d50da61f329efc4fb022a04f29eec62906a208aa9edc73b02ca15329ecc1fb03ae1784412890f11814f5e09e93d59066204e46c8812a7a71af417853d18eca15fa9e7c633045d17c62e885f0a79b193c13e836b00de096a9e5c16f279305a40fa411d823e04740fa53c7909a23ec47253c58d8e12929e1c3ef05dd4f062eb86c709514eae10e93aa914f175c252489191f6224241fc8fb107d225e0ad81f48ff31fe4453484f8c7e4ee241dc83b11fa213a422c463112e21129dfc8fd10750bae1f782ea912f1ff444b53bd907623f4420483991f620e29ddc3fd0819210e4768842a773085c11a53b7918e2036470880c82c3057c0b1802c82bb05840ae802ca76b055c0aa802ca7671d940c2857ea76318b436b53af80e6096a9d6c863121e23fa390c121067101f603e808300591c6e39086050e354eae09086e706714ea60ed81e303854e9e10c80210c1e09729d2c44b25ed4e8e1078226a7430864306832f04b94e7e3db87af03060e729cdd39b14d624ec18389eea7374e6c501830312a54e76090802d0c320cea583c30506362c1a9cdc305063624aa9ccc06b00de07d29cbc30506362c529cad3950ac2155c72a53959cd6154c72c5393809a053a853d393214e00c401a9138a14f4e4c85d803b214d4e4e0198039007e42a29c8c20107e1) (ReplayFast.packedGroup 6 0x547ea5b80c90d42547c6d150e3a24a435413290e2aae7121c2f75571916e230aa5bcb291aea52dc1878cac8b771fa42dd54b79aea2ca418d94b6aadf18cc1419410aadb05fc0c0802caad7061c0fa556982b6153aa8fcd75062e0c14a8f8c46aacf01ec01654538306514aab2c7330f99558e35a8496aac31dac1ce955f8dd61f32aaec0530469556e02993b8aab321e446485e4aaaf1fcc416822aaaab0f0caa9940110e623eaaa9c17907520682a41c3b7290555462cb87d50bc5553e14b87af0f660e7c0f29510aa9b1eec1cf438782f21d741c3553d9b3e1fbc2f755238d060a92a67c6bd01c61b5ca9e810ca983533ca9194c1018e549aaa5c63b2775552615e9160912f175444b55479b3e55163f79466aa87239c4395541911a231aa91cb291aea0c3ca918cacaa7f051c0a0802caa7b09fc9e9553b851a0e1aa9cc4d3005954de4578542aa6b0614a75552d899650fa0a6c0cd029a06faa8cc7e90b6e532aa67d52d299e546465683111ae954ce17582f10d820aa2a98c31b1ae9548641b8886a9ef1f9ca7b5519aa5a1a7ca8c550981925422a8cd5192a42368aa97c0dd093154666d195191ae954b6a9183e0aa571dc42c155298d361872060c0c1016e00b2a93c0870211548ea9194b6aa4b1564208872902a6150aa41c75d0b2e1f54a4155239aea0c6c5949521819235d418d8b2929820c14a8fcd1901c65476043951b84120412a8cc31b1651545e00a8338aa2b1dac0c383330741544e0719511852e4f0aa87c18f0b0154363bf950b9046242aa84c10b01ca12b46c054c981ca0432a60d4c9298235d4623950786120bf418a8cad1a322ca4071944aaa0b0774a81c1eb02e95406104810aa9ff019c12c54fd8d760394085847f114d53eea4185e2a9f3193c12c54f78b6e17a22ddc2070b7617baa7ac5b70bdd53ce3508caca9671aec07286d7276252cc25354f18c7208baa77c1850b0153b60f281068ae31d6c2b854eb88ce1602a74c7970a61539e06794e5840605240df54e3818e0814a6c54e188d6028aa6fc18f0ee21602a6ec0e30192042aa6dc38705164f0aa6cc0e50215535e07193c2a9ab012411954d381c652faa68d3fb0bc5532662394c9299f1a746d154cd8d5e104424c54cb841a17baa11c0492845532618b8d74a98f104422b54678406519aa62c065011153066ba83e129820f6aa61c17b0eb613042b754c1988e0c5c18a82fd1b462ca468c80e3052e52fe35e93c2a97b1b1c9e154bb809218e411954b98c9e5192a5bc6a11b4552d631894b38c9a19caa58c75d0efd207e167942e901b203440f54af8ff2220aa44c75b0add520e3bf947b91ce230aa3ac0c7037d519e2dc85eea89322144145433908e20aaa11c6330465508646988c080cb018c03281f4a83b075c46b540f8d76129a9fbc8d90bfd4fce05e802ca7df012411653ed8d7a0bb29f3c12d0de20cea9eec011003a053a9ecc5c927b10bbe10c82ee915b1c94456539d8ac251ea9c8c3ef2891475610c9466922f46b4a3a49158fb65082489c21d2739244618491d4921f174ca4449038b96520a3b1c76327ed2116048884492030c64a0748fd8432508a47dc3e3283923ce107943291db01049f7484d8cf62132470c03f27b9232e10793ec917f1f949f948b98c4a4f9a111c20f04450a461098290852b084c14a429384260a4a2f1c5c90bc50d8e1f383628483084412042438422090a11fc211047d118e1fc846286bf0f9c1af435d87ce0d721c1c3e5070508a61078228844b083c112422b841e08aa195c215065521f61f1939087e30f8c1f8440787ea101a263c3fb098d13161fd84c48ae3172c2b844978b9e125a412c87d104921ee43e887a90d721f4435486190fa21820ebc8cb03ad208646588209143232c450488f919622e2437c8cb111d003e437800e906f21bc41b480b90de202a3fdc8bf0ff5202645f880891bf238446f489f91c2227a446c8e1111922a647988a890af23cc42b48af91e622ba445c8f31115239e4818900916f240c45b48659206219242ac90310a9234e48788d28fff243c3ff48b5921e22d2455c90f1155226e487889a90c7243c4314859921e216246cc8d911cd22f646c88bc90db2364436489391da224a425c8ed109520164768804909323f442448cf91f6233a3f9c8fb0fe5228e47d88a28f5b245c3d6490d92221eb246bc9150f59235648987ac91a724343d645ff91a617fa468c8d10bfd233e46785fe9057235c2ff482991aa17fa0ebc82903ad209641581d68fff20940eb400f8ffe003a3fdc7fb001d1fde3fb800e8feb1fd400747f38fe6003a40dc1fb0b92178c4618903103605e40cf89010eba1df4460890f10c60d241c2c3e507090e1e1f283868ae7172c2b9456f8b9615ba2a0c5cd0a81150e2e685428933173c24c446187f21182232c3f908c913261fd84c88bc317242f045dd8b9217722efc5c90bbd49fe100927ea9030faca40440d87fa10329e8c5d327a1519610c9464a87f1754a1f545d87d65172a34c40328d1501e32c9406a85b085ca16542f842e50baa0dc1ff283550e633d9438a8171bc4a0553e387ea4f8a2f6c2070bd94fe61f293f8a79f085c9e753d387de4f4a9d9c5af27650bb61f782ec85e70fbc1794233842e08ca116c217045908be10b822e8953175c25442a384360a8a153c21b054d)) (q (ReplayFast.packedGroup 6 0x1e647c856319f2a1c141bb80fd0e7e3e32b17c40d1f1a18ec39f8f98ac5b1934213562b8c76547ab14c70504be0fac1f68337066a4fc4ac586e702223e247848f9909f60d4401f8629286208a2b13c22b2c471c1c46c8832ac3b0fac1f68337066a181400a8232ac271494b07c055277523a630694868e0b5874b098f411f1a1c140b88f092c4623a431286292c1d588e27385050a0e3df47cc960d8c761032474c70502e23c24b1096131e8200fcb0e873d2c1a04ec4098815106623a411496231eee589c7cc86dd0e0d589eb098f412c3a1d4c1378f94ac4b1e5c1ec562387d60fb419b86d90dce1c1c7cc562187d60fb40888113066a3dda382d6131e823a4413683ed07d6077c0f681752b163ddcb0e8e912c423e543a98f990dba584c7a08629006a3e3439e960d187630f4114883311b21c1c38284ff0eea0eac7c88f7b03720f6ab10c4511f195856318840ca8d31b94a345613ac2a584ab0fc1ed03be05d2b09d61d0f6e1f14b0d875703da077c3199612ac3b0fb41bc561b87da014c11986332c330de4b0bc7b70f8a1d5ab06c7b707da1f14b068f772c2e3d04b0a8f9906923c24a0883790c661d5ab0bd60d1eee0fb41a283471e123e641bc81710ea63e3474884511f2958560f681df295a18f4b09c233009205d2b08c0490c7a08cab06c3eb07da5832b07cf950ea63e62b06c337066a562c30286e7002a3c241198f9906a23d02b05c3ed07de58260338254ac0f0ef447d560587ca1d74469558f83ba0794ac756038756054c394832306c223ec42c8870abff183421295feac03086c10c82ecabff136c2a8555f8dde557a1afc72706460d7a68cc02d29223462afec03f044557ee3f794caabf3082c0ad85ef0f62153aafbc7250aba1d02afac20d2be71fbc2f855f1901e04eaaf7c1e30b05558e06e9562abdb056c0ba48b18b121d6c3ea81fb2aa20f24ac2489f818e08140e147a381ae22c4455889f118212643d195d4abd7063c3b8857eab0f1f54ac355e981be038401655e78b6a57963f695d8abc706040bf95678102559aaf0c20b29eb1fa4a7a55df82f21d741c255dd8e720dbaaedc7d50b12178aaecc2070bdd35d63f68d74abaf1f8caeac1ff09721792ae9c72902a60d8a1c3c3cb051a0e1aae8c5970341573e42e8866ab9b20dc41555cb8b2e36061db8d80ab9312dc2558be6ab8f197c640513f8332066c89f55c58e4a56ec47b88c9116617940e58540ab87570467f858b174d57062c48597173d399e2b285591cb2162473355bf82ca1542adec75b29f556ee3928744824f04ac09381f4a8a3070ca288181055156e61f5818303e956de0c1839eab6b06142368580ab671ebc3b5876f27621872ad7c14902e9538e2df814d028a00b271ac5bb29c638d4ad784ad1c6156be25b8e358b761a7473a84ab1c692d665ac8e7516fe12cc71a4b5996b212f425a8e3096b32dec2588b58a9c7538cad755b18d8e03bc25355af8d3a16ecad78b7b096e2dfaad7c4bb097239d2a70c18101d25382a9bc1532a6d56b604b95ab8d060a9aa29c2a70136025c0854e0b87a6514a6f4ce0b095637a26a1c4ab1a8556a60c1945caa1f1b9c38e4677aa12063ca87839e8ceb19d43008676ab4f054c39481d710be0d82ad2c143029600b2ad1c04501a15686265854cab2b56540c48334ab3f18d438c553d8d8e54f2acec2eb03d60dbaacad3f12b2a0cdaacdc605286d566634482a8ab2f1d6c3bf4d9f9b3e067aacac6ef0afd564e44f88c6ab23033c1e79450828b05fc0a281beab1f033c0de558d86464fe2ac1c1532b05562e0908334ab1305942a755878bc25616a3d877cab0717341f2872906460d84ac0c8610f5953ee3ea94faaaff52441785531aa62132c3dc857eaaab100c200857caa8f033c0a481c4aa7b03bc17853f38b7e078c0ab815529ca05349f955378e520d82a98c4cb0afa15342378160aa1b4f14a278bc4aa1311bc0c68580a97b119ca5e54f3aa6e2272a75c18903e952f63d787b3296f1604a0fc1e5114d369e380813323d5368ea8581a09b3f20844344d8182f21d74a8681a09aeb16c42f74d65809a034240dc5971035346614c93c2995b07942c04c478cb201cc2134bc581de52f2594c0ad1016221a07ecbc501fa08245944bc581fa2ca46ba8bc5019232b417b83091a3253cc6234bc581fa2ca45e28da31aea042c07186a11a320bdc6564bc581fa2ca4a0f8d75062232b4a758d9f041a542207ec0fd2a62368ca5b954681fb54c46d180fd1b4e35d4187869f195903f6a988da301fa3594a5b953c81fb03f45e24d65a96e082c6cf40fd8b0a54c46d1941f01f203f4abf8d810d7635d41878303195a346407795112aaa3592abfc4af283d55861f59560aafb51ec2f0550783ca0432a75c4b7283d53063b294ea8a73223c0bd875b03ae14e42b754b78972507ea5b94c1040a35d4a838c47283e031465682f71a3253ce07180870219507ea608d75296e0814a0f8d19060a0bdca798da2aa3f14949dd54cf81be042aa60d4b7298235d4a8f8cad05ee0c241888d19188e368c3f38209299d55ee31e822eaa1f0a9c151868b2a1d55e6116822f0026180c15354c19b4e2f14a5b94c12af2547c65683cb2622165c6cf94cb1aea1fbc1888da2aaf32f14a5b94c12a3e32b41e58487021245c415e92352aef0124abac6392771) (q (ReplayFast.packedGroup 6 0x10f474a4fad9ef61014b4e8be69ef73aa438296511ef63aa43829651088210bc81b4f5b8e0a3aa45f380432ca23d6c7bdd007086a40427adc7051d522f9c01d9651090a3b8c21a8ee89d531c14b3a969f1d523aea7a9c0f51ef64e8a754d69f0e0a5944821843720dd2f9e5f3969f0e0a59447548f6b1ea63eb42178f5a9f5b2f9c75487052ca23d4cb4f8f6b0f9207c43db81df1d9200f4b508f4e9d531c14b448fad1d525956b2a803700623b7ab2ace9d007a3a1a754c7052d125a7cb2887c90f6e11dca0186d71d523aec7518e869d535a7c382965100623aa27d6c4850e0a5a24b4f8fad006e5a4475d4fad8e0a5a24b4f96511d3a401c21e902897cf5a7c382967717ce3d6c242968b20513d6e2428f4e9d5b0be41878d3897cf59dcb4f87052ca21f240f881df03ce3ab47d68f6b1ea63d147a78ec92cd2593424084a91eae0b2c3508f671eb612347a581c30d9e066c5f34fadad3e1c14b2887c903e21edc0ef96892d1a04147d28fbd1d2a3ea476880f508ee129c7d886d72caa3eb2756d6772d3e1c14b2896a32d123ab481490431d763bec23b80f505660234837905b2cd6123433d96a5900622442314ead8e0a5a240f881df020a5a7cb2887c90f6e3ab423b86d72d4a3a8c21e844f206d5a96743843d1dc53ab6b4587049d533ba407d96569d4707c43e484a71d463ab475486cf01f212345ab56a3acee5a7c38296510f9207c43db81df1ed63d4c7a78ec92d4311dc2538f5b1eae1234b3ec6d702161b3c07c8b56acef5a7c38296512cee5a24b3e5677ad3e1c14b2896772d3e1c14b2884490862410ab4ec705055a593415e82af2d3a1214768569f87da1c141f7827d28a95a661f583ef2d315a7615682af2c9a3e92840c11507d60fb47cc833d0dce4202b4dc08d011e3e94b34900cad330b5cb4bc68305555a5633d943328715a2eb2890072d125a2ab49caef19120c0c6515691ad12594421784491d4559361f583ed07de0a94b2682a2ad1f3ef4b46c2c71d215a2e21e8e9cad1309dcb055687ac523b7ab42d6850c4a188c7a75685a05218ac7b5568398160c0c609568186360c1c699567f8c261c62b3ecf6b085e3d4ab3dc0f50fe6200c05456798dca048c28e945aacef3aec2178ea2aceb09ecb05561987da5862b39c3471f9559c619b83350c1a007412e566f87d60fb4817963f1f9559b604b82aaacd70234056566987d60fbcb33c68b01420aaab32c67b08c5598e13a9410acc3144c2f75063891a41ac2b390629e4741ac0cb8f22acb718841a4965aacbf18a41a38228acbb20049d148cb82260d14465565b8dba5902b2cc7fb1069595e3e487b70dae07c42538efb1dc63b9cb2ac48d0d9e2d5ab29c7bf03ce146428f857eaca30fb41f7964f8cb201cc12e564d8c16006c12e5621811e5882b25c069084d5926048867b08c9591e04780b0ac8b1e6c0dd83dc910b221420356418e7e141c383563783261dd41ee5621906a20240585523837a120c0e04f9987d60fb47c1c12d0de20cf27bec2231ef73e240564f4187d60fbcb104f0980ae3b3631f93ba9d230fac1f79522963306d41eb470596323df47a087052c523b340188e9096332c647844f779ae60c0c68b4f099efa3d041f58f831e120b441ec4f099f063df47a096291d9a3c241f581df03ce3dec0de81952c660fac1f68f769f073c247be8f4107d60fb4b1b8f7b1f063dde1a783411f323ddcb1fc6e7066d3e0e7be8f412c523b3478496371ef606540ef81e7037a3e0c5dd5637ac520fac0ef81e705a21e6cb1b4f839efa3d04b148f0907d6077c0f383ef1ef63e0c0de8ba917720e9c5ca869f060a2f0ab14c63905a650b27c1cf7d1e820fac0ca83a9077e3b341698ca09eeb0ea46b34b199efa3d0402995751f063e641f683eb2b163ddc7be8f410e0a07c40ef83ef2c523dd416882d31ef60d0c1be8d611a1a0c0c58c8281020958a67be82c71e81588e04680b09f2303d40564f839efa3d04029863d27720b4c76682c71eea02347c182ad0e0a02b407a8e9185023a427c1cf7d1e82014c31e93b9055a0fb41f5958b1eee077c0f38803107e588c7bd82c705a63dd4766837d28720a3c7c1847b1f22070c0cd8bb917960c141de86a10d52301ab11cf7d1e82014c31e8f8d85a24ee27c4c80510613df6b148f771f120d1478481711d223e34b1184471ef9588eb148f771f120d1478483471f32587e02a962a9f131c147c482871d2200d4b148f7704be587cb1f873d0ea63e6431486dd2c4608a2b1fd61f2c7e3df43828f89050e58a47bb81ed07d6077c0ba80552c8220cc46c96430a4a14840a48f991f2218a436e87090eea1ddc1ed8f7aac8718c49dd5641ac7e3df43828f89050e3a4401a825f0452088c31482bb1f323dec2929640ac3f58fc7be961f1f1159063cb871aac3f139c318960f0e0a0a1cb0f563f8e0a3e241438e91088e3e327cac62f0e393e267ca8f891efa11147c6563d836e4e4ab1dc7950e3558e637287950e3d58de0df83d6ac6b06f40ca963397762ee41d58bc6ac631cfc07e562f8f360f6a7c4c705043e3e241445621812e0a8a7c4cf8909ce3e54382825f02e23c24b10803f119704ec9ea88ca9f133e54382825f06ee03f4b178e91006a232c41a88152c623e6431d871b0e3a4eec372805500a23e247848ecd022a04d40ca81971ef6) (ReplayFast.packedGroup 6 0x3c6c1488113068a1c1416a85f7205e1b74428c2611dc517de1f5962485233f2c3828f1b176e044c1a2803f1fce344c7a585f50bee3a547d282b506fa57f4195823910a2210c1484d139f963c6c0898345007e139ca184bb78e0a09840898345007e351c8178bb71fce344c7af82229a27044c273882d106a043c40a8329027a1b7c0cc90150a2a408a5dbc03f068a044c3828d13048108f60db823d1ac62edc80d4d478c521b7411483291077043c41642419a8e20b411485f70be60ca441d82409a8f20e40878d469a273a1c7514bb79dbe11f47e58f1b068a0fbc5db8d131d0e3c367d282db0e093b8e01f86291eae08a25dbcf1b0a0e14048178bb72045358e11e81b708fa358c7628ee30a0a3bc2771c47d1daa0d143158043110b1c144428ee29db31ffc4384d639ac63c342858ed89e1b358c7868505210a143c2828bb7211d3c367988bb71e76140c7954ed989fa3caa6b1ce871ac63c347438f9d068a3b647a04f5787d620d4419881511b204f4b1b87089e830fbc6b58d1305ee329a76cce871f3a0d1431580431b853a1e1648f409ac7358c3828e871e223f8c1a883ef05b6344a6b1ce871db218ac0218d629db30d1c1a28f3a9ac72214157822a864f046c1934bb787d606ec3cc83da864f1b7c264423d836e11f411e8fe71db23c54021862b1f8a0d147a5882d1d2a3e8441f870504220abc16d884d08fe3fb211ec1b708fa077c0f38d631dbe3b5476281bd008618ac19f8f57045620b441a8837102a044c1fa8bb71ece3dbc193837d047a3b42193c3f50e0a08441f583ef1a1a08ec3f9808b2d3108f6382821107d60fbc19383a91a1e08f411d882b0fe619e404582aa9edf044c09a4f6787d6328465183a917293d5e15682b51d223b426b1c1b708fa358c7ab4f5f855a0ad47a08fa49eaf11f47e5833f0e0a0fac1f78e95179a3e927a5cee30e09370e1568dbf910a08aa6b1c3eb1b7e3d2c788833f1ac60df46e14f4b87d60d2c6b18d6b074e0ea465380cf177936fe6df8f110a1e3f8c27c8fd30dca142c7ed8f478f2a376e31a871e9b7f36fc6e184f90a1e142c6ed4f058756328a6edce951f823ecc7dc8dd98c6a58e26e1ce951e1936fe19f870507d60fbc5e64d5d90f623e20dbc47d1e8e3b246ae81b71e0a3d2c1a0870507d60fbc74a8f45179b0df480141b788fa3b246ae8f4b1e8e40dc0db837d1d2a3d120dbcf4f1e960d0c7b78f63036e1efc1f587b703be079c5e6851d0a463d7c2bf8f670bde05246df8d271eae370c1dd8bce9b7f0fac1de83c91795349e6ec8ddb0b162f4a5e6cf4b07d60fbc6938dbf07760ee45e68cc1018a0c0c59b41b7809a139c27584fd036d40de1f58d5d1e9611f47a38ec91d2a3d141be870507de400e16d8d0c9eaf1e5423f8f670ace3d5a6aec47d1e8e3d3c76483eb1aba3c147d4c1b505aa0f5a6aecec91aba3ea2743c3eb1d0d3ea61f58fa91d0e3dba7d4c3490c4e01047d48887080d3ea60898817027535767d48f5f09ce0fac6ae8f6703760f6c3cc8f6f0a1e3c1409193929f5313ac7b14d5d89fa3d8a0dbcf5f1ece048c0db4d5b8c261c5a5dbc3eb07da356c6ae83a9176d06de0db814e9d0f1e5c7d44d47848217ec194447d88fa3a1c6a38ec89ef71fcc4074d479f320fac1f683ef066a562c19b80230c261b9c1558f451ef6351c7d4c2d507b1351e7af8f4f1e0a13e41f587cb07de0b541eb81bb27663d9c297847f1eae159c6e68d47051a339a7bdc3eb0c260fbc1558f451ede3d7c7a78f0509f21c147a5834f05b60fac1f78d131a1a343c29783ab0752346c2e08ba89d0f3a1cb434eed858a3d02743d6292c3a0a041418e8708923bea774c83904853aa63839497027911f6190847d0c5618a4b37447d9dce11f47548f7b08fa3b9c7548ec51f323bb40218fb11dd13aa675480430e0a3ea41a893e3110e20dc7714fa980863e643829037080e221c40b88371e4609847d483eb04524e8c1a582ad20060f5c0c98136a06f141427c90749f6309843824f2784c608a2754c3eb07da0cdc7cc8f271e463cec27b86131d523c34021870504c20abc7ad4fad89ee101a7d4c11121013dee7918efe9eb722149d14ee986a23ba41144f2387d60fb4b1f447d9dce3b7c23e8f1a9dd313ec08a943088fb11f474a8fa488fb1c14130803f06423e6480a8ee9055a4e8c41988d9106a205441688a3107e045410882db109a4034791835109f61b6c9ef87090992164423e90229e470c84b374ee99e823e9415788f32cdd3b9e1f583ed2b153b8e13082289d530fac1f7966c910b221441a4ea385b63e9274ac3eb07de1a0cb364be7811e159c23247059ef612147bd8ea92d3e1c14b2887c903e21edc0ef83ef08ee129c08586d717ce3b8c7748ee72cae1b3c2468de7060635025f3c1f11ef611dc2408fad1eb62f9c75486250e0a59441f683ef274e08640f38e952c16019c025825f04ba4e8c305882d106a22444048ea3014600b47d4808d2cd6588c07c9037209a3c8c33d812308ca418c2314fa99d521c14b288fa9086a3ec2751cf7b09023eb47ad870507d60fbcb2682cb0556022c05680b101f2410a74ac7c92d3e1edc7bd86d703e2077c08584771f5a3d6c5f38ea90c4a1c14b2883eb07de3a8c13880f5274620d4404966b015a3a540459696a08741ac0cd8ff09d2b3aa438296511f52)))) (q (q (ReplayFast.packedGroup 6 0xa04a6a4b398c563b124d3c74111e2235240bc5c30381204e2e985d7091a159c5f1480f89be518c00e860d2829201ea3c87488c4f0b3c5ec429b80d25052113c5192179036e2ea85d7204500360068efd0c4e1214816400d9672417400682272132201c81680db217a41fc2b384f11f19036e403902d007a2ce482e82272132023c1fc829b0baa174c273881320fe100ca05851d1fc23ce484682150226065c09b880f0fe6036c20b90469027201c81688130535201e14d81ef0baa07842eb88070a32149483f908d02ea14d48119046900f089c84c86351672417485e907f100e583c79c4807814a07840f485d30262065c0df856709ea2fa2113c2270536201c7a3860d0dca269c83f48078536145440b400d801a201c84c4817a0fe204e846853501b6411a403c481205a189e838843f2119089e240902c801b429459c905d011e089c7df8d27102e189c79c81970a1a02c4403880b1012204c4438835026e003475f46279a4e205c59c905d0b0a429404785d31eda40b43138509080e221c40580b1033640041658e8520fe159c2938ce69a4f00e401e8f391eda40b240bc2ad214a17542e988171eda4f7c83f812309ca1814aad8d26a7bf161425f852727bd4fa63068338a7bf2ce482e8567214a40b42848f8d853617442e98e410ab242327b6cb3920ba0a6c440907f0ace1ed42e887c30ba642343ab8f6d0aba39aa7b6c5db20e13d6e2e885d317f2156c5fe48818a3642ea40bc2ad1e72205c81686371102349e15e8f6c902f14340cb88ed27c63f844438b6f102e41fc08a81369103015c9dc4227967241748528d270566084c59c905d044e220440888311d7e3ce48268f5b00763db2693c28b0b0a429405287bd0f6a17440f081e90ba640041cf81c30f3a066c3bb8d2717fe0df42b38fe116de41fa7adce85209a41fc7b685670c523d5a75fc039032e4f8c286813f11c240b41a78f6d0c6e400402b8f8c844f19ec04785d50ba6210c402889328722f9c83f840328163f841be90011d0a3ce401c82269d0b17542e9840328163f8485d851b209a139c8168f6d007a189c1a38dbe97e317442e98bf11c8e162c7264dff8ba6175c050868b08e537f63cc85c49bc31b9c19d4b3988ee41c4816842b1671036e2ea85d7088e108c0348ebe81b3036406d87f29b8323c43a44dad83c207a4630d04d2c5206fa5ecc63d28592dbe2ea85d321012ce68238b2f8baa174c2eb84210846182c00d84729643010c7ad49a78baa175c84685350842411a4d2c58b1cb5268e2ea85d30b12164c71c47f78baa174c71f85871cb5104e2ea85d30b12165c5f9429b85360d7e3e387b50dad0a6e2e885d527d20a6c9ef8e5c85370ab474287c703e617540f085d30bae0d7c5908b2f062e0c146308ae3134a26a44d189a7185e032408293c305e20a6414d8efd02e2524cab384731e72411c088905d0072104c04780ad100a1fda597c5d51d0a0d7c59094310fbe1f1c0f987b503c207a43e185d71bc22d0c62a8a5d14be12c4064810506023bf40b8807b1a6a423479c93c32a260a642af85651b8237ac6fe94e30eae2f646b68713032a206c6ff4b2186320c6c62a435fa8621f7c3e381f30baa171c2e985d706ee0dc4a088b21060e0c6c69a8de11bee37f46b68dad05e254443578727046e0d7c6e04b218baa2c841828b4296431f1c0f985d50b8e174c2eb8b5116422da45878b2f16de1abc17895110e4e08dc59c835f86be1d7cac0543183e617442ea8df9062e0c6c63b8b6b28230324a8e53e98ba217549ef8cf31cba0c446fc53dfa0e212dc2ea85d70956388a9eac2010fc61d6c2c483bd2c0e550c3be487783de17442ea81e10ba6175c9ea855d0aca158c7108e3b1caa05d4098814917ea36446fc817b03f20eec3ee83f110f221dc41088df033e1644730869d1cba197c35784ad0da14f568468eb7089e41a281bd0371df94e9e09184e4a19b18e4a0850bb8baa174c85d50bd8dca518a85dc12309bd4206201940aa0d71e6c0dc85c4a0c70b44a784ecf9dca524c767504d85a2410e31c955aa06f17542eb8449085e3a24772902380d2108a80dd0892132111481350158b122fa2801c771031e0e7a7f6c5850b1215fc5ed49158b92164c37d89151fc751e43a24fdb8a3210327e9c7e727d13f160ec94ec9f831fb4a654fb986f60aa27d9c0f901593e867d08347069242ea7d0d0bd06a243327cec5fd09913cc61608f309edf204c4034f5f891a2d3a7abc67b011a0adc2328899108e202c41b8293015a0bfc9d14f41869a0b041154f3b8eca15ea798c34b032a4f5c1154f15811e02b2788c1850b053bfe1b2825a8feb4efc3fa4ee386ca0ce276ac73b2b7d3b16021822a9ac700ec01a90ae910b0a740c583989077046c19f832b107608aa41ec243063e212c41e4851a95e101a148c261274508f60db847d047a0a4442888851ac60cfc1a28f14910b18ac02184e71e223f141a588849d470a1c0ba4dc3876e1c226b1c62b0086139c4424d138e0a0b6c7da4851836e0a443158043047a139c23e8d631daa3b14089834510a23bfc5db93d51a25214636e8345022618ac0218dc310a21c126b1c23d05aa17dc6b185309d2b1f741f88d5d0e89358e16a83eb2c89344e1f583ed045608a4156825f07b21c4c1bc4bb789ce04ea148c23d09ce06dc23e8fcb1dbe) (q (ReplayFast.packedGroup 6 0x3e143ab86d703e617440f085d702162d647ae48d1855a410a421cf51209a0afc7f4480b801e2f6c240800d1fc2188477e80a50f7a07cc0f4835f1016403c80c8f511d7e0fe436d8053209a18e47f49043058e028c1cf8fa7042619ecb4a88d106fa210c7e6884d0242244c19a82db0466092c7bf480b9652202c8214dc382360caa594c00d0c423bf47b08f5909ee023c2038b291eb9202e00686210f8e1ef40f981e9209a0b1c9e1839f1f5e3fb42038dc3110e202c05680f91fe53fb677e84f70a0641e26e1c00d0c423bf420388871106202c46c80ad1b8603e436d90649f5f023c0468fae9b8702b40588dc31fda0f0c6e383071a493fb66e1870907761aa46e44dc3875e370a7f0c00f17b600347f08fed09023d6c22790129fdb12047ad8ea09fc33efc2408f5120660a04a564fbf9eb60032594c0f916513eb606d8f549f1b191402e826b04852dce5b18b7309822db26fec1b90ba2174c2918dfc9f0b1cfc7b24f6d8d060aa27adc449085e3d0e220903901b63aba77ec51721753ac632286431d573d0ca498f5497df407c8498fad20f12f6e7908bdb1e4a123479280a5001a1f1c0f987b503c2175cb3e4bdb801e2fbc78f8bdb00192fbe2408f1c801f003c3114bdb81b61124745487790ee3912311c623001921de725858b17dd188e79284351e3e036c2278e8a801f003c5ed86231d5621dc440800d0f6a1f0c3ab8efd11023d5c2b3845108723ac406d903a9eaf17442ea85d31cd63ce62ac8e589dfb17442e985d720f2159c7358e2b095641a243bcbdb001e188c7558881001a3bf439f800d10ee036c81f843520d13bf62e885d50ba6424c84185671d8b15942ae8e549d57003482b845108723aac06d90349d7f17542eb86450c863dfca49900a8c47188c0b88ebe8ad315ac2b4941c9d7f003480f84511d41188e3e1800f0f6a1d5c5ed800d0c4605c443b4e858baa175c7c79493207d349e2ea85d71f36524c82546238c4611148494be98baa174c9d34623807a188c3de87b50ba2174c2848407110623645f485271c8a392c2c4858b0e06394c5f786d90dba1b6c3ce83d31a4e3f525f4c5090c4617542e984032816048c27286d90c0a1c0c38387771d0a2fa41a384451fb13a16aad844505a23fe25f4c4451ec92f6e0068bcfa112114421c8eb901b641025cfc055114b18dc9dd48478baa175c322864302db3e4ca499040801f003c0b68327108d2266349861c91271a0c3554855857a3d82423c0a509110c9e31d960e82db42f405281e103d2174c7998f21037e3ca42b3816d022e2fa20b6cf211e6642f479485670ba2174c0cd8f1902da39042cb87971c8d05b685e8f29022f13a4797400f814a00340f081e909ce003c7998f21037e023c08b83270a323c74311803d080e21fc443880b106e02c40cd8f1902da0b2c1688f0f11723c1a193cf33014a07840f481bf0ba2174c2eb8f290ace211c1938f070c4a215478c819b17c62fe43508bfb09623c9242ac03b05963d5c78748478ba2174c5cf8cfb0336570478c879719fd0c9e3de81e90ba60b441638f19073e066c5e78bdb074a2efa08bc00f1e42003442a887f1e6602940f081e9037e003444c8797055a18d427383df022e3ca41938f1307120acc78743278ace0ab419388a511262f9c2fa8847277200bc02b84071e39215642a8899857e3c6242ac2ad014a07840f481bf1e4205b47994847857a3c1a232c567064d05b63cb88a31122139c1ef81171e52159c5f383270cf63c4c1c48f0e822f146402dcf1d088a3cba007c00d09ce149428e8117104e0234109816d211241ec82c902707f619ec311803d080e21fc443883f1146119473f8fdd02361b7c263800f119e14d402d8641282a4102232c7bd03d20dec1cf9445209a0adc7b4416d801a139c292851d022e209c046821303d21ef4423905120ae403c311803d080e21fc44388a3106e21542fe88991fa239fc1cf904d1eb205b413284649133147482883fb20ae139c2ea85d70236131c007853500b6108c81a4855914620fc1fd808d0426215473f8fd102361b7c263800f119e14d402d8641282a40d242ac7bd03d20dec1cf9445209a0adc7ac48478f7a07a433d88552032159c5f38899112a211c3fc83271f9a39fc1bd839f288a413415b8f5090ab19ec311803d080e21fc443883f112220dc5f388551cfe3f5474288b91ec13a16aae904d055a3fd41be94389cff1b9c693c121067521563de81e906f60e7ca22904d056e3d82413cfa7088a3eda08bc51d0a4a139c052800d03c207a42e981170ffa3d447b48f611eb2188c01e84070ace023c43f88871106228c40588bd064e3d24373812106760e240e18f4d033602c42ce83c7177d1ff6163955c822f147429284e7001a189401d82bd022e0b2c80d88270ffa101a413c5d10baa174c80f9019201e159c67d855919e1045e27385250a3a0af405287bd0ba217540f081e90ba6070c08b901f2032403c8138fe90ace066c5f98bf91eb61c4c5df8bff077a3fb208bc03b0c4a101c01d862510fe221c44888a3101620dc76293a304ca09c4413808f016221547fe8ff50ace045a413cfef067e119208bc6f5064e045c232cf851fa204661b293aa822f0c9c04784610162119405685fd03ee035c26481170232209c42ac19b02e23ae2413c5c71cfe0d5442a882697b3) (ReplayFast.packedGroup 6 0x505606b84b528231abc24c4dbf808636faa05c09705514f963f28756a7bf082448795670ba653aa9ebc20d02154e9e0bb81e529b542962a989032ae2177a84cc1ff0966576a846c1f92aa541fe188831b15f5411e3ed95baa06f41846ff8fc286531b741944eab86a20d247a44813801e07840f4865d206e089c8238eab1dea41e40028131090206fc32e80052112065c834881320bb11dc82b5047890a40de696800ea05b17542e9901b8dca13927dcc8f10e893eae37387189f3b00fc9eb82289ef33de47a4834b1f913de61a283411e993afe13b808897cf159c7ce8be69d63003c21a8f869d5710e40074d998b222fd26c9c1130dba5274b2d4d65841e2384a0c884c976f0d9477f860d176d351e286850121252fa628084f520f1236613a9062901f17542e9880e8c8b0ddca1a46418baa175c755400f801e3a4c2288e84898704c408cc1ef03c205d2007c0db2072036c5f48feb0d9e1ed432e87c70dae3e0432086450c1617ec83f8f550c4a003c13782bb1d9e2dcc81a81190c460d2c46c411987f2083c2ea85d30bae3b4c81681191afe364c6cc822508ba130cae64119867e04647bc4be981b61b3c3da865d0f8e1b5c7c086410c8a182c2e9907f1eaa09bc5f480050c463b3c7698dfd16e640b482090350ace09ec63f4be981b619047c0907f1eaa1ed432e87c70dae019c322860d0f9607cc46c83451ef20d9413d8bb7866e0e2417748d98d9e17442eb8d7f026b12ac6ce400f8c8a183432e8625001e23641a5803f058206541158835102a04d246cc5d50ba6044408a84e52059214e0da8d648c8319143078d2710a6036c32048538baa174c36d86dd205a502c7bc4641976e3d541078f8100ce349c31086450c22183c306860b0bf6197432088d9000a188c1378ecf008e2fa46a38b73205a40d41fd88cf0cf63eac04b802d022204844298f7891b32edc7aa8d2706a200fc310826f045220cc46c8eb08c831884472864106a23ac6b208e849a8f0d1c7bc83650e412ede7c086450c0209dca6a46458c8a40dc7bc48539bfe40d41fc8321042a025c42982c9021e0854467832b0cf23ee2429c0971bfe40d41fc87bd03d23fac1ce82bb044a20b446786790e7f0b34154464585363e0480086410c8a3d5483f8d2706923e041ba8e8520fe03f439f8d268c8b190408983571f0218941a2803f04de08a46a3882d106a349c087881520361b7c8168bb72179190e64084ab18cd190632e8ebe8bf7197432086450c86411c749829b1d7e191432190471d2617ec3208f8110a63ac413b94d520fe1814693834f069241747bc4853868a214c7bc507f84ee5842835d06b00b541c600e8338a0d704c40ba505d8f8e07cc7c08feb06ca0ce419b801d07124f0c12e504788a2411a7bcc5d50bae3de2823c6430c8a3a122fdc6430c8a17ec742501b86ae0d947e78113065117ee32186450bf6406c693503781b63e04429c27b00ce3bfa2fdc6430c8a17ec81690bd0a3240da423c71307c117ee81b88470bf6191432184511d2517ee32186450bf6190432e80db1f02400413d80671dfe0d5ca1a8fcf1d62046c1948853102a04ec75fc1710c4504ee01f813a908f190c32284e7108e349c85e9047205a13ac75f48478c86191432e84ed09fe141c81688471dfa188a823c4e70c86191432e90bd205a13bc2748005108e120c7675037888a3afa7bccfcf29263de2816c5d50bae3e2ca49903a9d2717542eb8ea729263a4a80dc6f50c8619143da87c30cba1d5cb188e849d9f17542eb8ecea00309eca324ffd84ca09c47494eb18baa175c7584fed812e0a9a489c00512263be27f0ce170b2638b27dfc5351cb13b4e28e90ba9c0740dc7704d7b891a35ea5b9c5d30bae0264239405b96e6121c02d4d2d887210bc80f4b7380b60014489d03709023b823fec33907410ae65b98c0680b7001402d96291dd5016e002805b2c523b1a02dc6390f8e1ef43da904d00b61a0c16387fd0f3a1b5c355405ba09a00343e387bd03e61ed42ea81e103d2174c1cf805b057222047df96291da63b7477793c302161b5c3678fe11cfe149476b89131c060df41818d2c9fc33b743de87b50ba2175c3ce8f030eee39dc2558e369f7f121477c42b9ac523b8202dd629206d001600680051bfe003c23b805b104e11dc00682b91f673d6c80942b988ee11ec0068f5b014a07840f48f51204e41347f481c30572066c07c80a5001a07cc0f08fb302162b1a7d9c1f303c21a8408586cf15a53ebe15c819b01613e1628a90bc9047208c3d64ecd8dfe39425f7c63f00a6547a5edc4c11c3117fe2ff8ba296e739c42c58e7696531a741f045ff8ba2174c680858b19f9003e01d800d000a174c2eb82bd0e0e20d4404868108ee11cc7ad808b1f66404a002c00f17b617fc0024843832602c2405c5d10ba641aa2ffc5ff0902003477e835f1f7e2ca480c45ff801a148c240803b0c4a3bf400385ff110e20dc383c03b0c4a0af49f245ff888a2fba003d01f0896404a002c00f17b63bf4006880b000a001c01e84811086403c80c8f511d7e41347f4835f16e6139c2919033203e188436d873f20860b1c7d3867b2d2a17fc46c870307621c1a5b9cefd090240640068b29814a07cc0f0901302161b3c07c89138baa174c5b948d18a423b32405cfe10dea2f6c052800d0f8e1ed43e1880b11a2))) (q (ReplayFast.packedGroup 6 0x5cdeb8596df183d5cd601d90f52cd55c0e01d800121eb3e249d14da382f6368cacb4fa1843e3e84863834521e90f7e1ef8580834b02e4b8141a3834607240d248238b92208cae856bb86a25aeab99c8ff0ef55aee2878dbead3b2444b5d8c1f2d3a2bf240dc7d510355cc621280eb05d55a9eb8d80732d4d5cbe6bf8b2709663672b96c31106262d02b95c31106262d2ab94c0e32a015c9e5738adf2e4b12c45724ead9d5a0c4418982fb16115c8e037825aad635ac4184830d1c1d5a2692a968924c54946928919d0692488ab80c0952e015c865bf830f1c1d5afe9f3836e92235afc488831106262b72b8fc7270fb6370286bd0d72e3e113421f90d0ae3f490422390d4a1af435c92a844324855c2eb85831105f60c34614571d887a4532b85d70b18b60bdc619571b80e60962864d0c904d24362b8ccde7095638221b5c06f06d5481e86b8267240d5b9607396e4a1b73e8486d571787e235743a44fe38dfa3f8c2f24ecd8dfa3b32b8ac72712295c4e1878e091bce383c0ff80d709661f6c24c95930bc95bb60f296ed05d50f7e0c7818507bd5c461c5833aae1f35ccb86c30f164d3ab67568b4905ee2c4ab85c30905ea34e2b5fd6bf12222b9ab84c7d10dfa1d12b83d26304d2481ab82c7b32de15c0e061802cae0306b406853bda77a090a1b5c36b04b55bfe2169248adfb05ac2a756fb84025562b7cc6ff2db15bd6b7a8cd4adef021cb6856f5860a326ab79d6eb062e33242088cccadd75bac60a5541aa821792b5bc7d92d6d5bc610685f0addf23bc47c885910f60d8c0e583f091eb1d24446c88d11e95bb61c7809d2a655bae2088c18add332c418b8c0eadcf08046e056e5812e0baab71c1bb0a615b862088542adbf5b7c182831718155b7e6098301191d5b7610085652ab15b6e577831b19455b6657b831b19955b5e0f58104adab0394a4d53fba4fe4fec43e55598fc6556443e56d399aa0c5c61056d199aa5b3e18d8afead9b1d7ca1056cb994e33bc37e8cecad93008c06856c7ad8e0c1c1828af2ad8f323c18d8aecad8b335cb61c31b1601512609384e49b831594403c8070bc902ce3938748815f1c9c6e040018166000405753e3a8924f8ab60c06928b15afe187830b18b55af62598cdead775aec579831715ad5aee18c831b182551e6a3c85e4ad7308140638104ad6f1c9c368874911e22372b5ac0e305d5231e46388df0da15ace1818c98ad6332141888c5c998f0b943644cbf997e0ef41d28cc6997f32fc1d88cd6ad5f2e4c1828b98ad5b1c0437f8d0aad5708140de56a980d21092b53c6c72c615a8e62f83cb17155a8600580b0ad3f0814082432982260ca2b4ec31519a55a663dd839b073a0b94b4bc09d054d547e01a951e90771b7c41d4d19ac023462ad3c5cd2b4d57162ad95c4ab671eecad950a58b0e42927d7c08d1f5d3cc601d8f30922b1f4448a55bd8b1256f23d1c4af0f45232e01f88caaba307ecae846778ee219da9f9c1db27e522b62ad88ac90370ec440d51d5ac164752b1fc6492c7d538e0fd94e29b7f18ac6df4d938692364a7e9c3eb1fa5268e01e84068fef268c3fb414d8b7e0532a66c4ad2999530e2c794c29bb314546ec4fdb8c763f6a6b1c0431ac5577e1db95deab6b16b4ada555183f65542a60c5ab298154d62d69534909b084c42648e1841e238243ec7e310f950260249408ab5b0b34ad654698262016aa07c51d28d14ece072940e9f2f174c9d94eb19d623e5ab4ac2bb055e4a9ab48c1d903ca042a528d6912d2a29441d48986ad2b0eac1e1896cad2328f453883b712dd5a2e15d82af25455a26225843524955a1eb4382f705fa262ab43c99b05ea271ab3ec21d043659de1ec967587c2060c1d0566d8c56142c6df565d8372053a08ec11d029d596e23580e9094558ae023962aab131cecac456578c92192c3e649158ac22452b20c5a92c8159463938360a0070f3c14b9002ac9b025c04993c2ac8b178cac98498ac83132cad75409850a5022ad7c1850afd4d3e9b1935d0ace4d3a103c2070bd52d4e5a984b9095e38a25a9cb7109562d4a9afc2032b5d44ae30786070cd9444e895844f086a444a895d35f086e44aab1cd639088610dc9945639a22a10ac88555ff83c6076c0df415f803a057caff4e2fac72590425784bb1c5d5906b1c8b55095a2de2b1fc67d0c5a1872b1cc4b9096e12ac5ab56378b7e16b427156318ca21092b12c7c90f8217540b1854f2c3b01b40fa55bf895e379285ad5bf01f603e485a55bfa24203d48c45553aaa646fc19f91a0aaa70d2c1a09228a233587488c95bf087a554a88cd61d2232441c21a910cac3b5894adf961d2aa5589688c9104ac3b56fc2279324aaa7554c99c55bf888656fab0dc42f08824922afed5fd085e10ac9bf55fda6d211049ad55cdab9a0d141a892deab9b47ac1a391bca37746ec1a3834523c146ee8dd835125b14bb6ae692ed06a24702ae6c347068a47eaadfc44908624d62aa9c44f086e4cb288cd119224a10bc8885119888210ac88c5423850a508aa56d4ad2c35547e131965d00f153b6a30939904b553ae2eb80e503e952860a9872906461504a509536a9c7162c2f050478ab6411aa6dc5c90b9a397aa57c32306a9527636b82890d720972a4bd1e924ae0d449be54638d7e1872a22c5a108ce52f42f781d903ba1604a18c7bb114d) (q (ReplayFast.packedGroup 6 0x1594bdf577b91e25deabeac72701660c8c6e088ef03962164b2857d3af9e1772be8c4ab15e95f3e46288c311e2239c3a287a728995e5604d82a6ac370bf49fd8c1ca5775e54b0d82af25755f36be697cf05ee0bd462f57cf9a7a0c2461b57cd993a308c17e8cd6af974ddc99b842f26a95f262c181e30aa1355664884ab192d35166a284ab1aa95f1e06e94f382a653cabe2c75b02f6542e3be950b033d5f0e6998309185945de91e9177055e3fb495457c18e0203f2bdfc3c12df55ef6bdf82f52f795efe69b8309186155f6abe94b0a93b0434070949caed723c447386fd2ed55ef617b8c58a9e7104439494f2af775eec18482f51a755eee61a82f718b95ee61de93faaf6f308466a82fd19355ed664b82fd19a1439e137826121cd5ec61e18ba0abfb57f49a58435265d5ebebd797b098971d7462557b389563052bd8d25904c24a32a54d4ff29515ebe13782692405482e139826704da482abd6c5970b2616245668b412c822d12bd5cb472f530bdc58854ef8b5e53babd3ccc906063242bd2cc9d0606335abd1ccd10606325abd0c38905490e0e3ed85e486bb2164431835d05b60e0ab41d6832f425e8c18482f516115e8e57982fd15d95e86b418ad715b20bdc56e5683ad060c2c18a82ff191d5a0eb41830f05f230a2956d2bb08924ab2bcfc16506dd236e34c88daa2ef45dc15e923caf3b56048dd843d1f415e6e0a98540af3312dc8c6c56523195e4eb729532a90b52142f155cd897a573290ed21d05664552bbed6bd15f957362588af4a4a309cc1369250ab034bb4928d2512b0249aa86dd5cd24b6467c1a492249f433e8486d576b8ef61e9c3a256b78566452a8c6c65f2d6d42ce859918d089245eabb2c069094556061a4835124594ede25b977c98970f9c39495812ba5236e9db96df2d3a038c3d997972eca1804bb593b72dbe1b1cb5488db0d5a5e4c1848c671902190c10087e32e7631e420885590bca231446088af1136549424c8c4b03aa5b8439283752d615e4ebb286012ed64edcb6f86c72d52236c03b8c1f19be340410087e309565cec67a84110ab21794462888b115e115ca92866319725e3e1ba8d06aecb1804bb593b72dbe1b1cb54969d01c6236c31c862d0f66316c6f397652f2e3822bb2d73b1bf610442ac924b04de4d92b90c7d50b261782b62c5a10bd14ede1bb976b2d8a236c3d996f3276d53cea798498a76f1804bb286c72d5201dc31b86390c5a021cb908e2f2c360aec15e93b7061e5b745bc53b79c5e38246f38b490fb6035c9db5765810e3ab2ba3c2bb057e4542b0dd61b24b15b1646d8cd32ed618b431a86010f661f040438afd0606326436396a92d8a1d5c68385652de63402b62c7b32d8a5bce10585f0ad8b1f041b88cb915fa1b1c66f8d012bae231445795252dfa33d2a63c59707864fea46dc62d0c6a1ecc3e08757298e0c4446d96df0d8e0c5c60a84ad2d3a038c3d986ad2da65d94bcb8c1ca98f236cb6f86c72ed6531cb625195857a4652a63c30d18a201dc31686350c021ecc35687c12d525cec62a886f0eae5ac2437c4ad0fb2197c2ae86d110de531ab62c62d0c6a1ecc3e08757199212b460986610c025aa403b86ad2da61f6436888dd11165cecb798ccd0aba115a46dd79311b60c44bc888db2f265b1cb62976aadb316c42f456c58fc20c6c18886c70c021ab43e096a92e8e197c36888dd11e20dc4ba280b30aba55a457c48db86ee236a471c5b12db1236e300976b2f265b1c36396a92f1e1ecc35686a311c60c4cb958b3f169a1f6432f85cf095a0dc410586d1165a236c1f3872711a61d6c5a285a10bdd238e36386ad2e9e5d1c57996d12d8a0dc42e787d90cbe5d1436883e70e4e238c46d88d311421d6cba48ccf0b4257e2b63cead2d8d5e4ebc786030c021eccbc986c901c65e5e9eb848729955e4e10687b301ca55cc085578f8c5a5e4cbc7979706ee5caabcbc31306222d1c75686c7167e12c432f856526ed5e56b0d82af256610bc9565793af1e5b1c36386ad1c5e5e4c83f97652f215e4e3568cd115e607fcbbe979186ee5b42bc7c0872ed55e3625b8c970d8e12b466e5773abfa4ceab0dd61b24815daebb597732d3a5e16071949aa1ab5e14139826f21a95e2e0f1836eaf13004421257878b0215ec0c4945aaf0b49641369124aecb197c1009764af072ccc1878db0af030ee4b7d54d18fc6534443e577f8fbe1792928d2ed234946ee8dd9250a7ef4fdc384577d8cbe5d92bbdc6ff0e895de62d985eeaeef0eecb7d577583aa1262bb9d76b0c7218b414482470d8e18dcbb8d63122315dbe20891baaed75dacb9bcead2d8e2bf4b59d6b319a55b7eb9b970b2dbe334c17e8c98aedb112421e923eaed7180430196d50d915da62b2976789565beabb2c565118d5d8e0218406aec312b46f248c78fbe231c2f2575f825207d2baec4ad096e337222cc88d08b15d6e1dd93faaeb333441828c96aa3f0174a8f5757a156457c21e9164aeab12dc57d5753808608a2774cee9105921be43788e2aea3158c37d874aae9f332418d8af4ae930c6c664974919995d3659384af1afd5d2e25c87db276d5d262089414a76f07fc2b285e5276e03faba3c4bb095a2bd2ba2ccb106362bc2ba1c85906c55d068f9834525c95c460949710ae7f07e41e188faae7b07542a1573b8f8255a2b9cc5bf29c9) (ReplayFast.packedGroup 6 0x5e96bd28b00af23076c2a6577da80a08c40248108ad2f0cbc1cd969707395d66bf58ccaadeb07ac0864145818e16fc084810b2d2205140df80472bd15b1e0f5810a95ff2bfc66a56afa98e2c02afbc4cd0a9956ee0a88550aa171664a8554638fa25e42991c1a50d965b7c1bb87b328c65d6447188db0d961ecca319759034a5ae4a3396f50cbe5464afb96f52b761bfcb5796c707c21c6c1e49322aeb3069436596df06ee069436596df2eb25bd435683712f325df2bf2c3772dbd5f3e46d974eaf2307ecba2542582f20ebca12578d818e042abbfc4d108ce15eabbecc8b060a32c2ba7c67d0d555d262df81c4ae8b0f242cb86fd2f9e1782b7cd6050eba0edcb7bc8ff0ef95bbe2e694c30eb622de45b890c8e93197c3a456db8c9219bab68d5e903e95b1e66b83051939367eaef83b702f2367ab5cc6490cd957de6498305199556ee65183051911518e36581a52d8d07563619462834b07540d280e327ff021ca4d4ed9840256ea2f6d4671745069636386bd034a337c2e788db13ae2764a2381d50f661f0457e80d727fe0dc46698cb907c607f43a58cf502a60ddc68395f71a02082c2f797790bda167c6848ba319fa0f0c47d817b1db157de57e81fd2efa56ee3f1855b0bca270446253ffa7fe50563d996f2a7ff06940ea83770d8e1af4680977d15fa33ac683856103fe1f6c2f288c511e20dc465c87270e8a1bfc6554cb5af1e18720d2c1d506ee06924eac3c91731238e2d894ca834b07540d288e3010e4ffa471c1a50f66275410596d10bde158c47149d583aa1af436086c50d8e236c3e0866d2ff65b441b896db2e8a1c9c3ec865f2e9e02cc47b88b31142275483f8af90e965be465a507f82a65b8265ad43f0dca4e324ead749282a103cab449c191e25fcc37a95ba834b075446d81a519a241fc1bb89c080eb091c03a49c18d8a1b041b187c11a0627042b197ff0e9633a24e0c6bd0d8a19b468180e30fc227544e987c90f8e0824a8e8371010e600c65b96b9046e091cc038727174202e406196ef07524ed4016956b198506960ea86c10d8a236c3e081a50abe15942ac837719da307c3a58cf6834b07541bb97912e0e038c3ef82d92f1a075435e86c10d8a1b1c46d87c90f761f1c3e0866d2fca0804bbf88c5115e23c44e0980719c2277460f96f72a3a5494c018cf7048e057c0d249c18cda5c1c07189c10c320dc465d82092a3a021c32f80b901864ed40fa9803048e00b40af8127025232d437986f52bed270630e83711381601e32f80b2afcb5e4407181d50d5a3354a8e80c7173207ec9db579183aa5f942b29790afcb07541bb82d92f1a5f94100977f118a23c43ef81d52da2197c05983712e895f96363974f0fbe1f0457995d51182226cbf29414b00750b414457fbafde0c6cbfbc9c713921872bf6c4cd02c715342a4816308495e3e20183ff0a915cf610e84030de2187260fc9db13ba18721b1c9d313aa18720eac6bd06c65a7446d8cd303aa5c1468041d58d7a1b1c66f86ad09561f8c1008c1f19ea156420885e5118a2304457889b2a4a126465c81d52dc21c94bc74c1f84021f8c36386bd19be12acb8389d9288e1b14338815b2da6341c60f85650bca3704462872711e232e4c0397f719d65fec65543638d7a5a74b828362ad331ecc2f84363afda1af446d86c50ce21b1c3e09699062e19846688cc906c63354bf296d3084233342ac936486c71b1cb4c83171992334433082d92f1a0d8c66687250aca1f7c6e08749039a23dcb74c8a129990d8eb4c831719a215943ef866105b25e34bf686bd2d3a082407187c90f8e056c44b973d2dd21c9c0598dc111de072c0fd885917320d8cadc8181046e54cab9ec15b0d7a5a74c039588a4a349447d0569985b25e34bf686bd11b61b1433886c71826307460a82012d325b4c60c85592efe2314457952506ea5ba2b69c7b30f82056c3ab86e50a995a6660e8c1304021f843638c1505b25e34bf686bd11b61b14338969d2e0e1ab4b698c1f0aca5dfc46288c1115e23c444d88b501665ba40ac98072d325fdcb758c1909321c94b9e5699983a080435e86c7182e5a64c0157ed8d7a5a74b8386c10d8a236cbf6861d062e2722c04c5a10af55a663608165300e5a641d19558b00f1b0436286c70f825a9c21296b506de006c19782a8afe71ca40a987bb0f8222bc42e97f2b00b0d2491456998f82059476a84bf0de2135c1b78c1b2d32161c608875f02fa15bac01cc2118325bac60f855d26c96006bff8d030ab233dabffc5650aba33cabfed24f08624912455c8ab11de1d22bfdcc1f0dfe1d1abfcd1b104c24692bfbced508061334a2357f581ae53ca60fc65f0cc6307ab83c21b04325ad294ad70704de4a52bf9c5412a6e12fc19086f2a52b098494a47a18dca1c723a5c4cd287d1d1e3a587a10e8d5fc63cc871aafdf249c492861cafdb262c4c69446af875f0c17a82f718a55fae17e8c92ac4b5ed460e45178f825aa42108425287e57b400e96250a2e06ac0a74aff95fe0c0c64d57a3af462beabf4d7ab05f234dabf3c55d29e55f9620784112ad23332bf1c4ab1a6135562ec8d5509560bf466457e189563142befc3a3077a32fc1dd8c23174e56dcbeecfed054e026ca8e5563919222842ee94772ac6161c566845b29de2d12bedc0f103e95f4e37e87db2fa55f660fd8accafaf))))) (q (q (q (ReplayFast.packedGroup 6 0x30ca16865d28b235146d983c117622eac6a14bb18d7a2ec44fe89ff1a56348468a81f92a66580c6a54bab8d5a1f0443e887510f221c44788821175655a46944bab975634742cb908c9a5317243e88727016658142ad8d289b675f8c69b4bd5834a0bdc04386bd0d6e5f7435d88db0f762f5407e8e131bd20f1c6d483d92c352f5635e80870d6e5f743dd8bd51b53526c08481e5018e0f841cf4bd587b2236c35e820906e2069417b80870d6e5f7435d86ad0106526c084942d03ca07ac07080df018e030c5ea8da91c1a299c6d78d7114ca37143e895330eba560c6fc4da991b6069435e82f7275a0f6435b86bb0fb607ec6d496971b661c6cace91772e2a1bfc6bb4db383f61aec356935f20fe36cab4bc4ab14ad41fe3ed8a5d2d2e29526d9d5a502e936a617b8db320fe36a2b63d7f51a6932e665c830f04025b1a65ccb091a7a347c65c8d32ad8f2c5c582971516195ace588830f2fd15a5e2b28af4aa0f0764a83568b8a5214c43728718ac4b100c1fe8526ac37020ca1692351fda0af48b855fd82ca5cf41b7559d9bbe12ac6f74bd597aa12ac5ee5593a4aa0af415791891fda4adaa16d68b246a0ac490b4083a77250b40418108aa671aec3e487c70f8251f40b0815f2da1538e0f283a0a7b316942bd53ad878a0f2c6bb532383b65b1a83fc59707960e1c9d694b0962b41fc58a830f1a7541fe17c82f7169535562e496cd29c533f62c5817b27b132ee20195eb156132e60ff97149933006c0759532992b38241878b7898331eec3d984870f39303e6078951061e29a2607c311062624e24c6c98d14d60c3c4a9498d86220c4c49d4915922a29ac18489b2922b0c34188899c8bdb086c10c821d2b3906962f68377192a1ae435d86b70bda069446d87c12d063264afa96251aaa2634bf9874b197215641ba891504ae08bc67b498d834a3254b4195f52c4a236c2f6822f034a325435c837504ae1aec6aa855f19ee069464a96830d6e157c35d8d551826080465d49158d721aec35687c113162634607891518325fb4a3e4cf7a4aa09849444cbb8bb2304c606961b2f72556410297cd074a514c7058c1099371e5c38f4c99ad2e5fda64ac5ed034a5f9257ac4ab082232542f24af18c9219c22f6d323034a236c35687c10bda2bc464d8d0713b6277435d947d19c21d2c67b8aff2f6e0dc465d95f51a06156471a4af18bda1eccb6c88db0bda32649af8cfd15e21b4c57a48ab915641fa57ac0870d721aec2108cc495e3326435c86bb11b617b49af87c10d6e2bd467e81a52f4653cc1b88af0992b564ca974af1834a325435d86ad15e257f2a79c4b92fa14d7e35c86bb0f821d2c0ad978f0a9e51f476cc01f08492bc6bf78ed915e132566668af90606325267ecc990d721aec35b85ed034a236c3e096252d0619cc57a8d5526be108467e808129fe08c494a96eb26a94d7e35c86b70bda069446d87c10e965e3cb4b89c728f935566aa97b299fb069446d86bb0d725a0c2108673198932e66668c1905fa325264cc5ed264606943e08c991a025b7c66996b315fa021c2b28371197253cc67a815b2b424d7c67e8ba31956162cbad54f38aca1ab471a96d519bd38d606e84ab29e52bd62b297ff0e960d8a48acc1d18163054bd997c68bdb4c8c0d289150bda341cafa8afe8bdb24540d285ed15ea57d42b197ea95eb2bd448a85ed1c6a021c1058109034a236c3d9942d06e21b4ca4e57a7a1b63e8421b91baaf130484b1e4af58bda38d448a86ad034a1aecbf596930dfe5e241b88af4af13082c35c86bb0f661f04ab485ef0a2f5e2428b4af595ea57f66648af3095e57f257ac7dd15e21c9c3a288f711662bd4bd3830320fe325257acaf520fe2be2bb9c1f907760fc2afecc8f19923334be38cb09c6b24542f681a52bea5a0a66cd5fd2ee533160848485223117b648a9323034a1eccb6f8cd319d6158c65585ed0dfe1f740fc83bb07e221d447887450e4e0dc465c4915b01a24546818ced0abe069435b8aff2f6e33645d297dd19aa03f4bdc98131c6a382cb7d83a51989336607e8cd50b2a5d6a48ad80d19b2158c48a5697ad2e1874b4389b8ad2f26ec17e898c922b603466c86b90d761adc0d288db0f761ab43e08915192e33741b18ca92f463344bda962507d2173c37f87dd06e232dc393874511ee23bc47c88b310b2234c43d869d0e4e32a466887dd0e365f7c68283f10eb6072c83f8cfb2ca233cc19084d70de52456c068cd9034a5a5c6518c8904020bf46068371193e1c9c34e8915195d5a5eb4b980d19b26054bdc869d30252bc6645830315e1604e12f86bb0d6e06943dd8ce330265e92c0ac6ff0fb61aec664837119621c9c3a288f711921a74c0a581783fe12cc2f258158fb6335c2c9975989561772b4bd80d06f2069466c96972f721a74be65697834a1ae435d86b711b61eec4e389c9182618746aa869d2f9a164cbe983a32d2e32fab0dcb851826302c2ca83bb2c3533660d28ce92eb25fac2b286b70d761eec6538cd90d3a332cc09d7df2ecd604613690e4b01b4c8c0d28d071a0233acb6f96b315fa021cc068ba3301f031c08457b98b265ee2c06ccd30ac21654bad8caab0171becb7c57fb8c1a184c36457ef8d721adc0d288db2fde5fec18189b8aff71ae435b81a511b65fbca3e830313755fcebac8c16afd7332c649830315ed) (ReplayFast.packedGroup 6 0x517c06784b70d52527a6e3c083019e371a58bcb171699371e88a8c550bb2517cb588371160a1f6c2f288cd1b8e21ecb634dc7918a23c4c034d238762371a68fcd1f0636348aaacc7db22ee5d1469e552d981e5562a4fcb4915a62c4a88ac08318aa1a849cb480d8f921f1c88a949f04b903fe40680fe900f1f6c392855b100d36c62ad856116f254b46a44d1f9a3e36c28bbcbdf060e2eba69ece11060e34f2599c72722ed2c165968b051665347e1838d1eac8b1f54b22561b8dfa1bfc5b3559d8fba5b9a56acad5077a0f0c5644ad595aa0eec5954f7792a20c1449c4d238606348a582c305160935366a68b029bf73ddc18d83071a1d3536593830516352b4e58b8305298e2b4a58bcb17060a2e0269ac1f92c3531ee3698c7a96db2de4587cb6d161d2c4669a8b1096f32de418383031bf534d6b66831b2d652de669a831b1a992c465888b7896db2d0c1828b6ca8bf4e5ca2f959d0aca5b3670483031aa5567618d83070aca34daa2fd45f0aca2de2a2fc56516214e5eace93971c1e0c0c6ab5397a72e517aaced59d16fd5b1e5a48b272ee62b4ab59c3071a6d5ac610097d8ac7312ac5ad55bfab7e2d1ab0dc3bb22ed2c465888305168d56769cb8b4a9b871b746e155938f761f04be4557d8646367aab1c7d11c1931560438c54aa83165cabe52e98f921f1c092975ea3ef47dc933834525d154ce14e80a2a9970834a6c549daa82115aa33c043007e475a9d6c7dd07e14b7e96f833f24b54d7e91a92c1068e4c52959c6510851312e2e68c4aa3571b9c19c518d81ca128a8c0c7db0fba38228bbc7dd2e2d44560378bd4a11b133c2a6507fa0fe4234227843522294236898843726c941fe8909355087a4dda731d74124c537a69a38347259d36a6b1c9121266e10c49aa4d4ba2424cdc22493769a8b19442104d4383b65b5a63cc60118f134ae7088bdf076e371a694d1fb087a431a5e9c3a507760ef45e94d2183b65bd268ecc951a3a2ae264ac56519292fde2ac8bf69a3b15645514c958aba2a6a63dc62d2d7131e630186c898ab020c0648108985f0b6c8d54c2787760e945d64c0f981e0c141dd83bd1769303e1dd83bd180d2f563e487bb0f8e1ecc6904bb187420f6a5abc5972eb5238e022808882bf025404981f48107020c0af88e3034a1af448848e38106057cb4146b995ca12ac56f430d890217ba118c06d0849057e04181a511b61ecc104830d06120c445ab807b04621b1c35e80e32e0e58c4b588915288e042c0af8c790be21af418483110d8e319c208855d0c864d520afc2090f921f0444b815f012a559a35bc72508225dd42a142318106236c5ab8081046201ec0d2830d05ee0c2410487b32dbe5eec35d86b90d6e1f7461596310ce6514c4718101090a4aec25597972f79238eb6f86b728a61aec61585cf11b6263c4c8947d034a1ecc35696910216037caf495332a2a30bc613872508222ec425597bd2a32238caa294cb2f9a5f0c5c3858530152ec695982b323012d5ebc282090106043407096df0d721aec46d86732c623312437c66318b50c36b82830c8a2f121cafd430d8106145c36581a5061a2ec45ab86c701c65c1cb58891518a2316403b82090f921ab49db886f03f631545c595e3112d2d5e04186cb2dbd145e04188db0a2e2ec4040807b04622d5c36396310f82020c0d296b111b65b6c62d8d731c12198c1108d1d24c52ec628b978516af020cb6f451781061af40d285172f752636641855918f5145e46d822f0a2d22aeb5496fc8a2f1adc35e86bb034a5ef42b295932f7a5f8417a8db28107020c0d288ab06222ec41878b7f1d5a0dc459986c716ae236c607898d288e1f7410587b3164e145c5b6855d138221d4bb9946715a522ae5ab81a501062ec41b88bd506265cac59683130e4e1f6475686c7167e082c28b865f168615744554bd596ae06940418bb106e2383cbc18b491d5a1b1c6f380d704161ab428b84af2fce37ea5abc1a501062ec475686c717aa0c3c1888b7f164e2d5c64a83b92ed12f5604181a517623ab41b886c70d5a38bc5ea83132e562cb48c68b4697ab020c0d28bb11d5a0dc43638c0f11b61ab47078e092f065c3c5a48de70fb6159439397132baa1044462977b17a9145e3d987c12ad217bc32885169a43518412e4d1daad232e62b285591cc52f563e08a6b1be237ec3a594469763021cbc280872daa020c5d8867d0d912ec6043820911b6192432982893006556ca81951c810750540414bab8d3a0f62585ca7314ae297c52d8971147e1f4437d85cf0e4a5be2041c6bd034a2eac0418b1506e2069446d8bb10d7a5acc35d856517aa0c3c5818b0b09565e025eac5650fb61af435d86ad1612343c68f8bd52baa1c9c9af88c52ef634ca5d8c6bd034a236c17c82f72f562c6c59687270fb61aec59f87bb0d5a15942558e3516864d7c5a086ff2ac623dc3a2408386e21ecc46d86bd0412021c3e487bb0f8e1f0404193e129392eae35e81a517562c541b881a511b6347435e96b319721aec356935f0aca2f541878bb109562c2a68ec3710d7a1aec0d282f905ee5eac5a68b3f16362cb41e387bb0d5a15942558e352fa65eb45a14bd5961234c468f8db32d8d2ec6bc097bf1a352eae3d988db0d7a08241b88bd5010e1adcbee86bb034a1eec6d48083293604241ec949d03ca038406f80a5018e)) (q (ReplayFast.packedGroup 6 0x5ac6b5996b0afc719543e657e1acae19b2befc68108e55f7686d8d4cafb3012c45257d3850250d2be4d43b037d37ee45284889a9b37ec6a657c7af8e0c6c1828ad8af8f30a41838adc9a8b311c17886c71a895f0e3f685ee8303051c0a083ef292207d40c0953eaf6f03f433197b6af7f284418d8a22af775804016949100ce0bc2bdcc31b19095ede32f8c44af670864179401f802e007c044574dae9a12ec2568b1c80eb01fc03a57ad8c024eea80dc531203614a2bd5c5630b1a4e2abcccf892c455e5e317866d0c1a3e52b96c8b311421ada6adc6351ab61aaa683c6150c0e1aaa675c6e509b92bde57b972d06360c3c6754af795ee2d025bfcb7f061e341a57bcb6306222bdab96cccb2e5a37c2103c5b9040d5e0e66a972b1c1d5dee8fa92e7068a499276cc6111db15de62aa8a92adc31c942ae96e0995732acb86d70d1ae60c4c58d570d86225c32655cca315de0c6c65557778c1a08c2bbac6010c161aaabb0c08900c601a42534f05884e01b44534ca1997e32847828caeaebf01a4044574583ee0f2c0538da2870b19fc355436190ea21c442e8863070a0d82b5fc1652b124f6cb8796beae83033c0e2573d82b20dba409c81300195cd610588018fda17c209fc66b02731fac36b407981ea0af44008078800704fc0018138ae37362c6b5831b163d5c663268670acb3083c131805d2cb2088a5c3cb8717220c145c55717a71a10f49b3570987fe5c22626cb8b18be0edc6264c078756301a708c7df0faa3842618cd3718615c569da93de986b30d41828c5c915b161c4564cc78d0a331aab1c7db2ac557de39995f6a3031f648c0571384165de2a97c6b52a5d53be3b294ee8e971ccc3a5570f8cb25c6aadac76d2b6956a61e995a88ad3172c2b445398b9614e2a98d5552a615a9e32996a6a4b31b4c92c57098ca21872b82c6490c6219c2b7eccb30472324ab7cca9f155a130454855fdabfa4f6ab7ad6eb264a10e499c56eb888a10b49ac56e7a636110497a56db80d258c2b63c42d088a10fc9ac5681a4aa4a248c492b726ee18941328b78a3df245c8d6850509d647bab32cdef17ae162c6f655d58cc2231a005c197027a002c0555583856e36fa6a4c2fd062e3522a19ccd1095633226a9c65304ad34de69b82fd062e354a85cc67b28662132618cc3118b1331e3298cc69a87350c0ba50b1a16210bc85c555981225992905c4ef0a024e1a873cccb17360ea466050c9a416439c864512d985a314c1828c7090032004111510986020c5c4f650c38ca609622a3c5470b05430688490c1218613dc8635109a212143c27c912ca213443c27d91088e131b74384552d8db61c22138c2712202433c13290de84e309c491d826b23f909c6131827124f530ae17b8c2aa55b4a34549855515454a362ae8563150d49663248e098c5a19c269bce09060234da618cc81060a30c2501d259140629ac18089ee94070c5c17e8a02a4b326cc4c883051339480e6909507021a53ac11850ef824e06424c6c98d0aba159463b50e3a1c643bc1358271240543be92c8263251935466a890eb21e611048774d51a55a113c6a854afa95e440487b844121f552bea57844f08924bc2a57d2f708864c4a7bec08d056e3df2a2fc7c90f8e049c26f5415ae3212dcbb053b78c4a2de26e3c4312309354622192b09a7b4a7c62ad0e908864a8a5bcc2b72e692cd6096852c960f0a5c0c183cf073d2b4e05282d690d703249eb46c982461bca352d41501061a8462a80830d5a1a9436486a91bf621ac58749c18c6a3eaa435d397162207fc3ed945f2baa4edc46288c3166a5daa364c6a518aa020c58394ae8d4b0dc462a939716224e6c33e8dc701061f045698dfb10d61a94364865113821aa40ff8b0f1a7a55624e0c55b2ad22de2352c6c30d4921ae3dd8d51079e086cadb46a598aa2c149cb8ad3162237ec0ff87270fb64e6c33e8dc701061ab43e0945f09725e64aea8fe3118a2c3c47883d10d4a1d1488a861d0dfe35444e0952d16f232d44354ad398aa2b4c58254af8d522c5a569cc5516224e6c9cb8dc701061ab4a2f979912a22d245898d510d522b4aa3cc857295d32d63a58cb49fc71f6c7f1435d90e2218c1c2835ca2ef1f6c2ad9479208d303e5878c0f079245da435d6811be121861f2872706461eb4430886b1b6359441c2c1d1070935463dd87c70406060c1e795b7037a0e7414e8147028254fc9da96db2b7134f637e830306364f545d994631b623542587d6c7063634f2583cc5516224e5cb738d4d160e1d741d887db0b921eec3568371160a1c9cac19605161e23fcbd6944cadcf2c1c6a687db0b921ab4100960710e25814393837116095b6e07683712ff60ce259ec6fb0ac2164cac34b07960e2cf2b6bc4ab16395b562a88a5e9abb35743a356d19aba5c2288ac21b042e0b5a691cb4d07922c6a68fc4af17c92cd61de8d22960f2c1c59a4acb95962b341db8b34960b347c5824dc7a22a371a1d7c3af07622f82ab9c94d14ca0c0c4fe55638fba558a565c3ab07862b2a6e3cc551b8e1ecc588820b2ae55b361a591eaad675a04b598df0ad8f34f41818d58ad670c0c6a456b196822d8c1828b0ca93f08042f24dc79b8e445635080829b8f44542ec8c550106371c6fd945f019e12e4354949eaa5b0c0cbbb8bb2a93f07fca9695589b8f176462a80831b8e) (q (ReplayFast.packedGroup 6 0x3ad2738c44d087e3a7a44cc5cd0b92226403e8f7111766124738858303ca229cac98e3b0e023642738c07d307e17342e4889915322a6c2cd8f7111761eec3b484a10c9a3b042d28e3a9cdf078c0f594310b05226603e8e2b11321f04544c7bb093657bc2a6489980fa22640f584a4913338ac03e854d0f721274252c467114d12760f2849d0b0501f67b885cf0b9617342e4807d094a2aa472a8e29154e2a24715841b1cde153439988989cdf172c2e485cd02b63952715c54b0a9207ac3e084a6951322ec25285cb0b9239b479b85c9094a172c2e68e5500fa6102252c5cb0b9a12945448b75ae6a3962544c5cd0b9657842528e5b11761bec2f38e38894b578403e859b1ee222ec54484e7094a2dd4715841b1d8219b46a7c20b2be52dd6400872f2f212a26544807d0a9a076c2f887ef0f6620042f581eb0a9257847b888bb0b622dd420d88a70cda11d426d4a898b9e172c3d887c10bd217c40ee8a89114e16c470b4a8980fa1ec42f881db0a960ffc2f487370e5e1cccaf08f71117616c42e58b75151241f2252c20b100217c43d887b30fd2153cc018b7480fb01f425285e78b624ac226dc59b0bcd129603e8e6f0b363dc445d85c709b65bc4afa9519041a1ecc3db87ed0bd6049c5ba84e3094a183423a866d0bcf422c21f902a89b701f445d85cb09b617a43f687ef0fd2353a26dc07d2de601f42db8e6f0b363dc445d85cb0b8e1ecc3db87ed0bce1fbc5ba84db024e129c45384bb09be106c721866d1de539be45d85cb03ba17ac40085f10fde1fa42d88b7501ca353e26d84bb1c8639bc37d8e7096eb173c2e58e2b1c2d136e5af8b750df62dda03ec4031ee222ec2e785cb0b9a172472a8e29154e5cec20d96b900fa07c40728b71097639a423585cb0b8e1724c2698270fd639aa235c68f0c3901f62e785cb0b9238a4b5c88a70b9a3954b9d85450836107455384030b363dc445d85c708d211ac30e84cd0dda136c720802d1de601f4c268e6b0fd619ac3e6952918fa0fbc3828dbd0472353ac26c5cb0b92173472a84cd1c82171c37d85631cda3a0c3f3982680fb17242e58e690ce212ec5b880c300f93bce779908b08ea140c815407d8b92172c553807d02115ae62e585c90b9a3954b9d8545154e173c71484030b363dc43d986bb03aa1334720984d15e20ddcb5c584d8b9617243ab908b0ac639aab9dc5c90b96173c71485cd1caa100cc26973b094d61362e485cb154e173c71485cd1caa3dc40f595990a9e1f0439984a120fb11a430e4ec189ce41f427b84fb1d81612e25084a30f8207ac2a85849b07e17342e485ab1cc1610e250918d0d762dac25d8e5c995b128425187bb195960fe2bd857d0f76507aa95c18f2a5560f62d5857a9e6f3cdc735583b8b4a2a32ac9c5cd0b922a642e78e210b96395454d87bb03aa13449ec552da88a389a715c5cf0b9638aa84bd59309411da63b4876d0c39415635d88a6a09318a42798777069a54b2822d045085640aa79bc6fd1b2d3cb607284a69de7425c284850d1d8340acb078f369c5b192c399861c9c5738ac37d8e2c912b015428d93ba8ff310d4804459b8b36112c220901c8b373dc445d85cb0b92112c242848108ee3bcc84390551d8222543fc88bd089e3ad420684e70b3641240cb90770a363cb2851c051277542763f685e88d031a042bd50918d0218727b8c6371ee1417eb548eb49d83173c2e58ec0a093172c2e686db09893dc63168f712063110421f908a9ee318b479ed02b08964072780c0990059024e0498099114d3b060478460917722ecc1e9030917722ecc1d8ec091773dc479e804b0b9e172c2e48637090a4eec780848108ee139c84e905f032e023c2cd8461112222ea7b8d83d20620154c1f905f3096200cc2490a30c624244c1d8433090a4eec76090491e02146cc21808f050a3dc415e80f9007602b2c25c5cf0b962244230808f090a3c02c24c44b2121611e091802cb08b1fbc2f458438c9a592c33998418e5e50fac1fd83d08ee40c2c1ec43f212160ee2269090b0730b1cad5428f857e0df416d828eb06f13c46df42918c560a42c1ac08d16f20b6c2fa8292909f015c4275833a9aa1804a7f57fd897a12d46be50b9842642e2a68c20129a13afe02480671d7d5db6385871103a954a61f687310f991a463489528a7331af409f50d380e6434a958c20b0bd5487633486650c39459e90e82bd055e459a8dcd39904b9466e8cd8351068e46e2955d2ab256210f487550d9a2fa460c2179192a1a34344bb697fca1a7196421250d1a1b2434421790d2b063560421c91baab331cdc2a75221872256628cdd19b06924882c11c6bd27a6608c176582f8c16180c339582daabe0cdab13c6292c4d60aec158a9515861bfc513582baf822a4c37e8a14b053006c073825b27a55f0637d97c0b04f1bb437487ccb04b1ccc3e686ed0aa11d8e3b182a8b047039c15458218586607a118d4590c9a08c403993d2b03f0a0c9e7581d8c9e096ac0dc6e30dc21f32c0cc27d28fd60563a997f0b02707dc1e580a703415dfe3b4977eb01b1d9c1d055858faa164c380875d2b0a1772c05c62d0cd9601e396872b0c39600e0f584a6afff1fbc36b57f78fbe07fc25e85e4afeb44e41a49146afe71e6c0df57ef8e164f92bf6c0a504795f9e397854eafcb5f1c6198ae70606316ab59d3970ac6) (ReplayFast.packedGroup 6 0x22643b4861d08e2229c0f885450f9911a620e81d32de601f403685cb0b8e17245548e41154e145428f8e2b0836166c7b881d50c3a11a43dc87c50e5e1a3cbf044698a9a07ac0f688a70d0e1f3220ec1d32de601f42e585c90b562aa47208aa708d6107420d874b1ee241f220ec5cb00fa1724b7985ab1c82074c3a596f303a616ac2e585c9093611ac5538aa903aa129c0f584690839126e036863b093511aeb7985c90b9616ac5538aa903a601b47b8846b3096128437281d488d75bcc2d585cb00fa172472081d30e965bcc2d58f710b92172c5538aa903aa17242d596f30b96074c20d8aa7155201b445380e516e212ec734863508d516ae0e996f300fa01b42e48467307e32b420186e50996106c54685ab296e18d43b445ab80da1afcb8484db1175074e0e9807d2de617242e68e3b15322a6c2e58e5500da16bcbbf84670c6a0754a0f85aa8b5f172c2e485cd1caa119c2e585c90b9a3954036983f195a1464326859a8b571da430e84710b01074eb7985cd0b9201f471d85cb0b4a395203ec07d0bd2074c2db807c83a701b427381d30e7a1c6a24fc6e30dca56ba03ec1d30e7a139c036871b0b9617242e6807d1caa01b42d585cb0b92173472a876509ce119cbc386e5307d074e03e84e700da1bd43d485cb0b8e074c0e787a50b9a172424f8e5515362a64a6d85af17ea364409987f90746542c73087652eda1c2c3888799169e5e1cb3c84711cfa2a225a7c7652eda1c2c388879927a25e1c0f384711513071c3e647f9893e173403e85c90b5e2fd46c8813329b601b43fc8f1706ea172c2e485cd1caa36ec9d58fc7064637540c7877107391fe61dd8df88b5f139c03e849f0b92173403685cb1caa080c2d78f710e3e1b8c2e485cd093e01f42e595351ca916be0c28f970b5e59e43cb81c0893f511424f45798c9a592a24fc07d0b9617345ba407d89ce01f40ee81eb03e2039424f85790be201b42e585c70b922dc473584bb1cd21aecc0d872f00da153427180152a961aec2cd8e9f0cd65d822bcc49f00fa15e4273806d0c6a07c42e3806d0b9617240728b71097639a435d981b0e7a1a7438b457980fa07742f845458f72151424e449f80fa07c42e3806d093e606c07281e509ce17242339445298212841ff841b0af21cbc3e6876d09b618d430e894d0b363a7c25d8ef3156515e6273871b00d9127e03e81eb0f82127c2a744db8c764eec00b861c893718bc82284410ff101f6036807d09361f0426d85478dca50fa26dc7c12f1e01b42a3863503a9126e03e84e700da171c45384a70936106c26d85470af222ee317859ba0623cf22bcc40120f9151e2e585c92de62a9a26dc4010c764eec00b907c894b100431a909080fb01f4252449bb0361b9437081ed0a9901f67b8806d09361b943e0978f0d7e1b0c03e861c89371f045448e2a80fb1eec03e81e308ce151c251407d802e1b1c35d87c90f82139c2e4854f0a9a126c9dd9445156627f425d894d00fa53ac2bc848901920bec4e9407d8c36139c03681d929821c7a036c07d00da5b1403e806d0b42136c03e806d16a21ec47138e710fde1ebc45d85cf0bd6076410685810b36386c25d8b4e89b701f40368b510f62389c7388f712776168400880170bd6076c2a784db0849389e2cf95a11c4b076c2f54e238c1a184420d889896a301b403e85cf0b9a2d4471187ed288a3892711c06d2d8a01f25a8c06d00fa22ec2e785cd1c622d4437d8e230bd217c42d181dd094a389a711c8bb16a21bec036807d0b9e17343f4952c96a301b403e85cf0b9a39c470a859f0bd217ac3f7820d1c4612ec5a84e7180da511403e4e3180da01f43d996c48d030624016459b8b36140c27f84ed204a15d480b459ba03a13dc28490770aea421a036c07d1ee2173c2e685c900da388453d8a7d1c62144c2cd8e71081a1694265873709af1da426b86810c3939c67388433089a3a92738d03d086e3ad22cdc5c90b9e01b471885cd2ad2388226bc4d70b3538c62e485cf00da29ec2e68e2109b639c4718859b8e66058a26dc07d0b363dc439b864d2116136c2268ebd081a012c2d295a103c654c2718c5c90b9e01b453e8a7b0b9a388403e8f71117610943b4861d002239c40b1872f1c623a0423693d89d0317242e78e192776158c83b84f7203939c621280112d5201f47b884cb277639c482f8443203922660ea84a1094e11c40f5841dab321872036c89900fa01b426b84cb08063dc420e85132776119c00b81d50941144e289901d085640f2289c433087e402220ec07d08ce01b420d889900fa135c26584031ee210749dd801703aa1da445381e50902160220ed3c500da107420d88990a8a01f426c84031ee2172426d8e83087e39c428988a701ca03a45888e810b8e17247798673010a55cc0164e8389b64f14036841b1132151403e84031ee2171c741901d08863ad428988a701ca3b0477982870ce53bce3f5866b0f9a007c3b44ec18b922c42289c6bb050e2bc2036c07d08ce3b0403684db0c9a592c74f406d80fa119c760859b1ee2144c845864d00d93b062e685c93085144e03e846711323dc4219844d1d8232b4752851308193b0603e84670b9a172454c88990b363dc4760806d884e004403693bb2b26229a760c4030d86193420f88a71d7a03a4206804b2a71226603e846711313a7e738901d0886)))) (q (q (ReplayFast.packedGroup 6 0xaac76f823b069a0cfcb37423b9e9e00ec011870504c20ab4111882d106a20242fb8fcb047605c474e805d00f108ee1f783eb1e1a599c806808f07f20ab41d187050422077c1f68f1b2526065408980a90fe60c0c11d8bc880133d3c156829307d60fbc2d18fa52cce1a0c166900d05563b7c1fc808f001200ec3828261055a0e8c1f581df07de3c6c949834b032a088c5d78bad07560c745da831b0d3e2eca004cedf0076008c38282610bee3f2c19f8325044609044168009107208fa2fbc3eb07da0cd2192cedf07d60fbc19f8d0d0e0a00ec19f83252cb205c474e431d9062212c41a8809063a0ea405445a39e9e0e8c1f583ef05160b5c052847d1f960df419f8d0c85271c147f387451f4a3c341498e9d00ba099c2fb82ad05aa0b4476f96550b463d3a2fbcfe70e8a3e942fb82af0e2a3d3a2fbc70505263a74133805d1fce1d147868fa50bee40bc38a8f4f006a1e942d1823c8e2b0fac0ef81e7209a0f641eb96292fe50a4e7f387451e1a3e9438283ef0f1a0a4ca048f4f04c20abc1438c0a85271d1438287c903e20ab416a82d11dbe3d3c38a969b00760a4c0309007114e5b023c6cfe720521e3415682d505a23b7c7a7803b0e0e20d440486a91dbe5a6c1f5884307b51e367f3878d2aee3f9c3a28f0d07de3e941598f4f0bee40bc3d28f1b06a232223d2c3eb07da0fbc644958b2ce51e361f58edf2aee2c6411e474585963a4238ad669014a3d3c38281f103be0fbc78682612022042c14380f915b10a4e7d287051e1a098414946878aca1f6c33182390166370447781cb2e851a063508e2e82db41b40b68f6903e617440f085d7179e003426d9041086e3ae4a04828528da1a8433bc10b1c5d17e6109808d0fe5136e2ea85d700f905b63409027090a05b475c80db208241b4219908882db3be40b6909f0c52136c82c826d1bfe3eec5bc80f720d9136e0b6909f0c523be4136808f007619dc7a9416d9df200ec33b820f04da03d426d904107ee10f4006862f0e2a41640478687204e02b40b688030fe617e4b098f328e2b37fc7dd8b790c5611dc81344db84da05b401d86770baa175ca498f9309b641646ff8fbb0d7f0b6c2d144db89b61a1c81344db811e0fe42eb85d529263e4c1ff80f504da05b401d8677041e089c83d80ad100620fc3f998350bf2046c7dd8f33000a3f7434185250c9a1b9c26d416d8baa175c02e805f02d91a1e2ea85d7089210c4006807d20811a062eb906d1eb610ac221800d20825b0475c46778cee0abc7dd46778f8e07cc2ea85d7057a3be4ad682f1090a524c813906d085641022fcc11502263f745b7907a8be71f5c47d88752ed621ca2d7d36709ee4d722d5c71327c9168e04682928313062409742938b4617d42f993bd0525168e9d185a3105a17e441f82928b473ba49d1459b86461d743e886fd2e6621644318db08a8f51e44334545ae1e03bc86945138b1a240a26bc72f0a91127e38a870d0c39126e1f786c50f99073ea3e86d680fb1934210406d839e01b424d807d0b42135c31d85eb0bd207643f6849f0dca146438b407d80da126c31d81cf00fa173c2e585cd1c3e144c28f85b7041617c440087b10a8e1c5a289d2b1039d135e3f485a30bd1127e2bf87af0bd106360c68680893b011478041cf89363dc424e93bb081a0144084807d1ee212749dd80510b9e172470c81cf17ca2d5471784810d3a1a847198cdd0b32029c77b449d8b9201f42e78f7114fa29ec2e68e210b9638a4036851f0996102c26b95310e6e078cad0449b80fa3a7c2cd96c10a25073e03e85cf0b96172471485ad039d11c60ad81d3840605d20e7c1cf00da01f42e785cb0b9238a424f8f7114fa29ec2e68e210b8e074c6e587712c8211c464d81c488e31dc4b2083eb093e56d430e873708e21c7c3c586a90f9a511c33b41d38b9a17242e7807d1c4229ec03685cb1c52127c7b88a7d2b6a187439b81850b8e074c23881c3113e077c5aa8de5093638cc3c587650d521f3466e944705ee34fa24dc3ab01f23b6a238c49f030a1e5c0d7871f029a54c20e9c203037d073e036807d0b9e172c2e48e29093e06147b885cd1c4211fca77857d09961c7a03ec06d0c6a01f40e781d300da52f43c685a50e3d073e23885ab093601f42e581cf0b92151424e8e688a8b1f9c73685451c0116ae03686f50f561e943a2844b0e85151647c887b2c0e365a24ec4710e7a01f403686cb0f161fc224dc07d0b9617343f7849b1bee395c25d8b6901ca0c444358cf0893701f43f487ef08e21cf40e987b100da3dc438b849b0a26166c20d866c8937146428f8e250a9911c603e849b03a61ec403684712e6a4ac43f4943f0a2a3dc438b449b8b9617342e48e550fda3962238c07d00da172c2e487511cd511a62d8841d841a17aa0e9c07d083a1fa43f681d300da1b9c37a87a90b96073c3d285cd08d2396c6fb8e592562161423585cb0b9a0e8c1e183ab17e64e7c6e9446b8efa550c9d6446980fa01b437287b1287d10760e9806d0dca01f43d885cb0b9a1724a1f8e5483a701b4372807d0f661ebc23384a1093a229a03ec06d00fa5bcc0e9841d0dca1b8423584691cde1532234c5cb0b9211a2235c41d03a65bcc03e85cb0b92119c234c74b1c8110767b881d308d211c420e96f300fa171c2e4983b08d511c6201840107fe425a235c1d51c46) (q (ReplayFast.packedGroup 6 0xc5469c4bbd8d424fba5dcc7e70dad129637284a4975b0b147f6423b857e08ea58cc7b10f821b5a546cf6d054a026c17848eb890e0702468c6bb2565226607182f090df039482a486d8e5e153241dc683059a502a1c1c1ff070520ce32f886e8eef0fbc1058897013e54441038a8c8e931cecbcf466f8cde491a3a2c65f11311afe1d883232b1a573ca9b45b38b661fa42f745fd82e607d22bac669300d14561a3834d06a246da1e6c3cd068a0d2c96443cda3a60cfc8e142c1848a0bc215bc7250aba1d2215ac179076e0682115c5911b4508961439376815b02b4575831b18bd02b618b8319169902a628f97f0811702b47fb808b001202a47b182d1109d02a604580090c6e02b47fb870507d6077c0f380a90f2e0f641ed82d504c23bc401d822b00ba3accb15840d0a3e06fa054c0ad1fee1d147da82b5011600243e481f10f6e077c1f7908f0c52089416085ef079a345424284771de2229c83382b7011a02a42598d10879b02b47fb87451a250ad60568ff707d6064c1ed823f8d520f5a112c3eb07da2eb2056c08b0012077c0f383a3044a3caca91823f032a06640568ef0847f08fc15a83eb17722eec1d386a91ecd08fe11f82251e560d047918fd6856b089479583a3011600241f581df03ce0ad42418ef1037a065414a42b5844a3cac1d183eb03be079c84281c103320a56b198bd3075e2f2a11fc2251e56423c1a782b5052a08fa15ac7bf07461edc160879c847f089479583a307d6077c0f396351de10896045800900aa08947b188d107d60fb4ac58fd7047e423c1a182251ec60e8c3df87b703be079c842879d0eee359c6bb837d07523ed45e38eed038508fe0458009044a2fbc7b142258116002415a808b00120894292863b07d60fb4ac58fd7067e0e8c3df81df03ce161411f871f0dca41d42bf848508ee3bc40e190530336159c5df423f811600241f583ed2b163f5c19f83a303be079c3548485047e070c7b3422587d60fb4ac58fd7067e022c004805507461efc3db81df03ce423c11290750246146c0a782c1210a1e740e187771ace35dc1d380cf195d0b0604584810011089684783eb07da562c7eb833f0116002438287bf0f6e0fbc11282b589024212112c629074616143bb90490f3a35dc6af8d1b11d6359c11c8837074e089214ac08b090a002211fc2b51d223ed2115c2ad0e0a1d1435f8fb4815b120c842408b84563cac05680a5011610140ef81e7051e3fdc0de823f032a3f5c7918f99211e14b48d6834f177908fe04580ad014a08ac1478ff72d1a3ed41be823e851f0fac0ef81e705a20f5cbf983d8847f08ac79580ad014a0fac0ef81e71fee06f411f422b815a0294045968d1f6a1c141f581df03ce0fbc8268ee71fee3f5c1be82db1a1a34941a18c27077a423c0e187951a5d02b604596291de1022e202808b015a3bc4421823c815b022c3a28fb5051e1e5c7b180430e0a0fac15b83db03265e64148408b851e3d8c5e78fd7008618ac1f583ef1fee0cfc1e682c1163208ac41a8809052a3ed434182ab011602b407c9066852b0cfc160822b105a043c41f808d06fa0a5441d94390bfa41d4829832b0dca14542ba811109c50f361e68f63179e3f5c7fb828f0c6a010c315840507de3bc411e95ad1f6a0df415a883b20ea1b9428e871e879b3d8c5e78fd71fee0cfc14780430c5610141f787750f2a2c64778823d2b5a3d2c7da883306fa0ad4436883b079a41d40c981230a3a4e4a58cd0851ec62f3c7eb833f051e010c31587bf03ce0b0411598372cda20d483a8f2b1012503c7d785812cd23ed2147d08f1ec62f3c7eb83470e0a0fac1f78bf3051e3bc4ad68fb510862f347fb484387d63ea2147c3eb17921424842828f19123fda147cbc909ee41d409184e7179e3f5c02183eb07de0b0458c882d106a20fc404828f1f6a1a0c15580130116210c0a7428f851e1c125e4cbcf1fae0d1c5e487452b063ed2644c1b92c5d2fce7b18bcf1fae0d1c31584050e0a0fac795823d0a1e044c4768f31210a3fdc3cd83db032609847ce4bcf9f3241d4791908f080a11f41f583ed07de562c19b83351e56184c01182ab1f6a0adc4794bc99fee0b046df4bb59dda08f25d6c351068e3cacac58fd697531754ab24b7981c62dd6102978c96d30294ae84b5581c6145c9eb4b5181c621aa5a7c597076e52c258cc6291e812a360f481e703ca078c0ec85f10bd61ec42d090ef0a992a2631589a29177011cc2348998aca1f7c25b97d490831c141338e8c907320e4286850124c920e6934850724c11fe6b1481088feb3c1c7558f728f57354ca2a86d68f531804306871e8b370ec42cd47a58f761f1c3d9965727f91e362bb84dc8e2b5f7c244466f843e466c969834523b902a601d822b1f1202a22fbc60b0c0619ba2d7c5af2651168e220934686ab086cbd9432587de1fbc35e87cc863b0ef437e8354852755b40de42438fea090a120c3ed07de32241918c8a847f0d040ca8bb8847700e40ca80b080130fac1f7829300123a447d28f0d0562323c64683a51911002614983a303be079c1f78009058e0b4c7d28f0d1dbe08ec7e58f231dce40bc78d81bd069e06545d4423b9dbe0e8c38283eb03be079c1f7837d051e21049df823b295a3c6c0de8195175908ee382828105063a747c6902880130a4c1f583ef1e9e00247868683059a) (ReplayFast.packedGroup 6 0x5aa407787772a7a4ebc5e28c330112011c5ab868309c60aa40b2948727de0afc6a491a5032a501c0b9922d2b720d045ca4de79112119c43696a91b66521c5ab93ef22a645d415d8d489b6754f49d78bc501de1ddc06d83ff008a126a6acc38f0bf935261378b5711125aa4a9e93af0d0e1ddc077846710da58040b2948707fe05c4a03854d186a4bb46a4831519453526b548bc52a7a4ebc343877701de21b4b008165290e036c1ff8171280e153461a92ed18662bba641c3c305292f4e14a8bd31ee931ce6398c830ac631ba639c5650abe31ca642c3ab16792d5e3508466958b58dc0df4777988e54f481144679112119c33a96c12a7a0dd4a5c44e381b60ffc009849b98665d7a233c889190a0fbc06d806908ce54f469c9023084a58c40f281dd03d6038c300860b0c1a195417694c5002a011c3bb829706761d245938b5709360de4c20875709c62b14ad0871e89c71d942d584e296af0de43f68e2f0ea2436a3bbc069111234e4071969c88cf22242a296a7275e35246ac84672a225a72233d0d308ce2f143458687188e0fbc06d950d0eee1aa40b283750a9a1fc45ab87cc9ab322246abd3c521a5352662393af1112434c5e296a70a8a036c1ff8c329a7734ec1a683cc9a7734ec8d38343232d34ee1a0834f245d30eeaa98c3b07563122619c16518664f6a69cd53d2c620bc2642c0492ebe038c10493ef29aa1804b548bc5058a042a3c7c78f0f0e1f3261bc2cb07c130d637286351b6130ce1f78209010207d4093809d2f752ef691d826923f922260e68889177a2c4a614c5651b112ef60e686a12d052d5ec138772958b509c3b9964b0dda6102444c1cd11125a0a44ecac515ba2b6c2b28b56911739bc36b4889839a1a84bf24833879e5262343c6550e76592a321c7270d0d115e0b381be841b062ca9941cd84120734072810b177a0834b8780c91be107365de8c33010239c4106970f00d201dc20783ff1db2408c21286010caa0734af4864318b630a461a8c51095a20cca97889d1116115c2b1943f099e314a400d33726f2143c8f34643a9aa5ebca1f84cf081a20020e6cbbd18660834b878077081e30dc6428c310c8634ec8c08e810aca198c0e684571112226c6a48d392a5e379a6a4c301282234c269dce0f060234ea642c86b1be130de5de8c33041a5c3c03b840f1be2316c6148c3518a220cc256952f113a222c22b85651cad2ef610494fd10da39c436b87ef18660824106970f00d210943058c37177a36cc35082f528652ef65de97ae986f31646148c5d18a21594255928905b64adc3509452986739c46198c3710da5ffa61bcc37062e083417e8d570cc61f7461982090be24ac410387e917663564b9f887511e25d442d88bf2986f083461a87dd13625c3c6f88c330102082403483ff29ea03244358207186e532caf48b87204610940fc83c30caa50fc95884d9099e16141f8887311ce565c3c186fb18d930ce104820d2e1e01dc2078d49190a37c461882010fc603247468e83186a15942f2949d1182197c44d8c332a5e53646334e8da9b2190a642ce7110da1b5a61acc3519093a0e3f18201062e0bf46ab8e818aca198ca4e4d499a9208343f8970f0d5237c26a4c2091d023524a6c8ed89a930824b87820d1d02042c072902307fe0204af48d4906f13a0608087b70f62020410480db00d20ffc23f886f1db2408c0ad815f005a049ca1f4e7d81025c52738c20d1cdf1934a434c1784c2305a72cc59703f653ea72bc86b186138c632a872f2c9534fe2bb8772969334fc1308b489a7f45641379142841b08343f5886d0dae5b04072886f041238c2436c6bb2db50836104820c8cdf466c3374801a52a10fc5e4420dae1e01a41ff88010216039476c96c120461094300860d041a042c072864301be4c8c43688bb2dbe1aa4ab38d3f025a52ec38f97af21b638ae7158c3c8c8730c42559415096e350417e864290030324b6f420d841a20024d8c9b1131e0c144cd4e3188fe042a715cc45060a309261bcc37190e0c1462f4e278cfa19fc3e64df19be25b7a712c30f18b1388ea638ac49c3f266c4908303131d386e0af97da9bff30f456d8303184937c6b4e80831131379639d95fc9bbb1af45dc4dd599462bbc18a8c0c964f37545934d258dca1c7a593cd731a4a2c9a6ecd1f523420d1c8df4dd59baa2c6c18c8c3c9bab0c5c18d8ada9ba71a9c34a861c9b970b8cab58f6c9b830c5c5a04db1a88e187434193c2894b36c4252847b0a5136ee185830f18b920e641c91a09b6311ec2984d2b8cfa1a0ca6b4c07a46e0af48b94bd19a56301c5e883c31bb9301e1d48c069b472bf4b5e8d009abf180cb3f4d5398ce12cc6404d498e9204b49ed4d3f8e5e4232388c70b0e221872697d64d2b45349618a8c4496ff5e0c5bf972b2d9d2d8e5b18c71062a37c268ac3190636314a689c3c91b91344631396e29a1b477427f91d899170b0cabb4c8985025842398c73106dd309e94a8bc909d613f42818c2704d2098492f92671bb249aa613cc2704de4a4494c8dd92535309e90692051bb248225f9cd491a660c046f84bef8fd6073a586cb0d05fe0bf45a04b0d9a660c545864bcf85e24f4cbe74bcd869605c48d84a8d8d062a325e5c2cb2b552f265e491ff04d249125e4c26f04c24a0a5a4c26922a52c4e4808b1305fe0bf45a44b139626))) (q (ReplayFast.packedGroup 6 0x25c42c286a113925d143e8973514dd30deaa2802707fa006420084890d420342166c93b059a30da619c20b1ae9241e49d80d707fe242445094cd2bf2297a099c1330e02542a2a2ca5b14e618640158607142258f438f8da6859b30cc535831313921aa453987d311be02942438545059a0b544b893c303ca0774aaa85ef14c6553c2c88d81147d237e535831313921aa453987d31062295c35784b507fa100424485850b4216e453189711876565c48388df2e6a1b4432f8a6e986f29ac49d883114ae12d453381ff0fbe30dc4b88d3914e6554446188e718762d3cade8a629a7329ac18986a9139131ce0a896d4969f1004201952b169e28fa61dc3c92f7d30de4188a5714d60c4c4e480cf0fbe07fc25a83fd0802122435485850b5a16fc53985e314c6296c461875b11ce1de438097be986b2f345314c3383ee309e103897098231c4cb124bcd8802100c3b2983c971716b434348318d8e20c25abca3f0eb654ac5314b4994c61a1c4b847a3882254942ac87a290630ffc20080ef09511d8e3b1831505fa24aa3b1c9230606264232ad8450caa1d8c42588310d3a223444ec3fd08062222446c6190c0e1c7a444d381268613dc9c5486d87fe100c0ad854a9097100c2af85630aaa2ae4c208a9a90631a1c4188aa90b1a1a7455d48318d0e164c2c3869d15611d8ec2286550802100c4bf87630b26161c4c48f3b12f51d8ec22897f0caa1d8c48f84b90abe4dd23bbc6bb09411d8e4bf855f07fe4ecc4b984ab26ea164c34e89888d0f0614aaa4655894a25d230fc3ff08021ab435784a914e9129625284668bfb1aa454a44a594b61294067830f13990e5e1ff840101aa035c1cb4545aa8a138e0678d06894b031c4a1449b81de4f02233c3fd0802122222aca2f1daa2a1a1cbca75278227ca192c34d245105968e391cf0ace472a023c75b29861f4437d88b52ded00be06d888907de119c4368b57008e00bc3f587cd072e54f4b6086d6805f2224233886d16921ddc06d83ff005e038ca468c33275d00be444804702e600ba053d747246d011e32a86872d524ebca9e402f80d2022400985fd1112119c4368b4916ae0fbc06d802f008e3f4c3b1404795ae036c43680690112011c02287771846029caf98c1c814f304c61085652bae029c0f280ef02ca3052053c8cd10f62304431815b07de225c0538c112b725cfc5c240a787561292017c0db11120fbc233886d16ae2d240348089002600bc2fe8455014e54f407783972be61f343f3832518b2159424d8f6c894b1d749d3449b87de1ddc44b8069011201240ad886d1692036cadc838f2d4648da192c46710da22241f780db16ae029ca9e83970f9a1f9c3bb80ef2be617f45a480690112004c22a815b061e2b945758683055256e444e40a78bfa036c444846710da2d5c034808908aa011c0228077084a434c3058d393046034c0f28fd32be6029c1878adf15ca2bac25597d6814f316456e8c5f03fe5d2c25c82bf014e56f45c58c570b5a06fa017c5fd1112119c4368b5701b601a403b802f2a7a34e4a46842501a607940ee80890c161954022804730463f4caf983251826308c6108c1502ca3072192c2bb057a11541928e2515c911566dd8ae8864b5d2c56f976915b905962b29769298e0e8c0de8b84805f2224233886d16921ddc06d83ff0a8a4ebc0b284a5005e126a0b2c0db08ce4ebc343888916ae0e5c192877702ca21b48698db30cb215142fe960100ee103c1ff861f0c4a18ac314867308aa0af48bf8db12bee103222acc1d184215943a3888d08a91296233886d11120fbc06d93af0d0e2d5c1cb87cd0fce0c943bb85451692138c0b290d31b6619642fe86cb05b201a41ff8171280e20c415e82bb114e3db40b2960118662b1404483e1009645cc2528c72906305c410f8c1d1826308c61093a30aca20c4a63884b170a0c7c25c96dd18762b1610195b8872f21b45a48689072d17f6444846710da2d245ab83ef01b601a49f78ac5186a1a0c2fe8e310fd609843e683972a7a523454696c101120e4493d804b05762f345e48c271b7d0e5e4368b490eee0fbc06d839696934fb42a293c28bfb119c436888907de036c5628e310fd61f347138b570eee2d241cbc545275e059427182a9072e17f25a4cc3508ce21b444483ef01b62b1471887eb0f9a2d5c9f780692a7a34e4a468a8d2d8207940ee80890722011402381bd186e2d2261ac46710da2b143f5865d0dad2b165ab93ef11121ddc233886d2c02036c03483ff186a1804305860d0c9a195432c9391304634e4a4681e503ba07ac0448171252a0054022804b0a9a2d245e48c27158a11147e98c3704c20af48d88dbf06a21c6494d4c379fa6469461b923b057e06546a4cb99062a2b1a61acb5711121ddc233886d07de036cb54953d01de2f149d7868302ca138c1548d591112119c43696a91b662d5ca9e93af0d0e1ddc077960102ca0d5c9f783ff1a9209bc7078de702e2501c89c91470a9a454461a8d9322a9383e3bb96a92a7a4ebc0b2868706ae03bc436960107fe05c4a039199243e153491b8c351b2648f26f3c46701b621b444496a92a7a4ebc3438b57178a1ddc077960102ca4fbc03483ff057e30cc044804706ca153461a8d3b19460c545774d4996ae521c9f78de71a92383c91d4d49857a3522707c06907fe036c444846710da) (q (ReplayFast.packedGroup 6 0x125c0a8841114be3b542a88a2b0e461cbc53787db0c86234c4ce856d010e447c21893348a6f2f3401383fd0b86031c38a4387808e29cc5e68a63026605dc0bd817d12e228fc2e183d3113d072609980472a3229ca099c2cd2736011c34e8a72808f04cc53387d5008e25c45ab82cd13de0fa467e87ad0a7e1a1c5318589070e296c32a858314de2d2452f88650ef22424464888f0bc617740e485370add21961c38a5b0a7e011c4b883fd08061bd40a4852e8cab1f542e483fd0806234c47f87790dea149a1c3c4e7008e14fc1c3865514d514fe0998a670faa011c4b88b570b0a16fc52d853f008e25c42df8a5b0b0a1eb467e813314ce1f542e48b57059a27bc1f4890911fe232446985dd0e46154cbc78a5e8f5b0e1c535813314ce231cb4b43878d96011c4b88387018e0b34a938a028a7f1de43808a10870f0b34365939a8267309c023cb57059a27bc1f483fd080204cc53785830fa233f46c08a6711aa0edc6dd88d3121a23fc43283871392011c0fb893b019212242c2877e808f23540998a6f0fa22d5c67e82cd13de0fa42c18d8114ce36ec48688652bbe0c843d681791ab21004201882502a236c452f81531456011c53185a10af61ee41b78371291d011e16689ef07d204cc53785830fa22d5c67e8d8114ce36ec3d688d502f2356441280471b62297c46b888f06f6064c3ba83ff0b2215bc29c8b0b0a7e16c49b140479b02299c6d88a5f11aa0edc0998a6f07fe1004a228a630942164402387b32db2296a6ddc5cb0b9e298ca228a5691ab23544368a5e91ab36fc0e58dbb026629bc3e88cfd059a27bc1f48b570b06100c2008a3f2a56298c2e588d5115e5b826dfcb570806100451f952b14c605ec0998a6f0fa2160c16689ef07d233f42e587ad1b02299c6ac88251b62297cb7785e714b536c60a88db09b77100416689ef07fe295c4638a6b231a0c1c49d4b578802100c3ae8b569b0333f40998a6f0fa2160c16689ef07d2100420185c903f6165c6ba85e11182232446b960516ad33f616689ef07fe100435686b50942295a099cd592e6a299c3ea813314c635d45a48a5f059a27bc1f48cfd02a60dd45154d59859a27bc1ff840101aa037449d918d14ad04ce099973514ce0ffc20084032a5616942bd95550f7607942548a57147e0edc2cb81930eea0ffc2008a1107b6206c980848d261104ceb9a8a6703f61f54200840314b63564a958a3f02f20edc3ae81331421356652d973514ce100c5318d590b2e07ec3ea8553298655c42f048c787fe10043bb42cd859a2842435c0c905ad0b364188a57059a299c2558dbb118e25c420184011b0254ac531817b14e61d6c1668a670faa0f240fd813314b61644a4288b102621bd4a3842cd859a038c5aa886b118e341a6c0c2cd118e181c01386151b0236fc15494d30d5536fe5a882cc9b030b346dd88c7147e29cc4b8883114ae009c30a8a67103612c453594d30d420aa261ac5851b01241e8dd866f085e560229ec53d120e2622463cc351b7625c46df8a6703f620c452b82cd01c6231c2558d750d3a29ac35795d5133a121ca8e48c79b7625c46df8a671062295c166817b0b1607ec2e783fd07fe100c2558d750bbe23044668de70d521a744e48a6b0d5e1f7c46389151c1e4cfc810932b0ada124c20888d3104a297c39195ba9c1f162c1ff8449085e021c88b4de78b1610049b64dbfaa320b326ddcb790599145628a83cc86db0db412d4db38f820bb26d8c3ff0806152a4e2c401080605ec0bc89d12a5627126d3ca351daa2a6a6c9c4ab2aa124ce4998ed5128d34e63ed85650bb931ce1fe840327124e0c2789344987730ec55c87df157930ee3ec87db1569241e4838aba969f25ac76a8976960f1eec9e149078b162ac246fc40108063cea2a2d4832aa114f629e85910b2e2aa229ec97f0b1225ea233c4670b32165c547446792ea164c4bf42cd90621004201893b14ae0b343dd86bd14d60c4c4e485450af6298c29e897108ce299c3548a730fa61d6c2c88c3b120e1dfa233c403080215ec5318a6b0626272423380a5169e29ac3ef858b03ee20c452b84b502f6178c46194011876574229ec40308020b343dd85450af6298c35e8a6b12760c4c4e4883114ae12d435687c101ae033c58386a9147e29cc1f2875f02fa1f4c46f8a6703fe14f246fc545059a1eccaec453d8b9e0ffc20195db0b125914ade88c1074622d446993a90ade14f4b6a4545859a1af4535893b062627243dd87c11062295c06b85cf07fe100c2c2854514ce07fca0d88c1119a22d446f89710b5a16fc5838a6314b628fc1f2817d120631cc41248df859a1af4535893b0626272446f8b4f8d5229ca46fc93b0b0a0b3435e8a6b0a8a299ca0d88c311ce1f7c61d8b4f2b2e298a2a2ca6b1062295c25a85b90b6e16c44b8854511bd2d26397978e8b070ffc20187270e4a28ac76a8a5e859b0b3449d883114ae34e453384b31b4e07fc350869d139229cc3ea8b491186239c2c189710d0e298c2c48d928b07165c2c14b49aaa2576c5a44da79062295c49d82cd1a72299c25981ff0b0a1a8434e89c914e61f542f188c311ce160c4b885ad14c6364eacb83c71421160e0ff87d50bc6230ca00840108060f2cc0997451cb205dc53187590b0535d620185650ab229bc6acd84114bd34e649d8c370b6e29cc2d08a632a8a) (ReplayFast.packedGroup 6 0x16dc4468a15029e216a277c02b0032100c273853881b3064c43681a30056006420180d9092613bc0d088510a730d4c275814f239513be277804707762852277c553008e0eec50f449390962a1a1a9c3fd080613bc28292f281b321b42c28401080603641a98a9b152e07eca9585a7148a2a943ae95df0faa0edc6cf8863026223fca3886f50ef90d4e06c855906a506861fe83ff080606821a9c5a515510686979853525dd036606c81a114fa20c44ff8047118e0c1455a41a181b221b4023855914ee20c44fb84010342251c4378305153d0686418830313ed0366273886d034616142de80d9008e156455284ab07861f8c0fd817b290a178c09888c328e2239c37a897081b305ec1f983fd07fe2a6c48d8abb0eb6011c1f181f907860d4c2b68821111e14e40cf81a10ade124c01c811524664bbc06c887f151115b61e187d712121dfa1a9c3ff0802100c97d8535260d068e436882b0ada1864015860703461ffc543835315261e4c38f881c90b71864015881d87fe0dd419c8865085a46ea3c9c56d03462a1c2db885086a74a340d1c6190c0e068c39e835328e21e6438c4353834606e41a989770ab624ea1a9c82b06a6068a2dac5bd15490d4e0dc81310746161402387dd03f20fc443a887910ae208418e896b10be156c3c988e11561068e41583a30b0a1004201885b026206e402381a306ea26141a988791042522c4b58a4f2a562aba1a9c87d2e7e5dcc55c8ac30f9e5c4a0d1c1b9008e05c409883a30b0a1864010860f0e42068c1bb825b0b6a26a44bb885f103a215c4d0835290bf1004201948b12d62914a958a968b6b0084307825b11aa16d4a9b89a1132d16d6010860f04b6011c1d1858510be2164410887110fa1e4c2da896b12be2686136826121b91e4e1d185850f265c4c2d3897f155225ae0fc817b033d068e1d18aa3130a28e446a81f92a6e217c42c882110e2068c0cf948b2c0e0af44e28a4f07a22b0a42dc6190c0e51c43cc871906ea216c2dac3a3008e238454b8ab1146654dc42c887110fa5cfc55485b512f5216e41594710dea1e6430c86070e320dd41d1804712d62684552885b2a6d26862c293d512e22414485885d10f654dcb9f8a9b0b6a25da4b5c58514764f544b88a35121616d443d973f12d5216e2c2885b10b2239c438887d12e216c455d49718eb61f5c3be48e18802100ca9585a907b523561ff8403244e14d4911482b8ada20ac46a88e0927716c44bf48e190da285a46ac6190056235419c855d06ea03f246ac86507fe100c2ae842d24464b548b492d90c561b6c94289a290cb0ff41ff8403259a14d496548518ab22a3a415c6190056181c3cc871911aa186430383fd08061c645a48753142e20ac29a92cd088a4b82415c75307fa0ffc965844525ad15b6273802b07fa0064201856d2cba47ba2b6c4e70c32181c2b647f3855e0af48b1473f83d21f3236fca0d1daa285a232c0430c56214423244c98c565d4a263c2cd13e5105e16d90b8882b060c1cc40918122181c00c823301220a0432a4225a5fe10bc98d409181221054112865507fe10ac220828726c9089632a83ff26aa10bc1124415882a105c1fe83ff0655105e32a8019004205c4044860707fa183c201867313de1d4c296441587fe2842195d7cb085611049b240ff834607dc07f40919056219404881c909ce18647a3409187fa490c32a84c901220d1449d409187fa10549a384c92486219404885231429024620183fd267a046c107946723ae57c420183fd267a046c36f840126620ffc99480270c2a0fcc08788a30656131c1bd84170fe6024404792af0e7e45f220ac40307fa4cf4921840126620ffc99483f3082a475c415c1710ca9117e107845e89930ff41f983ff265210049988403267a490c96789a1268e10544b8445f8076023caab44158db618a4107803f11c2045441688371146131c2648415082e20ac22f87f2934318640158607067226841ba8faa93431e54432c65507fa100420189d110ca4cc499e8567134228ac50149a188060ff499e865509ea24ea432c9d1134213c428588649343006401086551342022412f8403147e295c92e4a3f8032008432a89a10112097c2008a3f14ae494a51fca3f13a1295e3158b20947f19542b38a0308060ff4515c1710a5126861fe83ff1342490c508d24b08564952501c40108062a2c46f95550d0e15ec54a81d90f5e17bc23349a193a2195430c860707fa0ffc200840302e214a44f789a126524d748ef934f09e223cc5459367179a1c7a4d0c3ff080619540b5854b07fa05c429489a118e610bc99e84f523ad268604389a1150e104453a8831291e4a524f7c3ff080619540b5854b02e2021c30c802b0c0e183c338867327661d4c1ba81c906722854543976f14e927461fe83ff26864d8c21593749393320c5e949bb8d5227424cec1490a5125c632a83fd127705c48eb48d586ea0ce2432c655080605c48f647ff80560064b2e47ad93b20c6c18382cd137519561fe83ff1b51177e1828a228b0709f412d456d8f321c7a29fc371067113e6903826130210e1e31593a283930ff420191ad268e04ce8fa84f92709037651d8ed51549011e0e48a6707fe04cc200918d14ae12ac16689ef01ba1ad46ba85c9008e29cc1f483fd08062f341c3853714c625c42c581fb0bbe230444d87ff0932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xadc54980d90a2213dcac38047077a03f2288c131056e2a4c06c97c10a21072615b8a9301b2072229cd5fb186d0d8e6a78362895313dc8c74363808e2af41b1831113b90d8e1b18abd16a20c14503436392ae14e455e42c1804e00642dd95190d52034215bc0470c2a181c30c82b70c1e0b0460f80d90ffe216c55c881d0fc6527c46288af040221b455185a706c626d418b869f15790d8e06c8363140e1a943c984a915050d8e418837106c5169e30a86070c320adc30782c1183e255c29c86a115790b0606c82b70ffe216c55c881d0fc6527c46288af10da2a8c156830905ee020c4da8a0705820c3c4ab42c18952038c16083639506549451c42b786c60adc43687ff06e226a4023831706122a7c34f89ce86c70adc2d3836310da16f43ff8a310e4e17342da80871352198c32189f72b3a0b322dac2b70b4e0d8c43685bd0b6a0ff41ff91188b9b251c0d1869d153d16f620084b9095612dc4a38a7710de2a7a2dac65d0b9a011a2d3c85b0ffd0d8e15b886d15350ade3ff85a7056e216c30c86070c2a183c2da869f06c516d63ff885b056e16d44a7830f008d169e3ff885b056e2ad42da894f0b4e00841fe801907fe1004895865f22324d64044841114fa20c435284a08b4f1ffc42d869d09762ad215bc5b50ffe0adc25c84b70d3a254a15bc5b50ffe009c1fe801908021eb415685bd056e034424442b78ffe0adc0ff8850856f16d43ff85a71296036449782b7123e162cbad8046856f16d44978193056e011a3d6c5b50ffe1eb435489268f5b1ffc354869d0f5916d63ff885b07fe10042da918d0d3a17042efc4ab096e2a022e0ca7d095a2ad22dac5df0ffe216c2e080470b6a287a42dc7e92e2516d639280d907fa0ffc4bf8d350cba198c2da89ae8b831ffc1fe84030292170429445df8ffe011c10085df056e25a4428c8510dea45da15bc0d90fb6527c46288f10ffe5e0442582b70dea21444b1869f130121461fe84030292170429745df81b21f6ca4f88cd10f6169c2ef97731435177e06c87db293e230444d88c5115e162cbad85df13ca20c450986b70d5e1a7451145df84021f6c06c83ff0f26284c9d985de909708048bb44a987fe100425445a78b4e237a06ec3ff08061c9406e47ff8c32181c38c80d90ffe19523e9c7d3096e2b02415c3bd10f920761ff8401097212ac4ab918d15051b7e1ff84030e4a1c9c36f47ff87fa100c0b8852c8fa712ac4638a848f271ad457a45cd840256744038727146116d604391188b6316943c980d90ada197c4d345a587fe100c39287271b4d151e2e685cb152d13beafd84ee8a7b0ffc200918c89df0ff420084890192341a249c3ff080628b476a8a7686a70ffc201893281bb1c9c06e420b87fe100c4f48ed513ed06861ff84030e4a1c9c5a740d990da03641fe8403034213bc249909d12fe082c293852906a61bd40988a1f15760f242a3853d15521694410890912e2011a2d2c96b008d151e27780d9092642741058353157606844bf8a1f0792100c1fe85290262149c37a84012a5629241ba8a350646151caef420b89de0364249909d151e1554105449389264ab2277c55904150d4e06c8c108417068406c83fd0802100c4bb8353150e149c29486f50262285c1058a9b03f613bc3898aa50b2e1f541e497c5152e54ac5228d9f06ea0c8c51844ef86a62a1c249cd1d0417100c06c83fd0a4e1864303820b2f8616cc38c4353834225dc06c86190c0e100420184e70abe2a6c10585ef008e5f0c3e787af0fd207e4551857b154a1c5c54b83c30b321bec90597c48343068427780d92bca124c2aa80d92bca13bc42841a189de06841a944ef81b20ff4201899c86a713bc1038a9a81b3121c06c41a18aba5de206cc0d906a60682277ca870ac22a8a254c0e5095106860d085d910da34720d0c1a10b6221b468e80d906a7181c00c83770465068627781a106a514ce1b8823286a721b41a944ef90962a3a06cc0d90ab2169427780d907fa0ffc29988c714fa10442da843f0bfb112c99645b587fa0ffcb7593248a6714cc68e866b135e186430386150c1e1a841b18309008d169627780d90b6a17f43c9856d0b9a14cc2c28d1d10962a3c1ba85bd0b7e169451a8abb12fe2aa439487d30eb6243447387ff0786011a3ffc7d30efd1e4e1f183e9059a27fa2fec55901b116d627780d90ab22ad22b6c6af0d6229f441889fe8a730c6c02344ef81b216c40d0c5550aba5cd454940d990da068454d80d906a72a1c2b197351545068e18d830709dd068606c855f150d036606c85b11a3903662df897701b2161402385b5142e06841ba8a3083431f5c1e1840108060c8c522973f2a5621e44398a971042239c3ad896b06921df206cc86d01b206844bb85bf150e16e442541a181b2068c29c81a10b7e15644bf41a18c32181c20185fd0ada0d4c0d088510a0613ac38f93168bfb17f42a985c312e917f62e1897e8adb2aec2a98a9486a7011c1de8a1f0aa60d4a29cc5b10b7215544ba4353808e0ef450a40d981b221b41a98c9489df0b344fb43538b624a3206cc86d0346036429c83530b622a1a1a9c19306a615b4023435389ce00ac1fe801906a613bc0a791c48adb0f0c2db8aa48a7314e42b68047077e0f0c2aa85fd1399178e41889f28adb16c406c453981b2068c2d88193034213bc01580191526) (ReplayFast.packedGroup 6 0xadc38b83fd08020374c15933283c70adcc1540dd87fe100420180dd09ee10ac9a640dd8c32181c15b871707fe10042159350815f1f6c2ee402b8622011a013c02b040e009a015c0dd03920adc0f189750df6186430380af0e2e0dec01583fd0032100c0a7896907621152013c0dd03c6072415b802712fe12944ba402781ba0adc1cb8687004e2a3c554858d06c5009e1cb868701ba072415b8027151616241058a2f0b362852013c6870392037430c8607056e02bc38b837b0056009c30a83fd0802100c37d8593092651cc10582cd067a0aac97592bf06fa4c840da8488872f16140e480dd0fa21d741f282b701b212a41608a8f0b920e5c1a982cd14ea27cc35a88d711925d62254c5850b5a072406e8363094b011c249c75d040232121cbc3ab27f50d8e06e81c9041628d42cd8a1e8417072406e87d10eba0f9415b80d907fe100c76a854704160b045478a8b150e05f41a98a7506c621e446b86b513e60b341d5887c86c72324459888f0bc217742b881cb091a150a1a9c0d9106214f446389f312862a44bfb86b12841082e1ff84031daa151c0e480dd0fa21d7430c8607056e02bc38b83e508021bec1058a9b0b4a2aa428984c1111e4dc49b088d7092215b453e88c71569082e06e81c90df60ffc2018ed506ae1f443ae8353152e05f42d383b5167a1df410088ff059a218ca9d820a86a7151c06e81c9115a0d4c1d88a1a86a722b439286fb0fa21d7459e877d03fe080447f894b059a581429e89fb0d6a29e206ec0af03c626242548493015e078c4c483530392037415b8a9507ca17243ed84ef1562161c1b188c111a612945428831072d129635a86af14162b0416683a70949124e05781e313122e2c24944ef815e078c5c58988892702bc0f18989092612a61038aba892702bc55885cb03c626241a981c901ba0adc54a83e50fb6161c1b188c1119a234c1cb887b10fa0b321cbc39714150d8e3ed80d90fa617721a9c40108061d643af8f111561078e1b180af03920d4c55d81fb01b21f6c1f282b7152a078c2f088c32802509451343978d6a1ac454288c715810d4e0e480af06c60e5c1a987dd008d0e5e20084030eb21d7cc048ab086a707241f280af06c60adc54a81e301ba0ffc2008403072e2a1441888c7288a282c560984b0a8e2ac4358835315490e5e0e483e5015e0d8c15b8a9503c603741cb8ac10a721684558849314160b345aa895b061e129635089e08927173c1f286b511ae223c24943978b9e07241f280af06c60adc54a81e301ba1abc46b888f072e256c27785a11562124e481846790da2a921cbc5cf039202bc1b180dd07ca1abc46b88a101ae21b4a668aa483c7037406c83ff0802100c2c2858f0b2a2ac455d95550af65114277853903c61ee43ac8a8512b62b042a885cf0d5e12d43ec8aa52e5a235a1b1c193015e0f940e482b707fe1004201875d0fa20d8c2c284670b221664277853915160b044a18a912aaa15eca2281e303ca1ee453a83970c3e15442e788d72dd22a1a1b1c3b703921f443ae80af056e03641b182c130561df47dc890486c70adc30c8607015e1c5c0e483b70df6064c1bd83fd08060d8c22ac3db25f10d8e15b81930b7502be5e680ae86a722dc48140af834202ba160c1c9056e0ffc2018352834745ec254918683430ff420085b705821222057c69d056e02bc5488ab5155a161c02380d927f60e9c35489d8815f02bc0238311137502be3af80af0b9630ec0e482b7151e16c40a8c6ff143d0356260979a815f30ec0e482b701b203540a8853d03421abc3588a7513e222b42c382cd092649fc46286cd015d068661d81c9056e0ffc20181a103460d4e392872708a9068e1f280d91aaa25d42e184a4834330ec06a8151034612c429e875f0b960f940e480d90b0e177446088c311a6500429b81a103f6509436f41a38a7a0f940e482b701b229d445684930e4e355429b897282a31d7c2e583e503920adc1ff84010806250c4568587128e0d4c393815111a6230469c84b1309624fa0a8c6af0d6224fc418892a81ab05f43af85cb07ca072415b80d903fe12f4bfb88c101aa1c94852815081ab0364bfb88c10b96072415b83ff080603545438ed5145e1c9c0a8c8d30d5e1ac42f18a7481ab172c2c381a301b25fdc46688c103fe0ffc20183630b9a234c391855102a2209406a80d70b79173635786b10b7b124c418820a86c70364bfb88c10e4e234c358836306360b321b1c72703fe197c9ce86ff13c907261b181c9157a0b3418885a781b202421b1c1c9157a281c182804683930d8c55c80d90802100c0e4952b179a293c56187d50b4e16b44c281fb076e55022d3c363157207245e68ac3056e2a4c2c986190c0e1c5c06c889c8393231c541836315720adc54980d9004e0ff4557858703921a7456187d50eb61c542d38909119251dcc0b8985018e255a2d3c36315721f5415b85a71525072634e81c88b7700ac00c814e83930d8c15b8aaf0c32181c38b8ac30b8a072456186190c0e0adc38b836315722a4c2c380d9004e185400c80c70d42277428882cd054e60ac9dc91668a231f541e0927f28f6565a0e4c40306c62ae44638a8312ae12cc0e4851126e516d610181bc8a230adcbe08a928393231c54183631572426446288a90eb60adc54985870a2207222d3d7c10ef114461b18ab903fe)) (q (ReplayFast.packedGroup 6 0xdd4c2089e72a6e27d20cec9ed078607e40bc819d098f029488a44a9895221cc4738a0913c6124c4f5875d13da0eac50087e1062e263c3bd86fd06ee2812254ca0913da124c4f583ab10fa081c4fe4491819e44520edca010d52282437a89ed0c360874304821913c61c6438f83bd092227f43f695e712ca07e424a887110e6218c47384a513f203642cf89eb0bde577c19181db0e62279a252c59112e112464f68a0913c60ef4304861b0e3e1bd4100849112ca124c4f5875d092a21cc47394410b0a16244fc818529cd1256b0389ec8927087410d83cf082912464f68a0913c60c6c494849113d603644fc84b711611246064819306f60f6c88a4467818a445222ac217043621aa138c17104e10f3610e8217079a48f20c7d27d247a098c88140d9831e0362203c0190412051ca9f95e9016a041a201c0190412100c03d95670182533a201c0190212526c07080c08803060c1ec81c487ff1e0c3cf878081671f6c05943fd8c9e09fca3243f3873a0e643448fec876f099446543978f821ecc3ab4133a35a245c8f7813286fb07740f281bf0382032c1ec436380960222164cda905830b24160843f085a44421a9c0190ed61dbc90e433d92ce28742c58a18859b0d1cb1342c9858244142199106858310ec226844726490ade28184ed267d082e27f84fd09d24d020f1c58f0b32165473641a1876e35da07fd1712622065c8e440dd83f607e40fb8b4681b3087410d8771074102be0fc81f7127102464988939125a256449a96031289011e2cb877e80572c4cbf2402796c634546e08ae08043437c939843124e100662d3802b004e0ddc06c80ff015e006401089150121008601080dd008d008601380210c1e096c06c83ff08064ecca46804705fa27a44f895f513fe08043f184ab0bca231445798412a4a27da00cc019004203cc04480d90ca902be01080ff0c1e096c4d9899703c6248c0138403308202bc4d489af008e1e8c0d0899e83c752344c883ff2766267c35a802701b2100cc2095f5135238d44d741c98d6a38d20d0c401106221bc3b141518592488207fc375004d035639480d4815f036401080192bea02ba06ec3090d42249a057c0890ca901b622492b4804f02bc29e806d004e072406e869d18762ad42e0856d0cbe1b440e4806d0b4a0adc54780d911ba23c40a8874081bb14f406e80270d521a744e5802b1501037601380d907fa0ffc255869d01fd02be013869d01b201b41fe83ff22564e6c4188e2f2f9501b60d0802783c6100c200802714a654ac55880af10da2a9426080dd00da0ffc208935283c7072406c86190c0e0adc38b806d015e1bec9bc41d1898215040e8948881bb01b406c83fd07fe037446380ffa2565f2a06ec0af00da186430382b70e2e009c0e4840108062a1452086fb2a564dcc53c84c110da29da057c2b7015e29d4418853d118e27cc4a18307152102be03682b7080218643038717015e60ac9b740af83c601b40e482b7152a1f442018401004e290ca958a8b0eb602bc06e85cb0582246430c86070e2e0fcc1ff845d067a1be437b836326a6159c9ab85b912ea0d4c35786b30d6a125454888cf041627cc5aa887f059a250c20389a3078600dc07f4353856e03742018401004e290ca958a8b0eb6172c0e487d10582036446b88b311421adc1a94363856e10441a9c86d150d0cf606c83ff26b6124421789a683c70adc20086190c0e1c5c1fe83ff03c6515a057c2b701ba2a542018401004e290ca958a8b0eb6172c0e487d1058201b406c8a8f0b1202bc46088cd10f6234c35a89f3059a20ac50a420b8df21bdc9f140dd87c60fa4263406d804e072415b8401080601b406e82c114862a54a9587d115161d6c1058a8f06a60cf453a435390620d4c1f489f2867b100c200952b1516162406c84b115221a844e68511008d082e15b80dd152a0ffc200820712ea082c53a88c7231a2a4425d894284170adc03684030802009c521952b15161d6c0e487d1058212b42578a9112862d544f983e90d6a234c438973f008d037606e86190c0e0adc38b80d907fa0ffc201842b0b5d037610580dd0b5a0adcc1586190c0e0adc38b83fd08064d0410580dd08020ffca2b836309824cbc30785b9067a231c53e8cd9086e12e4339910f010e24fa19ec2b7067a177c53e433d87fe1004201853d3096251c19e8a9a86c70adc1ff8401080629e42dc853d118e612c554894b067b12f4b7c40dd8416037430c8607056e1c5c1fe83ff0802100c34381e32692515c9a0856714f2122446384e28417037430c8607056e1c5c0e483fd07fe1004201820b067a0d8c1be86fb131232ec2c7933f265613042468aa530962a121bec3fd08064d249a0856712f6166465d43638c32181c15b8717004e07241fe8a53148e1bec2c69348867b186430382b70e2e009c0e483fd07fe1004201952b195a294c52086fb28ad082e06e86190c0e0adc38b81c907fa0ffc201820b26824c9c37d848d150a14f4463895b09762b02105c6190c0e0adc38b802707fa0ffc20084030416515c19e85c52a562904524853d118e24dc25e8a4c867b0ff430c8607056e1c5c105840107fe515c2d0886d06c6130453c853d118e0cf44a5436387fa10041ff945714ee14f44638947067b12ecb7c420b804e072420084030df6294ca958ab10982119a06ec6190c0e) (q (ReplayFast.packedGroup 6 0x4a9424384e282ef02bc04882f702ed0766138859703b109c64bc858912f907662c88aa682ef09c410e821b0732060c052896f018a0364530859106aa28a40ec817707361ebc3ac81cd01220fa410c84870bde4b14952927914ca0d6c17087d5104509c60e684e3015d073606280af055a087410d83c107960f3420a896e818b02bc04882f714e102be10e821b018a124c4ef80af04e20f0c1cc818312c102be057849306ee186c30489bd0e3212540e6449986062492249c0c5092602ba24bc091042e086410d84988927186c3048493144a12444c383bb092a07341bb8718839b024410c821b0399124e88a80cf092512560cf8091042e086410d84c68927445424b8493092a0324350892d0636288224ac19f042e086c88a809104321254263c3470933483c16d91fc892b5cfc43988e70fae12543bd4493892e0ddc4b380910c36182410c821b0e32124c4c14497877a0f0c4b34495843a086c3ac875d0736032435089350636292a062c0af018a0ddc5078a710122186c3048219043629b438c84938dfa073693e82db2551067e048821d0432086c94e82db24dd03164e380c5138e29c4249896f0792283a057c19f015e12545388a3d039a0ec450741cd9336116c04882d9042e086418082ff14d224e44378a55092e47f413690df039a49cc2469276892f024410b821b05b60984907449581220bf404882d91316115470f4271892a271a131c1850b525392057c091015e5a1a062c49114a102be05780c5092225ba062c0af01220b6417e8e1f222a03144ae40af833e09c4057837f04c605e424b8a3c84c7067c0c98a5104e202bc1bf826310d2242424b8a3d14ca1d74aef87d503f6165c3be8499141e55f437e8a2906ea29b224cc349141d125e04887d703f20bf488a8999135a0294ae542639042067c0c98a5104e202bc1bf82170436098c5328ad32ba1098e410837f01220bf488a8b69135902be048968704e2067c0578263056b125c534809105b24422131c09105b226c2057c19314a202440578a3d05fa2662057c7ef093202bc26382630b325b6452c426393360ad413140afabea02ba131c217043249e491c95fb04c6007c87f42b582f20ad440c88b50ae21684530449981220b643eb81f905fa387c88a95fb014a30d224bc2fd0121067e0cf8271936e024417e8a70833f087410d83990306067c138896f077a259a1f1c03d2c4509c610e821b0732060c0cf8271042e0f0c4e382d7138e024417f80c9127109c64cd83c312b9067e04883e304e208e40cf898a87c70d540488a2905fa2652138c219042e47f410e926f06aa0dfc0cf83e3068e0d1493e91a906f21d4c138419f843a086c1cc818301b2266c4d5895d0fae07e40cf43e3843a086c1cc818301220f8c17e896e87c7086410b91fd043649b41bd83e324f211ec240927524e250e4a0c8b3887c7087410d839903b20e6c3d780d90b0a165c2c885ef154d0dfeb43809086ab087410c821b07360e643dc978a8457031c27141db8c121844338417b81a2138a0a9c15b2fcd02460bd81db01225c1c277822b096615044a8409183b605ec0a9821d0432086cb83960127da0bac3e086ad0f76254406981e503d617b41d087df127202441888924812324e41008935126217241aa837f092e256404894d10b12164c1f1449784020f9c1ea892d123a0c8c0bc94d12b4e16542c5894507c72504ad0894886ff0f9c10e821904364b04951837f24ed0d561d184910a25054e0a98537133605ec0a996010f8217b4514817b2c02086410d93ed02a6076c534821d0f760bac0f283a1147a283c1bb874514d9054e0ed817b0a860c6c1bd822b0a82054c1d583550d522afa0a9c0d703fe086410d960105d61f0435687bb03ca07ac2f68a370fc60f8c43e94d110f216144508499092e103c22d854f0b022a74555872902a615a22a1c17b0636087410c821b2c024fb417587bb29c6292a115c22b0432086c9f68a7e83b7076c0bd854115665c1c4a6831b14c90dfe1bf838106b20d6ca0e45418432086c9f6453782f6086410d93ed0a6d14f62b097208a7360341eb453782f608acb8385370a7213bc4a884b314fd14e6304861104be085c10c86712f5d14de0bd970703b62acc18c894c89df076c0bd822b0a6e13bc4a6453783b605ec11584bd096a29ea289c939126a0ea448e44ef896224f224ac3ab13850f461e889610752270a1e8c3a7077e25b21e6c9c714e20ed451e435593ae29a41d38a4a845703bc363835483b705ecb00821904360bac0ee969882f7076c0bd89b913da0c3c18489292a4e263a0edc0a503b60f440bd89ed092a28243eb83cd12ca0f740fc80d9045627e224ac17b137227b434e849483b70f440bd89b903b6138e10b821b094a12a68a482b3241d129615782bd22b5076e1e8817b137227b40ed8495862228021e8c17b137227b41dc89e283b7076c4b283cd82f626e44f680c7061e24a20edc17b1372085c012821b002e064c06884870d3a57ec50489fd0b2e48e415792a4833f085c10d82d7014a08aa0bdc6a102f5067610e821b07a252020bdc6a903b627b450484a912ca07e41e189e3092a21e4438882110c605ec4fc80d913d60f6caef819d02620d241e6417b93da07e424a887311ce21e4447882110ea21741e1817b0b221d6c252944d033e15bc5028349097e) (ReplayFast.packedGroup 6 0x18843128f7284e340645b78fcc83a324244478905115e074210bc68f0d32119a0ebc0e901da14da0cfc62f0ea63eaa00fcbc10b22365a00bc091003e0c0c00b8a0e803f24b400bc01701220b64359401783ae085c10c80170cd6007a00bc091002e29b41818954802f075c1b8819f002e1aec01283a30e4e09c449c835d129a08042b28b330b7619745dc895886bb353c0eb427186e2067c39381d704e2353c2a2809084e300941d1809103fe12e42b296dd1fc629c417c869f138d067e4988091060628a20bcc4bd22ed005e00b8179033e12bc52a419f833e05e20cec7531f2905e613881790d4225420bcc017097612b449e40178122005c1c1835d02f206742a2c30314c906760cf81ff004a0e8c51e80d9033a2984ade8a7082f305e41aec38306ba005c48e894d126a03644a4858b004a0e8ca68893887070d7400b80910d620c0c4b78a6501221ac4181838303ae1a7c2a28a708d630e0c1ae81d7002e24744a6869f125a206c4ac438382f209c6138892482f3024417c817886bb005c012809104e20d7418186b114aa271c53285cf0d6a0f3c1ea8a3d14e2283c3ae87d5070628a42cd837714d90e0e04883e9043a08643a4837314ba29b42ad872528420e0a1aec271004a024410e8219129a24e449282fd079e0f54490893512b224b43ae835d12621d241b9894512aa1bf4425435d804a0e8c048832306ba21f200bc1d729ee005a359c6b11c3e0bf449c4017840e005a358c09105b20bfc70f4017802e24b40488303141d005e304861b002e5cd438c401f803e0a22357c42d2309007e1bb801e802f087410b90db0fde00a400b96d9029d1ab624881748d2318d464d46198b5a061430c468b8c5a1aaa038c0712c391a1e3b284d32a1200b232ac205018e16fc30fc59f037d1876050868b054d186610294748c2b080c0e0460fa8fe4f4a303d23d0692487a2f6c0ed0059178e0ff8b3c8bc30e840fa82e3294d16ae06396aa8ad316ac2b494128bbf355cb8745dd80d20d8a2e6c4b52e491476317851d0dca1d4c38e45cb8c22182433945c9a51243942219280880f050420345c18ca25f8a2dec4d50dce04ba2ddd6d12c0d006600c8bee8b73006473e45b780321c422d8c0191ba516be00c957e8aeb00642ba45a9803222ea24fc019093d127600c849c8b4f00643b445a5803238b20c6c01903190a4e00c8292839f00640e745a180325eea2cfc0192ad915de00c9806830300640c04571803248722b7c0190d21075600c81d4828b00640a2456d80324f7a2b4c0192c7d154600c95668a9f0064af14547803234622a1c0192bd1150600c953e8a6f0064ad245138032511a277c0192b65138e00c93f28183006406044c78032525224cc0192721125e00c88fc892b0064a0b41c78032071a249c0190ec1057600c815c892300649da416180320582016c0190059119e00c861c87ff0f0cb9f954307fd119623282af2a91119690b82b3229d1156bfa9154856b1bb42bb84e4815f182430d8719042e086405790c906ea024417e8a2904be024417e82ff005e0ad449c8153276657d452e8a5503922992166c03f0dba0b3220ac4150aca15645504415956e157454c43e78e02164c3be43d181b213921e6c57f0e290ece3dd86d6875f079c39f42b789fe0ada1d2c4f108c90e1e1d18d3a851f58a414743818f921e92148c043052101d6075807486b72404be341c98ab207221acd67d00490d560218386860f1f8ca4f43058dda1e3217dcfb1108109de13b983285ef1cacbf742e18fc638420a8c09702a10b7e00c82d901225242005c03900150b7601d8f7c851b15643c9422b87ce569a0e6c7db2b8905ee1d283ae818b194c40640af8c3618243a98718804b02bc34e8025039a119c062817b13ad031606281cd045600920ebc09103ae0c0c1838a6883af3ddc04841cd839a09c40488925060e275a062c025018a031c0628025015e170cb48889e82f7024418289c682ef039445340c5818a05dc0bd83a7074a1a844de417b82ee031435089c7075a283a0bbc21d043602bca408935033e28f2062c0c501220b640bb83a51a9905de062821d043602bca408091060624d2062c025043a086c0579481147a283c1d68491138d00960bb80af2a32075c0628025002e07340bd896083af087410d80af290203144b68967074a25ba062c1cd018a087410d80af2902009400b81d7124a144c0bd41d782ee5464057419f86060242062c091060603cc0e6821d043602bca408a3d004a005c06880c5138d05de0e68177033e0ac41578496833f02440bb82dd043a086c05794811386274c2e489c72d0e0f443f1819f07020dc41bb89bf137a21844ed41798606271a0bbc17701220734b43417782ee02bc048817913a6299434f8305156505e60bb82e108aa05dc14685c9043a086c057948101220fa410c89c712c20f4410087e302f249b494e82df05ee075c43c83f085ef0d641b889be85c302440e68499138d0a360bb821d043602bca4089c3039b1aa40574177815e024417b82fb0d3a29a2062c3b309c502be0128017015e0ab40e6828d02f605dc2c280c52bf6182430b80af055a1aaa062c28d02ee0314170896f0b2e2992170c0af05ee0242146c1cd015e08ac057827181220bdc17c893882ef05dc057809104e20bdc51e4271839a02bc048821b051a)))) (q (q (ReplayFast.packedGroup 6 0x14042c281e903c20c8c0df80c702fa1ca42e881cd045638341d185d10baa174c1e98dc51c0237e46b8834504424fe462c8867115e03541b88dae8457140427a85d10baa0c3c5be8b2516d60f4c1108b3b15ca52841b88b30839b045c06b85010b0a07a40f08323037e031c39483a30ba2174c2eb8587039a2d145a996fa839b161c0be85d30bae07341878de2839b05f4259830f0b0e045c27a850d02fa17542e98d6f044237dc62b81cd06ee381206bc58503d2078419181bf018e05f42608419022e16140f481e1064606fc063817d0e5217442b584ff0a7617542eb8deb1bbe35ac5a08351068a08840ff80d7096608ac62991771b560dcc6f9453b8a76154e1878b1e8a770e8c1a2887d10e2218c9fc830f16ce0f4c59b44198b0a07a40f08323037e031c0be85d1083213fe5b0830f1bdd10662c281e903c20c8c0df80c702fa174c2c484188983174c20ccb5f061e37b208bc32308323ca408b858503d207840df80c70ba2174c2eb845d1e42159c7208e1716be12cc792445d864616140f481e108fe06fa20cc1170b0a07a40f08323037e03340be82ad0ba217542e985d716de33ac26e880f1e263cfc36c86130c0a3c7c10a8b7327720fdc79086b71e0e36146c48d871af218a42c4841908ba4fda08bc3230baa174c08b8f2919d63cfc247c4ff1e5d0f962e885d50aca0d862ae8e3a807f424c7b28fd90a1a18a401f81130dba3aa2191c729036a0c8c5cf85850df10c8e1f2836106450f9624783238e5205f4156874506461fdc0da90bb03e60f945ba876309b641a429a9038891f1ca40be81b50d3a0ab40f981e102162bda191c5d1064637bc2e8832302fa07cc1878b7516c10f9642a8eee86470c8c1b0c72906c213a4279879721250d8685d872920f213fc3cb9082864742ec39481b50262154c39481b50ba617442c68d970e0242ec09883e50a7604c477a848f212505f6260817d064616341b085850ba207840f481bf018e033c57d8d0519a20c6c34e8d0089830d840be8729026206d485d855b07aa130477780050ba2175467985571a061d4c84184ff20f1155e2ab90788ab742ec39481b5026205f4191858d06c2154e3b28eef000a41e42ea85d11cc2155c27f8e790ea6420a191c36102fa1ca42c285d103c207a42e98cfb019e56441ea81bf0ba617446cb8e6d0e0242ec09883e5064614ee2748eef2106123e3a980048647174c2e88d971bae0dd4ac58dbd06463f621f2c5d10baa174c9ca871b21250d860be87290ba6164c2c383e506c2381c1ea8cce87cb17542e98e5b07aa33c21b0c17d0aa6161c39483a306c20f542e985d72ece336a1b0c17d0aa6161c2c987290746174c67f96fb03e6512c3b1417d8e5216142e885d503c2174c0be8e4119ce38e4ac883d51b9a361c6f68e470402580c6da831d06ea391218ec2010ab61c942dd417d8e520e8c2c285d103c207a40be831d07ca33bc0679591037e37446fa85d51c7e36343f1875f04020d846dc81ef0f8621f4438886327f20c841b783750dbe156c72943e58e520f541d18ccb0ba205f418e83d3198216142ea8ce5194e1f8c3af820106c232cc43e887510e223c443193f906ea0dc467687110ab6411c1a38f64863b33a41ea8e4c82fb1ca41d185850ba217540f081e90b8e175c3ba85890eb633a470c8e3b019e56440df8dcf1b1237bc09890bb07ca05f43eb86bf1b6e0c7411b94930ef61b7c1b28779091e3b3c002956f0c820d1c3b48d26891f14d4246853b091e22dc2b9477b8baa175ca4990390baa174471d85d7082238623bccfd50a6a3f3a18ec1ef0ba21f0c1b7832127f2219c42b831d06ea392a36fc131046e0d9436f881328d20014765876f9e060d1c76b46dfaade3d9436f87698ea61c6a394c58503c207a42e981c3019e1ca43b787690ef233bc2c48ce68ef3164c2c38cfe8ed31ca43b4876f1fe61de42c985870ba6366c1dc8e068ef31ca43b4876f1fe61de42c48d8d077237d23bcc5d31c8e0f1c6c3476f8ed207a42c281e10386033c3b784c10ef23fca260c5d10baa174c6798cfb098233a23bcc7290ede1d942e883c70ef216346c447798ba2174c6cb476f8ed216140f081e9038242ec83247698e5216140f081e9038242ec0e180cf113e17443b187691fea1dec3bc8ce90ede39323bdc5d10ba633ec73683c71b2d1de62e885d70b1a38cc2578b7c8ed307a42c2889f0e521d8c2e885d50ba6175c3b48e2917b638823b4c72903d2161444f87630ba21da42578b608edf0f1c6c447698ec61d942e885d30bae16345a947658ba217542e98e611cda130472647638bae1d8c2c385891c3a12cc5b347638ba6175c3b084b31fc11d865af859316ed1ca62c281e103d2070485d81c3019e227c3de87b50ba2175c3ce847f0d3a1214aae8e2f0ba63fcc827901320ca3d742b384f10576339a1b0c72906460d841f84745aab618cca3447419fde3f440da83451e411cfe7ac85671ec11b7e36f90928e63415c2b3907888a723d422947238baa174c85d8b6f19d61fd2388c1e103d24f3ca179469037d1be60f081e9037e380c09880048def006c04446df868e3f621d2cf65203e3f6483c83a520ad1b467ec83451ec91b3684183511ec11ade3598f3f1e0e0d1c78946b39d563f941a28f728d6317542e985671f7d151602e805f001d0e0e00f8da086bb) (q (ReplayFast.packedGroup 6 0x8ac9d18fb70b3a0e241e28ff882fb18ac06a84e716de3b4c7ec8f2f068a05f2107c22700160f9400687530ba6175c1079057165e407c83c903f205a10c40118eb708e60a1cc17420f844e12fc06a85850a52407c82b8b2f207e10c4107422780160f940068227081e3e3c83c905d09b640fc2b3826108260a1c75b848f886e41a2209c5d50ba6175c631841118e9103e1f2800d09b6002c11380d50a4a1d4c0f785d10baa07842e98175050e263420784132076159c7628f568827104c1308f8a882717442ea85d30a6a159c35885651ca9103e26d840f086611dc827440f84c23e021f2c3e506be112c21c84c301b640e21afd069089e10d41af43e58cba002c06a86230a4a34b400384491e850d7e22e8eb686bb16245c743278d061e5c16586aa84d70d1c1a68fc8807f111c819400b84d600fc005840f02e20b22135c03f0b0a14c406a417d84c208aa01fc00b01ae03542c285d50ba611dc01f817d0d6e420429542298ba6175435b90810d9a3ca20bec88102fa10dc219820f82e23ada0bec0d509ce17442ea85d320e63d748349065209e18a436d85350ace09ac72a84c5114615944728702807f11dc00585d50ba600fc440817d20d2419482785350ace363a0bec5d30bae10cc82b87311af500fe00580d7007e3d742198f64807f00fc08c413b88663aba01fc477090a002c0be862d01ae1f1c0f981e1050e00fc35082f102165a0a01fc0d50b0a14ac10783f709ce17542e986750ce21cf430684e5022200fc2198eeb1e4a3e1c827803b011e04ec0308f7a807f03542c2852b16de3cbc77a8197007d002e0be80d7064e136c242847720963d547c09035207240fc2ed826109b640e40f985d103c2174c2eb800b06a23c7c440903b0ace31f45a98287020d002e772803b0c5217442e98229106a2054404800b110240ec2b38d9680173b9406a84e70b0a17440f081e90bae3c7c0df81971a3e002a193c0d7064e3d547c0904b0c52402c06a84e72ec6221c41b80430b0a149c5b78fcf04c2597a193c4db02f90c4631483470e1109ae06a85d10baa174c72a8149082508aebb19521099105f606b800d06ba3ac406a85850f8e07cc178817d04d60c44134822b1ea23b2c002813111da14bc5b78f4884570c9c1158ee0864f003406a84e72ec6221c41b87071c050c461af8eb1001a035c0f987c705e205f413595ad1f6617442eb8e2f0d9e032406385ff104e0abc2208f5084d712141af800d06ba09a4135831104570af4115431183e617440f085d70cee3d72135c1f30ba207842eb86771dd508ae00680d509ce001401d81970e0e0d4441a8f9d10125a820bec00d06ba3dcc137817d206612147818005032e0af4b8180f920e505f606a84e72ec6010c44388370e0e22e478195ad1f85045e224903281af07bc06b828103c20a0c83540d781aa16142ea85d301ae51a408b863d286a08cc00a901a822f161406b946901aa50d429840d78c6616142e985d7286a08cc009804f0e29035606a80d7022e204c0be822b046e07bc0f0817528d20a220bec00d03de0784835826a81ab0c9c06a80d7001a0c440be83e51a5a117606d903e883309a4006432781ae045c409800d04d20ddc11540d582fa03542e885d310ed035e08b862f0ea61c7430680d70d3a602a191c7530ce90c460f781e1062205d4b068116845705f406a85d10ba608aa188c327022d09ae11b8ffd04d63a3a115cb8d18de162c636417d822e05f427a84e9045618ecb078f2e845705f427884e9203d05f608b90bd02fa406427e9078839b1124006417d822e42f431d817d2c1e3ca20bec117217a2fa206bc0d502fa035c5f8417d8ba2174c0f1817d0b0e1634602417d8ba617440f18bff0b262fe208bc0d50ba2174c08b817d04560734188832303c6165434e8e68864717442e984ab17f10c462c3858d0b1e301434e8c00839b07342c785d10ba6175c5f185951c5108ae08b817d0ba2174c2eb822b0b1e16542568e288457045c0be80d5095a07362e885d30bae2f942c38be282fb05f483290bb20e61434247417d89e641ca08bc0d50ba2174c06b8bf10d521a740be8bed022e2e6a0bec0d501ae2fc434e86a90ba2174c0be858b19ce045c721417d81aa035c5f885d10d3a39243548ce90ba6045e188966481af03542e885d301ae40545f540d78ba2174c2cb85911c8103562c285d103c207a42eb8323037e031c06a80d7039a117408b8d891af22c7c259904e822f035406b845d20c2045c2c2872906a236b47ac40d781aa045c2c281e903c20c8c0df90bd01ae13d4285905108f2406206bc58503d2078419181bf0e52189c06a80c70746174423f87971bb6413c7ac86e70ec61d046c440d581ae0354115858503d2078419181bf018e03340be82ad0e5217542e985d70982137420c86051af22c7c9dc84fe8983035c06a822b08b616140f481e1064606fc06385d30bae130439f8e1716be13fe2598f5c898316146d6872881af035411581170b0a07a40f08323037e1ca42e885d31b1239042b380d7083236b436644198baa174c26e959b0e4508ae08b858503d2078419181bf0e5213d40e690bd0c4e3d820e6cd47022d035e06a845b0b0a07a40f08323037e1ca485e86270e7d03562c281e903c20c8c0df80c702fa17442e980d701aa164c2c68b71061e380206ac11701ae) (ReplayFast.packedGroup 6 0x1d4c317871905860014005816d0ea602a46fe8799033e0f9401f8fd9088e3a62002c04f000a0104019800b02da1e5402f8f7906961b9c02d8ddb0a3e3fa202fc00b02da121c489405b800a00342228ff8809f00cc0208f65000a0034005816d009e147c115404f8066010401f8f490dce002c7a3816c800b0104005816d006600147bc8795033d0016020800b02da013c28f85230bae0014b608f2f1e3e10b478e404f808218bc0028753006600fca878f7902e23c4a002c041006600fc005816d009e3a6c7478e9906961b9c7458523024258f4744819d0009013e0208033001605b4027805b00be148c7fc8f650696188a02fc03f001605b402f808d000a188c7ec97891de902361a58ff880bf00cc7b2405b809e1144006404f80821d4c005816d0232148cb1d40418066002c0b680411ee640141a58f3f212605c47618447090240ca020c04f1ff2013c0198f4d06a23c640b8804109da013c02f80331e9a0d4478c800b02da07cc2ea81e11d36016c7f4852109b6120c7f58edd1fe6041c29a80f716b9016e027805a80bf00fc7e480331e9a0d4478c8121001605b40028edd2c7a14840b88ff91fd2016e2238e9a809f0104019834d009e3d441a78f071eca111c13c404f869a0d3c783800b02da120c76581711eca00142768310808300cc01b8f6121060d347fa4037801605b425f8f851dfa08a2019c03f001605b402080331f0a2dbc7f24033808200fc005816d006e3f947ea8fc9191218f474c8033001a11242408fcc8067035c01f8f13006604541fd8283286a4f3c1198fcd055a004402780d51dae3f3c0ca805f022e0b1c7cf40378082035c3de81e902fa016c1cf808d28460a0c3199435279e08cc01b82ad0022005402780d51bc2412c79f90831e063f0c761903307ee017c08a8195022f17e440183e2811b1ef40f4805b073e0104005816d090206e4006808d022e3b0a046c6e70c7a04c202dc17d00820734006805b011a322406b8118811b023414590371e0608440dc8ec28423065401c808f210604541fd8545042609d47cd8211057e59ea109d435022d073614182c7279d05f602080d703de078412141319bc20cdc00a8532811b013c3e381f3058a4ee4a17860304ea0bc45d640418082016c1a7808d2c523b72046c5d30baa035c09890810082016c1a78ff5022a1b6c1fd800d0c4217ec01c817d1f46084c046825910521fec2a281cc84b3002c0b6867b08f63fba0bec04100b60d3c0be8fe9058e213a0bec04100b60d3c0be81cd9d3606e614094ba82fb01040e64131807e3f241a78f12808318cc141823300220354a11943500820d3c0be8fe8808318cc141823300220354a1180d7286a3a2c78e84311e3d00fe01f834306820cfc0208f3f1ee606e4a344041808207bc0f081312ade0852098c0411e0e3d940b88e8f09b610ec7aa4041801605b4006805b000a3b2c7b28483045500fe19081ef03c200fc098834900823de4121d005042b32240ba4041807e0d141908259001a010436884391f5a11447474041807e096400685fb0692044c10a87c703e609ac1408c89191650d4a6a881f27863f0c81986011e0609dc04683f500820a6c7cd904b05b609a4030824284d7130c01f425984b20a0c831425982620c84005816d0d6e1e643a9862f0e320b0c261403f8642002c0b6826b007e188c11386b70f321d4c317871904b20b0e14388e884b3002c0b68623302a147c78e8f2f088e3a2a113c6230f8e07cc0f094230c660a0cc0f98211d1650dc12c93c31e1e3b1c08282db04ce03d456c403f801605b46fe82c3007e06e4ab78f65044e55bc005816d1dfa3d8427681711d1e0c442238f5086233a3c765800b02da07cc0f085d70a4211d426d8f5d020e3d647aa80f71ebd089e005816d2ade05c411384831ea106e6ab78f72807f0d1c005816d1bfa06e484983210ba2174c0b8832906221714290803e8623002c3cd816c85870014005816d1bfa0c84161876f0016121c0b642c3a8d23d94a34800d08a209e60b88e8e84d73c6413c826b1e9a55bc02d42799e32002c0b6852304f21d4cb1d42799ff2002c0b6800d000a3b7424184451fd1096631987c703e63c2c78c82790c9e0b0c11993c300220962115c4451ea1083e44888a317cd007e00f85970b122efa01bc20f008200dc745420f9e3a00cc75040d58baa175c3268428801f0c4475b8431203d002e06a85850baa175c00582372926083c742800f001a40e4115844d1d2508ae0b8822a87cb3f341a28f1c84d709ac802833f1fc9083e1078171074b0e9421d848e874b036c75b43299d860d1c74c4311887610b4750420f83de07840ba858501aa002c115820f001908ae11585310c5e1d4cc0c422b87fa10241ba9818841f10d421c90688277193c33840db887604ea06bd56f28d1010e19493c70621002e06b80431eca010c06b800b01b63d542198f5c8017035c021800b01aa07bc0f0822b041e3d42115c0d700863d94113c4471d1d083e292817480870f9400684db00161d4c2e885d5044e010c1158447085a3a9c1078f808457136c7bf900b0ba2175421d8ea1041f0a1c130898c8087089c021820e82fb3a6c2188fea8087116c00583e5001a035c06a84e70b0a3e3c80f862b2ec6010c43f88871106224441b88bd02fa14a41d28731033e39fc13096490eea))) (q (ReplayFast.packedGroup 6 0x184426d860d006e011c05183eb047d028e3c48242808f123cb0a804b0cea0e940b8852b0c1a5b040a986110d0e1394095816b06c622fc3df86a907f65b7a01bc64b0cea0dd4b6081530c9218443068209006e05c40b5852b097e011c1f780e3024e0d7a023c6751f825b040a9861109b6130c0238d731ae21f7c0fd40478cea3f04618861109b619d4261816b2d82054c306860b0412028c9f580470a8600b4272805f0f7e5422023c2e103f2008c15583eb073a017c3ac80d3008e0f0c1468d8281471924308860d014604ac2698399284e272407b808b1ff6176c7f840a38a8600b427280b9031a11bc051428d9a360a346ca41fb9ae235b46b48d0f03f60a3201bc4db07b60fac01b853701be062c0b340378cea3f041ed83e12a26130c1f583a32d82054c104852b0eaa03dc9fa8759006e034c276804709d2310a276d4151ae239646bb44e99a6e011e170887d10f221cc45088e7008e360c6d294cd1b29088624092b10441136e0a486548443123ca1183a50c965b04b0a81712ad214ac110837527e21254264422182d605c4a1183630cea11d49f886a1099226341109800899337641a8834525cd11d632786110412585402583ed2bba04b42a18474898b082429b80b9299d123e1d28631091e0c8a261cb8917760c5c5e144c1a3ce49541a292da891f1834332869d0e31120e0859691025e150a23ac10b090602e4295812700590e961d283630c6219c41048475091d12fe9f8849782e214aa24ad1bb0866436a247c485021511d6b0a804b03ca037c080973909021a7434786a107c200942a18537042e127c26a852a87eb18c422e804b07e9117635d8af088b71ae425784b918c900c60188f9088af5bd4be5443b8e7a5f042b08593271510a639e87750e3636246cb97c12f55106639e8b23163e2c942c497c10ac24e2a20bc47f10dd104e1f6815900bd103e18d830f1b4a1a84657439bacea0e6a1fdc20901c6017a1fbc5150c0e46621facf2d2ec10f961f284b7095a2b947968c6487cb320457384ab1e5a319a1f1c2a1031655349e143a58c6219ca1afc4e505be063402f43298c5a5c62193c3471e4d0c46037806b00bd0b1609686f11dc5069e08e81a700bd0b0e291963c85371aec45393c52f2909e632783fd0daa13bc2338735011909de1c7809d1ed909c604e805e84d718b424b8384800b00142f04071800a01c212cc0050b81090e002856884670014c16422b800a372a114c0051c35089e0028456842b00147134213800a2b12108c0050f1d07d6002982483e70014bf04181800a06020afc00502bd07be002982683d30014c0d41e1800a46e20e6c00529890476002811c82cf00140b3419f800a53b20cec0052cad05f60028fd282db0014aaf4145800a56e2093c005024d04c6002956080cb00140324119800a518208bc00523a903de002941281b7001424a40d7800a4f8206ac005279502a600293c8811b00143e6405f800a07d202dc205028900de0029827289100ce00280710849003600282190f0a1e2c349946108cd0016002800d006e17542eb842b087e408c81f400da0d200142168033001a1114002400f80ce09fca7c400b87865342002c00b02da12040024007897a3192002d01f006e00142ea85d7000e408c006900b001e508c2ac85651ea203f41bb837518820ff41308f7e809f18343028670807f156471e4037806e00fc1af800c807f136c1d2903e806f00dc01f800d08963aba01fc4db01b63a9a01bc45108761134006803389b640e2007c0050ba217542eb8d7d08223642002c00f000a002c0b687c703e607840f480370376013c168863911b2607cabb884f27720bc47588e03002660e40198e9705660b6c0a68c928067001400782d1303e0034224800f000a23640f987c705e218e416893b9002660e4c0f800d0bf6002c0b680370376213c7018eb108f600cc01f903304e2403c7d386210db60fec1598416809f002c0b68481001e035c019803f0baa174c0278fe5210251ba027c0050746003c06b8227007e13ec2878270806f003c002800b02da1e6c16883e0801f00dc005816d03de07840ba805b0a42003c0f781e1006e05d4005816d00b614840278007001a136c75384472015016e01b8005001605b40f781e1101605d2027c037000a002c0b6808d1e5e202c75b800b02da148480f804f207e112426d800c809f002c0b68521001d00de027803702e23cba01bc05b009e00dc019817104523cfc27680a90a5a017a054c00b090205b202dc171009e3cbc01985d70452188c29a96c11e3d013e046805b009d017e2ea85d11c76175c70a80050746002c25594d11bd5016e2eb96c100b610cc019904b06a23eb2027c04f0f8e1ed402d86d70ba2175c0438e2e80b700cc02d404f80661ed43e18757009e017c046c03321260d447b2405f8ba217544c6405ba0e60d447ae404f80661acc00287cb03e6097c20c8eb100ce2eda019c033000a002c0b68799007e013c28f863b1e121c7c3738f48809f00cc002800b02da1e646fe803f03de07840278007001a067c10a8f48800f1114003404f80660014005816d0f3200fc7ec8f65203e067c644800d08923ada019c033000a002c0b68dfd023100ce019800d009e002c0b680070a3e5832027c033001a1014696844508b9010631a832680670014005816d0f32) (q (ReplayFast.packedGroup 6 0x42b4221843722d645b423b8d5684ff18b432783fd04fe0dd433943e5882e0f9425282e32a010f9615d82bd22ea105c12286bd0dae45c43f78545082e0aec15e826f04f645c42a29171005e56c422d4245894a1a0c20b8025055a091407183e50b1e170431685738ae61aaa2c7c0250b1d170620b82bb094a09141f282e5090a025c1f78025055a52bc02281030b4216ee248822a8b3b038c08194650b42061c20943e5882e091407184a50d06009415683e50c5a1aac2b982f12a3a49622b9c3ef05ca193c2b943e5882e091407182bd05760094156917507ca2f3c17887b30f76236c04185130e161e742409171088245aa1f2c2bb057a45d420b824501c65474252841705ca09bc12280e3057a0aec07993d722e2042401783e48ad30ccc233424384864c52122c4a50d060aec20b82ad048a12142b4953d0afe52bc31686ab0b3a0bc40ee80eb29ea516471785b7a5fa43ec21892f08b3b020c3a98c188aff025c41d80252b46060c243857f0b1f2f3c17886a30106144c3858c188aff01140ee82df028207022b4c4a50d06105c1f78025055a0b942b4862d0c9e1aac2b9c66d0aee036a2b4c2ad048a129441d8097082e0b8c15d8485004a52bc02295a304d712441094245894a1a0c15e82bb082e0ab4122953d04d618b435591710a2b5784717426b882e0914a9e84a50d060af415d82ad22ea09ac8b586370d5645c471794f52d3a077421a828905e25b6c8b6426b85760af428a4245894a0af415d841707de0ab4172824522ea18b4135864f01ee19b2122c2bd0576105c122916b08ee45c49e290d3086a45b2122c4170ad2092412282bd0576112480090ac8ad30af415d842f089245b401790ac8acf1e2c0f4456182420702252c2bb055e1294242929f082e2f14a1684412d2a110c21590e92d824a8229ac0252b4615044754533ae9e194c2db8c188a470da40fd44178ace105c29a95ad090a50b42b485330562148c143802f0856484a299c4170a6a1214ad68569285a14cc22190ce8a67105c29a95ad090a15a42b3942d050e00bc29945358ae6159c20b82ad05ea1a0c29a97950ac25404b4145738ace5c2c14384170afe0ac42b995ad090a432c2b48447243115fe2b3970b050e105c86785732b5a12142b48447246d15ce2b3970b050e0ab40849736895309eca7f42f589520ac415f914485470bd4151456b82d6017a2b3c4170ace56b4242942d0ad2110491d82b1243515a691882b12421159e20b856724760afc8a94567882e159c15f85298a52453a2b3c4170ab748d4294c44b014d105e294855b055e0aec2b395ad090a4a7c20b828718a9105e15d855b0a52159cad682af090a4a7cb85942d088610ac20b90e88acf0aec15684a52b56026ca8045298ab60abc15d82ad2d065cdc143827d0ac2129487484850a524a7a2b0c6d32b561a0c546809d07e514568ba84450a29156e2ab82af057656b4242942d254e110494f455785760af48ba9171089614522a2c44f215914ee1b2964e8a6b193c01295ab0d0618b400d809d054a119c9d0876b07390976022806704b912368b7916d091a45c2151cc2b18a109767f680970c1609741514533885648ca20bc417254114a6221942c882f105cb6045238886432a290c59f11d50fce01286670c5a1b54098846684bb0094016825d030e0cb41f94515ae8e301a27fc59f00bd13ee090802c89db1a64bbe40198d321a3c2b8801889d3018cbb244e58c76146469244dba88659aa256c0c9018e211a24bc4ad092d13160c6857e898755a4c0044bf83be07c4085440f8cce085a1afc5a70af500de9cb855d16d90006143800100f600da146c28d07c900de01b8287074a0004031835f06a10c56595840f1aed0bfe17f83151a1d00de1438001074a018c1af80372d0512b6a7984af19b9125ebe88afa806f0a1c01b43a580ce193c13f83a4891f0af4247446f857a11ba247c46f0bea123a237c0f9007643d4237448f81f2023cb52846e88eb1204295446f80763c52095c12b01f90bd618482f51a61115692a9379068e4b6a1afd3d32e0a0bc21a8c6a100550b86b6b8b24851b505461882fd062e12ac6a0424386a24722110cca9095632920fdc16d067104de25684ab1ced04d62568be4822304442568134822335fc25b8d7c816312e4b1c40ab99f2338c64e8d05039232f2001c08f032e00e40588f6f0005011e1f58353011900de03d80018902585402582210a36011ca1183a50c220d8c10480f309ce121423b810b01be038c2a18111006e495c8a78001233d00dea11848f008e12040fd96150442146c02592b106c60e943088209090a042c2a1812d0222038c06f84770c965b04ab480f309ce04dc01b866501fa04ac8a880ab24c104de22a80ab24d2468c1a4922a8157000421991a08003065c01c81371022201400080ab055a0acc04795ab242908861d284812c2a0d8c308848f04121214110423f803e31246bb83171b49088608580df0a6e14aa0fdc481008e0e94308848f0c965b04a11924d009658541b184db090a4ac48a684972492146c8ce95692496065c2ed8bc117ea12542ae93f106ea300a023c481008d028e6578b951946531c6544047ac2a0d8c1d2804701461994247852b02d611d41bc412b8aca15746c840a38c221312023c221090200de02583a50c96123c33a961506c6) (ReplayFast.packedGroup 6 0xddc101855b01a601fc15082d9012215041c883890b1e08ac35e81ba87bf3764264980524c906eebff8021055a0f840dd80a50e3601dc452847f07be145418a80fd08525d2c20c4515ab0219bc22090da886314542db82bd0b7645e421c917e86270c4c21845bb888a1aba2dbc5b7247e10e492245b7888a10b4927458f81c600841568b7507c109ae115869d04d516362c68e0084d70ab4010822b04d641341f0820304ea540c9e941a3a18203ec07a81a283a3163c2c18b7d16d62dec5b88b612f821c940e889708b1f2cb45a68b4316962d145a0872703a2565a184c39107b109ae115869d05120b8c1238021055a0f841ec830904d6080c2c7848509025f222c7c0cd00b1160e9fd857f8ec2161c2c48b66846b50f4a8b82348ae70e3c0d683dc8a03143c286934284ff14142838501269108ae1158bc504fe0ab431c93b90022213cabb82752ee20bb2115c021055a09fc11587910c724ee400992210022213cabb83ef04ea54f488c82590849158639c873508cd156e16c809107de0a841c785578922017a29fc5a7031a160224fc2d901221b14360849f072d14d63a68751011909ae16c809105c60a841354533ad120af48c99183086a462228ad0d9057a498c921842f24950c4e15e919322fa11048c4427f86ee0084156827f04f65bb4a9e808311320bc4176852903ba03ac34183890a2a05c4b8683130f221e6c3cb85ef1c5e436a189d70d00420ab4bba86ab07c2109431a97393062132418992648a2b00841c48683055a34bc0da83d3040e5c343558e2f0c6a436a13fc37704fd0fce5e290d321a20abc036427f8512091c1248021055a020c13f8637090a04245bf970d07e61e243c887970a2a0b6404883ef0d060b8c233830902da2ea4623979c84ff0a241238021055a5e145bf970d04fe0fcc3cd87970a66145628a916710b61bfc57b4533ae1a008415682e3061214c457b85630dfe465441c43f3ae1a0ab45bf802107b20f840c197391ab60fcc1898af705c60e242b183092ef514a654682ec8a431a0c2334515978a38bc23244a5a4360acc8a9448d8fe64544159921888634954921844124c5105e09782de87e70ab46ad916706270fcc20b8b650626393a20bc41706263b346c54417ac362c7a1f9d7c107e62e0c1898e7a87e71bfcbe08da506262caa184c2d901220fbc0b4816f0302017c1c783d6857f1e243c8808c856316dc15890f9085643da158c43708864bba010c2ad004253c420b83f3055a008442786392772004c024983906120fcc20b8021055a18e49dc80133072012442782b1057e42ac8ae844322c1105e0108283055a18e49dc8049082e213ca574417855a0084427828304ea0a0431c93b90022005420b86bd27da2a3435e93d303ca54f488c86d7084a1ebc306853f0739105e01082ad0c724ee4008828104ea0a0c42784172a7a5dc220bc021055a213c1f982bf050609d414081092a7a0bc417681dd045653d471790b287e758a401043a587de12441fd430986120e9469e8443056645c21f2c1df03e204321d2d16b05664a7a1b6c36d25ee10e4977436d885a1114981406da5560db403690ec86db10bc21890f2848b121423f817704890c2e185910106da43ea185c30b260610dc989430b86160db621a844f21f10c2e21e92fc85eb0bd48b84309a1d20acc85642f581f203d487d422b8c72224a0aec60104b5034632b836c814f061c02f4063803a1682010c0a7082e0ab40ae822b00425b94068857f00c60baa15dc45b06120c2cadf84ab167d07060f281dd038105760538417055a00840ae80670d7a593406894d3020604c20aec02100ce029c20b82ad02ba593415d80d1808a009406882030a82148215dd64d008a16841f78025055a040c2dd94d68043029c242802121ad09fe23f93c5048b434c88c422b81c6163a0aec02511b6020c33e853282631af4b2680450b420fbc012883b0456061c0ae812507fa0e743d786d6814f105cb948131014e0afc0108417229e09fc8a583a52152091421b82bb2299091601080a7057e105c098914f0c5a0bd43418025055a0914355953d0a290e9600083a52a7909fe01080a7057e453c13f8443215109fe01080a7057e453c098841704fe54f4b60842b229904c601080a7057e14a48a940a7804204c420b83e52a7a48d41f990cf089a029a1f9d6c1000248cc215923087cb008417a8417004a0ab4098824504fe433c0108417246a110c21b923124660aee23b93c50461091631686830ae504c6010923b0042156a04bc001005e0fd2010c2bb082e009415684a50d06091435e83e51076025c246862d0daa155ca4693d32a7a12140f281dd01d604c41f984670a6a193424385ef0042098422d85b68aaf1b54316809710761af434183ef004a193c13c84ef08ce035c09887352a0e060c06880110b05123620b82450d7a1b5c3d784a507ca20ec24693d303ca0e740ee82ad012e523424282bb090e52bc01280452b4615842d745458406225a246c245082e1af436b87af094a0f9415d82ad090a52bc171809710760fbc012804500ce00b40c3839d024a08ac081821301a10f9620b82450d7a129434182bd0576009415683e5291a608c9e9953d22ae0a840f282610aae18b436a83f30262119c325864d27ea5f7c2468adf061e31421f2c41707ca0aec15e917104fe))))) (q (q (q (ReplayFast.packedGroup 6 0x61140a8808b090a199c1568287059250ec59481b308e21752049c01b0132024c1c8853f0d3a02c2263c1eb279a0bc206dc6690fd619943a780db008e0f6224ec6bd2c9a214c1f783dd0afe52fa15dc00505750f760ee81eb01d6238c0ba438f8552608c327982884f309f49e981dd03d63a8a102c18307b10546263800580da0084156853b000a18b4b8583ef1a561aac3c88789033a19c2002c0050a7601b401082ad02a20fbc0719707291a1af43168d2b0212042c13c85d3040a0f720e8c09d05510546002806d021214ec01793b300020ab4316977d2646008410481d101a5020e23395150a85001610482ad00da14ec010849d2e1615f41f780830bee37c4a6b940b0c9e4f340a8838f071200122bec57d07de535c2bfc15101ed15f646d8af08ab718cca02455784fe47e22a9c3770aa514ee1bb853b010e0f942a9c06d00420ab41f9453b810e042424ec2ad0042031c594442b83d207bc29643f38c5a602cbba87910f1207ca1c8d2b7055e495215cc2b90b2e16245fd43138b5208f4093430f8c6650da151c64d2b3108ae3b583a0820b490c215924a81a708ac09f842b08c901b6156810501a601b4b4140a78922029a081c101020601142a780b50aad01b606981052e1601b4069802f276657d406982ad00da4fbc1878485020a56b401782a32f7a12ac95d430f81a6041415696830412034c156806d27de00bc0828021093a4c8c0e8d5ab04ee3a4406f805e81a70e4434e82ad061e01b41f9804508fe008424381052b5a5c040528017072201dc1d18377010601fc58a83b30dae61142c087cf0f621edc2f0856502e205ac0b9837102be017c1ec802d01a60e6ca8a974b025a0c4c2bf943f03a114ce2bb875683471f9c0d1808c898f2c542b285e087e70ab41bb808307e60c3c1c88105162a1594bff85e087e7022c036810500420ab41f9848d0c3a56ac13b809b06ee020c29988a7204605cc44b44a5855a3a4415e82af056606da15ecf45057a3b4224ec4a5045610d423243f380da0ab4abb41178d12045a0b0c045013212740b081270a990e461568105061e5cda115c22b055e0af48af430f810e01b217cc5531ad50a9631a8d5f0d55093635186930ac108d60f4959e80db04142ed82ad00da5a0a0ddc57d0ee5068e12c84270e66131a09fc5b7055e0af48ae411787220a92036c1170d3a041401082ad022e1a3c03681bb0c724ee40098bcb209a04142ed82ad022e213c2eb83b31aa20dc4156802107b20e6c13a83e12a8a17840c193b9002a0044427801707e60ce49f882350d7654d430686eb027e109c58a8565196a0c3c0d18b41185e2c220d1c2f9034634ca0ddc1170d3a0dc40dd863700420ab41f083d903060414144806d2c9e156cad580132e724eea0ddc28900da06ec12682ad00420f6408285db002e045c34c868f042e10a488c853b0b89129625282af057a459229dd0d30a23187414d40b1816212e45a984ab0b12144459f430f80420e8c187858280db045c34e962905120414ad6811700420ab41f083d9035a1214036853b07660e822f0d7e9061e5ea22edc109018e008408b82ad16510ece3d783b28bab01c42134117820a3ab408b810888631804aad43f387e64ee4008801527d210921f9c6010c0a41c421243a5840a06fa0ddc1050512593c86882bd0749045eb1481052e160a241b881052c9e1214036c10521a20abcad6806c820b06ec08283f3005e045c35e93ed29a6018c04483631d7e0114218411783760fcc08282d901220084156969d29ae5ad43d987bb11b6020c08b851305ee17122e9c7e70ba61e2408b43f38baa04140dd8021055a5a74a6b96b52d4e23641f945d5820a2f149f690d303760ab42ea942928da175e03682b30749175608293ed178a434c1f9c3f3090a156e2ad82bd05661294115843d2195174e35e82d901220fbc34687e70d2e1e242e8c561011917161ec832f073516ee035825a80c7006c031441381d614dc0ba43a58b7642c42248dc685c701c4211422d8d9e03ec5734227808a07320aec22d045e00440ae410585c61a74010879b055a09dc0dd83ef2d3a038c08280c7040a089cb4f410583760b8c34e82ad2d3a038c010827705b202441eb82a104120e94061808102090b8e3418021055a0f641c881bb04ee0f842e286990b8e1af41c482d901220fbc171808d0ac20de2171c2030f620de4209815905c60dba2e3c6bd05b202441f787eb0aee02322e2cb792d39170608c825a8b7745e48bf843d215d16deb5b9210845745341599212837706ec1158021055a2eaa2c7c1dd03ca31822add757055e1294b8e90a8837708ac0dd93ed049252fc0f286bd05b202441f7855b0fce60340b684c68ab708ac0dd93ed049252fc07386bd05b202442ad80850b42545410b455b845606ec9f694bf00d6039c0f581dd05b2024401082ad07c215040ba44c9890206fa214c67f0ed6119a0ddc22b0d3a06ea031c01100c509ae5d4873708cd06ee13582ad2aee06ea20cc7271fc506ee135822b0d7a0b640488021055a0f841ec838905420e3c03f8085092215042d08377025e06ec26a80212e7216fc189c485285614c20ddc2ad00420f641f0826b010a0ddc03f82a105b202442a0822b0d7a06ec01082ad07b20e24bff871b114a145407e83130ac630a20ddc2ad00420f641f0826b010a) (q (ReplayFast.packedGroup 6 0x1a7404140b58a86225a041c0830412523400281c904f20a1c1b894c929360424a838d2101be038428b80b4823f18aca8f40b58cba082408f95630442274c64b8cb71a0a32a46688cdd07d21c9c37e83bd0b9e1ad43a188f711de23e4459885911a621ec3ad83f12ee633ec0e58ba12dc2594420380b519e60c8426c812e844315941108ca319ae518c0638b98844308041108239197a338c39384ab2b39088664f82212e3d047e4ed811f065614dc75142798106072432e800f000a30346118c13184208e4afa8c1c84731bf42b28d5d105507260e480870ff20a220e4c083001e00146068c23182630840ac81c918390566100856502b107263f784948107082400780052bea0ddc60e8c0d1846304c100960710f2232404194fd170a364c60a408386ee001400781c90cd21a3c332898b291a031c5ba9795021202040b8854f0b56020c1ec41c9800a1fac24641bb995e11d4651416188e2275466b4159877a17ca08fccd501fa342c1de845681874ba419a40a386d608240e4400f823e003c12f80a30c9e4f3405fc2370e0a0824a8381c88147097c08f8161305e172c47480a302b20fb4104800f0212541ca4d815f01c2030c01683ed0daa11fc34e8487042e0674aee832d025a06ea051c11f04be4f3ca46800f023e042424286d302c2097c36a888b305e172c17d82090c5a5324002869d0a2e031c05180bf07c20ac411c849d095632c4647864319a908e62398cd0823f003cbc2811f04be5c3c0078cc482c3097c0b08375071d0586007825f02c20beca01855b09490586104800f023e097c9e784f90cca042490184850581047e00790c904be53c2007c69d001d034ebf684be81a346ec216866e81476004261805b8f7209aa00cc5770a661e14046400f803205ac08f837502d6097c00c960b0102016c007982f01a5016e002801902d6047cafa807b04be0344104808102c2130c9f7836502e2086415d88a5090a016c24180a31fb60f7a0b0d4fd21a5047e12f960b010201ec12d82550c16034ea6980d307f50066afa801881570e3419b4019800a0064055825f041201ec08f9409291a058467b80bf09565ed20b0c005003202ac12f820900f6047ca2c98012b120de208fc5cb01ca21bc9d994d90af252cc3d887b702c102ae00281a504be13b4bff8019000a4a54c0080ab04be00bc15940ab841200640029295300253f458c88aa803300140d28139281209e4052848500321c1413081b680330dd400295f5291a1fac10494fd0272199403d842502a602ac3478279090e02e40638485020219a40408359004a006415785b9092215440f481ef00be047c297825f047204ccae096fd21ce49e213cc7eb027219943348209097e4c8cb48810b01be1a3c1ac802502e209e21acc6690fd60dfc1ec8359055d129612f946d219102fe66482fd192102d605a80bf00590dfe12f83d906fe0d4a24ec2fd04be5f34a638b92892b0014246c1a50dad0e3e3f582190f56534c35e8d2b29564ec4157838e86570cac2af85631a0511d61e18b9488e75ec46824435886a446a238c3bd07762e9a232d0fd2636113c987445799aa3384bb38d028843440421c90f887bb112c2199302878b061c2a843918a720f82195cced0aca33a212cc2590ba908e664b8cdd0d6a34146688c97183a33cc65b8cc30fae08e462540a7808a029c016430f80422eec1e08bc6861b13840994309a646120a17cc3392ced0af60f487168577115c15d832b265210d49a242bbad8e10cc2fe42b5887e111483741f583ea566423342b38e6e196a157c577008d09e63478577042e154404686ef0dda04ba13bc3eb00bd0476026811c831b161c5ff409f813e0634239425d84ba110c22692ae84bb43ac21f90f083930feca54415182a200020b3c0450b3904160828433087e48fa0b1d6ff24810546a5a83f4827f310461c8c251886072461f4131856a14b2069c09d05520a9c0c386bd0b4102c6098825c80430ee41e283c717c100160028021122202c41f780210aa502c601080051d5902661ef866f088e3e82049c16d0ae101b60b181eb114d0086010813f209a0264049806d0daa0ab40a880b1178a52fc232823103ba0aec18680d282a301b4010813f01321b4c0028017055a09f426393d303ba03ac0c08b28827f02641f7806d0da618b4002801700420ab409f80b127da036ca3f413f813209e403640b18d0602c43c4830881630fbc36a862d0b8e0674a4340998126001401082ad2d060264826813f094a02c209fc055114a1a7408bc14907c102c6010904d00da199c04986d30daa18b40028017055a04fc13b86832f2a045c30e846702ce229c5d4842105910266049806d055a0264748981f057a0abc1598ec8813301b400282ad2d06199c33580930da61b543168017303e02c404c848d2de6054204cc6832b56119c00981e903de0262058c2ad00da607c04980b1027f1234232843f027d02c60368005055a5a0c33386d30daa18b400b80210d0656acbd0811708ce006c5d481e903de10ac21381330592502417c849507bd026623a88a4812701b4369862d000a008415680932d065934429849d07ba183a049c06d0da6001401082ad012659344298278812701b4333866b000a008424398450da618b400b82ad2b5a17840a8809910a601341878092813301b43358021090e) (ReplayFast.packedGroup 6 0x91c2d895150a8d111e4e093f10a590ebe3a585b083c70bb41d882eb0f821eec16f81210d9106360f1818d0b1a2b4418d8c00841b127c16f93c2813f050c0a5814902de0fbc5e283af05be09d412393c301520b5c29b867d013e08341ed4413a87e1f140ad43af85d607740f580e708250cc61d882eb03d60cc416f43958a96174c1ca844508a2441a1cac5d32672111c892436786ce0da41ca83af00bd17ce887844f26950a561a0919e82330ca416440c582320a544e480c48233272408c82948bdb12e425b8ae68bc316fcaa344b189621bf45ac40e981d217b2224d37f2676112489345db81c214da2aad73d06f100fe01f85630aaa397a2ebc0090116111c2228eba8bab172c2a64347868e4d7a2e9c44d087e112c88641b1836206ac02f45d18f0e1bb469f453bab161c8437795b6872b017c1ca853a8b8f0adc37e8df31c9e0c6c5b2440f866e0e1a15bcdf51ca20c6c5b3420b856e082c20785090b8d103e105840f268d13aec2093db06f1056e0ad854d0f62174215bc889056e4d2427593868b1b163470645d18f721f0404145cf8e420ce40aa81748b9b14b424ad3f1070d0d1e24a92de864b0d1c2e6834306491736973833f24c90d1e98e92c3068e48da2e5c7b90f821f1404142b580120ad4045427784ee0ce20fac03f03e9171e279933c869b0c341c3424384860d3492d834f233d171607585408b7b0c0c60545b987de5a0a2dbc1ff159900ce038805f006603a401642f585ea03e407d90ac84e3026c13845af802a5b222d5c0cd017a12422d4cbd71bda16446fa4583959e2d7c2c88b66812b160c60680951825168656e8ae51c462baa2cecad51a462b322c3c1ef042d160e2c18c5f077231222c1c3c7078230f22c0c5911cd50d762cb835c8aff1e6ca74457d8fde5b6211cc2a308ce169411c44dd83de13722bcc6bd079115ce318960e80fb3c1403e4311803a0c422b4c4813089156e09283388aaf155c63b855518dd155e2ac855f18d5016e34781ef00b5154e0ce84668a97352c2a591310882442a2a5c44f08864d12188c01b03220c422a4d3db275e15242a586572e4514ee092833a83f707ec9f881210a5514e60ea84a0831b078c2c9818c8a5f4b8c8f8834524c10ace159827e87f3184c1fc45178a2e5b9a1ddd415077604d228bc43f274912ce960834523910d361a696cc8487090c91a44b1896612c45be84b51c6512c625884bd16b5143e6f492428a034dec945826524ad13f6106802c87ef0d9c1c5805e870f0e1c1fb4327864e48ea239c78b0f0a11ca255cd010956337a278c00f2dbe061c44c44ed847a13860d981ad00bd136630094a289672e0473b84b31c6d088601280c0824b049411044d18ece0672130c261250d034606883de86030c04715448d8c6a08543c286aa849b1aa41268785030e0232177c2ef2d6909de094812504ee0cda180c48d062e0c0468744c785960ec2252d7fb03d10dbe18683de86630cc41b74305860a04ba24ed72f2ffa2c742588b24893310a4379449586860d34912448d9ae60bf468b43cba046592c3618176877f0f2c1df8d768907048459a4475977a09bc130927a88e70fb42e84195a622462c0ca91e887eb46440ca91f087e30fd41f88317170d11c630586030ce111ae9a291f30a1e4e3222fcbf3225902fe0c180be88af1ee43d7875687eb0fd45ef440f89e24e12203c4d106bd04d6ae48135180100663f2801887f7086c0968f83053a00b21fcc6050d55001eb938d532e4e173400343f5970e0bf45d943f1970e0c045d742efac16019cb0480e305dd0fa695b82dd23110f9eb48839c861b139c1864327864e0d2c19f91c0864f4b1c1a291d085734a0413493448527176415c4035806a0c9a023c7eb008d0036351800c84db1f541f341b5836a34420c0c02505250586101818080f309b403c4021804205821f1c5070a010dae1b5840e879358042d743b186c2126218fc005063d02ae37780aa871f0fd4000438d81ce0f8a1bfc3ef07f5085e1b58216851f41341474291800a0a4203ac15700e90dae007801686c35c1c00b435987f2117a03cc03500f10cb6002883c86570ec4ac242c18e765afa0d2c2032f91061e00281a482cf061c0b342b389fa0aca13fc2c104fe3432160d343268e14348eb42b38a06155a158cb0d18a62b841818c2c84f3004c37b416382c64952135c26b04f20ef41e18bc0855f48d41379312853f062c2a840938fd60874369809284f335c41e48bdc84d7301470683bb1b4109163e8846a847307bc2a64167804a059c1cf42218252017a0fac3611c95072e011818b0ff907260ad95690f8a07d20d0d553239a48dc1a292c282f702bc4d64167853e15a41ce41318e3616f4acf411983423582062c17b1a25016e02d943e817f0274155403f8abe159401f40b1826214c2007c6a1001d028e4e48c4c812b0ef4611408384d60232007c0830412003c13d827d06e2526c084950701c60314122400f810608240e482370e0a003c32793cd303a53e405180bf06ea534c35e9691012a60bc0b3940a801f020c10481c9001e1f9c6ee8118801f020c10482370e0a003c0028c230396534c071949b2a0202c42b9856a839700140078083182608240e4825502320dd43f78c21181a056460e41c9846e1c1403395070621046611b8705295253e41d981188107))) (q (ReplayFast.packedGroup 6 0x183432684a1018601e41bd81a507b5030e717974d0bce37ec00a83392f4d01e68538449224e463c95e936f01ea19ec26d40578d52013c2408485003e0dc402986372e82015c0258281050e103403f82d70bce14ac1fd8387013e0b5c25480fe80af013c029801f09025d04354848508ee0dc431b82ad00f20a0c02b82c71e12179c0618e2f091654f404f9397160a11242ce86550b364aa4422930a8187030c1d881e30c7a5454062830a818711242ce931480f30a24c058c7b0c1a193425080790bce57e42f48dfb0f5e0054bc3833909be0e1cb8d974d04ad01e6717824300f1027e6a6953d093901e603c812315922f0c18d8bba803f1aa4027805304be0dc413d827d04ea121423b848103ae434c12782cb013e179c3f88e2f081608dc3828017003e080c1e781fb01865f7200fc5e704ea09ec1b8825f07b6537c00f90db27e214aa00fc315003e034204fd0d3049e37ec00a809f079e081c19a8e2f21b604ea04fcdfb002a0f6ca6f82532bf2137c151974d05aa027c15b911309ea34a48f042d589ee171a151c13b292e0adc12bc4f700e9094e717813b292e06360c682b682775c6c27b813a849f5d0416b84a9061508861be83da83f71aa416582d50492091c2d8861f07b6152ca8a82e909f9075e13a827d04f60dc49e285fb029d03b69e2970f01d9075607481d5114d03fe121931301fe03f432f8bc28333090c07f8ac8829f1284251806b17a904ee893918f257a496c07a82dc8247066407f4121a35e4a5c479928e81bb4db492b92b926fa35948f4409fa26a113c9c74075a3d64dcc27a937c80a701d40a4804f00ea014c02a86370286027c92c813b0241027e03a8143009e014c02a86370d2a027c1cb845701ba04861e4802a81bb005c2bb83750286146c02a80dd0e420cd42c6860d00d6544412b40dd802e1bcc233802b04a6151a04fc04f00ea179c354848500a6146c2758171219a0de406e90c9131a027a06ec04f00ea121402996190a36015400b863700560d9434a85610d52050c0b782df04a2093c06e83db0c55037624c85b0813f42d42d04053809e015424080170c6e014c32e827d0d521a541bb816925621fc403a851b0292050c3368c7b0baa19341e480dd1c5e027a08cce650ab239da06ec1d7094d027e9cb8b1116da201c06e831880a7014c16582d10d2a1aa4027848508ee120400b863702e20ddc0b492b105121fc4b07851b013e01a42ea8449006e5c5c89940d18c4e0882029c6a9009e121402a8481002e014c0908ee701a20ddc1b892b10fe20cd40fd86a502e20a5c04f40d18242053c0b783712b220cd203acb9f009d014e354804f090a11dc02a84810c6e014c16b80750a36048c0b880d10512091c17240538d52013c2408637058e0a0402980d106ee4ac40a49397162216742b2846481a31954b58837725624e5c21d8b1080eb015416b817125620a24b07814300d203446638e2f068e353403a854681a356c425083970d4901a686993c50bf9013e08c8069050e18b4b8c817102d6508c1a68675009e496409d82a30ea60dd444c830101a20c3419c848308bd0d3600b80690c5a0464143834d0ea60e041bc85f708e652921a6c11900d2508c143816b02e218b4b8c8675009e04ec15183750056131c593834d0b9a009a1b6c5f906f108961b6822525e91636771860d1dfd02b614b80ac8b070ec417581e5045512a606282970b3901a603482ba856f163415b85830b521644307446b8d8a1eec3e082e91dfe188a15ac4b7052508868c5925705ba4ae20adc48f23c501a608c806902b61f043e482b52db619a40728173287e540409382d504410ad608c815b0ca2005cb6d86690d8e12a42d896d30cb506e614c863c82b704640ad8087005d056e08c866f023201a4354815b2b3e136438d874b084d056e08c81b9023205c400b86a90d4e1a5415a802f04f60dc4042846b0ce2408c0ad93f10a2a5c6c33b8d4c88d704cc27b93f10a2a03f42b188010b4611aa33bc4cf079119c60b8802f04f60dc4a9e8d4d2d62111c28a466f86ee00ba334c6512c95196e01796db2a7a1a92171d4eb05c5195e13e813a8be718b463d981905d911269cb8d4d0dfa195208cc39502320ddc1ca862d0cda19341644441889217cc2208443226d19565878b1683c72f140f146539a8a03ac07784228c930ec4a8a863c8c870ddc01541e383c6434c30097308b4b1694ab442a385465f9cc0546218c82105a27bd7c10c421bfc18a419b8c5a136433641998332066c89e44b38f0a1e2c0f94343a26613dc894433f89660d2c19f91bc80f3448c8c5928b24ae017403c40c3ace208cc17480c286830d0c98e91f506824b9a320c3b109aa18f616f82ea85cb0b942a345818b0239e2319c1e32e1d18ae01290cd0a6e02a404e82d686870d0c1a7834925850d0e8df83432399189e8c580f52245188ea2f86f28c4339ec709831b170516766a68c0f0b39183e18d8bec86230c4412d4607964a35c418d8d9c8bff032c01640bb8176032c10185410d5917f662393db2c9d17ee14483712c9d17e62b085548b6f1aa438d4319840216da076c4a3094203b486140ad97a2028c05683191595078e5e290d307625ddc175405380a6598c0f1441785d607940f584168beb07940ee81bc866336cc19845d3846e1c122c6cb5f1bda0c6c721454b8492) (q (ReplayFast.packedGroup 6 0xf841ed80c92a26095403b8053099a132c26780af067a154414e81ca815f0f7c06190da80a7021c03d951304aa4fc4104805302165ebc86d80e5027d01de1f080c907b60e5cb0b909d010e139c1628053005e5f9a029d513010e082400780f302165a4407282e305190146b8c838e803f147c292801f034a007c126851f0a4a1bd4104807b0102021c06384690c32187c0bd80af069a26dc4d593d51335007e126851f0a321494104800f00ee0ddc3a9870d06ea610484e943500a205ac03d801f00a600940c480e30202032423c80b900420f2c0538111066e0684193811908724bf2071d43501c504a6ae1820c82233fec8e7855b04a1038e007811101c6068408c833f244a0a5491a4119856a112c135832681c7003c791855b01c6076409183f082230464088852f089647da088c00f1e4646ac2ad812901c60394171811082334c448f4834b24ad0446a0a83bb07ba0c02029c01f00a2020403d816b00ee0ddca1a851f213a1464c2083750e1a1d443a9824d0a4a1bd42738209001e03cc1d183db095a0fac02981112e2202ac1c4837f29d617041498135282a0ffc1808119062e04dc6344301a7f630c2149d37b0a02495c8c593b7257104460408209061214bc8fb821908960b12029c3db2bd60fac00780530612042c055838901c6170408881d9856a30c2088c00f01e65ebcb408c3107e20d742ac89a480a702bc0ec89b6803f014403d816b00ee0ddc28f909d0a3261041ba870d049a1494104800f069a0c040c4823f0526040423c80b9003e029c08880528313147c28c95eb2b2a0622149c34d0412003c1b68f230526156a1b6c08104120c221b1c18b07890c0600784ad02160a4e071830080a31494104817502ae01dc38683750b9e0ddca1a851930821d4c126840b06c60db401280510d5a503421181a105260314442802085270a4c193436d8a4a541403b84ad2a350d8ea828363069b02bc4c941898a321494b298209121e06242a840778a4a0d3403b429388a2108203bc24d0c761c643a5851f0a3214942349435001e18ec26c866d0e321b8c30d8fab0dea10141b6807700f602042628293025626340c68347a3ee0cc43308cb8831b0634733855d1cc2366472a4293866a063414983831cc6198cae34293868e0a4a1b6c63b0e32186ca82836380a2546a0d2c0c703490d36043950527fd0146104805101721ab2198c98d0cc20cc219ac6750a5e5edc9c443319cba157473a424d8e1e1c4c292824c85471594151424d8662021c126863b066909361bc83ed043a1e2c1264347896e197c22c8746866b0de41f68797001a1a4c012836c86630824083d505020d0cbe0029800820f121408342a39e72162c5fb412f83d604bc07442578546095a18cc7d50bc90c5660d8c1d0b12308a189c00515fd0c463f582e4861f0014653430d877e0c3a041c69301050bfe0c3973707de023217ec3d9081d0bb6002969285d30014bf542e7a97e16ec17642e591a21b5a16ed6fb19510b5631a82bc85a30c4429441cf8fd61c340e742c5a3d24dec92b928b076e4b7215bc6a1009d059e011816705550a8e17f8dfe84af2b6c58d82fd160503e607c862684a71a840014251a4720d14962424f81a232d20a7c49b029d00d63148034831f063c65f40bd817a5382121c67f0ba1037634280dc845b087427d422184361482053c3eb014d069e3d8852282c700a4189404d809a069a082c10502c508366828cfb0b222e820fdd53d2e6d06360c68c03181216245fe41f199ae5b0c68441999b46573457d84b519b90656178852903ca51720c7c3b9075a0f1c6e4418d8b02165c2c58e728247048c0ca40f981f603e485b413b97322e8c18d8ac6824b061c294973681ff2bec680831b19a10376173979481a31ec42e5409f824a0cd203ac05708c9019e0f887c9114d015e225844d2201014e06293108007001cb9a8002803f229c25186c3084d000e0038643009e014c00186a9003e001c16882cb08ee2f147178057081618dc033852b058a1902033c04f00a6000c2058637000e005c34a857708ee0b2c16890db0c422c9c32b824900ce16c426a820c80cf0b2c20b824903f616c40ee8b070de5015e156864305b2037402b83cf00ce436c9f3809f00ea143427991e4813f0ddc0134067862a5c6c2c9860680af0f6ca6f82d9031a0372001c007003e427402786a908ee007c00380530c6e1214322974100ce0b5c15684a909ce14ac0018e2f278a015c0154003848645c4988930500064722033c40d05ae12a417a81991c5e4f1432140579a9a0dcc24a401f8902013a003c057003e013c2ee83792b1218dc34a80170ac20544b0c94350d5212040b985eb0fe2012c242847700a600ac9e2800705960cc41b2806704a2027c30f85b10a7e0f6c3b586f308d61372003cb272e820b5c12183870952001c1b28474813f012c310807980ce0d8a02bc6a9009e120400f80530c6e015c16882cb0cea0de40158b27013e0d9403c833104420baa04fcfa124a2560411690da80f30d9419783b080af1aa40278481090a11dc00f8053286a0b5cba092b106f200ac59384a9278a090c1c384b1000e0d940c7401f80a6013c31b82ad06e2007c23b848509021aa402b82d1059601e40258287081a179c295864127e25f7404f83df0187112cac0407986e20a24c058c7b0be6) (ReplayFast.packedGroup 6 0x78c12e817d09f2172416d809882fb18b413e86328133087c00780170d96001418f8aed109215bc41781e902da0264111417b844207bc21581e902da02640b1c133163d047e86b9337000a0d54416883f2242047c85a95ad256e0b6c426847f26d5047e002811e82bf18d41c2974f0a6a0a920a9c01f2ebd05461ba83fc8297007c0a085ae827f17741c7410389e25a0a01dc03b2c42040a09dd22101ba023209bc57108ad04d600f969c825f174c14440b983ca060c05c412b86ce09da057c1c5015e0062093c79505a9036e3f3862f0f0a1a3436985670aa50346007801701b500fe01f85372a090306a9e82308157241c655401980322e6c0688ba1024e353c5d14019803e2b1c5cc80ab01822e942be80188183007c06040ab86362e8a00ccba10156159400c40d18bb202ac2af801881830ddc06040199732007c56381ff00322e9c18c88cd10f620ac5ca401980322e1400f8d488033049c5d18b99060e233443d88c510ba007c56381ff030e25841818b9300322e943468697275a0e8c09580d10ac22e745cb95372ba60c8411b819482570fbc3f3808d02fa124c1249822824f007c365813a803319ac1f7868d0d2e0062055cba1015612e40078ac6823b002452b81b682330fa492a4089803e0222088c55d0e4a1044229410d811a0da4119410b8cd6041e6a7803f807e07d2081c03b2745039623384d12815038e16394f1058e18e413a962901c6224c42793b9002600547b6818701c9038e163884f2c520a04141904301c652ba080c5c3038903963b3838d2a7a0fbc1788195034e079410883cd06e24fc2071c275050637749e985f5004103862738a5681bf005400e808881a71a7c02740c1800a0302064c1e5025d031e20d824e818714c4121852c818335245c240b78d120a9a057c0af227e0fd2057d1cd22e6065c98c40ab896e2e8a048c637009d020e3c887890105021e043844f0869021e9b48437226d0206893937f087a4d6a03dd31f2632114487f40298b86070a00fc07b018e12fc03d80c700f6003ca93809103b602ac2a780810cea007c104817102d60dd42da83a500be0dfca75854300525b0407b8153010d02ae00780912a4e076c03d80ab2d3d02a60d480a8815701ec06f80e10a825412048c09100f605ac05581010206138401240ab80f602440b89691074a12040578091b01e01ea043c0ab060901ee05b808700f6007cb0a81712846034a043c3e500f702dc060800f010e19d41ba807b05b2024423880c302d60dfc1b181d105dd030e03d820929b901ee060808700f6030a060c0b7003e038c2b980b701c6007c10493dd021204740729459059101ee05b801f041201ec31896150ae6428c6a140b983a20bca05bc0b7010e020400f88a5019102de0848485072902d617b85ce80f7003c02740538bf64462028d7c12d5a32ba014cc7915e1007e00f800f009e014c0b5808700a2052400f800f016a040403d80250a9e00a203dc0a5036a13b2029c053018e0142029c0511f8a5ce2028c0b5014a007c104800f00a2009405c807b010e0404083867500a602dc06085370ea6508c0b1852c80a702e40839409001e021c33a8051004a02d4052801f02e21d4c11e80530a59041e05c8087003e0322029c16b020201ec104856d00a502e60288025016a0824690949b07ca05d40af85da8043008405c40f3872a58b416440af810e0322028c0b5015e210c104816902be050c0a5800f003e013c1f083d700a203cc1bf8bcb301903ce05781712a0d038ea82949a815f003c00f804f015d0366878884d2239032601782ba8187003cb6f40b9861a06ea05ac01f001e013c084808702d6003cb488028815f15fc1f040a78f721ebc2464077a0465aa439b943e803f007c063801f2d225ce200fc01f0296050c1048171021a150c012821b01be03841169507021203241c8405187d608741c5854301a9010eaf5944f05521db42bd401f8412007c083402986fe5b7a00fc48100ee0094043802902a2007c295816b06f258641ab80a700860142053c0870102082426795890a86154444b818b013a078c1604051803e14ac01280c3010e50d4028838708d2003c11f80a680ef01dc043802902a2007c295808102d60de4b0c83570086133426795890e7602bc3a496a7057d02be104821d06760e2c05a4043841216cc3ba808702a250d400f852b09ce003c02880a7015e5edc095938d23e6498c02192e4815f0144043800f07be560420a833101860a8a053c151286a003c19a812b068e263203bc08700520544a1a801f0a5602040b5820906f258641ed80af0c02182420e80a7099e01dcac440af803e14ac1ed808702a250d423480a7099e02bc30882190c2e3792057c40307c1029e29580b9010e003c02880af014d02e606c80c2815f06341ef823e814f0cd4057812a80a3087406190808053102400f852b06ea021c0b58029004a427439e807b09ce082400780512c2e115c45f80c300a64fc40439435070e003c11f80a680a7040405c856b00a6049c0c840a7a7e2021ca1a83e7018a001405340c38412134c4878550814f4c8491c91cf059a4b12014c637005101de14f803280a704040af80a68053007c2958087001e014402993e505ee1aa4349872f0aee0f5c01483d080a7007c007808700a2115c1cb96170a564fc484e943500f6)))) (q (q (ReplayFast.packedGroup 6 0x5cda04dc25f013301b41f7801f005501f60b882fa80db1f243db80350dad016e02d82d32ab9016e1f7805b003e00ac03687c90f6e1b5a036c75300b60fb49d58705046e1f142aa405b80da016c0f687b703be1f143a9851d011615340a582c30bde0cba036d61f00cb05c42eb405b84be0294156961f001206dc07087c50116016c3a9851d2f2e50fc085405b82e204ba023c63501b612ca022c7ef2955010e0c780431aee32bc1d38d6680871dd465083b50782358201fc203003e0fac0c1806d007e010c0ba82131d4601943a78047003e080c0c183eb039a0114419969c808f005c02386bb0d7a09e40784043807e01b400f801700861d3c02d8187008d016e036805b0087080c00f8017079e20cc94980cb092100fe0c1801f06ee01f4021803f08ae0e84b4e87eb0eae1cb43958699044100fe021807d00da00fc0b5821303060fac3a68751013216d404d822b2e721a4204dc09b0275026601f8377003e080c0c183eb044d010e036803f02d6010c109407d803e080c036803f03060fac0328377002e01f4309860506661b9c29987eb026a0f3c41992930bfd01f61bb8375007e007c06f8338807f080c1ba803f016a56a201fc09d00da0dd40e98099007e055c1bb807d0f52096c864409d80da02741bb801f2d3a115c04c803f06ee080c1ba818307d61fac0cf90c8813301b404e81d302aa54141bb83750306026201fc06d013a074c0aa950506ee0dd40c1803f01330574117942f2af618142da8457072e0f4c17c82f12af100fe036809d2a0a0ddc10183eb003e02841cb8099007e1facb4e40998142001404c40a180da02740e9815506ee0dd41f5801f0dea46acad48095014200146098ad7184607f43eb88fb10e6239c05885350d7a16f2058cc230eb21dc43be8585213a0c52050c37700da04d404ec1d302ae080c00f8017017620ca04cc37700da060c22b839d079e30347d0958108a20f7a03ec01f002e0302036c01f0282051c1bb816904260b7cb41806d030605241e7807d2b520e743b58ddb08ad01f61ba81710406007c2e793ab0dd61d5c3f5800280db05a4109806d028e050416f83eb003e1d4c03e8035000501f604d80dd016e03da036c37706ea051c0a0816904260b7c00f806d079e5a0a036c1830a760e62030c6532b61016e00f83772d39010e1e7958e807f05b409540358d42030c36980990cce00d413e8a8d00b60a1c335825f001e005c3658043090211dcc22807d0eee01b416c82a127a603ac01f90b501624d5494480610c8e0cb2036c0990cce1b4c021847700da1b543168035044207bc24080c303d21a0cad59795002602746fd80d50a55010e06186d30daa01b404c86670c5a00d411081ef00b60a1c13e80d108f6187405080432a7a1c52061c099006a016c14384852b5a194c164403581b2611402d809905060a1c333866b04be01b436a86d3001e0dac0b681e9065e00d423b80c300fa128206cc05b01320a1c33386d308f61204068c07d0591016e04c806d0daa1b4c316800f002e016c1b540c3890a000400290b5092e115408c40b1801e024a04cc6a100bb01740b880d1001e017406f806d0d1e030c34e80990daa1b4c31680170856085c2b8864d039208d405840d1801e0174036868f0186005c068835302a2608c08140d1801e017406f93cf00da1a3c34e80990daa1b4c316801728fe23a444582bd0392516c0838105000a05c40998c170241017604c805d059103060a484e303a5026606085690131030e36a862d001e005c06b819d0aea19ca060c6a128510266350800f027e01742428099216a1014316865d0182030ca3f84f908ee2b8c5728ae90eee116c3ed811115bd030e007813f090a026485a806d0daa1b4c3328753042e05b40688005064a2bba060c00f00ba01b436a86d30c5a0304332858709ad030600b982f0b490266007862d002e1a3c02e85a5001e1a84347806d0da618b400b832f01ee0d4c04c93bb00260aa4332800f06ea0b9cb41409980da1b4c36a800f002e1a3c350832f0ae207bc332862d01ee169c1a98753090214ac1ba814902de0b44b414093800a125a036c6a107de1c1411b81030daa077c2f8808b07de003c33586a100d3001418985652f45017600786a10b72193431686730e9e1d4c36a86d3001e005c07b8215026e1bb402e806908ee11ec1058527056101a6326807d00da08e202ec3ef0182194c0f78548806b024cab7808b0592193436a86d30c5a003c00b8035044207bc0f4816d00ba03043298069175210a4350944e80bb435c00282c92b5a17f427c85c9023e0174221834314ad01766b1850f267a4b3c885934722fa088c08d805d0c5220b41ac810f2662370c1bd9666806b435c04580050592193436a86d3001e005c36581e302fa13e42e4811f04ba0b6c04c831f15da21242b7882f03d205b41aa92cf221600d49a34099800a42d407d910b06aa20b441f847f01b1024e045800505921b54369809321ae030c0f1817d09f2172408f809901f6442c8628a572d76139c2859133225e1d4c09340c38592024c045864d0daa1b4c316800f002e08840bd90b52b5a20ec32984ef1751024e141946d216a1934316867301161b54369800f002e418c3a9874f01ee011c10a81370186024c0f7834102c5026604583950daa1b4c007862d0592193410f946702f6) (q (ReplayFast.packedGroup 6 0x39c05486930d3a170c088801f01a6039c101804d28a20422073c0e7022301540a488a481cf007c06980170d3a5cdc07385c481e31aa400f80f0815306bc054410587a604147b640f18d3a5a7202dc2b304fe03c402d91f0821f001400c404d82d205bc02640098012066a085c01f002e0b7c14c810a821b007c00b808500fe01f2085c49100bd01c60388422815f001426180ae80131e5c01280088213061c9e19736820f00640fc81f715e5011e033964b0eed00260048046820b002413841038012057a06dc00901b5020e004808281cb002407240fb80120432054c0090151027e004809e81eb00240d84033801200ca053c009014d036600484a481af002412c40d580120fca05bc0090a8901c600480708163002411440a5801207ca04cc00903c1025e0048896811f00240ce408d8012023202fc00900bd016e285805a811317b457284bb19010036004800c80db004c036407d8012080c27f406d804606e2005c597001501260258152804f002412f806d003e01f40b8817301320224052808f17924d2c0248bd90c0a009c04b825706920d3c96880b125ed025e024801f012d009e044825f00da023c15c807d02e2029404c934b0a0e2f240248173003e00249a58b27004e00ac1a4834f0a5a4b4497b93e727e204b416f83f6812f037c2bc408f80da01f4be9929504be00bc04b808e81635c440e640a584be476ca1a97f8811301b412f807d005e022494a842d011d02660368c8904be00bc03e808f252a025e21997ae811f0984927408b8406060203ec26904de097c036802f00fa022612f94bb00d901f69008439252901b603690c904be53c420282b680db432412f806d04e6099ca1a928280db432412f806d04d250d4870406da192097ca1a910c80cb009423382ab0ed6059a02dc509011100c68e4805b090247240048065090a44ec03e91d1012e42fc07a806d0c6e001401281090132122c23b91c700ce023c01888031122118c23095590cf205948da84670dd21bb406b803d1c120b1c12f808a81331a040584097890a44ec23b8097000203648e491c704be122c045c48f233101f68e4844b239901b6032863700da02dc85f406da39211348e64065a392016e8e2843f239900f6baa8afc806f0a5c3244029803e38ba004c01f0e0a08dc1f7803d0012007c1f78377011601b4b594009803e00243db81df0f8a0fbc04c8377011601b49cb80370aca50fcb308b10801300a40048445011500f61a88102805300a40838fbd00b63bec1f783eb2cce416c01e806500fa3dacb42846f20dd019601481072d1d00f601e8029020e0fbc1f58fbd2cce416c02d8efb011e3ffc00487051e6a08ec404883505225a347b5405b814a016c5da4029805200f438283eb03be079c1f7800505b603540328c8d191e0ea41d58019102e3272032c0d500ca00a401e83eb03be079c16981bd0d52031206ac065007a0352032c029051600f438283eb03be079c1f7823d000a02940de82d700320b6c6468c8f075203ea014c28b007a016c032800505ae016c38283eb03be079c1f782db191a323c08283a9075600640148c9c820b0fbc07dcfff003e0412032c03d00ca035607d8ffe80cb1c1401e82db000a1efc1f587b707de0adcaae8c8d00ca323c3ce85c301a9019601e870507d60fbc16d8c8f191a32741d580651ffd00f601e8107856e007c1f78105806a5cda075c07f010a00b2032c705046e0fbc1418102807b01943828009051e3dac1488835102a3cd4082800507d6041c8508f231fbe044c1a2803d07b61e64b369094807b002401e819301d604f2083c009051e3dac79a80052d750416002870507d60fbc23e8efb1fbe016c743823d1f7a0b3c16d8241191903ee0f681df2ade508c0ba40f781d2128a079c5190f4103c613f83e30566142c9c540eb8012141404540e1806a04e206ec48103890366142809681ab0ea400c404d80b60132043c60d010d024634d8090810f18142034081810e0202065c005015d030ebae84aa8177121402740b78bce1032033c6c302ee4f140619737278a1b0c0bb84a10c9a030c05d88a703ca106c20f80670c220c4417283b303461fbc05b9577019503460e084870be9032e42780f2816f1934b4186590c1a18041448171016e0e7c1b882ed0e320bf205bc64d0cb25a0c14480052f4601a4bd2817107c202dc18980050c1a18041b882ed0e3259dc223815906de332a061c6c302ee4f141a886a10d8605dc1bb860d0c021aa438c8002818350d402740bb8d86182c30e9795114d02de2428601081a16fc3088601081a012c2cf94e4816b54f432c95b0811347ac04480b723b9022604480b5218e47ac22691f4811302ec00f80c1218e47ac23b91e323f602248d3862508de03048638089234e47ec12f826500f246ca060d1fb089e47aa05dc4852281022614080b523f600bc8f0842f01764772031c063011102ee31f94d4816b02d48ee91eb016f10fc8fa40b5a3d6007c000813f0916097c14291a7090a11dc0ad91408163071424b81230031028617084af097235f204ec1e503ba06fa04dc2dd1945016e02d87b703be17c202dc4871086016c050909b013a029424280050136002408e8503011502861f7806d090a002404d80a5013a06dc3db805b0f7e1e7400f8005162219542c98a56813b01b41f7801f05a6) (ReplayFast.packedGroup 6 0x7c1ad80032c3e023c16583b105d61b9c04e858307b5023e16b830b038a02b2041c0c129e101c600f808d009a0224871802b005e0e541ad86a9090a12040468089009a007c0f1800305960a5cb0f808300e10226046801f005e0c8c001408780ce085a026c02f0122007c15b86a108ee38bc04480ed009a009a041c1c5014501c687d931308a2119202fc203012e01c482a805f08f611fcaff4077890a120420081be80db16fc0df82052e91017615b802e809b0ca4047403f80660132004c0350ea60022015c07718e2020c5c88207190200ac63f801f15ce316c0368c870eb600fc02e85e3077a311201fc06d190e020c5c8803f189e007c1038c8100ee31c4044855f06563112036c08300d900ae0418b91030a00ac2d68064805701dc63880831722081c640801f000e321c1d18c5b005e00ac8018c4f188a1d74136890b10f621f2041c0832e6a017400f8ae703ee316c0438c8700ee31c42cc86fb078609143d385631d29021eaf0808380ee31c46408595188a020cbad8c5a8107320403b855f18e101de62d801f0bce022401785e7190203c464380771722033c62283bd29a216241318c7e80ef03c464385e700163202036c00717210196019861480ab005c0414039828a027a019c039005e00e40a0814702d2015407a82df035605c41b880650292080c019884f05125eb404c4033807205040a3816900aa03d416f81ab02e20194101801f002e446401984310bf500e601c8055800e0152032c147006a01940a49643009d0196003803506ee02d4345402d805a091c1e4405d98ba017404697b880bb007c574405187b2001c1eb400d801a5cda023c02107c2000201eccd3001e2bca01dc0fd1952159404d400d803e00bc006837716fd003600f8cab001a011c01d400d803e01440178005001a01741de887d040221e4464853d15ee019413d80b1003200f40054065803e0144002953d03325b7202ec01f00a2001457981ff19a612f401783711962159420c4047803e00bc6558371000a011c02880070032041c01e85650bca231446688f110f65dcc6588cd30cbe02ca006c73d00a2001437e800d063a2be418d8cf4801b2bcc0ff800c80a3001407f40478fba1f64669403b800a07c201cc481056d00a602896ca804b45c491a9313276e4a8a000c001008e11dc24286372fb2012cbe993c50d2a009403382d70b621d2cb25965b00ca03da000c0470d42120400092b1005100060008047055a120423b8485262645c4982803925460b1c91a82af0c4a00ec0b8812280731214023863705162f6416b403180624c448b8930502464c3401c805c808f011c024c4812561011e0238481090a05c405b801f00d9011e01a86372fb200940248fdb039e00d40b8848509021a3cbec857d08ee18dc01280af0826011c03b4049806a05c4242848101965f4c061868f2fb215f40078637004a14ac04380af00920dc49f8832f070e031c05040af963202ba061c1710902121405bc1c50246043a04ac53909461b9437380c880f718ec079405580aa05a40b8809506ee00d458c83b325620e545cf81490a361a8423b80210a9a045c2bd8465031a01ea04ac08d00a9021e01a839701c1015600f8055009e587c0014055aeea01f4821817100a901f63168e0906ee025202ad77507f2007c00b92b1072a2e7c2428637112a11dc02a814902861aac44981d500fa0014061812921aa03e495c925723164edc9bd406d800a00f2031c02f00da007c1b080df02e6024403186bd0a26013c02584770902229431e80370216021c16585e10321018e017806300960ada05ac60b0c060252058c203029257b2054d6af15e5025601a866c811f1174250408d8d4200ba02ec115011900be00f802e808b060c05b402fad06011405a802f000a125c022805d2d3a5a0c0c397ff0fde193c32580b1011d011602e802f2d3a5a0c0029487008a125c05493c508ee0e5202ed69d030e0382017c02f00ba5a72017c01f2d3a061c09c94f106f25a0cb4e8ddd030e04e458c8045000a375404a97af21aa05c41b2802f0986130204acc1318420254b6e8c1c81634fb429483930aa902ae01a82888153001401796832b62125a052c1490099023610788032c8d020e2cf80b080fb11b41af400d999a334466a8af302f2334a003c0f10d52001c3ca8797001a5574b1481c4801b003400387950f2e18d40e2807d0dc205241bb871c80fb001c3c2878b0d52061c046400d86ee02a400386350f2e1e143c58795003e005c03e800d0106036c052400d8f1611fc34e800d03ae036203ece0b000e1e5c3ca86a9003e005c055824701a651ac0e080cd00f9034e0b4816081575e4c64c81eb02c20702054c0070c6a1e5c3c587950d52007c00b95ad10761a0cad486e7044203941248083851205ac0b881c1021a0a2201ec03d097212ec680404dabfe080c0ba81bf03ca0432003c04d000e020c3cd95ff0d3a0f5400f8203037e04140f281088107001c0268100800f1a74054804d003e001c2e180830f220704a358109042620ea041c0a9003e1a74003804d010607043ce876710760422041c0a9003e1a7400380d3009a005c1e98789036606b407380fb090a0354351808301ae02aa073c0a9003e1a74003818681a71a7400f80a9000e58a40788275009a04041e9812481530ddc078404d8292))) (q (ReplayFast.packedGroup 5 0x401a800903c60aea004c001004e4e6401a86bd0d321a3c00d80190006001c004827505024ee407182f1017207742c7814d2c76001401484408013007400480010d1e0064001800b0552014400980330115002e00080032a8a0074005801b004e1af40078017054200b401980eb00b1002e0048001004e4e6400580190006001c0078017002a008c0bf8f6d00661244045813107460e2404990db000a00ea00ec001004e4e6401a86bd0006551434c868f0016006c00c8007001e005cb1480332c9a502c24380cd030600b42d5806502620e24b45805b003a436c187401d8a2a0282005c01900022f14341829b08fe002a00dc485000600cc00c8203003601440c184c8803700cc06e40198d420002006c0010d42002e001800b2a1a0184077804480170004004800b02e2003400180bd004e000401a83b3000e003c00b8203010a03ac045861f2cee014423d80118666021a005c001006a002c4278394801b1a0c288400b8002009c055803506e2593c0a784770575002600d80010d42009c00480112aea02ac12395ab049601cc037806b00021a84001800b040600e2005c001006a0ecc00180072cee0e6c021830a80130004013801b001e005c00e80ea8007000435080010d3a0004001802107c200d428b92f1262611149874003800215a42428047000a00640008035001e1b2c01083e105ea00f457d8b010152015c005400180561aa40008003001a587c01383770b6e50ec2428481014a139c03d82ad001218d423b8fab0e321b8c00f839d018a01d4018401f80822ec2000c01f000600340138477005600bc3548fdb009618d4206827b0902587c242802506ee02947d587f10e32036420b803705960314000402f809618d4206961f002e13a40338095075e109a006c01f004a013c006402b804a007c0064003803e0094001800c804b007c0128049009d0096015885b00561a4c3f48025014e18d400b81c705fd00ae0818025805618dcaf0848108ee094c3559775004a10349dd8011005e427405a8081000a00a2017c425278a5cda012c2072bc2094c1f08027005618dcaf0825311261aac61980b5109e121412f802100020bd403a8024805757840279775004e081c03e83e1004200aca57827b03f500ae11296a9295d009e078802f004e00ac026871a804f179c013404d811a013c0138481213900ae046801f0005009e046801f004e00bc02780790112020c02690d5005602ec354848108ee0d6c2ef825320fe587c04782cb09ca15244c685572a0a127c9e1402780ba0234044801f004e018cbf2405d809a0234041808921c601c402e8481090a00bc35486370056) (q (ReplayFast.packedGroup 2 0x44b3b4005802a004c00080032a8a002400c8007001e00cc101801d091201b4b1d800500d20ba424b8800803b000c10180090002003c00b8027006a58a406685ab00aa01fc029401588fe009c23d803f0005004e1bb80268017000400c868f0012000c05f9795000e00d4019820300be01dc15d40098036) (ReplayFast.packedGroup 1 0xd8005002a000401a83b3001600640018007001e005c00690550066033406880e900a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38944 : (runProg 6 (evenMask 217) (s38944,get4 s38944 0) p38944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h96 h100 h102 h104 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38944 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z6524,(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4358,Z7179,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5187,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),(R Z5743 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3635,Z6670,(R u76 Z178 76)⟩,⟨(R u92 Z1010 92),Z4640,(R Z7357 u108 108),(R u92 Z1010 92)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5307,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z5915,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z380,Z3874,Z6836,Z380⟩,⟨(R u24 Z1189 24),Z4798,Z7701,(R u24 Z1189 24)⟩,⟨Z2149,Z5412,Z2149,Z2149⟩,⟨Z2984,Z6099,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z646 79),Z4180,(R Z7002 u104 104),(R u79 Z646 79)⟩,⟨Z1465,Z4902,(R Z7833 u108 108),Z1465⟩,⟨Z2345,(R Z5564 u90 90),Z2345,Z2345⟩,⟨(R Z3202 u54 54),Z6260,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,Z6553,(R u65 Z27 65)⟩,⟨Z875,(R Z4410 u90 90),Z7217,Z875⟩,⟨(R Z1812 u100 100),Z5206,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2543 49),Z5824,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,Z6706,(R u65 Z239 65)⟩,⟨Z1063,Z4686,Z7435,Z1063⟩,⟨(R Z2024 u104 104),(R Z5328 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z5992,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3982,(R (R Z6864 u104 104) u108 108),(R u65 Z440 65)⟩,⟨Z1235,(R Z4820 u90 90),Z7729,Z1235⟩,⟨Z2180,Z5439,Z2180,Z2180⟩,⟨(R Z3017 u90 90),Z6140,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z695,Z4228,(R Z7048 u108 108),Z695⟩,⟨Z1499,Z5084,Z1499,Z1499⟩,⟨(R u102 Z2376 102),(R Z5583 u90 90),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3233 63),Z6306,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,Z6588,(R u1 Z44 1)⟩,⟨Z939,Z4484,(R Z7250 u104 104),Z939⟩,⟨(R u36 Z1830 36),(R Z5229 u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2594,Z5843,Z2594,Z2594⟩⟩,⟨⟨Z285,Z3758,Z6738,Z285⟩,⟨Z1093,Z4728,(R Z7581 u104 104),Z1093⟩,⟨Z2084,Z5356,Z2084,Z2084⟩,⟨(R u127 Z2847 127),Z6027,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4022,Z6900,(R u76 Z486 76)⟩,⟨Z1294,(R Z4852 u96 96),Z7758,Z1294⟩,⟨Z2212,Z5485,Z2212,Z2212⟩,⟨Z3092,Z6170,Z3092,Z3092⟩⟩,⟨⟨Z720,Z4264,Z7104,Z720⟩,⟨Z1515,(R Z5111 u90 90),Z1515,Z1515⟩,⟨Z2393,(R Z5657 u96 96),Z2393,Z2393⟩,⟨(R u127 Z3257 127),Z6346,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,Z6628,(R u1 Z104 1)⟩,⟨(R u24 Z971 24),(R Z4534 u96 96),(R Z7283 u108 108),(R u24 Z971 24)⟩,⟨(R Z1893 u38 38),Z5286,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2666 36),Z5859,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,Z6769,(R u79 Z331 79)⟩,⟨Z1142,Z4777,Z7620,Z1142⟩,⟨Z2133,Z5395,Z2133,Z2133⟩,⟨(R u113 Z2940 113),Z6064,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4126,(R Z6939 u104 104),(R u79 Z555 79)⟩,⟨(R Z1364 u28 28),Z4885,Z7786,(R Z1364 u28 28)⟩,⟨Z2254,(R (R Z5521 u90 90) u96 96),Z2254,Z2254⟩,⟨(R u127 Z3151 127),Z6212,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4312,Z7144,(R u79 Z746 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5147 u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2477,(R Z5726 u96 96),Z2477,Z2477⟩,⟨(R u63 Z3273 63),Z6440,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,Z6535,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4366,Z7184,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1755 102),Z5192,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2529 113),(R Z5747 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3652,(R Z6676 u108 108),(R Z190 u100 100)⟩,⟨(R Z1019 u88 88),Z4654,(R (R Z7378 u104 104) u108 108),(R Z1019 u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5313 u90 90),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2744 113),Z5956,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3878,Z6842,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1193 24),(R Z4802 u96 96),Z7708,(R u24 Z1193 24)⟩,⟨Z2153,Z5416,Z2153,Z2153⟩,⟨Z2990,Z6106,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z657 79),Z4188,(R (R Z7017 u104 104) u108 108),(R u79 Z657 79)⟩,⟨Z1478,(R Z5059 u90 90),(R Z7843 u108 108),Z1478⟩,⟨Z2351,(R Z5568 u90 90),Z2351,Z2351⟩,⟨(R u118 Z3212 118),Z6270,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z6558,(R u65 Z31 65)⟩,⟨Z888,(R Z4426 u96 96),(R Z7222 u108 108),Z888⟩,⟨Z1817,(R Z5211 u96 96),Z1817,Z1817⟩,⟨(R u49 Z2550 49),Z5828,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z268,Z3710,Z6714,Z268⟩,⟨Z1074,Z4696,Z7443,Z1074⟩,⟨Z2029,(R Z5336 u90 90),Z2029,Z2029⟩,⟨(R u118 (R u102 Z2799 102) 118),Z5998,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3990,(R Z6869 u108 108),(R u65 Z449 65)⟩,⟨Z1259,(R Z4824 u90 90),(R Z7736 u108 108),Z1259⟩,⟨(R Z2184 u108 108),Z5448,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3037 63),Z6148,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z703,Z4232,Z7057,Z703⟩,⟨Z1503,(R Z5088 u90 90),Z1503,Z1503⟩,⟨Z2381,(R Z5587 u96 96),Z2381,Z2381⟩,⟨(R u63 Z3239 63),Z6314,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z6599,(R u65 Z64 65)⟩,⟨Z950,Z4500,(R Z7258 u104 104),Z950⟩,⟨(R u36 Z1834 36),(R Z5234 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2621 113),Z5847,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3762,Z6748,(R u102 Z289 102)⟩,⟨Z1110,(R Z4754 u90 90),Z7587,Z1110⟩,⟨Z2108,(R Z5365 u96 96),Z2108,Z2108⟩,⟨Z2855,Z6034,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z498 76),Z4030,Z6906,(R u76 Z498 76)⟩,⟨Z1298,(R Z4856 u96 96),Z7765,Z1298⟩,⟨(R Z2236 u108 108),Z5491,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3096 u28 28),Z6184,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4272 u96 96),(R Z7121 u104 104),(R u15 Z726 15)⟩,⟨Z1519,(R Z5116 u96 96),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5662 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),Z6408,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R (R Z6636 u104 104) u108 108),(R u65 Z118 65)⟩,⟨(R u24 Z977 24),(R Z4542 u96 96),Z7289,(R u24 Z977 24)⟩,⟨(R u102 Z1900 102),Z5291,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2684,Z5863,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z341 79),Z3848,Z6782,(R u79 Z341 79)⟩,⟨Z1174,Z4782,Z7627,Z1174⟩,⟨Z2137,Z5399,Z2137,Z2137⟩,⟨(R u113 Z2952 113),(R Z6074 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4136 u90 90),Z6962,(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 Z1371 92),Z4889,Z7795,(R u92 Z1371 92)⟩,⟨Z2303,(R (R Z5534 u90 90) u96 96),Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6220,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4320,(R Z7154 u104 104),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5173,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5730 u96 96),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),Z6496,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R Z6542 u104 104),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4380 u90 90) u96 96),Z7192,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1770 36),Z5196,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2533 113),(R Z5751 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,(R Z6687 u108 108),(R u1 Z213 1)⟩,⟨Z1045,Z4664,Z7385,Z1045⟩,⟨Z1989,Z5319,Z1989,Z1989⟩,⟨(R u118 Z2783 118),Z5966,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z406,Z3882,(R Z6849 u104 104),Z406⟩,⟨(R u24 Z1197 24),Z4809,(R Z7714 u104 104),(R u24 Z1197 24)⟩,⟨Z2162,(R Z5423 u90 90),Z2162,Z2162⟩,⟨Z3002,Z6118,Z3002,Z3002⟩⟩,⟨⟨Z669,Z4196,(R Z7027 u108 108),Z669⟩,⟨Z1482,Z5070,Z1482,Z1482⟩,⟨Z2358,(R Z5573 u90 90),Z2358,Z2358⟩,⟨(R u118 Z3218 118),Z6278,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,Z6567,(R u1 Z36 1)⟩,⟨Z913,Z4448,Z7238,Z913⟩,⟨(R u36 Z1822 36),Z5218,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2570 113),Z5833,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3721,Z6722,(R Z272 u38 38)⟩,⟨(R u24 Z1078 24),Z4708,Z7450,(R u24 Z1078 24)⟩,⟨Z2038,(R Z5341 u96 96),Z2038,Z2038⟩,⟨(R u63 Z2815 63),Z6008,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z459,Z3998,(R Z6875 u108 108),Z459⟩,⟨Z1277,Z4834,(R Z7743 u108 108),Z1277⟩,⟨(R Z2188 u108 108),(R Z5456 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3051 127),Z6154,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z710,Z4242,Z7065,Z710⟩,⟨Z1507,Z5098,Z1507,Z1507⟩,⟨(R u102 Z2385 102),(R Z5605 u96 96),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3249 127),(R Z6322 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,Z6608,(R u65 Z68 65)⟩,⟨Z961,Z4510,Z7264,Z961⟩,⟨(R u36 Z1838 36),(R Z5260 u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2632 113),Z5851,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z294,Z3769,Z6754,Z294⟩,⟨(R u118 Z1120 118),Z4764,Z7594,(R u118 Z1120 118)⟩,⟨Z2115,(R Z5369 u96 96),Z2115,Z2115⟩,⟨(R Z2880 u54 54),Z6042,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z512,Z4038,(R Z6912 u108 108),Z512⟩,⟨Z1308,Z4877,Z7775,Z1308⟩,⟨Z2241,Z5500,Z2241,Z2241⟩,⟨(R u92 Z3110 92),Z6196,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z731 15),Z4296,Z7125,(R u15 Z731 15)⟩,⟨Z1535,Z5135,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5692,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z6420,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R Z6644 u104 104),(R u65 Z129 65)⟩,⟨Z986,(R Z4550 u96 96),Z7343,Z986⟩,⟨Z1911,Z5295,Z1911,Z1911⟩,⟨(R Z2696 u100 100),Z5867,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z349,Z3860,(R Z6788 u108 108),Z349⟩,⟨(R Z1180 u88 88),Z4786,(R Z7690 u104 104),(R Z1180 u88 88)⟩,⟨Z2141,Z5403,Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R Z6082 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4148 u96 96),(R Z6985 u104 104),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u92 (R u76 Z1428 76) 92),Z4894,Z7807,(R u92 (R u76 Z1428 76) 92)⟩,⟨Z2319,(R (R Z5538 u90 90) u96 96),Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6231,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4340,(R Z7163 u108 108),(R u79 Z754 79)⟩,⟨(R Z1629 u28 28),Z5177,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5735 u96 96),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R Z3316 u96 96),(R Z6506 u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z6548,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4402 u90 90),(R Z7197 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1782,Z5202,Z1782,Z1782⟩,⟨(R u113 Z2537 113),Z5819,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3670,Z6692,(R u65 Z227 65)⟩,⟨Z1052,Z4678,Z7392,Z1052⟩,⟨Z2002,Z5324,Z2002,Z2002⟩,⟨(R u118 (R u102 Z2791 102) 118),Z5980,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R u1 Z424 1),Z3946,Z6853,(R u1 Z424 1)⟩,⟨(R u24 Z1201 24),(R Z4814 u90 90),(R Z7723 u108 108),(R u24 Z1201 24)⟩,⟨Z2170,(R Z5429 u90 90),Z2170,Z2170⟩,⟨(R Z3013 u90 90),Z6128,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z690,Z4206,Z7042,Z690⟩,⟨Z1494,(R Z5077 u96 96),Z1494,Z1494⟩,⟨Z2367,(R Z5578 u90 90),Z2367,Z2367⟩,⟨Z3222,Z6290,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R Z6576 u104 104),(R u1 Z40 1)⟩,⟨Z922,Z4464,Z7244,Z922⟩,⟨(R u36 Z1826 36),(R Z5222 u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z5838,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u102 Z277 102),Z3739,Z6728,(R u102 Z277 102)⟩,⟨Z1084,Z4716,(R Z7470 u104 104),Z1084⟩,⟨(R u36 Z2048 36),Z5349,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2837 127),Z6016,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4006 u96 96),Z6884,(R Z482 u12 12)⟩,⟨(R Z1285 u90 90),Z4843,(R Z7751 u104 104),(R Z1285 u90 90)⟩,⟨Z2193,(R Z5461 u96 96),Z2193,Z2193⟩,⟨(R u127 Z3062 127),Z6160,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z716,Z4254,Z7097,Z716⟩,⟨Z1511,(R Z5103 u90 90),Z1511,Z1511⟩,⟨(R u102 Z2389 102),Z5637,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3253 127),Z6334,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z87,Z3572,Z6616,Z87⟩,⟨Z966,(R Z4526 u96 96),(R Z7275 u104 104),Z966⟩,⟨(R u36 Z1844 36),(R Z5264 u96 96),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u113 Z2636 113),Z5855,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3823,Z6761,(R u15 Z315 15)⟩,⟨Z1129,Z4769,Z7604,Z1129⟩,⟨Z2122,Z5390,Z2122,Z2122⟩,⟨Z2912,Z6058,Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4046,Z6929,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1355,Z4881,(R Z7779 u104 104),Z1355⟩,⟨(R u36 Z2247 36),Z5507,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3124,Z6204,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z742 79),Z4304,Z7133,(R u79 Z742 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5142 u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2454,Z5701,Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R Z6432 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3618,(R Z6656 u108 108),(R Z162 u12 12)⟩,⟨Z1000,Z4632,Z7349,Z1000⟩,⟨(R u102 Z1957 102),Z5300,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2700,Z5871,Z2700,Z2700⟩⟩,⟨⟨(R u24 Z369 24),Z3864,Z6830,(R u24 Z369 24)⟩,⟨(R u24 Z1185 24),Z4793,Z7696,(R u24 Z1185 24)⟩,⟨Z2145,Z5407,Z2145,Z2145⟩,⟨Z2976,Z6088,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z621 15),Z4170,Z6992,(R u15 Z621 15)⟩,⟨(R (R u92 (R Z1442 u90 90) 92) u96 96),Z4898,(R (R Z7826 u104 104) u108 108),(R (R u92 (R Z1442 u90 90) 92) u96 96)⟩,⟨Z2328,(R Z5559 u90 90),Z2328,Z2328⟩,⟨(R Z3198 u54 54),Z6244,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z761 15),Z4350,Z7169,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5183,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R Z5739 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z6516 u108 108),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z6530,(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4360,(R Z7181 u104 104),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),(R Z5744 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z179,Z3637,Z6672,Z179⟩,⟨(R u92 Z1011 92),Z4644,Z7359,(R u92 Z1011 92)⟩,⟨(R u102 Z1968 102),Z5308,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z5935 u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z390,Z3875,Z6838,Z390⟩,⟨(R u24 Z1190 24),(R Z4799 u90 90),Z7702,(R u24 Z1190 24)⟩,⟨Z2150,Z5413,Z2150,Z2150⟩,⟨Z2986,Z6100,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z647 79),Z4182,(R Z7004 u108 108),(R u79 Z647 79)⟩,⟨Z1469,Z4903,(R Z7834 u108 108),Z1469⟩,⟨Z2347,(R Z5565 u90 90),Z2347,Z2347⟩,⟨(R Z3203 u54 54),Z6262,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,Z6554,(R u65 Z28 65)⟩,⟨Z885,(R Z4412 u90 90),Z7218,Z885⟩,⟨(R Z1813 u100 100),Z5207,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2544 49),Z5825,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z244,Z3697,Z6707,Z244⟩,⟨Z1070,Z4688,(R Z7437 u104 104),Z1070⟩,⟨(R Z2025 u104 104),(R (R Z5329 u90 90) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z5994,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3984,(R Z6865 u104 104),(R u65 Z441 65)⟩,⟨Z1236,(R Z4821 u90 90),Z7731,Z1236⟩,⟨Z2181,Z5440,Z2181,Z2181⟩,⟨Z3018,(R Z6142 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z696,Z4229,Z7049,Z696⟩,⟨Z1500,Z5085,Z1500,Z1500⟩,⟨Z2377,(R Z5584 u90 90),Z2377,Z2377⟩,⟨(R u63 Z3234 63),Z6308,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z6590,(R u1 Z45 1)⟩,⟨Z940,Z4488,(R Z7252 u108 108),Z940⟩,⟨(R u36 Z1831 36),(R Z5231 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2597 49),Z5844,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3759,Z6742,(R u102 Z286 102)⟩,⟨Z1107,Z4732,(R Z7583 u108 108),Z1107⟩,⟨Z2095,Z5359,Z2095,Z2095⟩,⟨(R u127 Z2849 127),Z6028,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4024,Z6901,(R u76 Z489 76)⟩,⟨Z1295,(R Z4853 u96 96),(R Z7759 u108 108),Z1295⟩,⟨Z2214,Z5486,Z2214,Z2214⟩,⟨(R Z3093 u28 28),Z6172,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z721,Z4266,Z7106,Z721⟩,⟨Z1516,(R Z5112 u90 90),Z1516,Z1516⟩,⟨(R u102 Z2394 102),(R Z5658 u96 96),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3258 127),Z6348,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R Z6630 u104 104),(R u65 Z115 65)⟩,⟨Z973,(R Z4536 u96 96),(R Z7284 u108 108),Z973⟩,⟨(R Z1894 u38 38),Z5287,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2667 36),Z5860,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,(R Z6772 u104 104),(R u79 Z334 79)⟩,⟨Z1167,Z4778,(R Z7623 u108 108),Z1167⟩,⟨Z2134,Z5396,Z2134,Z2134⟩,⟨(R u113 Z2943 113),Z6066,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4128,(R Z6941 u108 108),(R u79 Z556 79)⟩,⟨(R Z1366 u28 28),Z4886,(R Z7787 u108 108),(R Z1366 u28 28)⟩,⟨(R u36 Z2256 36),(R Z5525 u90 90),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3152 127),(R Z6214 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4314 u90 90),Z7151,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5167,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,(R Z5727 u96 96),Z2478,Z2478⟩,⟨(R u63 Z3274 63),Z6446,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3380,Z6536,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4368,Z7185,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1756 102),Z5193,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2530 113),(R Z5748 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z194,Z3654,(R Z6679 u108 108),Z194⟩,⟨Z1023,Z4656,(R Z7379 u104 104),Z1023⟩,⟨Z1977,Z5314,Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z5960,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3879,(R Z6843 u108 108),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1194 24),Z4805,Z7711,(R u24 Z1194 24)⟩,⟨Z2154,Z5417,Z2154,Z2154⟩,⟨Z2992,Z6108,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z658 79),Z4190,(R Z7018 u104 104),(R u79 Z658 79)⟩,⟨Z1479,(R Z5062 u96 96),(R Z7845 u108 108),Z1479⟩,⟨Z2352,(R Z5569 u90 90),Z2352,Z2352⟩,⟨(R u118 Z3214 118),Z6272,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z6559,(R u65 Z32 65)⟩,⟨Z889,(R Z4428 u96 96),Z7223,Z889⟩,⟨(R u36 Z1819 36),Z5214,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2551 49),Z5830,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3716,Z6716,(R Z269 u38 38)⟩,⟨Z1075,Z4698,Z7444,Z1075⟩,⟨(R u36 Z2035 36),(R Z5337 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u118 Z2801 118),Z6000,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3992,Z6871,(R u65 Z450 65)⟩,⟨Z1260,(R Z4825 u90 90),Z7737,Z1260⟩,⟨(R Z2185 u108 108),Z5450,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3045 127),(R Z6150 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z704,Z4234,Z7058,Z704⟩,⟨Z1504,Z5089,Z1504,Z1504⟩,⟨(R u102 Z2382 102),(R Z5601 u96 96),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3242 63),Z6316,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,Z6600,(R u65 Z65 65)⟩,⟨Z951,Z4502,(R Z7260 u108 108),Z951⟩,⟨(R u36 Z1835 36),Z5244,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2622 113),Z5848,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z290,Z3763,Z6749,Z290⟩,⟨(R u118 Z1111 118),Z4756,Z7588,(R u118 Z1111 118)⟩,⟨Z2110,(R Z5366 u96 96),Z2110,Z2110⟩,⟨Z2859,Z6036,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z500 76),Z4032,Z6907,(R u76 Z500 76)⟩,⟨Z1305,(R Z4857 u96 96),Z7767,Z1305⟩,⟨(R Z2237 u108 108),Z5495,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3097 u28 28),Z6190,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z727 15),Z4284,Z7122,(R u15 Z727 15)⟩,⟨Z1520,(R Z5127 u96 96),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5683,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),Z6410,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R Z6638 u104 104),(R u65 Z126 65)⟩,⟨Z980,(R Z4544 u96 96),Z7291,Z980⟩,⟨(R u102 Z1901 102),Z5292,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2691,Z5864,Z2691,Z2691⟩⟩,⟨⟨(R u79 Z343 79),Z3849,Z6783,(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),Z4783,Z7629,(R Z1176 u88 88)⟩,⟨Z2138,Z5400,Z2138,Z2138⟩,⟨(R u113 Z2953 113),(R Z6076 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4140,Z6982,(R u92 (R u76 Z599 76) 92)⟩,⟨(R u92 Z1375 92),Z4890,(R (R Z7798 u104 104) u108 108),(R u92 Z1375 92)⟩,⟨Z2304,(R (R Z5535 u90 90) u96 96),Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6222,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4322,(R Z7157 u104 104),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5174,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5732 u96 96),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3295 127),Z6500,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z6544 u104 104),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4392 u90 90),Z7193,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1772 36),(R Z5197 u96 96),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2534 113),(R Z5752 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,(R Z6688 u108 108),(R u65 Z221 65)⟩,⟨Z1046,Z4668,Z7387,Z1046⟩,⟨Z1990,Z5320,Z1990,Z1990⟩,⟨(R u118 (R u102 Z2787 102) 118),Z5968,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,Z6850,(R u1 Z414 1)⟩,⟨(R u24 Z1198 24),Z4810,(R Z7715 u104 104),(R u24 Z1198 24)⟩,⟨Z2167,(R Z5424 u90 90),Z2167,Z2167⟩,⟨Z3003,Z6120,Z3003,Z3003⟩⟩,⟨⟨Z671,(R Z4198 u90 90),(R Z7028 u108 108),Z671⟩,⟨Z1491,Z5073,Z1491,Z1491⟩,⟨Z2360,(R Z5574 u90 90),Z2360,Z2360⟩,⟨Z3219,Z6280,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,Z6568,(R u1 Z37 1)⟩,⟨(R Z914 u90 90),Z4452,Z7239,(R Z914 u90 90)⟩,⟨(R u36 Z1823 36),Z5219,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2571 113),Z5834,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3722,(R Z6724 u104 104),(R Z273 u38 38)⟩,⟨(R u24 Z1079 24),Z4710,(R Z7454 u104 104),(R u24 Z1079 24)⟩,⟨Z2039,Z5345,Z2039,Z2039⟩,⟨(R u63 Z2823 63),(R Z6010 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z478,Z4000,(R Z6877 u108 108),Z478⟩,⟨Z1280,Z4835,Z7747,Z1280⟩,⟨Z2189,(R Z5457 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6156,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z711,Z4244,Z7067,Z711⟩,⟨Z1508,Z5099,Z1508,Z1508⟩,⟨Z2386,(R Z5607 u96 96),Z2386,Z2386⟩,⟨(R u127 Z3250 127),Z6326,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,(R Z6610 u108 108),(R u65 Z69 65)⟩,⟨Z962,Z4512,(R Z7267 u108 108),Z962⟩,⟨(R u36 Z1839 36),(R Z5261 u96 96),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2633 113),Z5852,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z300,Z3771,Z6755,Z300⟩,⟨(R u118 Z1121 118),Z4765,Z7596,(R u118 Z1121 118)⟩,⟨Z2116,(R Z5370 u96 96),Z2116,Z2116⟩,⟨(R u118 Z2886 118),Z6044,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4040,Z6914,(R u15 Z531 15)⟩,⟨(R Z1309 u28 28),Z4878,(R Z7776 u104 104),(R Z1309 u28 28)⟩,⟨Z2243,Z5503,Z2243,Z2243⟩,⟨(R u92 Z3112 92),Z6198,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z734 15),Z4298,Z7127,(R u15 Z734 15)⟩,⟨Z1536,Z5137,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5693,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6426,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R Z6652 u104 104),(R u65 Z130 65)⟩,⟨(R u24 Z989 24),(R Z4552 u96 96),Z7344,(R u24 Z989 24)⟩,⟨Z1923,Z5296,Z1923,Z1923⟩,⟨(R Z2697 u100 100),Z5868,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z353,Z3861,Z6790,Z353⟩,⟨Z1181,(R Z4788 u96 96),Z7691,Z1181⟩,⟨Z2142,Z5404,Z2142,Z2142⟩,⟨Z2961,(R Z6083 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4160,(R Z6987 u108 108),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u92 Z1429 92),Z4895,(R Z7822 u104 104),(R u92 Z1429 92)⟩,⟨Z2321,(R (R Z5539 u90 90) u96 96),Z2321,Z2321⟩,⟨Z3175,Z6232,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z755 79),Z4344,(R Z7164 u108 108),(R u79 Z755 79)⟩,⟨Z1659,Z5178,Z1659,Z1659⟩,⟨(R u49 Z2509 49),(R Z5736 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z6508 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z6550 u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4404 u90 90),Z7199,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5203,Z1808,Z1808⟩,⟨(R u113 Z2538 113),Z5820,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z6698,(R u65 Z232 65)⟩,⟨Z1053,Z4680,Z7396,Z1053⟩,⟨Z2015,Z5325,Z2015,Z2015⟩,⟨(R u118 Z2792 118),Z5988,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3958,Z6855,(R u1 Z426 1)⟩,⟨(R u24 Z1202 24),(R (R Z4815 u90 90) u96 96),(R Z7724 u108 108),(R u24 Z1202 24)⟩,⟨Z2171,(R Z5430 u90 90),Z2171,Z2171⟩,⟨(R Z3014 u90 90),Z6130,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z691,(R Z4210 u96 96),Z7043,Z691⟩,⟨Z1495,Z5081,Z1495,Z1495⟩,⟨(R Z2370 u38 38),(R Z5580 u90 90),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u118 Z3223 118),Z6292,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z6580,(R u1 Z41 1)⟩,⟨Z934,Z4468,Z7245,Z934⟩,⟨(R u36 Z1827 36),(R Z5223 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2575 113),Z5839,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z281,Z3742,Z6731,Z281⟩,⟨(R u24 Z1087 24),Z4720,(R Z7471 u104 104),(R u24 Z1087 24)⟩,⟨(R u36 Z2049 36),Z5350,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2840 127),Z6018,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4008 u96 96),Z6890,(R Z483 u12 12)⟩,⟨(R Z1286 u90 90),Z4845,(R Z7753 u104 104),(R Z1286 u90 90)⟩,⟨Z2197,(R Z5462 u96 96),Z2197,Z2197⟩,⟨(R u127 Z3063 127),Z6166,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z717,Z4256,Z7098,Z717⟩,⟨Z1512,(R (R Z5104 u90 90) u96 96),Z1512,Z1512⟩,⟨Z2390,Z5639,Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z6336,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z6618,Z88⟩,⟨Z967,(R Z4528 u96 96),(R Z7277 u104 104),Z967⟩,⟨Z1871,(R Z5265 u96 96),Z1871,Z1871⟩,⟨Z2645,Z5856,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z318 15),Z3826,Z6763,(R u15 Z318 15)⟩,⟨(R u24 Z1130 24),(R Z4770 u90 90),(R (R Z7613 u104 104) u108 108),(R u24 Z1130 24)⟩,⟨Z2125,Z5392,Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6059,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4048,Z6935,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1356,Z4882,(R Z7781 u104 104),Z1356⟩,⟨Z2248,(R Z5509 u90 90),Z2248,Z2248⟩,⟨(R u63 Z3127 63),(R Z6206 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4306,Z7134,(R u79 Z743 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5143 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2465,Z5704,Z2465,Z2465⟩,⟨(R u63 Z3270 63),Z6434,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3619,Z6660,(R u76 Z172 76)⟩,⟨(R u92 Z1004 92),Z4634,Z7350,(R u92 Z1004 92)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5301,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u49 Z2719 49),Z5872,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3866,(R Z6832 u104 104),(R u24 Z372 24)⟩,⟨(R u24 Z1186 24),Z4795,Z7697,(R u24 Z1186 24)⟩,⟨Z2146,Z5408,Z2146,Z2146⟩,⟨Z2977,Z6090,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z622 15),Z4172,(R Z6994 u104 104),(R u15 Z622 15)⟩,⟨Z1447,Z4899,(R Z7827 u104 104),Z1447⟩,⟨Z2342,(R Z5561 u90 90),Z2342,Z2342⟩,⟨(R Z3199 u54 54),Z6250,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z762 15),Z4352,Z7171,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z5740 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z6518,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,Z6532,(R u1 Z6 1)⟩,⟨(R u79 Z786 79),Z4362,Z7182,(R u79 Z786 79)⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨(R u113 Z2527 113),(R Z5745 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3639,(R Z6674 u108 108),(R u76 Z181 76)⟩,⟨Z1012,Z4648,Z7361,Z1012⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5310,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u113 Z2739 113),Z5942,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3876,Z6839,(R Z400 u88 88)⟩,⟨(R u24 Z1191 24),Z4800,(R Z7705 u104 104),(R u24 Z1191 24)⟩,⟨Z2151,Z5414,Z2151,Z2151⟩,⟨Z2987,Z6102,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z648 79),Z4184,Z7006,(R u79 Z648 79)⟩,⟨Z1470,Z5057,(R Z7836 u108 108),Z1470⟩,⟨Z2348,(R Z5566 u90 90),Z2348,Z2348⟩,⟨(R u118 Z3208 118),Z6264,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z6555,(R u65 Z29 65)⟩,⟨Z886,(R Z4418 u90 90),(R Z7220 u104 104),Z886⟩,⟨(R Z1814 u100 100),(R Z5208 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2545 49),Z5826,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z247,Z3701,Z6708,Z247⟩,⟨Z1071,Z4692,Z7440,Z1071⟩,⟨(R Z2027 u104 104),(R Z5332 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 Z2797 118),Z5995,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3986,(R Z6866 u104 104),(R u65 Z446 65)⟩,⟨Z1247,(R Z4822 u90 90),(R Z7734 u104 104),Z1247⟩,⟨Z2182,(R Z5443 u96 96),Z2182,Z2182⟩,⟨(R u63 Z3024 63),(R Z6144 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z697,Z4230,Z7050,Z697⟩,⟨Z1501,Z5086,Z1501,Z1501⟩,⟨(R u102 Z2379 102),(R Z5585 u90 90),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3235 63),Z6310,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,Z6591,(R u65 Z62 65)⟩,⟨Z948,Z4492,Z7254,Z948⟩,⟨(R u36 Z1832 36),(R Z5232 u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2598 49),Z5845,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z287,Z3760,(R Z6743 u108 108),Z287⟩,⟨Z1108,Z4751,Z7584,Z1108⟩,⟨Z2104,Z5361,Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z6030,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z492,Z4026,Z6902,Z492⟩,⟨Z1296,(R Z4854 u96 96),(R Z7760 u108 108),Z1296⟩,⟨Z2229,Z5487,Z2229,Z2229⟩,⟨(R Z3094 u28 28),Z6174,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z722,Z4268,Z7118,Z722⟩,⟨Z1517,(R Z5113 u90 90),Z1517,Z1517⟩,⟨Z2397,(R Z5659 u96 96),Z2397,Z2397⟩,⟨(R u127 Z3259 127),Z6406,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R Z6632 u104 104),(R u65 Z116 65)⟩,⟨Z974,(R Z4538 u96 96),(R Z7286 u108 108),Z974⟩,⟨(R Z1896 u38 38),Z5288,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2678,Z5861,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z335 79),Z3842,(R Z6774 u108 108),(R u79 Z335 79)⟩,⟨Z1168,Z4780,(R Z7624 u108 108),Z1168⟩,⟨Z2135,Z5397,Z2135,Z2135⟩,⟨(R u113 Z2946 113),Z6068,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4130,Z6943,(R u79 Z557 79)⟩,⟨(R u92 Z1369 92),Z4887,(R Z7788 u108 108),(R u92 Z1369 92)⟩,⟨(R u36 Z2259 36),(R Z5530 u90 90),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3153 127),(R Z6216 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4316 u90 90),(R Z7152 u104 104),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5168,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2479,(R Z5728 u96 96),Z2479,Z2479⟩,⟨(R u127 Z3291 127),Z6448,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3395,Z6538,(R u1 Z15 1)⟩,⟨(R u79 Z793 79),(R Z4372 u90 90),Z7187,(R u79 Z793 79)⟩,⟨(R Z1762 u100 100),(R Z5194 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2531 113),(R Z5749 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3656,(R Z6680 u108 108),(R u1 Z200 1)⟩,⟨Z1025,Z4658,(R Z7380 u104 104),Z1025⟩,⟨Z1978,Z5315,Z1978,Z1978⟩,⟨(R u118 Z2781 118),Z5962,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3880,Z6845,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1195 24),Z4806,(R Z7712 u104 104),(R u24 Z1195 24)⟩,⟨Z2155,(R Z5419 u90 90),Z2155,Z2155⟩,⟨Z2994,Z6110,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z659 79),Z4192,(R Z7019 u104 104),(R u79 Z659 79)⟩,⟨Z1480,Z5066,(R Z7847 u108 108),Z1480⟩,⟨Z2354,(R Z5571 u90 90),Z2354,Z2354⟩,⟨Z3215,(R Z6274 u108 108),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z6560,(R u65 Z34 65)⟩,⟨(R Z911 u90 90),Z4440,Z7224,(R Z911 u90 90)⟩,⟨(R u36 Z1820 36),Z5215,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5831,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z270 u38 38),Z3718,Z6720,(R Z270 u38 38)⟩,⟨Z1076,Z4700,(R Z7446 u104 104),Z1076⟩,⟨(R u36 Z2036 36),(R Z5338 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2806,(R Z6002 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z452 65),(R Z3994 u90 90),Z6873,(R u65 Z452 65)⟩,⟨Z1273,(R Z4827 u96 96),Z7738,Z1273⟩,⟨(R Z2186 u108 108),Z5451,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3049 127),(R Z6151 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z705,Z4238,Z7062,Z705⟩,⟨Z1505,Z5090,Z1505,Z1505⟩,⟨(R u102 Z2383 102),(R Z5602 u96 96),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3247 63),Z6318,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R Z6602 u104 104),(R u65 Z66 65)⟩,⟨Z952,Z4504,Z7261,Z952⟩,⟨(R u36 Z1836 36),(R Z5247 u96 96),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2623 113),Z5849,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3764,Z6751,(R u102 Z291 102)⟩,⟨(R u118 Z1112 118),(R Z4757 u96 96),Z7591,(R u118 Z1112 118)⟩,⟨Z2112,(R Z5367 u96 96),Z2112,Z2112⟩,⟨(R u24 Z2866 24),Z6038,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z503,Z4034,Z6908,Z503⟩,⟨Z1306,(R Z4858 u96 96),Z7770,Z1306⟩,⟨(R Z2238 u108 108),Z5496,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u92 Z3101 92),Z6192,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u15 Z728 15),Z4288,(R Z7123 u108 108),(R u15 Z728 15)⟩,⟨Z1525,Z5131,Z1525,Z1525⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5688,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z6412,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R Z6640 u104 104),(R u65 Z127 65)⟩,⟨(R u24 Z982 24),(R Z4546 u96 96),Z7296,(R u24 Z982 24)⟩,⟨(R u102 Z1905 102),Z5293,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2694 u100 100),Z5865,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3854,Z6784,(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),Z4784,Z7631,(R Z1177 u88 88)⟩,⟨Z2139,Z5401,Z2139,Z2139⟩,⟨(R u113 Z2955 113),Z6078,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z602 76),Z4142,Z6983,(R u76 Z602 76)⟩,⟨(R u92 Z1376 92),Z4891,(R Z7799 u104 104),(R u92 Z1376 92)⟩,⟨Z2312,(R (R Z5536 u90 90) u96 96),Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6224,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4326 u96 96),(R Z7158 u108 108),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5175,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2503 u108 108),(R Z5733 u96 96),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3296 127),Z6502,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,Z6546,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4396 u90 90),Z7194,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1773 36),Z5200,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2535 113),Z5817,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3666,Z6690,(R u65 Z225 65)⟩,⟨Z1048,Z4672,(R Z7389 u108 108),Z1048⟩,⟨Z1993,Z5321,Z1993,Z1993⟩,⟨(R u118 (R u102 Z2789 102) 118),Z5970,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R Z6851 u108 108),(R u1 Z415 1)⟩,⟨(R u24 Z1199 24),Z4811,(R Z7717 u104 104),(R u24 Z1199 24)⟩,⟨Z2168,(R Z5427 u90 90),Z2168,Z2168⟩,⟨Z3005,Z6126,Z3005,Z3005⟩⟩,⟨⟨Z688,Z4202,(R Z7030 u108 108),Z688⟩,⟨Z1492,(R Z5074 u90 90),Z1492,Z1492⟩,⟨Z2361,(R Z5576 u90 90),Z2361,Z2361⟩,⟨(R u118 Z3220 118),Z6282,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z6572,(R u1 Z38 1)⟩,⟨(R Z915 u90 90),Z4456,(R Z7241 u104 104),(R Z915 u90 90)⟩,⟨(R u36 Z1824 36),Z5220,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5835,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z275,Z3733,(R Z6726 u108 108),Z275⟩,⟨Z1081,Z4712,Z7458,Z1081⟩,⟨Z2040,Z5346,Z2040,Z2040⟩,⟨(R u63 Z2826 63),(R Z6011 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4002,Z6880,(R Z480 u12 12)⟩,⟨(R Z1282 u90 90),(R Z4838 u96 96),(R Z7748 u104 104),(R Z1282 u90 90)⟩,⟨Z2191,(R Z5458 u96 96),Z2191,Z2191⟩,⟨(R u127 Z3057 127),Z6158,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z714,Z4248,Z7071,Z714⟩,⟨Z1509,Z5101,Z1509,Z1509⟩,⟨Z2387,Z5633,Z2387,Z2387⟩,⟨(R u127 Z3251 127),(R Z6330 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R Z6611 u108 108),(R u65 Z70 65)⟩,⟨Z964,(R Z4522 u96 96),(R (R Z7273 u104 104) u108 108),Z964⟩,⟨(R u36 Z1842 36),(R Z5262 u96 96),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u113 Z2634 113),Z5853,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,(R Z6757 u104 104),(R u15 Z308 15)⟩,⟨(R u118 Z1122 118),Z4767,Z7599,(R u118 Z1122 118)⟩,⟨Z2119,(R Z5371 u96 96),Z2119,Z2119⟩,⟨(R u118 Z2896 118),Z6050,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4042,Z6916,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1311 u28 28),Z4879,(R (R Z7777 u104 104) u108 108),(R Z1311 u28 28)⟩,⟨(R u36 Z2244 36),Z5505,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u92 Z3115 92),Z6200,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z735 15),Z4300,Z7131,(R u15 Z735 15)⟩,⟨Z1546,(R Z5140 u96 96),Z1546,Z1546⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5694,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z6428,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z139,Z3616,(R Z6654 u108 108),Z139⟩,⟨(R u92 Z998 92),Z4624,Z7345,(R u92 Z998 92)⟩,⟨(R u102 Z1955 102),Z5298,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2698 u100 100),Z5869,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u24 Z365 24),Z3862,Z6817,(R u24 Z365 24)⟩,⟨(R u24 Z1183 24),Z4791,(R Z7692 u108 108),(R u24 Z1183 24)⟩,⟨Z2143,Z5405,Z2143,Z2143⟩,⟨Z2965,(R Z6084 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4164,Z6989,(R (R u76 Z613 76) u108 108)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z4896,(R (R Z7823 u104 104) u108 108),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2326,(R (R Z5540 u90 90) u96 96),Z2326,Z2326⟩,⟨Z3177,Z6234,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z757 79),Z4346,(R Z7166 u108 108),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5179,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),(R Z5737 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,Z6512,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R Z6551 u108 108),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4406 u90 90),Z7201,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z5204,Z1809,Z1809⟩,⟨(R u113 Z2540 113),Z5822,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,Z6699,(R u65 Z237 65)⟩,⟨Z1057,Z4682,Z7412,Z1057⟩,⟨Z2016,Z5326,Z2016,Z2016⟩,⟨(R u118 (R u102 Z2793 102) 118),Z5990,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3978,(R Z6858 u108 108),(R u65 Z434 65)⟩,⟨(R u24 Z1203 24),(R Z4818 u90 90),(R Z7726 u108 108),(R u24 Z1203 24)⟩,⟨Z2172,Z5431,Z2172,Z2172⟩,⟨(R Z3015 u90 90),Z6132,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z692,(R Z4212 u96 96),Z7044,Z692⟩,⟨Z1496,Z5082,Z1496,Z1496⟩,⟨(R Z2373 u38 38),(R Z5581 u90 90),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3226,Z6298,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R Z6583 u108 108),(R u1 Z42 1)⟩,⟨Z935,(R Z4470 u96 96),Z7247,Z935⟩,⟨(R u36 Z1828 36),(R (R Z5224 u90 90) u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2576 113),Z5841,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3746,Z6735,(R u102 Z282 102)⟩,⟨(R u24 Z1088 24),Z4724,(R Z7473 u104 104),(R u24 Z1088 24)⟩,⟨Z2050,Z5351,Z2050,Z2050⟩,⟨(R u127 Z2841 127),Z6019,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z484,Z4018,(R Z6894 u104 104),Z484⟩,⟨Z1287,Z4846,(R Z7754 u108 108),Z1287⟩,⟨Z2203,(R Z5463 u96 96),Z2203,Z2203⟩,⟨Z3071,Z6167,Z3071,Z3071⟩⟩,⟨⟨Z718,(R Z4258 u90 90),(R Z7100 u104 104),Z718⟩,⟨Z1513,(R Z5108 u90 90),Z1513,Z1513⟩,⟨(R u102 Z2391 102),Z5643,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3255 127),Z6338,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z6620,(R u1 Z91 1)⟩,⟨Z969,(R Z4530 u96 96),(R Z7278 u108 108),Z969⟩,⟨Z1885,(R Z5266 u96 96),Z1885,Z1885⟩,⟨Z2647,Z5857,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z320 15),Z3828,Z6766,(R u15 Z320 15)⟩,⟨(R u24 Z1133 24),(R Z4773 u96 96),(R Z7614 u104 104),(R u24 Z1133 24)⟩,⟨Z2130,Z5393,Z2130,Z2130⟩,⟨(R u49 Z2921 49),Z6060,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4122,Z6936,(R u79 Z550 79)⟩,⟨(R Z1362 u28 28),Z4883,(R Z7782 u108 108),(R Z1362 u28 28)⟩,⟨(R u36 Z2250 36),(R (R Z5510 u90 90) u96 96),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3128 63),(R Z6208 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4308,Z7136,(R u79 Z744 79)⟩,⟨(R Z1550 u96 96),(R Z5144 u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2475,Z5706,Z2475,Z2475⟩,⟨(R u63 Z3271 63),Z6436,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z173,Z3620,Z6663,Z173⟩,⟨(R u92 Z1005 92),Z4636,Z7352,(R u92 Z1005 92)⟩,⟨(R u102 Z1959 102),Z5303,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z5883,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u24 Z373 24),Z3868,(R Z6834 u108 108),(R u24 Z373 24)⟩,⟨(R u24 Z1187 24),Z4796,(R Z7698 u104 104),(R u24 Z1187 24)⟩,⟨Z2147,Z5409,Z2147,Z2147⟩,⟨Z2978,Z6092,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z634 15),Z4174,(R Z6996 u108 108),(R u15 Z634 15)⟩,⟨Z1452,Z4900,(R Z7829 u104 104),Z1452⟩,⟨Z2343,(R Z5562 u90 90),Z2343,Z2343⟩,⟨Z3200,Z6254,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z766 15),Z4354,Z7177,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5185,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),(R Z5741 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z6520,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3376,Z6534,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),Z4364,(R Z7183 u108 108),(R u79 Z788 79)⟩,⟨(R Z1737 u38 38),Z5191,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2528 113),(R Z5746 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3641,(R Z6675 u108 108),(R u76 Z184 76)⟩,⟨(R u92 Z1016 92),Z4652,Z7367,(R u92 Z1016 92)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5311,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u113 Z2743 113),Z5954,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3877,(R Z6841 u104 104),(R Z401 u104 104)⟩,⟨(R u24 Z1192 24),Z4801,Z7706,(R u24 Z1192 24)⟩,⟨Z2152,Z5415,Z2152,Z2152⟩,⟨Z2989,Z6104,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z656 79),Z4186,(R Z7016 u104 104),(R u79 Z656 79)⟩,⟨Z1471,Z5058,Z7839,Z1471⟩,⟨Z2349,(R Z5567 u90 90),Z2349,Z2349⟩,⟨(R u118 Z3211 118),(R Z6268 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,Z6556,(R u65 Z30 65)⟩,⟨Z887,(R Z4420 u90 90),Z7221,Z887⟩,⟨(R Z1815 u100 100),Z5210,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2549 49),Z5827,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z261,Z3703,Z6713,Z261⟩,⟨Z1072,Z4694,Z7441,Z1072⟩,⟨(R Z2028 u104 104),(R Z5333 u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z5996,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3988,(R Z6868 u104 104),(R u65 Z447 65)⟩,⟨Z1248,(R Z4823 u90 90),Z7735,Z1248⟩,⟨(R Z2183 u108 108),Z5447,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3025 63),Z6146,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z702,Z4231,Z7052,Z702⟩,⟨Z1502,Z5087,Z1502,Z1502⟩,⟨Z2380,(R Z5586 u90 90),Z2380,Z2380⟩,⟨(R u63 Z3237 63),Z6312,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,Z6592,(R u65 Z63 65)⟩,⟨Z949,Z4496,Z7256,Z949⟩,⟨(R u36 Z1833 36),(R Z5233 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2610 49),Z5846,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3761,Z6747,(R u102 Z288 102)⟩,⟨(R u118 Z1109 118),Z4752,Z7585,(R u118 Z1109 118)⟩,⟨Z2107,Z5362,Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6032,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4028,Z6904,(R u76 Z496 76)⟩,⟨Z1297,(R Z4855 u96 96),(R Z7762 u108 108),Z1297⟩,⟨Z2230,Z5489,Z2230,Z2230⟩,⟨(R Z3095 u28 28),Z6182,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z723,(R Z4270 u96 96),Z7120,Z723⟩,⟨Z1518,(R Z5114 u90 90),Z1518,Z1518⟩,⟨Z2401,(R Z5660 u96 96),Z2401,Z2401⟩,⟨(R u127 Z3260 127),Z6407,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R (R Z6634 u104 104) u108 108),(R u65 Z117 65)⟩,⟨(R u24 Z976 24),(R Z4540 u96 96),Z7287,(R u24 Z976 24)⟩,⟨(R u102 Z1899 102),Z5289,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2680,Z5862,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z340 79),Z3847,Z6776,(R u79 Z340 79)⟩,⟨Z1171,Z4781,(R Z7626 u108 108),Z1171⟩,⟨Z2136,Z5398,Z2136,Z2136⟩,⟨(R u113 Z2947 113),Z6070,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4134 u90 90),Z6945,(R u76 Z593 76)⟩,⟨(R u92 Z1370 92),Z4888,(R Z7790 u108 108),(R u92 Z1370 92)⟩,⟨Z2300,(R Z5531 u90 90),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6218,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4318,(R (R Z7153 u104 104) u108 108),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5169,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2496,(R Z5729 u96 96),Z2496,Z2496⟩,⟨(R u127 Z3292 127),Z6494,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z6540,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4378 u90 90) u96 96),Z7191,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5195,Z1765,Z1765⟩,⟨(R u113 Z2532 113),(R Z5750 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3658,(R Z6686 u108 108),(R u1 Z201 1)⟩,⟨Z1044,Z4660,(R Z7383 u108 108),Z1044⟩,⟨Z1983,(R Z5316 u96 96),Z1983,Z1983⟩,⟨(R u118 (R u102 Z2782 102) 118),Z5964,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3881,Z6847,(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1196 24),Z4807,(R (R Z7713 u104 104) u108 108),(R u24 Z1196 24)⟩,⟨Z2156,(R (R Z5420 u90 90) u96 96),Z2156,Z2156⟩,⟨Z2997,Z6112,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z660 79),Z4194,(R Z7021 u104 104),(R u79 Z660 79)⟩,⟨Z1481,Z5068,Z7850,Z1481⟩,⟨Z2355,(R Z5572 u90 90),Z2355,Z2355⟩,⟨(R u118 Z3217 118),(R Z6276 u108 108),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z6566,Z35⟩,⟨(R Z912 u90 90),Z4444,Z7226,(R Z912 u90 90)⟩,⟨(R u36 Z1821 36),Z5216,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2569 113),Z5832,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3719,Z6721,(R Z271 u38 38)⟩,⟨(R u24 Z1077 24),Z4704,(R Z7448 u108 108),(R u24 Z1077 24)⟩,⟨(R u36 Z2037 36),(R Z5339 u90 90),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z2814 63),(R Z6004 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z455,(R Z3996 u90 90),(R Z6874 u108 108),Z455⟩,⟨Z1274,Z4832,Z7740,Z1274⟩,⟨Z2187,Z5453,Z2187,Z2187⟩,⟨(R u127 Z3050 127),(R Z6152 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z709,Z4240,(R Z7063 u108 108),Z709⟩,⟨Z1506,(R Z5091 u96 96),Z1506,Z1506⟩,⟨Z2384,(R Z5604 u96 96),Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z6320,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R Z6604 u104 104),(R u65 Z67 65)⟩,⟨Z960,Z4508,Z7262,Z960⟩,⟨(R u36 Z1837 36),Z5255,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2624 113),Z5850,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3765,Z6753,(R u102 Z293 102)⟩,⟨Z1119,Z4761,(R Z7592 u108 108),Z1119⟩,⟨Z2113,(R Z5368 u96 96),Z2113,Z2113⟩,⟨(R u24 Z2878 24),Z6040,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z510 u90 90),Z4036,(R Z6910 u104 104),(R Z510 u90 90)⟩,⟨Z1307,Z4876,(R Z7771 u108 108),Z1307⟩,⟨(R Z2240 u108 108),Z5499,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u92 Z3106 92),Z6194,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u15 Z730 15),Z4292,Z7124,(R u15 Z730 15)⟩,⟨Z1534,Z5133,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5689,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z6416,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R Z6642 u104 104),(R u65 Z128 65)⟩,⟨(R u24 Z983 24),(R Z4548 u96 96),Z7321,(R u24 Z983 24)⟩,⟨(R u102 Z1906 102),Z5294,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2695,Z5866,Z2695,Z2695⟩⟩,⟨⟨(R u79 Z346 79),Z3858,(R Z6786 u104 104),(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),(R Z4785 u90 90),Z7688,(R Z1179 u88 88)⟩,⟨Z2140,Z5402,Z2140,Z2140⟩,⟨(R u113 Z2956 113),Z6080,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4146 u96 96),Z6984,(R u92 (R u76 Z603 76) 92)⟩,⟨Z1393,Z4892,(R Z7802 u104 104),Z1393⟩,⟨Z2318,(R (R Z5537 u90 90) u96 96),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6230,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4328 u96 96),Z7162,(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5176,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2504 u104 104),(R Z5734 u96 96),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),Z6504,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,Z6547,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4400 u90 90),(R Z7195 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1774 36),Z5201,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2536 113),Z5818,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3668,Z6691,(R u65 Z226 65)⟩,⟨Z1051,Z4676,(R Z7391 u108 108),Z1051⟩,⟨Z2001,Z5323,Z2001,Z2001⟩,⟨(R u118 Z2790 118),Z5972,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u1 Z421 1),Z3886,Z6852,(R u1 Z421 1)⟩,⟨(R u24 Z1200 24),Z4812,Z7722,(R u24 Z1200 24)⟩,⟨Z2169,(R Z5428 u90 90),Z2169,Z2169⟩,⟨Z3012,Z6127,Z3012,Z3012⟩⟩,⟨⟨Z689,Z4204,Z7040,Z689⟩,⟨Z1493,Z5075,Z1493,Z1493⟩,⟨Z2364,(R Z5577 u90 90),Z2364,Z2364⟩,⟨(R u118 Z3221 118),Z6284,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R Z6574 u104 104),(R u1 Z39 1)⟩,⟨Z917,Z4458,(R Z7243 u108 108),Z917⟩,⟨(R u36 Z1825 36),Z5221,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5836,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z276,Z3735,Z6727,Z276⟩,⟨Z1082,Z4714,(R (R Z7469 u104 104) u108 108),Z1082⟩,⟨(R u36 Z2047 36),Z5348,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2834 127),(R Z6012 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4004,Z6882,(R Z481 u12 12)⟩,⟨(R Z1283 u90 90),Z4842,(R (R Z7749 u104 104) u108 108),(R Z1283 u90 90)⟩,⟨Z2192,(R Z5460 u96 96),Z2192,Z2192⟩,⟨(R u127 Z3061 127),Z6159,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z715,Z4250,Z7096,Z715⟩,⟨Z1510,(R Z5102 u90 90),Z1510,Z1510⟩,⟨(R u102 Z2388 102),Z5634,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3252 127),(R Z6332 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R Z6612 u108 108),(R u65 Z71 65)⟩,⟨Z965,(R Z4524 u96 96),(R Z7274 u104 104),Z965⟩,⟨(R u36 Z1843 36),(R Z5263 u96 96),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2635 113),Z5854,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R Z6759 u108 108),(R u15 Z309 15)⟩,⟨(R Z1123 u88 88),Z4768,Z7602,(R Z1123 u88 88)⟩,⟨Z2121,(R Z5372 u96 96),Z2121,Z2121⟩,⟨(R (R Z2910 u88 88) u104 104),Z6052,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4044,Z6921,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1341,Z4880,(R Z7778 u104 104),Z1341⟩,⟨Z2245,Z5506,Z2245,Z2245⟩,⟨(R Z3118 u108 108),Z6202,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4302,(R Z7132 u108 108),(R u15 Z741 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5141 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5698,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6430 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z141,Z3617,(R Z6655 u108 108),Z141⟩,⟨Z999,Z4628,(R Z7346 u104 104),Z999⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5299,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R Z2699 u100 100),Z5870,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z366,Z3863,Z6829,Z366⟩,⟨(R u24 Z1184 24),Z4792,Z7694,(R u24 Z1184 24)⟩,⟨Z2144,Z5406,Z2144,Z2144⟩,⟨Z2966,Z6087,Z2966,Z2966⟩⟩,⟨⟨Z618,Z4168,Z6991,Z618⟩,⟨(R u92 (R u76 Z1440 76) 92),Z4897,(R (R Z7824 u104 104) u108 108),(R u92 (R u76 Z1440 76) 92)⟩,⟨Z2327,(R (R Z5541 u90 90) u96 96),Z2327,Z2327⟩,⟨Z3196,Z6242,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z760 15),Z4348,Z7167,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5181,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),(R Z5738 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,(R Z6514 u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R Z6552 u108 108),(R u65 Z26 65)⟩,⟨Z864,(R Z4408 u90 90),Z7216,Z864⟩,⟨Z1810,Z5205,Z1810,Z1810⟩,⟨Z2541,Z5823,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z238 65),Z3684,Z6700,(R u65 Z238 65)⟩,⟨Z1058,Z4684,Z7434,Z1058⟩,⟨Z2022,(R Z5327 u90 90),Z2022,Z2022⟩,⟨(R u118 Z2794 118),Z5991,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3980,(R Z6863 u104 104),(R u65 Z437 65)⟩,⟨(R u24 Z1205 24),(R Z4819 u90 90),Z7727,(R u24 Z1205 24)⟩,⟨Z2179,(R Z5432 u96 96),Z2179,Z2179⟩,⟨(R Z3016 u90 90),Z6136,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z694,Z4224,(R Z7046 u104 104),Z694⟩,⟨Z1497,Z5083,Z1497,Z1497⟩,⟨Z2375,(R Z5582 u90 90),Z2375,Z2375⟩,⟨(R u63 Z3232 63),Z6300,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R Z6584 u108 108),(R u1 Z43 1)⟩,⟨Z938,(R Z4472 u96 96),Z7248,Z938⟩,⟨(R u36 Z1829 36),(R Z5227 u90 90),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2577 113),Z5842,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z284,Z3756,Z6737,Z284⟩,⟨(R u24 Z1090 24),Z4726,Z7485,(R u24 Z1090 24)⟩,⟨Z2083,(R Z5352 u96 96),Z2083,Z2083⟩,⟨(R u127 Z2846 127),Z6020,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4020,(R Z6896 u108 108),(R Z485 u12 12)⟩,⟨Z1293,(R Z4851 u96 96),Z7755,Z1293⟩,⟨Z2204,Z5484,Z2204,Z2204⟩,⟨Z3085,Z6168,Z3085,Z3085⟩⟩,⟨⟨Z719,Z4262,(R Z7102 u108 108),Z719⟩,⟨Z1514,(R Z5110 u90 90),Z1514,Z1514⟩,⟨(R u102 Z2392 102),(R Z5656 u96 96),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3256 127),Z6340,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z6627,(R u1 Z92 1)⟩,⟨Z970,(R Z4532 u96 96),Z7280,Z970⟩,⟨Z1891,(R Z5267 u96 96),Z1891,Z1891⟩,⟨(R u36 Z2664 36),Z5858,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,Z6768,(R u79 Z328 79)⟩,⟨(R u24 Z1135 24),Z4776,(R Z7617 u104 104),(R u24 Z1135 24)⟩,⟨Z2131,Z5394,Z2131,Z2131⟩,⟨(R u49 Z2932 49),Z6062,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4124,Z6937,(R u79 Z551 79)⟩,⟨(R Z1363 u28 28),Z4884,Z7784,(R Z1363 u28 28)⟩,⟨(R u36 Z2253 36),(R Z5520 u90 90),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3140 63),Z6210,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4310,(R Z7140 u108 108),(R u79 Z745 79)⟩,⟨(R Z1551 u90 90),(R Z5145 u96 96),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2476,(R Z5725 u96 96),Z2476,Z2476⟩,⟨(R u63 Z3272 63),Z6438,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3632,Z6664,(R u76 Z175 76)⟩,⟨Z1006,Z4638,Z7356,Z1006⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5304,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z5910,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z375,Z3873,Z6835,Z375⟩,⟨(R u24 Z1188 24),Z4797,(R Z7700 u108 108),(R u24 Z1188 24)⟩,⟨Z2148,Z5411,Z2148,Z2148⟩,⟨Z2981,Z6098,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z645 79),Z4176,Z6998,(R u79 Z645 79)⟩,⟨Z1464,Z4901,(R Z7831 u104 104),Z1464⟩,⟨Z2344,(R Z5563 u90 90),Z2344,Z2344⟩,⟨(R Z3201 u54 54),Z6256,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z767 15),Z4356,Z7178,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5742 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6522,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38944 ok38944)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s28394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 14832345237) (lf 8043600154838469885976) (lf 14832345237) (lf 14832345237)) (node (lf 1026930679425286276) (lf 138552290541646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500509225) (lf 7231925392399170682888) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79791760605864921497911300) (lf 3293515) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 126456052433063) (lf 8855337961075482624028) (lf 126456052433063) (lf 126456052433063)) (node (lf 13893181585) (lf 1062924286098661384) (lf 13893181585) (lf 13893181585)) (node (lf 13577380161132323242088) (lf 8560054943508725055508) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 3506553) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1387172460663054356) (lf 1135020364117164072) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 2040009) (lf 1004418176765280294) (lf 2040009) (lf 2040009)) (node (lf 16577650871) (lf 9002839868166017318962) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 9297969740255699828752) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495992472) (lf 9150485880549023481910) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457348640) (lf 945864779774967878) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 115457138689183988937637950))) (node (node (node (lf 873778601320824964) (lf 3424553) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1826977) (lf 8265042148516679974936) (lf 1826977) (lf 1826977)) (node (lf 57729259986953) (lf 8265105228598277226574) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 8707754990291166740488) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 3539287) (lf 5033271307) (lf 5033271307)) (node (lf 102266259726474) (lf 9150593952646429409308) (lf 102266259726474) (lf 102266259726474)) (node (lf 63228026183699) (lf 1004411577950584844) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896979) (lf 9002920916466635718676) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 9150485876150976970798) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1004423674591936554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114361) (lf 9002893914660080746552) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893333) (lf 9298059812248247402512) (lf 10268893333) (lf 10268893333)) (node (lf 16845856923) (lf 9150593969139103825978) (lf 16845856923) (lf 16845856923)) (node (lf 876579) (lf 1062972121162809418) (lf 876579) (lf 876579)) (lf 8658067569))) (node (node (node (lf 1613957) (lf 3506487) (lf 1613957) (lf 1613957)) (node (lf 6509830169) (lf 9298167903037351002136) (lf 6509830169) (lf 6509830169)) (node (lf 1908937) (lf 122605479125012) (lf 1908937) (lf 1908937)) (node (lf 1941613) (lf 6789167508031340363788) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 900819985864507432) (lf 16040452267) (lf 16040452267)) (node (lf 1810581) (lf 1004396185324437524) (lf 1810581) (lf 1810581)) (node (lf 68727597867109) (lf 8117396146029278461990) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182728842672787832836) (lf 15033172003) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 102266661453876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 882810542673657912) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 8707755023276515573828) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 9297861658262689251352) (lf 6107389979) (lf 6107389979)) (node (lf 138550948823196) (lf 9298086860234290741312) (lf 138550948823196) (lf 138550948823196)) (node (lf 7315693637) (lf 1062977070374420584) (lf 7315693637) (lf 7315693637)) (lf 17248952513))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 15369412741) (lf 98966515908636) (lf 15369412741) (lf 15369412741)) (node (lf 1053962173196812426) (lf 1004393985495842824) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 8560172032700990390284) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 3408241) (lf 5301723143) (lf 5301723143)) (node (lf 32439284424723) (lf 1116998268757737512) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650887) (lf 1044957719029415956) (lf 16577650887) (lf 16577650887)) (node (lf 16712114357) (lf 9002839863767970807850) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147990677) (lf 8264843985735028801552) (lf 12147990677) (lf 12147990677)) (node (lf 31339638497305) (lf 131953475846196) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101304989) (lf 891820484734795844) (lf 15101304989) (lf 15101304989)) (lf 16980599021)) (node (node (lf 10477894764999764770828) (lf 7600842268271616311320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581217) (lf 8043708267617806041160) (lf 1581217) (lf 1581217)) (node (lf 16040927463) (lf 6789068426640514777096) (lf 16040927463) (lf 16040927463)) (lf 3326217)))) (node (node (node (node (lf 155655) (lf 3473693) (lf 155655) (lf 155655)) (node (lf 270359) (lf 9297978751853001097240) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 136353804124246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 9002812823478508863496) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110511187370119) (lf 3490127) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 119857237147676) (lf 31338833174537) (lf 31338833174537)) (node (lf 16175079625) (lf 666609717040283660) (lf 16175079625) (lf 16175079625)) (node (lf 1657395039200706664) (lf 7231952420594004721684) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971768328) (lf 3375485) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12148170901) (lf 1135024762163740712) (lf 12148170901) (lf 12148170901)) (node (lf 15101141145) (lf 1044957720237375526) (lf 15101141145) (lf 15101141145)) (node (lf 70926621122665) (lf 8560181060790966075442) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1253401) (lf 7379535378184181071888) (lf 1253401) (lf 1253401)) (node (lf 1116998273120780440) (lf 136351656640566) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843421) (lf 1044957722384859206) (lf 1843421) (lf 1843421)) (lf 2105567))) (node (node (node (lf 4630585349) (lf 3457325) (lf 4630585349) (lf 4630585349)) (node (lf 1826971) (lf 113259898847256) (lf 1826971) (lf 1826971)) (node (lf 13490512069) (lf 9150666037728258162766) (lf 13490512069) (lf 13490512069)) (node (lf 8255266891) (lf 9003056017858387312648) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033385995) (lf 3539291) (lf 5033385995) (lf 5033385995)) (node (lf 7315218445) (lf 900815587817930792) (lf 7315218445) (lf 7315218445)) (node (lf 12470512453668770955282) (lf 1004418175020449804) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7718199347) (lf 9003056024455457079316) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 10200834072) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 131953073193006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 1098971775352168490) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712016057) (lf 9002902921859335503928) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805780629) (lf 138548129792016) (lf 10805780629) (lf 10805780629)) (node (lf 12953542813) (lf 8043681241621995257920) (lf 12953542813) (lf 12953542813)) (node (lf 1925349) (lf 1004423677276291154) (lf 1925349) (lf 1925349)) (lf 8658034785))) (node (node (node (lf 2617319431) (lf 3440955) (lf 2617319431) (lf 2617319431)) (node (lf 10805813401) (lf 819740897712603164) (lf 10805813401) (lf 10805813401)) (node (lf 58829979639883) (lf 122608834625599) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 7231925394598193938444) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3260771) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 1116992771199516712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443285653) (lf 1004403881905946644) (lf 16443285653) (lf 16443285653)) (node (lf 13724918087124272316468) (lf 8707745999584586399782) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931263069331460) (lf 5756068777307456864272) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772813353) (lf 105565196386356) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567320846489067610) (lf 1004413779926663224) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9298289549712696230074) (lf 9003056050843736145988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 900803493189976088) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 9150593972437638709312) (lf 516151) (lf 516151)) (node (lf 1908965) (lf 1099008066416705644) (lf 1908965) (lf 1908965)) (lf 3187075))) (node (node (node (lf 22541129293831) (lf 3293509) (lf 22541129293831) (lf 22541129293831)) (node (lf 15302295684) (lf 7084369465202851627036) (lf 15302295684) (lf 15302295684)) (node (lf 43435743043599) (lf 860288693024784392) (lf 43435743043599) (lf 43435743043599)) (node (lf 110620845065368920025317422) (lf 8707754992490189996044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11745239183) (lf 3506545) (lf 11745239183) (lf 11745239183)) (node (lf 102816619602099) (lf 1008916274136809512) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 1099000914557960212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 9002893906963499352106) (lf 2023543) (lf 2023543))) (node (node (lf 1677910023) (lf 819734300642836496) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023593) (lf 8265069185507607035956) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826911) (lf 945863680263340100) (lf 1826911) (lf 1826911)) (lf 17249050845)) (node (node (lf 10478164982626875768844) (lf 6715425574329711493144) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 614467) (lf 8265105225299742343240) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015)) (lf 3440913)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 221199) (lf 105563317338136) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 136354072559706) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803301) (lf 8117396129536604045320) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379382255801213173892) (lf 3227987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333096278779019272) (lf 138548935098396) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 131956429406408) (lf 1004400582834143244) (lf 131956429406408) (lf 131956429406408)) (node (lf 1974509) (lf 8560117993903508357140) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (node (lf 1515701) (lf 1135039055815114792) (lf 1515701) (lf 1515701)) (node (lf 1794139) (lf 1099000915765919782) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 8707908135768241799218) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31338296188949) (lf 8265006115321614434320) (lf 31338296188949) (lf 31338296188949)) (node (lf 11585104751532957909034) (lf 9298276005921082507318) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843877) (lf 1099000917913403462) (lf 843877) (lf 843877)) (lf 2056415))) (node (node (node (lf 9463472261) (lf 3506479) (lf 9463472261) (lf 9463472261)) (node (lf 1826959) (lf 131951596797976) (lf 1826959) (lf 1826959)) (node (lf 13490512009) (lf 9298167937122211463254) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 8559955859918876213260) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3277149) (lf 11476770955) (lf 11476770955)) (node (lf 20133543948) (lf 864790088797028392) (lf 20133543948) (lf 20133543948)) (node (lf 1728709) (lf 1044957718492545036) (lf 1728709) (lf 1728709)) (node (lf 16443662515) (lf 7453250308979743342630) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 927840484519739427) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9150593962542034059310) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1004411580500721714) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 8707809059874974351416) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349897) (lf 9298167898639304491024) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980074653) (lf 9298059838636526469184) (lf 16980074653) (lf 16980074653)) (node (lf 1990887) (lf 1062972121699680338) (lf 1990887) (lf 1990887)) (lf 8657838145))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (node (lf 10805780625) (lf 963856087935942684) (lf 10805780625) (lf 10805780625)) (node (lf 12175328513094792527882) (lf 127558314950719) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957302051044) (lf 7231952416195958210572) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 85771571798154) (lf 3260777) (lf 85771571798154) (lf 85771571798154)) (node (lf 16174817425) (lf 12482723880) (lf 16174817425) (lf 16174817425)) (node (lf 47834326425623) (lf 1004411578487455764) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114419) (lf 7453286339975785627690) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312403) (lf 83572547584016) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558553) (lf 109963242962996) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567320846489067548) (lf 1044940129259290680) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 70926889558125) (lf 9003056051943247773766) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 981868287690604568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 113263120072776) (lf 1564855) (lf 1564855)) (node (lf 2007269) (lf 6567671468958578475016) (lf 2007269) (lf 2007269)) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 3227975) (lf 22541666164741) (lf 22541666164741)) (node (lf 30239321546759) (lf 7379562406379015110684) (lf 30239321546759) (lf 30239321546759)) (node (lf 13893198023) (lf 1004410478170505224) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 9003056020057410568204) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620331187) (lf 13825065000) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1761433) (lf 1004400584578973734) (lf 1761433) (lf 1761433)) (node (lf 7986667575) (lf 9002920928561263624234) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 1008885487810969616) (lf 5838659603) (lf 5838659603)) (node (lf 101717107974297) (lf 7379562420672666271798) (lf 101717107974297) (lf 101717107974297)) (node (lf 778319) (lf 1044942878508122180) (lf 778319) (lf 778319)) (lf 9445872513900345131228)) (node (node (lf 121506572230797) (lf 8043591147639215128600) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 9150593976835685220424) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 8707610875103090622472) (lf 1908841) (lf 1908841)) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 1319067) (lf 9150449835259330035736) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 138553498501216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 8117450172732132589576) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900803498022609028) (lf 3359063) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400875) (lf 8265105201110486532124) (lf 1400875) (lf 1400875)) (node (lf 1080987069697294480) (lf 882810539720867852) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986913395) (lf 8560172037099036901396) (lf 7986913395) (lf 7986913395))) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 16443187381) (lf 105564793733166) (lf 16443187381) (lf 16443187381)) (node (lf 67626206978123) (lf 882798991828877354) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 7453367412465659838520) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428900450345598996) (lf 8043681215233716191248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824091) (lf 8265042167208377647162) (lf 12550824091) (lf 12550824091)) (node (lf 942183) (lf 1004423676739420234) (lf 942183) (lf 942183)) (lf 1958111))) (node (node (node (lf 10000375941) (lf 3326259) (lf 10000375941) (lf 10000375941)) (node (lf 4362346525) (lf 8265123213309972791320) (lf 4362346525) (lf 4362346525)) (node (lf 15638012101) (lf 9298240000213807661152) (lf 15638012101) (lf 15638012101)) (node (lf 16846250187) (lf 6789149493632830849036) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 1008905279020367912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482323) (lf 1099000914021089292) (lf 16443482323) (lf 16443482323)) (node (lf 16846315699) (lf 7305712385186817523750) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 13422362659) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 100067638165556) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1044957721042681906) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 8707908139066776682552) (lf 16980599027) (lf 16980599027))) (node (node (lf 6789122479188201341064) (lf 85772107743256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980025501) (lf 123158187999296) (lf 16980025501) (lf 16980025501)) (node (lf 7315726437) (lf 1062970465587028060) (lf 7315726437) (lf 7315726437)) (lf 17249050817))) (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 8265006124671490523280) (lf 1134992876326158364) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120410416439435) (lf 1004379691844468744) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 8560117989505461846028) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3309933) (lf 1140973575) (lf 1140973575)) (node (lf 131954281660560) (lf 963875879145439272) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104422856248573974) (lf 1004418175557320724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 7453313361573549899818) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876933) (lf 6641530507245635469328) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 113261777895476) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 1062972119954849848) (lf 16980353243) (lf 16980353243)) (lf 14020102025499227619436)) (node (node (lf 18143888187405) (lf 1134990677302902808) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441222253865320504) (lf 131954818023496) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7986815079) (lf 8117197971152999383048) (lf 7986815079) (lf 7986815079)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3162443) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 9298023790048298139676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165199) (lf 1004418174752014344) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 8707610881700160389140) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 16107044904) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430052505) (lf 882796792805621798) (lf 14430052505) (lf 14430052505)) (node (lf 16577880279) (lf 7748461271151486107698) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 7379508356586416799760) (lf 12282175639) (lf 12282175639)) (node (lf 106115288703129) (lf 8855301946572114755638) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827023) (lf 1062972120760156228) (lf 1827023) (lf 1827023)) (lf 1056863)) (node (node (lf 121506840682637) (lf 9297969744653746339864) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459205866317692932) (lf 119860592590926) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66527500738601) (lf 7453250292487068925960) (lf 66527500738601) (lf 66527500738601)) (lf 3375385))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 90117) (lf 90117)) (node (lf 14832345229) (lf 8264961083723387158552) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 119861129461846) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820872) (lf 7305712368694143107080) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 79791760605869319544422404) (lf 3359055) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 126455515504774) (lf 9150485866255372320796) (lf 126455515504774) (lf 126455515504774)) (node (lf 16175079631) (lf 1062972116733624328) (lf 16175079631) (lf 16175079631)) (node (lf 1657386792662171752) (lf 9002776801278559600660) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224988445433233416) (lf 3539321) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12416622771) (lf 981902372551442472) (lf 12416622771) (lf 12416622771)) (node (lf 1646745) (lf 990883183862710310) (lf 1646745) (lf 1646745)) (node (lf 9150697582724241866934) (lf 7305793456577180106802) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 7084369458605781860368) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780468) (lf 113261912113206) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450695200) (lf 1004418178912763974) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105595))) (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 1269911) (lf 8855337958876459368472) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 8265123242996786741326) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 9002902895471056437256) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 128655344124075) (lf 9298167905236374257692) (lf 128655344124075) (lf 128655344124075)) (node (lf 12470512453668972421186) (lf 909804096918732812) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896947) (lf 9002956945263654748180) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570224147) (lf 864770297789153296) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796967) (lf 113261375242286) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1044957720505810986) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018089) (lf 8117459206319666413624) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715094462601) (lf 117657408552976) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260044443) (lf 9298167921729048674362) (lf 138001260044443) (lf 138001260044443)) (node (lf 942115) (lf 1098989367538212938) (lf 942115) (lf 942115)) (lf 8658067553))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 4362346513) (lf 9150666008041444212760) (lf 4362346513) (lf 4362346513)) (node (lf 1646729) (lf 122606687084582) (lf 1646729) (lf 1646729)) (node (lf 7584194667) (lf 7453250294686092181516) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946263563) (lf 3539297) (lf 1946263563) (lf 1946263563)) (node (lf 11745419407) (lf 12214255656) (lf 11745419407) (lf 11745419407)) (node (lf 2007237) (lf 1004400583371014164) (lf 2007237) (lf 2007237)) (node (lf 68727597867061) (lf 8560118003799113007142) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931263069331474) (lf 16643981347) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9076653868811560468630) (lf 8264979113515059462196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 882806688410271800) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 9002902928456405270596) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 810731499300388888) (lf 10537361555) (lf 10537361555)) (node (lf 138551351476380) (lf 9150548936441364922432) (lf 138551351476380) (lf 138551351476380)) (node (lf 7852564549) (lf 1099005860212703327) (lf 7852564549) (lf 7852564549)) (lf 17248821441))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 1474692) (lf 7896017197248293535772) (lf 1474692) (lf 1474692)) (node (lf 8634058124478159274122) (lf 1004396184519131144) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 8707745985290935238668) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3441009) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 1135012667535654952) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430036119) (lf 1062930883168428052) (lf 14430036119) (lf 14430036119)) (node (lf 16980549861) (lf 7305793452179133595690) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641530511650192507012) (lf 9150287701274697891856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279119913) (lf 136351522422836) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 1004411581708681284) (lf 139103322218653) (lf 139103322218653)) (lf 16980599005)) (node (node (lf 85837127537679366701088780) (lf 7895990173451506008088) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105537) (lf 9150512912042392404040) (lf 2105537) (lf 2105537)) (node (lf 15638257863) (lf 7231790284410349322248) (lf 15638257863) (lf 15638257863)) (lf 3260685)))) (node (node (node (node (lf 286727) (lf 3490077) (lf 286727) (lf 286727)) (node (lf 270351) (lf 7084387477402337886232) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 138552827412566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 7231952413996934955016) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 110511187370117) (lf 3539279) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999399) (lf 123155772080156) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101141137) (lf 1004384090159480844) (lf 15101141137) (lf 15101141137)) (node (lf 1974511) (lf 7305739396888977145876) (lf 1974511) (lf 1974511))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 16443154611) (lf 1117015860944044072) (lf 16443154611) (lf 16443154611)) (node (lf 16711950489) (lf 1062972118746890278) (lf 16711950489) (lf 16711950489)) (node (lf 66528306077753) (lf 9002902918560800620594) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13745439023113) (lf 7379562399781945344016) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120764056) (lf 8043708257722201391158) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15101304993) (lf 1062958370959122502) (lf 15101304993) (lf 15101304993)) (lf 2105535))) (node (node (node (lf 1409392645) (lf 3359023) (lf 1409392645) (lf 1409392645)) (node (lf 1237135) (lf 117657945423896) (lf 1237135) (lf 1237135)) (node (lf 13490512069) (lf 8265123247394833252438) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 9003074032256896827400) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033517067) (lf 3178845) (lf 5033517067) (lf 5033517067)) (node (lf 20133003276) (lf 11677319208) (lf 20133003276) (lf 20133003276)) (node (lf 14698602707) (lf 990868890211549196) (lf 14698602707) (lf 14698602707)) (node (lf 16577896691) (lf 9003074038853966594068) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 10469269532) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 136351119769646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 1099000916034355242) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 8117477220718175928376) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715094446217) (lf 8265105194513416765456) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123835) (lf 8265042170506912530496) (lf 16980123835) (lf 16980123835)) (node (lf 1990885) (lf 1044950569250971730) (lf 1990885) (lf 1990885)) (lf 8658034753))) (node (node (node (lf 4764803079) (lf 3473723) (lf 4764803079) (lf 4764803079)) (node (lf 10805813393) (lf 864776894657396764) (lf 10805813393) (lf 10805813393)) (node (lf 50033081278475) (lf 122609103093823) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 8560090967907697573900) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 702640716170477700) (lf 3309923) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953444497) (lf 1135007169977434152) (lf 12953444497) (lf 12953444497)) (node (lf 1098999269451923604) (lf 882786897200971796) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936101522781798452) (lf 8707908129171172032550) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321931657363) (lf 6641512492847125954576) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 8265006135112823734324) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567305453124927516) (lf 1004418177973239864) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2072701) (lf 9003074065242245660740) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 10200875032) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 9298167925027583557696) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 5460866824533992112136) (lf 16443613413) (lf 16443613413)) (lf 3195139))) (node (node (node (lf 40133315338247) (lf 3342661) (lf 40133315338247) (lf 40133315338247)) (node (lf 15302295684) (lf 100066027552796) (lf 15302295684) (lf 15302295684)) (node (lf 61028197556239) (lf 1004403881100640264) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194347) (lf 9002902897670079692812) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3539313) (lf 13892722831) (lf 13892722831)) (node (lf 100617462112403) (lf 1080973869248479272) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843415) (lf 860280998456541222) (lf 1843415) (lf 1843415)) (node (lf 8121147507) (lf 7453376411968333201450) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691192343) (lf 864770297587630096) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 8043744285419708792884) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 1004418178778546244) (lf 794719) (lf 794719)) (lf 16980549869)) (node (node (lf 10537361557) (lf 7084360455804573614104) (lf 10537361557) (lf 10537361557)) (node (lf 680003) (lf 8265123239698251857992) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959)) (lf 3457297)))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 1106053) (lf 1106053)) (node (lf 188431) (lf 8043645190834743672856) (lf 188431) (lf 188431)) (node (lf 7896134315035445444742) (lf 138553095848026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 8560117987306438590472) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 900799099506311300) (lf 3277139) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1333122668064743462) (lf 7896134290838605381660) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 123159128375440) (lf 828739301478432780) (lf 123159128375440) (lf 123159128375440)) (node (lf 1974505) (lf 8707691946493453205524) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 12416622741) (lf 1135043453861691432) (lf 12416622741) (lf 12416622741)) (node (lf 51133398278219) (lf 1004400584847409194) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 9003056040948131495986) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31337759285257) (lf 9298023783451228373008) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957909018) (lf 105565599039546) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876645) (lf 945866978798223434) (lf 876645) (lf 876645)) (lf 2023663))) (node (node (node (lf 10000343173) (lf 3162419) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627507527822) (lf 136349643374616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012103) (lf 9150593986731289870426) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 8707529812508821061644) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3293533) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 900818886352863272) (lf 1433647) (lf 1433647)) (node (lf 2007251) (lf 1062926485121916940) (lf 2007251) (lf 2007251)) (node (lf 16577880275) (lf 8560054953404329705510) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 963869282075574307) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 9150666020136072118318) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 1004413779524010034) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255332443) (lf 8560280143281303289912) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805780617) (lf 702645107438092312) (lf 10805780617) (lf 10805780617)) (node (lf 12953493661) (lf 113262583201856) (lf 12953493661) (lf 12953493661)) (node (lf 1990891) (lf 1099000918718709842) (lf 1990891) (lf 1990891)) (lf 17249050873))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (node (lf 12953329817) (lf 1008892084880736284) (lf 12953329817) (lf 12953329817)) (node (lf 12175328519691862294538) (lf 129757338239039) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554573168874) (lf 7305739392490930634764) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 85771370446980) (lf 3309929) (lf 85771370446980) (lf 85771370446980)) (node (lf 12886327440) (lf 1008908577555300392) (lf 12886327440) (lf 12886327440)) (node (lf 12618104422856248672326) (lf 909808494965243924) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641320629) (lf 8560090984400371990570) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321931657349) (lf 8264825971336519286800) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023607) (lf 8043681235024925491252) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305051) (lf 1044957721445335096) (lf 15101305051) (lf 15101305051)) (node (lf 70926889558109) (lf 9003074066341757288518) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1286173) (lf 1008889885857480728) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 117661166649416) (lf 1564847) (lf 1564847)) (node (lf 1876165) (lf 6789032397843495747592) (lf 1876165) (lf 1876165)) (lf 3293443))) (node (node (node (lf 40134925950981) (lf 3293511) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540153895) (lf 105563585773596) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 1004411577682149384) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 9003074034455920082956) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3309941) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177462849682) (lf 14362001448) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15101255881) (lf 860288695038050342) (lf 15101255881) (lf 15101255881)) (node (lf 16712130791) (lf 9003056036550084984874) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 1080943082922639376) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 105565330604086) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843423) (lf 1044942872669577284) (lf 1843423) (lf 1843423)) (lf 1056891)) (node (node (lf 14832345243) (lf 8264952076524132401176) (lf 14832345243) (lf 14832345243)) (node (lf 1728707) (lf 9298167929425630068808) (lf 1728707) (lf 1728707)) (node (lf 62129454243881) (lf 6789167505832317108232) (lf 62129454243881) (lf 62129454243881)) (lf 3277077)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 1319063) (lf 9298023787849274884120) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 136355548954736) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 8707745983091911983112) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 9150548916650155622428) (lf 3959808043) (lf 3959808043)) (node (lf 131956429357200) (lf 882782499154460684) (lf 131956429357200) (lf 131956429357200)) (node (lf 8255348851) (lf 9002893894868871446548) (lf 8255348851) (lf 8255348851))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 1482901) (lf 9150449847353957941294) (lf 1482901) (lf 1482901)) (node (lf 51133398212635) (lf 1004410480452206634) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130745) (lf 8117450199120411656248) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428896601853558792) (lf 8265042144118633463824) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16845856947) (lf 123157785346106) (lf 16845856947) (lf 16845856947)) (node (lf 843843) (lf 1044946171204460618) (lf 843843) (lf 843843)) (lf 1958079))) (node (node (node (lf 1155205) (lf 3424565) (lf 1155205) (lf 1155205)) (node (lf 6509830173) (lf 9150566928849641881624) (lf 6509830173) (lf 6509830173)) (node (lf 13490495625) (lf 9298276029010826690656) (lf 13490495625) (lf 13490495625)) (node (lf 16846250155) (lf 7231871351402665394188) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3440993) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 1135006070465789992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832787605) (lf 860278798225293332) (lf 14832787605) (lf 14832787605)) (node (lf 16309182643) (lf 9002812839971183280166) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 1008916274136809507) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 8264961099116549947444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 1062972119552196658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 9003056044246666379320) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 8043483061248158040088) (lf 1269787) (lf 1269787)) (node (lf 105565599989916) (lf 131954281152576) (lf 105565599989916) (lf 105565599989916)) (node (lf 7852597349) (lf 1062972122370768988) (lf 7852597349) (lf 7852597349)) (lf 17249018097))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 319523) (lf 95667980976156) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 666607518017028104) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211051) (lf 8707691942095406694412) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3211631) (lf 3154255887) (lf 3154255887)) (node (lf 16107700368) (lf 981890277923356712) (lf 16107700368) (lf 16107700368)) (node (lf 103367511432038389123694614) (lf 990873288258060308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028021) (lf 8117396148228301717546) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147957909) (lf 7084252365015470014480) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542185) (lf 117659824472116) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832853149) (lf 1098979471933562936) (lf 14832853149) (lf 14832853149)) (lf 14020102025499227619420)) (node (node (lf 51129505521685) (lf 7084333434206809341976) (lf 51129505521685) (lf 51129505521685)) (node (lf 11806492703664705568800) (lf 136352864600136) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 8559919828922833928200) (lf 7047274567) (lf 7047274567)) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360903) (lf 109961632350236) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 990866691188293640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 9002758786880050085908) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 16643981352) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843401) (lf 1004410480183771174) (lf 1843401) (lf 1843401)) (node (lf 16577880247) (lf 8117396152626348228658) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 98965710602256) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184565) (lf 9150449851752004452406) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 1098986069003329604) (lf 1843297) (lf 1843297)) (lf 1007735)) (node (node (lf 14832378013) (lf 7084369463003828371480) (lf 14832378013) (lf 14832378013)) (node (lf 11953940559313576148996) (lf 123159127523406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 8560054936911655288840) (lf 66528037642313) (lf 66528037642313)) (lf 3408153))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 155653) (lf 155653)) (node (lf 8117288054694580748428) (lf 8855256894083166552088) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834057990151) (lf 123159664394326) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820840) (lf 8560090965708674318344) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 79791760605869320014209030) (lf 3440975) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 126456052375686) (lf 113260167282716) (lf 126456052375686) (lf 126456052375686)) (node (lf 15101190289) (lf 1098953083654496264) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200723052) (lf 6789203541226405904404) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784716) (lf 3187075) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702591025331) (lf 1008923970718318632) (lf 134702591025331) (lf 134702591025331)) (node (lf 2039961) (lf 1004423674323501094) (lf 2039961) (lf 2039961)) (node (lf 2039929) (lf 8560172053591711318066) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 8264961079325340647440) (lf 14429905047) (lf 14429905047)) (node (lf 9150449853405433594008) (lf 123157516910646) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12987084341976450695200) (lf 990900776048754758) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105591))) (node (node (node (lf 872488965) (lf 3375405) (lf 872488965) (lf 872488965)) (node (lf 1269903) (lf 9150485864056349065240) (lf 1269903) (lf 1269903)) (node (lf 1477237857281687560) (lf 9150593980134220103758) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7315742763) (lf 8560280116893024223240) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033287691) (lf 3440987) (lf 5033287691) (lf 5033287691)) (node (lf 128654538793098) (lf 9150666010240467468316) (lf 128654538793098) (lf 128654538793098)) (node (lf 12470404365078690807826) (lf 1004413776973873164) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332435) (lf 9003001981259928535060) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422773267) (lf 900799095143424016) (lf 3422773267) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 117659421818926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825607806998102042) (lf 1062942977796333610) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956185273) (lf 8560181064089500958776) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893321) (lf 123154966773776) (lf 10268893321) (lf 10268893321)) (node (lf 9224227823600260169882) (lf 9150666026733141884986) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1099000918181838922) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067521))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 6509830161) (lf 9298275989428408090648) (lf 6509830161) (lf 6509830161)) (node (lf 15638012041) (lf 122607895044152) (lf 15638012041) (lf 15638012041)) (node (lf 8389533805) (lf 8560054939110678544396) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140957189) (lf 3162467) (lf 1140957189) (lf 1140957189)) (node (lf 16040452263) (lf 1008906378532012072) (lf 16040452263) (lf 16040452263)) (node (lf 1613973) (lf 828743699524943892) (lf 1613973) (lf 1613973)) (node (lf 13724936103172250681444) (lf 8707691956389057855526) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182836929063844724740) (lf 16912449571) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 9297996781644673400884) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1004410481391730744) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 8560280149878373056580) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 819738698689347608) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 9150566950839874437184) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 1099005867393450088) (lf 15906709733) (lf 15906709733)) (lf 9482761497348356702400))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 1867956) (lf 8264952078723155656732) (lf 1867956) (lf 1867956)) (node (lf 1695823) (lf 1004400582565707784) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 9002893890470824935436) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956875) (lf 3457393) (lf 9731956875) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 13422362664) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650839) (lf 1062972117538930708) (lf 16577650839) (lf 16577650839)) (node (lf 16980549813) (lf 7453367404769078444074) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 9297861653864642740240) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 138550545711156) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353181) (lf 909834883244310596) (lf 16980353181) (lf 16980353181)) (lf 17249050869)) (node (node (lf 10478164982626875818004) (lf 8855220865286147522584) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 565315) (lf 9298086864632337252424) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 7305577260705321746440) (lf 15638257831) (lf 15638257831)) (lf 3326221)))) (node (node (node (node (lf 155659) (lf 3522845) (lf 155659) (lf 155659)) (node (lf 516129) (lf 102264782405656) (lf 516129) (lf 516129)) (node (lf 98531217821732469624815622) (lf 123159932829786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 7305739390291907379208) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 110511187435657) (lf 3162451) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241161) (lf 131951865233436) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174882961) (lf 860278797688422412) (lf 16174882961) (lf 16174882961)) (node (lf 16175177961) (lf 7453313349478921994260) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187983) (lf 3416479) (lf 1187983) (lf 1187983)) (node (lf 12148170901) (lf 1135030259721961512) (lf 12148170901) (lf 12148170901)) (node (lf 16711753881) (lf 1098983323579875366) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515496) (lf 9002920932959310135346) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31337759301653) (lf 105562780467216) (lf 31337759301653) (lf 31337759301653)) (node (lf 1531963) (lf 8265105215404137693238) (lf 1531963) (lf 1531963)) (node (lf 2105569) (lf 1062972120894373958) (lf 2105569) (lf 2105569)) (lf 2056439))) (node (node (node (lf 4630618117) (lf 3408175) (lf 4630618117) (lf 4630618117)) (node (lf 1564823) (lf 119856968712216) (lf 1564823) (lf 1564823)) (node (lf 110514274869385) (lf 9150566962934502342742) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 6124985642184786214924) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3195229) (lf 9597722763) (lf 9597722763)) (node (lf 20133543978) (lf 927837185984806952) (lf 20133543978) (lf 20133543978)) (node (lf 8929206034056095482002) (lf 1004423672578670604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 6789167522324991524902) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 981870486713819164) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 138550143057966) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 1004403883919212594) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 8560199078488010473528) (lf 2056315) (lf 2056315))) (node (node (lf 10268876937) (lf 8855446040869469945872) (lf 10268876937) (lf 10268876937)) (node (lf 12550840477) (lf 8855337980866691924032) (lf 12550840477) (lf 12550840477)) (node (lf 1876163) (lf 1044957723190165586) (lf 1876163) (lf 1876163)) (lf 8657969249))) (node (node (node (lf 2617368583) (lf 3506491) (lf 2617368583) (lf 2617368583)) (node (lf 12953329821) (lf 900805692213231644) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 122609640030271) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399416036) (lf 8707664920497642422284) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3178857) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174817455) (lf 864793387331960872) (lf 16174817455) (lf 16174817455)) (node (lf 1761367) (lf 1004410478975811604) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566708) (lf 9003074048749571244070) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268876947) (lf 7084234350616960499728) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136309) (lf 8855301945472603127860) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861148) (lf 990893079467360312) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732084845) (lf 8560280150977884684358) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 927825091356852248) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 9150666030031676768320) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 6124949611188743929864) (lf 15906676933) (lf 15906676933)) (lf 3219847))) (node (node (node (lf 22541666164743) (lf 3162439) (lf 22541666164743) (lf 22541666164743)) (node (lf 1368103) (lf 8264961085922410414108) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 882810539452432392) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 8707809035685718540300) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3178869) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 1117002666804314152) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761481) (lf 1004396186532397094) (lf 1761481) (lf 1761481)) (node (lf 8121147479) (lf 8560181056392919564330) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 900799095143464976) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 8855419039062914973748) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (lf 16980549853)) (node (node (lf 121506572230805) (lf 7379508360984463310872) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 9150566955237920948296) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 6272640657369000624136) (lf 16577781927) (lf 16577781927)) (lf 3490065)))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 516111) (lf 8265006119719660945432) (lf 516111) (lf 516111)) (node (lf 8486430125394151096454) (lf 131956428636256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465828) (lf 8707691939896383438856) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 900803497552822404) (lf 3293523) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1333122667058085896) (lf 8043708243428550230044) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 131955221397648) (lf 828739303625916428) (lf 131955221397648) (lf 131955221397648)) (node (lf 2105585) (lf 9002839851673342902292) (lf 2105585) (lf 2105585))) (node (node (lf 1187981) (lf 3539325) (lf 1187981) (lf 1187981)) (node (lf 16443187381) (lf 98967723868206) (lf 16443187381) (lf 16443187381)) (node (lf 67626206978131) (lf 828755794152849450) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130805) (lf 9003074055346641010738) (lf 16712130805) (lf 16712130805))) (node (node (lf 84626873552489231146975240) (lf 109960827043856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104751532957843482) (lf 9150449853951027707962) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942181) (lf 1004418179181199434) (lf 942181) (lf 942181)) (lf 2023647))) (node (node (node (lf 1122437) (lf 3277107) (lf 1122437) (lf 1122437)) (node (lf 2214830105) (lf 138548666662936) (lf 2214830105) (lf 2214830105)) (node (lf 13490512009) (lf 9298167939321234718810) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 9002677717688710758412) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 12080021544) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728661) (lf 1062972117002059788) (lf 1728661) (lf 1728661)) (node (lf 16577880243) (lf 9002776811174164250662) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 1008905279020367907) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 7084369478396991160372) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1004418177570586674) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 8707854095871248138296) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416458905) (lf 7084252369413516525592) (lf 12416458905) (lf 12416458905)) (node (lf 16980123829) (lf 117660629778496) (lf 16980123829) (lf 16980123829)) (node (lf 1089999768121016514) (lf 1044956066809110620) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 17249050865))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10134560903) (lf 10134560903)) (node (lf 15100813457) (lf 1080949679992406044) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 860264503768612872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 7453313345080875483148) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771571798148) (lf 3244397) (lf 85771571798148) (lf 85771571798148)) (node (lf 16107700398) (lf 900825483422728232) (lf 16107700398) (lf 16107700398)) (node (lf 12617996332616565440534) (lf 1004413777510744084) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549875) (lf 9002812842170206535722) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339658901) (lf 9150269686876188377104) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772715033) (lf 8265042163909842763828) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218715) (lf 1062950674377465912) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492573) (lf 8707908158857985982556) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15944730714125) (lf 1080947480969150488) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 119860189937736) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540137479) (lf 8265006121918684200988) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893197967) (lf 1004413776705437704) (lf 13893197967) (lf 13893197967)) (node (lf 16040911055) (lf 6272640663966070390804) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3252619) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376486105234) (lf 14630469672) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16711950551) (lf 1004403883113906214) (lf 16711950551) (lf 16711950551)) (node (lf 16712130775) (lf 7231952437086679138354) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893331) (lf 1134986279256391696) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 8043645207327418089526) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827035) (lf 1044957722250641476) (lf 1827035) (lf 1827035)) (lf 1056887)) (node (node (lf 10805813397) (lf 8855247886883911794712) (lf 10805813397) (lf 10805813397)) (node (lf 1613893) (lf 9298276015816687157320) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 7231889363602151653384) (lf 66527500755017) (lf 66527500755017)) (lf 3293461)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 1319055) (lf 109961363914776) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 138554572243056) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449416) (lf 9002893888271801679880) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1006739467) (lf 3473751) (lf 1006739467) (lf 1006739467)) (node (lf 3959775243) (lf 9298122869240100470812) (lf 3959775243) (lf 3959775243)) (node (lf 1728595) (lf 1004410478438940684) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 8560181044298291658772) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 2007221) (lf 109962840309806) (lf 2007221) (lf 2007221)) (node (lf 67626072694859) (lf 1004411579963850794) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 8560172056890246201400) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598984) (lf 8855337954478412857360) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550758555) (lf 131953878499386) (lf 12550758555) (lf 12550758555)) (node (lf 843811) (lf 1044957722653294666) (lf 843811) (lf 843811)) (lf 9445859000902036996286))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 2214797329) (lf 9298140881439586730008) (lf 2214797329) (lf 2214797329)) (node (lf 15638012101) (lf 9298276037806919712880) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 8560036924712169029644) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3473761) (lf 13624500363) (lf 13624500363)) (node (lf 11745452199) (lf 837769590141796392) (lf 11745452199) (lf 11745452199)) (node (lf 1810629) (lf 747678908379611156) (lf 1810629) (lf 1810629)) (node (lf 2007157) (lf 7231952430489609371686) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 1117002666804314147) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 8855256909476329340980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1098983324385181746) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 9003074058645175894072) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 8264843990133075312664) (lf 3959660571) (lf 3959660571)) (node (lf 138551351525556) (lf 136352327729216) (lf 138551351525556) (lf 138551351525556)) (node (lf 7047258181) (lf 1099000919389798492) (lf 7047258181) (lf 7047258181)) (lf 17249018081))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 352291) (lf 6862999529118679597084) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 1004384089891045384) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 9002839847275296391180) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 1008911876090232872) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 1004423673115541524) (lf 14430134471) (lf 14430134471)) (node (lf 16712114405) (lf 8560118005998136262698) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516339626117) (lf 7379400270195359711248) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 119858847760436) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053766813) (lf 1099000916973879352) (lf 139103053766813) (lf 139103053766813)) (lf 14020102025499227553884)) (node (node (lf 51129505521677) (lf 7379481339386699038744) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441222253865320480) (lf 138551887888456) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535)) (lf 3211529))) (node (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 8043681221830785957916) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101190345) (lf 1004423672310235144) (lf 15101190345) (lf 15101190345)) (node (lf 70926084186217) (lf 6789167512429386874900) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 18143082815497) (lf 3449251) (lf 18143082815497) (lf 18143082815497)) (node (lf 64324987412501) (lf 16912449576) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040033) (lf 1004411579695415334) (lf 2040033) (lf 2040033)) (node (lf 16577781975) (lf 8560118010396182773810) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 8043591143241168617488) (lf 12282159251) (lf 12282159251)) (node (lf 136901614280857) (lf 109963377180726) (lf 136901614280857) (lf 136901614280857)) (node (lf 70925010313249) (lf 1099000917779185732) (lf 70925010313249) (lf 70925010313249)) (lf 1007727)) (node (node (lf 10537312397) (lf 7379517368183718068248) (lf 10537312397) (lf 10537312397)) (node (lf 11953940559313576148996) (lf 131955220676686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 9002776794681489833992) (lf 66528037642281) (lf 66528037642281)) (lf 3424537))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 286725) (lf 286725)) (node (lf 270363) (lf 9150404799263056248856) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 131955757547606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807456308923179341512744) (lf 8707664918298619166728) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79791760605869320014209028) (lf 3457359) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035927981531652230) (lf 117658213859356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174932113) (lf 1099000913752653832) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723048) (lf 9002812830075578630164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784712) (lf 3219847) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1482931) (lf 1080981565829988392) (lf 1482931) (lf 1482931)) (node (lf 16711950537) (lf 1044940128051331110) (lf 16711950537) (lf 16711950537)) (node (lf 66528440393833) (lf 9002893911361545863218) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7896026202252887867526) (lf 7084387473004291375120) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1116994424628740248) (lf 131953610063926) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1585337444088922144) (lf 1004423676470984774) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2105583))) (node (node (node (lf 1409359877) (lf 3391789) (lf 1409359877) (lf 1409359877)) (node (lf 1564827) (lf 9298059816646293913624) (lf 1564827) (lf 1564827)) (node (lf 1477237857281671176) (lf 9298167932724164952142) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449960523) (lf 8707908112678497615880) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885902347) (lf 3490139) (lf 2885902347) (lf 2885902347)) (node (lf 128655344099466) (lf 9298275991627431346204) (lf 128655344099466) (lf 128655344099466)) (node (lf 12470512451469747699730) (lf 945832893937762316) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332403) (lf 8707908119275567382548) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570256915) (lf 1008885487810928656) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 123156980039726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 1062972119015325738) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018041) (lf 8707755016679445807160) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393367) (lf 136349106503696) (lf 12416393367) (lf 12416393367)) (node (lf 12953542837) (lf 109964048269376) (lf 12953542837) (lf 12953542837)) (node (lf 1892581) (lf 990907373118521426) (lf 1892581) (lf 1892581)) (lf 8658034801))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1543577607) (lf 1543577607)) (node (lf 6510092321) (lf 810733698323644444) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 122608700391487) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 6789203536828359393292) (lf 8389501029) (lf 8389501029))) (node (node (lf 1946296333) (lf 3195235) (lf 1946296333) (lf 1946296333)) (node (lf 96218744414351) (lf 1080963973643681832) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007189) (lf 828743701672427540) (lf 2007189) (lf 2007189)) (node (lf 13724936103172250681396) (lf 9002839861568947552294) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10182836931262867980292) (lf 16913031292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 7379562419573154644020) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 1004411580903374904) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 8707908145663846449220) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 864774695634141208) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 8855446067257749012544) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1099008059235991647) (lf 15638241477) (lf 15638241477)) (lf 3162371))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 13745036271623) (lf 13745036271623)) (node (lf 1867908) (lf 8855247889082935050268) (lf 1867908) (lf 1867908)) (node (lf 61028197556295) (lf 828737102455177224) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 8560181039900245147660) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3482023) (lf 9731956871) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 927851479636181032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116066455) (lf 1098983322371915796) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 8560172049193664806954) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1677910035) (lf 810727101253877776) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 8043708256622689763380) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135030266232520860) (lf 1004413780731969604) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050861)) (node (node (lf 10478164982626875817996) (lf 9150368770466037219352) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 581699) (lf 8043744296414825070664) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047)) (lf 3375377)))) (node (node (node (node (lf 286739) (lf 3359007) (lf 286739) (lf 286739)) (node (lf 221207) (lf 7379562404179991855128) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 131956025983066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 7453313342881852227592) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 684626317392527492) (lf 3195219) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999369) (lf 136349911810076) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079569) (lf 1004393985764278284) (lf 16175079569) (lf 16175079569)) (node (lf 16175177961) (lf 8117396136133673811988) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 3441021) (lf 9731940489) (lf 9731940489)) (node (lf 16443154611) (lf 1117024657037197352) (lf 16443154611) (lf 16443154611)) (node (lf 1117015867253129368) (lf 1098969576328912934) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 113643749955258445950943288) (lf 9003001997752602951730) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143619751945) (lf 8043645186436697161744) (lf 18143619751945) (lf 18143619751945)) (node (lf 67623924949035) (lf 9150593966940080570422) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843361) (lf 1098987168514957382) (lf 1843361) (lf 1843361)) (lf 2056431))) (node (node (node (lf 4630683653) (lf 3440943) (lf 4630683653) (lf 4630683653)) (node (lf 1826967) (lf 123155503644696) (lf 1826967) (lf 1826967)) (node (lf 1646791) (lf 9298140915524447191126) (lf 1646791) (lf 1646791)) (node (lf 16846266603) (lf 6789068428839538032652) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3244381) (lf 10403029131) (lf 10403029131)) (node (lf 164933992267788) (lf 819754091852234792) (lf 164933992267788) (lf 164933992267788)) (node (lf 1810643) (lf 1044912086343999500) (lf 1810643) (lf 1810643)) (node (lf 16443662547) (lf 7231889380094826070054) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 123151745310760) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9150512897748741242926) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 1004410480989077554) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 8560235107285029503032) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393365) (lf 9150593946049359642640) (lf 12416393365) (lf 12416393365)) (node (lf 16980074677) (lf 9150485886046581620800) (lf 16980074677) (lf 16980074677)) (node (lf 1925351) (lf 1062964968028889170) (lf 1925351) (lf 1925351)) (lf 8657969217))) (node (node (node (lf 4764917767) (lf 3522875) (lf 4764917767) (lf 4764917767)) (node (lf 15100813469) (lf 10469310492) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 122610311200831) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 9002812825677532119052) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174300680324) (lf 3211625) (lf 79174300680324) (lf 79174300680324)) (node (lf 16174669969) (lf 900822184887795752) (lf 16174669969) (lf 16174669969)) (node (lf 65426781003847) (lf 891794096455729172) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028083) (lf 6789203553321033809962) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516339626131) (lf 7379382255796850196496) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558569) (lf 9150449850652492824628) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567320846287716380) (lf 1004423675531460664) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727732084829) (lf 8707908146763358076998) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698373275) (lf 963853888912687128) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 9298239982621621616704) (lf 1564859) (lf 1564859)) (node (lf 1941733) (lf 6272523563778688778248) (lf 1941733) (lf 1941733)) (lf 3260675))) (node (node (node (lf 40133852209159) (lf 3211591) (lf 40133852209159) (lf 40133852209159)) (node (lf 30239724216359) (lf 102265050841116) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339913230) (lf 882780300131205128) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 8707908114877520871436) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3195253) (lf 13892706443) (lf 13892706443)) (node (lf 837769598330101906) (lf 1135017065582231592) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 2040023) (lf 860285396503117862) (lf 2040023) (lf 2040023)) (node (lf 8121147447) (lf 8560199070791429079082) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 9664004112) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719541) (lf 8855446060660679245876) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 1004423676336767044) (lf 778327) (lf 778327)) (lf 16980484317)) (node (node (lf 10537361549) (lf 98966247473176) (lf 10537361549) (lf 10537361549)) (node (lf 1630403) (lf 8855446071655795523656) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959)) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 8855301930079440338968) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 136354475212896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 9002839845076273135624) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900803498022609030) (lf 3342675) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1333122668064743432) (lf 8043744272225569259548) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 131956429406352) (lf 1004403881369075724) (lf 131956429406352) (lf 131956429406352)) (node (lf 1990771) (lf 7305793440084505690132) (lf 1990771) (lf 1990771))) (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (node (lf 12416622741) (lf 102266258800686) (lf 12416622741) (lf 12416622741)) (node (lf 51133398278171) (lf 1004403883382341674) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130793) (lf 7305793459875714990136) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330320810210796666888) (lf 7896107262643771342864) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550824107) (lf 109963645616186) (lf 12550824107) (lf 12550824107)) (node (lf 876647) (lf 990902975072010314) (lf 876647) (lf 876647)) (lf 2023615))) (node (node (node (lf 13221568645) (lf 3309875) (lf 13221568645) (lf 13221568645)) (node (lf 2214830097) (lf 8043708241229526974488) (lf 2214830097) (lf 2214830097)) (node (lf 1646789) (lf 9150666047623862812768) (lf 1646789) (lf 1646789)) (node (lf 16040943787) (lf 6567788564747913576460) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 981883680853491752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832787653) (lf 1098955282677751820) (lf 14832787653) (lf 14832787653)) (node (lf 16846315731) (lf 6789203551122010554406) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 1008905279020490804) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 7379517383576880857140) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 1004423675128807474) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 9003002001051137835064) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393353) (lf 7379400274593406222360) (lf 12416393353) (lf 12416393353)) (node (lf 16980123805) (lf 119859653066816) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 1044957723861254236) (lf 1876069) (lf 1876069)) (lf 17249050849))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 15101075617) (lf 1116978477548240924) (lf 15101075617) (lf 15101075617)) (node (lf 129207314800843) (lf 630578720997998600) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 8117396131735627300876) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1140973579) (lf 3260781) (lf 1140973579) (lf 1140973579)) (node (lf 16107552912) (lf 12885426216) (lf 16107552912) (lf 16107552912)) (node (lf 12618104422856248672278) (lf 945837291984273428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 7231952432688632627242) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537345173) (lf 9297843639466133225488) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136297) (lf 9298059832039456702516) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977949) (lf 1062950674377728056) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 9003074085033454960744) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069845) (lf 1116976278524985368) (lf 51129237069845) (lf 51129237069845)) (node (lf 1441187619047669792) (lf 123158724870216) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7449944167) (lf 7305541231908302716936) (lf 7449944167) (lf 7449944167)) (lf 3326211))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 945830694914506760) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 6789149498030877360148) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 15033172008) (lf 1482805) (lf 1482805)) (node (lf 15101255833) (lf 882810541465698342) (lf 15101255833) (lf 15101255833)) (node (lf 16712130743) (lf 7453313365971596410930) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 7084360451406527102992) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 1062957271447494724) (lf 1827031) (lf 1827031)) (lf 1056879)) (node (node (lf 10805813389) (lf 9150395792063801491480) (lf 10805813389) (lf 10805813389)) (node (lf 1459221259681833026) (lf 117661569302606) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 66527500754985) (lf 7305676339897124077576) (lf 66527500754985) (lf 66527500754985)) (lf 3326229)))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1204363) (lf 1204363)) (node (lf 1564833) (lf 7600959361861928157208) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 138555109113976) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 8117459179931387346952) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (node (lf 7181131819) (lf 8855446047466539712540) (lf 7181131819) (lf 7181131819)) (node (lf 50033618214931) (lf 891789698409218060) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 9002902902068126203924) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 16443154581) (lf 8265042160611307880494) (lf 16443154581) (lf 16443154581)) (node (lf 50033349713947) (lf 1004418177033715754) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114409) (lf 8707746009480191049784) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428900450345582600) (lf 9150485859658302554128) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16845856939) (lf 136351925076026) (lf 16845856939) (lf 16845856939)) (node (lf 942187) (lf 1062960569982378058) (lf 942187) (lf 942187)) (lf 8658067577))) (node (node (node (lf 1220741) (lf 3424567) (lf 1220741) (lf 1220741)) (node (lf 4362346521) (lf 9150593950447406153752) (lf 4362346521) (lf 4362346521)) (node (lf 13490495625) (lf 122604673818632) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 9002758782482003574796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 864791188308672552) (lf 11745452175) (lf 11745452175)) (node (lf 2007261) (lf 1004393986301149204) (lf 2007261) (lf 2007261)) (node (lf 68727597867123) (lf 7453313359374526644262) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29139004497941) (lf 13825064995) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 9150404814656219037748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1099000916571226162) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 8117459212916736180292) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 9150287705672744402968) (lf 6107144219) (lf 6107144219)) (node (lf 138551351525532) (lf 138551351017536) (lf 138551351525532) (lf 138551351525532)) (node (lf 7852630117) (lf 1062977062656868447) (lf 7852630117) (lf 7852630117)) (lf 17249018049))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 417827) (lf 7084360458003596869660) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 860278797419986952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 7305793435686459179020) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3375473) (lf 5301723147) (lf 5301723147)) (node (lf 32439284441139) (lf 1080969471201902632) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650899) (lf 1044916484390510612) (lf 16577650899) (lf 16577650899)) (node (lf 136905641205941) (lf 8707691958588081111082) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312389) (lf 85771570872336) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023605) (lf 123157382692916) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 891820491177246788) (lf 16980386013) (lf 16980386013)) (lf 16980599029)) (node (node (lf 51129237020685) (lf 95667712540696) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581241) (lf 7896134315027861192776) (lf 1581241) (lf 1581241)) (node (lf 6912794663) (lf 9002641686692668473352) (lf 6912794663) (lf 6912794663)) (lf 3293449))) (node (node (node (lf 79791760533807327459983364) (lf 3260747) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100067236438150) (lf 8265042150715703230492) (lf 100067236438150) (lf 100067236438150)) (node (lf 16174932169) (lf 1044957718224109576) (lf 16174932169) (lf 16174932169)) (node (lf 13577380161132323242088) (lf 7453250299084138692628) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 3473785) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 1080977167783411752) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843353) (lf 1004413778718703654) (lf 1843353) (lf 1843353)) (node (lf 16577781943) (lf 8707691962986127622194) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 8264952072126085890064) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184537) (lf 8265042165009354391606) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585337444088922204) (lf 1004413780866187334) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 974959)) (node (node (lf 121506572181645) (lf 100065759117336) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221259480481796) (lf 136353267253326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129453998121) (lf 6789203534629336137736) (lf 62129453998121) (lf 62129453998121)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p28394 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1492290c56d0a41134e2b784d289af15bc26b44db8ade136a26ac56f09a913662b784d888df15c4237444f87d2113a229c3e908a511361f4844c89530fac25445838ad6160a2bfc56b0afd16062b58580a0df09142c24fed8f623d621f8c3f11fd93fce35d8ff29f4b0f947d24fb580b23ed27eac3c71fa93f361f38fcc9f3b0fb47ce4f6d8aba3db27bec03f1ef90b261e982c888f715e423d440187da100229ac5750a69118e1f8846288bb0fc422e445b87e2116a19ec3d106790d061e8834086870f441a143a5879e0e92163c0b5058d12b61f984ac882f0fbc20b44e98aee13a219dc3d106750cfe1e8833e88330fbc20c441587de1052208c3ef0821104e1f7841288bf0fc422f446187e2118229ec5750a7914e62ba85388a6f15d429b453b8aea14ea7b0c3f11ec103c61f780f0a0db173c7eb4fff8ba23ffa7d4c3d11f5141ae08f82e51ffa051a834c8bb0ffb23f43fe5067846e031c07f821103c13fbe2f78feea0cb38e476282a91d59418e01783fc8dcf16c4373482191fa2082830c841113f230444f483f91fa20fa134c27f0502004c2d38268a0bf1b241fe905d90d223ca82dc11f2071416615f80b5054917b63fa88f28b5b17b42f2872a81e3018c2f7841881db03c4076802087fb0f941fe4019803216b41335031a0b240c44e48351158140c61b39030a0b3283c5b8835515a9415e2d38266a0ab08ec46181e5101b217c4065041848e4102829c08d20a309440dc45878ad6161a827c5e50c3141361e881790675412e45d88fb91fa23ea824d0492096271c1a989c4a0970dac1ac8abea0930db41ab836913f5411e2f28614a013174c80450458f0a1e343b8503987ca00bc0a2900b07f92dee5bd9038a087289403a899ea08315ac3d885831fb60f7281fca3f161601d44d7503d8432088c0dc4b7b96f60d9c1a88ac896f72b841aa8b7aa077088411781b8a073281c4eb834f143140de02b8284a06b17b42f4879c85cb097c1725033849206e2818c9fd069e283a817c5cf04cd40b62ed804b0c1240ae0418f8991a61f7e45a87de90573e24415502981b60aea813c63d017a0a9a812c79f0d861d6a811c5d1061e09aa810c5bd0c113d8e4ca80c714f52d3e4d780c7154125564df80c712a92cfe21185bd07f927de7b189f7169e2cd41b58b3e969f0d441ac8b4e93ef3d8c4fb89e906a627aa80fc03f02c540766078c1d0a82305280dc02d07ff17041ff4869916a21a280cc5d3008209a280bc5d10dcd1fd645a87f4a02b00ec131501386da1b22808c03b04d5403e2e5876b0dcd40361f281df1f4a3f44805c86b0fef21443fb50098082099a803c5af0b621d22802c5a90b561d227b4c5ef1ed12386485890d11c1400e33086450d0940063d283da8b0b15ac3d685849fff0c7c7fa4ffd90661fc27fdc0d50f661e72392c3ef0af215dc20c47198e321c943ce4833920a20ca7fcc64518313fde18b8ff5807e09a27f9c13709590ca61e4832887f700a41fd807f0fbb1f744314f59878a3d627f8c02907f53fbe03182c505053fb6059845c9fd7214c7f4c9191055078e2b5858503c63f9e45c8805921a20127f2cf891105035639d87390b690346068801501a93f8e10881049fc306fc2914fdf8cc21a1a7eec66104de0aea7edc85b117f230445f4fd98b923f5e01d82669fab1cdc0e083928e8b0f3c3a2866b0f393f4e2ba83cf0e8e1e727e8c2fd023e051a7e7c36706aa2dca7e6c5df00a210323eec9070fb93f2e088844501253f2608a80ce9f8f21841fe4fc58e7e1e727e1c20301a53f063da87709f7f1cf43b84fbd913224643fc4fbb8f9221827dcc6911f6f1dbc32943f787ca0fda7dac5ad0b4e10c420a4fb38eae1b2a7d6c0311f593ec61f283fe9f5f219446ac8f511a93eb608780ce9f5716a415247d18fa223c43654fa98e02061419f4fa7822e024a43cc879120a21827d2c5c3005e0ffa7d1c121028d3e8611d82170b06203c48c88b69f3f0fac34e812109511fce46e87f29f3b00f42004f9b82da1bb40ce87131f33200446089009f2f0f240b586ef06561c4c41e891911ed02662e48264812f026400980969f2b11043098f938e2e1c8c3ce4f9187e218f405e845e9f1f0c741888e949f1b0c741838e869f0720cc48288ec90333e0c40c4f8b8af219dc23d481f82f20dc40dc47d98fb2207a439c8b510e53e2648c88de9f0f241443c486d8ba209aa3e4c7c910d9001e00380010bba09da7c2c86d1f0724144664f8187be0e2a7bfc17b0465224e3e88892919f176c20547cd8c12171e3e688ce8873171c21c48358fa220d2437c7cd10dd3df618b82629ef71724133481b920e206a7bcc5c90ba6173c7a3443987da10e42004f778d26185a440c3ed085210023eac7d511013dd648288189ee7177430447eb8b92174c7304657917a060e47387ea82ff05fc0c180208ca7195c2d486529ee306040be80209edf05dc0ba80209edb1cf40e485389ed7036c0834f6980c60a1210ac21504221cc41ca875d1ecf211448c890887bb0f141ee40ff818e03fa7b2cf6506be0d1c1ad8ac89ecb3d945bd834915c13d961a68363157d3d8e7b18f6506ca0d344fd4f659ec62dec1a58a189ec70d7c1a3835d140d0b1e16382a09ec307140e484609ebf16ec38586c49ebb0cb41c24f5b80b6017c11943f987ca0fe27acc24707b5) (q (ReplayFast.packedGroup 6 0x150460842eb9ee20084175833ea2af0d640b586ef06553fe67fc8c14a2ab17f479c51538dda452448088bf113e161c10484d6a2a317ec58950818bfa42028a7c18509d145362a089c0a29709040ce51498dda1c42098c135026208ca8a3ca350a8e26e28a2c7a921b3090486c5143847e1e941ae83daa2830f3c0e38232a20701dc881513f948a150451d513d8536430289dc30d1fe944e61ca83dd226f211c42a4feb9fd60ae230ec737038221141ca461b8c36169c30e4fd1846e1fb44058fd0a26b037411b8f8d9f1a195c0825133829a0564010481390260412898c24521af435c083480990120782897c04904f144b603b819ca25718ec1535129827e08d40f2512784763e32892c72f0eb9448e60b8547151d448616f8fd4a23f04ac17750718b0641c43ad511d81ba036c597511b895a132a10ac29b042941d63d19074a233084c0835089a1120782870d0e11109222e408888a901b20340f34915837a1cc448a81e6a10b19148425117809217743e95115878e21143eb839302ca0b7419f51138b8e218a888d0710b05443e3fe885707b544362f58416a21717441324fab84c6099400a8faaa213195c8785107847a01d4083510587ba079c405885a906b226445b858682d3172430c416782d2059c17288350f9d20ae3308fdd10561a120e1c1c3038a0082881c16b03391fbe2ff80790d061fbc084433584660cd416448138306204a880c42f08f543fe27f80968df31be43ce50fd8cce11b287dc6b50f3943e633382b8a1ef1a7c40b50f59ec211ea879c877084943c606d8104a1df22f44728183116e3fa406d86611fbe242c1468106a1db06f439883949eff15dc7bf50eb8f4a0f743ae88f110a943a60a9814b0041439e14d8394a1cb222446550e39192438644d84d8a1bf01dc08350dda10e1a1286dc24500ee43662c39069033941ce3d6907320dd430e3d790c2a1af195c2c350d5845606e2869c3db21a320040ce50cf81c611ba866c5472139432e3a3853ca13b08ec063906f213a22f4108818302094326378817309b1426632f9098a18f00e406650c587ba429408250c3a15a422c34249158eba20364068914a183070439b8394a17f05e41a04fe1848a1e8c2a38583117222f440281831fc142f62f28282a17706dc04b50b9a14a0f7285bc16d033942d62e78264a167072429d50b180f2041a857c5ef082d427611d909ca15309240ab8204a10b1e84854906e92371cc448d86610536242646f8fe9108a421415c42158e621d7410a89091fd20ae2344c1cf0e8e14ea341c6890eee1a0a856c239215542a645c88bd11e2239485450ab8f5e0f72854c75d0efa1a12853c29b057142963f6885aa147091c3d883dd2143216c45f85869edb15dc2558f6ca13f00d4135509da0de3f9c0f3509b917e20c284cc0dd08d9412606e9048a12f060c083509591ca1a1a849c1bd03cd420e3d89082a1230fdc82e86cca11f02cc069508d9fce160a845c85d11d5422640287faa10f41f42c348019002216a842c21107293fc67f88092a1070d9c7ac50818cbe1a1a83fc58320fb22fc474507b822e025a83cc667057520260848183101141de4498866a0eb160c839c75d20e323c445c50498cae041a816c3df078540a61ed885b117e160a806c8691029400e46388b6a00301d406381089fe3014c02a82328fa71f4c40a4fe1818e3f467f181e69f97085c46547ef8fde23aa7e3c5c320bd3ece1ef850307153e8606e81069f2f00d41314f8d8f46151c2c14b7b872a2cfe42788c2826f04dc35d82f49243170c7e3491f8ad63e8248ec4212059078e11d81e287f70f941fd491b8f42400a48cc3591f2d245e2df8fb281ff08dc07f490d80522cfa485c3cb2051241e8248b7a920b0f1480043ff87ca0ffa47ec3e51fe123d6017900c91cf15b47f048cf87ce233a460c02f1fa122d60188fca914f0c6c7c642b987960ae222ac3e908a9217e1218f6a880f0f9c203440d87ce1032195c3c9065509e612d827884ef096c13b42bb87960aea228c3e908a10c9e1e48326864b0f241924391878e0e4215bc3cb056d0b9e12f82e687b70f141ed43d9878a0f621ebc3c507ad129e1f584a688130f9c204440b87ce102a207c3e7081d128e1f584a2894b0fac25245238ada148a236c57108d9204642f881090bb217c42e484f90be213a421c85f1085208e42f88229007217c40147ef90be1fba10bc8c1042d202e460880a9113230444448519182229a3f6c8c10fd9200646088008023214400847e590a21f923f0c8510fc120e642888388fa722d43e948b3916a22ca44ac8b51129239647388e4910f239c443482991ce20a241dc8fd1075226e47e889a90ef23f443b48f1921a242a423c90d108d209e4868826918f246446347d792321f5a451c9191145226648c88989107246444148459232211241ec9191079237646e88f09163237445848af91ea22ba43ec8f510f919a64838668902f241440b47c7920a1f1a446c90511191e06490878091b7246c3c048cb923e1e02464c91d0f01231e48b87808cd3236c33445a591921692462c8c70b49205e46285a4902b232c2d24217902a085a409c813042d204640b8216901f204410b47d7901e085a008c7d700211f4e3e980108f9f1f3c00847cb8f9600423e3c7c700210e4e1e38392872b0f1c1ca45258ada) (ReplayFast.packedGroup 6 0x2a6e01a902294c736dc6a985770aea055c0ad9219153a298c5b58dc50db22a6c2a18c2d06c62c0a54dca9b06c629425b5c7910f121af48374a638aee15d45b5854314c52a767ac85770aea2a7290cc15b02ae36dc3c887890ae615dc2ba8c2b153215146189215898e41be9008770886b10d48a64c2fa0de1eb4064823b20fa160a54ecc2f0a862a727f5c02f1efa33827acc5770aea15042a38a96964b402c0a041ff83fe48541a286910aee15e45fb8573180a370408a82d1059e32c45da8b2505521ec47ac80e30cce3faa90ad2150af215cc281849283ff48542b985790a0612420f1c0c1027215dc6db81ff150e06fc0f15095a12a0f6a837c7ad20de41f683e8686a2b31cdc8ac9120a42f08242c352158aee28aa84ad09510b1484e20984110026169c200412d825a12b2908c32d0701483e2bb85750236048408f8ca919221aec256520d87e63fca905c5cf24130c441325207806a40ba902c5770af2466c8b59203994203c464752018b9e3fd28ffc5cf23fb0c6c7fa51fb8aea15e48fcc63108b5453602c84128d4f1a9c39882e6a15f018c85749bb937645344de4fc58f6a3f127fec11f0d3e0bf40a28ffd05cd1ca688986068c331ca430c51f78d22194a8dbc0a1236d47d635286a9072547c631991f0912b225441b51f3894e002420651f1872e0a9a8f7c6330ca147b63488650a3d718c422f51e98c7a11828f3c589092106d60da81a704654796050862308a1478e2ed84210096102a8f0c32d0509477e2ee912e9037176c21086088f97206c3e551dd912e476e3fb8144a29f1c048a751d98b52169c238841523af006c22f4273a3a21c42138c29f053a096c13882730fa5441611c9104a3ab045406851d382521aa425451d190ba240a8e7c7ab0e22240c42e83daa39b1eac1ed51cba392051a026c25b0146013400851c98fe6219c7d851c78fb221aa8e2c017003e3f228e1c7c70fe147060c98423207146fe00b801f019d46f600d80cea377074c0684cf3806233ca03ec049032601f28dcc70b0d91033600b801f022a03328dbc51308a546d6210919a9933174c7eb4c5598aa00a40128c9898ab31b40168c54a367176c303505780520ff43ee808093b7415c4ed487390e620528d8c28f005221ac43187e10b8e020c1ac9020a0af0f441e9827f00260f441e99057050146be2d78654a35b004c1334cf7854633dc15051ab907e203a44ec5af0c99221e443889ca35310741fe51a78b4e16bc32851a582da45248d1cf990331468627d8496a33f1e2c3cb919d8dc21caa8bfd17f155d466e0258082a327012c0c98082a32321841fe518f913e232a8c4c625102d447e00984009a1b18ac2284d078b5e117a67bc5af00360a1a679c09100360332677c4711f21101e2ed840699d702ac315845299771a3c329443b806e10ec2004c5f8222024258dc0370801276e58d8fd9223e276c18d8cba93b72c6c01d89db1417174413349db93b6341c68685bb1a1a464c679911f05ee402467b802f231e0c1c67749db96360f4c1e689db021e0b4a4edc13916363234675919319e608b41e7821f07a60f3462f81b90326282c14d89da991b0f3c1e991889637464c679911f079e1e2c3cb83d3079a0c746869191191a341c395870b172a2c6c14d8ceb23330a8c15091978b52465600a8266991b4644646911f063632ec015831d1a1a0c1c677919319e60bdc116821f079a40247bd8cf7006a170c62f81b92026064c4e35191991a447c18d8cbb00560c74686830719de464c67982f7231e447c18e8d0d0b8646428c9c311223d46468048cf6a31f1a7c08f918f05ca20dc41987f511da05141b586c8a31f0d4c1a8918ca0271a7c08f918f05ca20dc41987f511da404c0a2518f86aa0d5c8c6c1450bda1b228c5c5cf202121b601f886ca31302c415051838842176c8bec04b081945ee20e85db204145e63548129094d27c64f989f10a8227e28bac8dd0d91447e885917519de406467b918922f20f441e68d0d223e32ec8c1802f22f62cd434f82e5106e20cc3fa88ed028a1b240c4836b070233ca8bdd17505fa33ba88fcd0d079e0f441e6911f007e45f4677826b05f61724679917b070546262db8264887300dc21c51878d3e1b228c1c3cf07a2046c08f82ef19dd418683084d8a303195c8b1517fa2fe0d3c1aa89eaa2ff270c1a88ab0a2f345fc8bc822d043e0f348c18fff0ba232ec135803518be1c848c08cf2a30745fc1e883cd230646162828380a30745e48be8cbb22fe08b43c5821f0f2e0f34679872b0b9209ac01a8c5f230306e40c989c3069e27aa8bfd17907a20f345b1838319e60d4c1ab8ab0a2fb34341e883cd007e09ac2e48d0722f62d8c1c1870b19e545ee3c583d10f2e0f348bd872aa2f345d467783d1079a45e468682fd05f632ec679917b835e0e028bcd17519de0f441e68fff19760be46798721070545de01a886ca2eb0f3c1e882f105de16ac00b826aa2e70f1c39888c6a1f71ebc862c24321891ae635c90faa2e31cc43ae516f8b12124a87ec0e321f945b61088106a2d7012401480830fba0fe28b4c16d0f52459e12081990ffa22ec2c35071839e1d1c29c40e78f4641c2072c0e501ce0082852d0a507b545963988392a2c709142c351618de205cc195515f853643b28aec54703cd456e0b686ed09ad456642388da9ee3))) (q (q (ReplayFast.packedGroup 6 0xffc430886b1f0e22343fb91b709520514658869d05ee1db249dc1e31b6e12dc2e68d750aee15d41f98ff31a7212d4670802f023e0ffc43587f7028205140ef82f705fa32c43b6d0231b89078e4d98c2f1b3a078c0558d23014232c404d800d0006274443587f7028a0bdc25f8dc505fa34e41cb9011097316a415341e3897e274443587f70b9a35d42608ce1005e078c6178d9d096e188c4308f8708a612e46d6849f0282147c228853f07d21db462885731b8a140c2828b5318fe12ec6c484d10806012c2348011127624f43d4891e897715dc2bc80f108263424021825b002112e62e68d75005e274443587f70aee15d41f98ff3097234e425d8dc4a01f016439249d1896e17346ba83ff005e26ce2608ce08b9b12c46d684c31b8a30bc6ce84b70c821e443c48575097a36dc3b885130eae304a216c5770af210b225bc5cd096e130c6ba44b78b9a12dc6588dc1185e367425984c7097e36b46708db7024200bc28989b31f621654254889723161fdc17b8144936717342598dad185e367425f8db70a26131c670802f02421db42828dc110c221ac44687f70952051434b82f7201d17362e68db7098226ca3e8c7d110cd26ce2e68db7095e370425b8cb11b8a33844e885cd1b6e12f46ba85c30eda15dc2bc8dad0242140c8b7811118fe40e44d9841f0e96362420891af8b4e46ba4e8c2f72315173625b8cb11b821db44e88d750b9a140c7ce49d18a7e37041fa91ff13a148965af8a610a862d724e8cd751b8a15dc2ba8ce1099600bc7d283f31fe621ac69c87f70977047c17e8144896f12dc25d84b31b5912ee25f84c3098e36dc6178d9d0a261db40608229215235d401680a107d2078c2bb85750af233840ef81210a0624b454a814114fa1fc420187c71b12010c209442d80b210b420944b79b8227446db84c11b8a15dc2ba8ce1005648941f98ff3096e12ec69c8d75023e476c7d252259b8a33840158dad024212f46ba8fa510d61fdc0a2922385ee42d25a9c76d095e06dc6d68d5302420bfc0a249d196a600ac01689d119c12d4e6e29223098a2d4c25a8dac96a737146ba85c31f6221ac3f08861111a3e1c6178d9d01421db40f185750d3a144c22784a923a6046c69c815b035e06b428185051aa631fc9128d890806466c5f6836316a5489611785770f2a15e40788411068216c4179522399c2488c8048d74a447077c47a8fa51a7221ac53187f71b5a04840a052218b6612b28edd1db10d5487e8fd8dc1243b486c1548d22a43715d42bc80bd0c7a118a90cc6b105e948563b88757152147762b9857513e31d2c2b3486d89a2133c23484671f9512ee2bb85751fe612ec69c82fd19c11db63b6874b10da15cc2ba856703a6130425e84af097e33846ba8dad1b8a00bc7d281211649220602085d311011db62b98a2f10da28d42b289b9047615d451681bf23ba370429f876d1b8a13042c08ce1116e22e44f88845100a0bf40f38d391faa283415483971a45480606f80e10f8d477651a876f10d927c66e2886d136726cc4ddc4bd1ae926ce2bb8575005e170c7d2886b10ce1fdc46e81450d96046c0908697095a36b2436c9f11b6e15cc2ba89b3137621b418a913fa04608841148fff040943e611082292402414e8c58204a04717448084a0187be0e5c1de49f193e233847be886c93e321b418882211b6e15cc2ba89b3137608a409c82051b8a27c417e8d392022298c2e984ca93e315cc2ba89f0936721b43c887891366482c3b849b3940233844d98db7044208a42e89011196208140ef89b8985b144c5b5c3f11b39298e2bb8575241929062bb85750af2104420985af0036118a51ec3df14730e5c1dd4a1b8a8628b2500c9b30f221e2490a49d1898a35d24d9c31110d917b62f686ca90db36dc3c487950aea354c436872b136628041dc83b51436274451d8543137d27466db8d530f121e54436872b136628041dc83b5143615d451c8a1306d2274251cc5431371286e2b98a3f142a0da44e94a0190da26cc6e28d5313de0bfc5b58ce0936736dc2b989b3145e27de2a08a34936715d4516486d9b6e15cc2ba886d13de26cc37289bb937627dc51c8547147927de2a18545148126ce43689ef1aa636dc11787950aea0ee418583b3067e26cc5008a1306a61b8451d49b38ae615d44d98a1514060d4c3708a3e9367150450d8a0906a61b8489f486d9b6e26cc4fb82f70ba2298c17b886c93ef0bdc2b98575137617448088cb103be3fd467049b39b6e27dc6a982f70ba24044658886d19c2077c36c89bf06c626ca4fbc3b707620bdc6a9822f0f2a1b6437186d513ee298c19f815105e9298e110822903ff404410241e38aee28ac0ff8d5314c612f46ba81e302ae338401784af097e36b46e2869d02420bfc8ee84a683c707fc53184bd1aea14fc2b985750ace1d2c3b78c2f1b3a15cc2bb85750af2370431185c1180a300c5fb8c2d1962078c32488d9022a21a4249841b07ed078e11785730af219e43d68491092e078c8294c2d8b82188c1f2802d203621ac43287e511aa30b43244c2f8aea15e41f88f9123f632c469182a91b8130b6050865f185d2c0e07190f894c707fc5318503207608a45818c2d21513d662bb8575180615046054c2d82222a72581c1ff14c6140c81d8ce11b6e15dc54e8b03021e32c2581c1df150d2a762b985790925) (ReplayFast.packedGroup 6 0x34b218bc0030e16167c28984a9023601bc2ba8317203e074c2a786c316b90c5e18683171a59003e25a80031ace35f46b585bb0d3a1d3c3858d4513a2003c3118d790b9e3fda007c51307d246dc43f87d51126205400784a893a315dc2bc85dd0bb626ee67d80f11ac51d3e6be84b51ad6000c05085bb13a234bc289869d07d2311c2b489bb094612a4007817114fa46dc43f87d511ba205436285d70bb2176c3a7875321c529f631185a31af12746289806f1377224443e84530c4647fc6bc451b8a3614647e541ab806606ac04ac057012924b62bb85791a2203c46c8412d8aee15d409645cb8b9612d46d445cb80ce000c6de85cb098a35bc2dd8fb110ce237434e892d0e163df46a7493d8ae615e482b860701f219e424b492d800616ec36482f70f9f00fc131475d8886143a2e5c02d098a35ba2d1c5cf2275164e2bb85790bba176c04dcd0501e2361a033c4c719aa0c7466e806719ca172c132406f8a26474a033c5770aea019c66c86af095a005c50540678c460fa48db8f8710c2406c2618ccc800701bc49e85a30f9e35d404d8cb1005a01bc0338db7096636b409085931f6221844358f87111a1fdc3f284a90006167c69191b70eb9164e03785a30136019c2598dad024236dc3e78d751962164c2ca85c109523704448887d236e47ec6ce4067897e01ba001c09b1962027c12e87cf1aea00b41f2806f0006077c090814701921f1c17b82a900ce370463f85cb213d168e04d8cb100de12cc25f8dad1b6e144c90f8d9c813701bc2ba8579096612fc6d68db7013630b42d1409b80de131c67080030ae615dc0c4809b0836143c3908d53032631fc350c03118bd168e03784c719c2000c2b985770312026c20d850f0e42354c0c98c7f0dc224b411787950aea15e402c80571b120d042018b8b06962d9a04dc06f097e36dc2598dad0eaa367428987551b3a1f3c6ba806f098e338401783f910c222347c38003125a05b42598dad02420f9462885730ad215d4254859f0b461a844dd920108a602a404d8d8909b210bc4508beb048220423aac5750af20fc204dc06f096636b43e78d75098e338401784bf1b6e0fe4430888d024212a42d183e510d624b44dd84050022026c35285950b3e474c69c800318a215a405580a91a461d548f88dc08eab219446a8867116217b42a58549046a1d5443645ed848217b443649bb8aea15e45fc492d8aea15e44968b6a927723ec464492d80de12fc6db84b31b5a15dc2ba8513180522a6088808e8f9f130c037475da43636722f6c7ad0f461922291c0510bbe102a25dc69d0bda3e8a0f1c1110886124a037c1e31aea01bc216c5730af210dc08a849280df078c6ba806f085a36246588577044208a42ba8579087e12f425884c51b6e36b4670820503be12ec6ce8513152a2a5c2018a7c897710fc2ba857908b616a458d406f83c635d40378d9d097a36dc658822104521314670820503be15dc2bc8437150a2a1c5208a7b08063622037ccb118fe00940f18d751b8a000c11082290aea0fa405084bb1b6e10dc25884c51b5a3384102869d0a2604840ef892d14fa12a403788930f9d12ee4dd81e383c612ec7f58d52897737140f1802f19c212d46d6869d005a32c400285c3000606243c485730aee1e542ba8579068a1cac28784c1083636dc1fb8861111a30b425441e39b8a170c1fa80031f62219c46e81e31152127434e893b027204844e886c50d920bfc09f8d53099612ec3a8920b1b8112ee7d88861111a129c43583e50a7e1cbc3a5800302da1f9462885730ad215d42b38203196212ec1208583014a22e428f88f11b3a48743ae44bb8ae615e45fd8c170a022f5c2018d89148212ec0508d9c814b09042c188bb116e1ff445187d7033a148c05280fb019127460018dc511521a742e18fb110c2223449d8121094e04e424e81e307ea15cc37684cb0a7e274417f86c3027e2d4c617c2410f52160c615d04b0e252d4e60c85651515274629f85730aee000c0c487050d3a170c7d88861111a0484253850f0dda05b443388dd10d61fdc7c38c510ad23e8c36582350e5e1e7c4e887130326110c63f49d1837e240447b8851042e231c47380a508d6189c228493b99c222a40f184c11b6e144c6178d9c9153078c6e285c31f62219c46e8861106621ac0018c510aee15a42ba8dad07e63fcc69c88a5096a3382452c69f0fee170c1f282fd1182047c36586c9046a06fc35382e705ca1514290816b114a22a441f884f1022455c02690ec83c737142e18fb110ce237443587f710c220cc1f2800318a215dc2ba81e31b5a0fcc7f98d3904be1a7c2578db7096a338417e88c1023e1b2411a81d705ca203c2a386ca901f15cc2bb85690aea15e46158c2302e6456c90085cd9136203a0f1cdc50b863ec4430888d0d3a12a40908ce103c613046db41e3800637142e18fb110ce237434e8861111a128c254812103c617346e0476d86da3e6a2e6c5c31f622184446869d095204848ff8ce0896f1c1428741e38a7e170c3c887890ae615d432087570ee230d436586c506ca45a2001cc2f1b3a12dc31185cd1aea078c6db893b1b5a144c001876d1b8a1a74254800d000a114c4d9c87907fd000e3118891112621f4433845300060ffa3b6c76d127b3ffc670476d8b9a35d40f18db7127636b46178d9d0a2612dc311802f0242)) (q (ReplayFast.packedGroup 6 0x447c209404f8f8e128440b400f800633440d58cd5005a16f4004800f0af215dc0788cbf062e3ec443185c7009e1d2c0708ce500ce10d462e80491279038643288d510c23e1c4348cd1035616f42bc857701e232fc12d83e9062e188c8f28649102a1ccc092404f99aa00b400185bd1f62218c2e388611f0e21a466881ab0012003c2bc857701e232fc12d80a107d20c5c6208569009e2054228873302e2339403386090c0e1e9c32f80e082e3002466a800f0af215dc66880f1197e096c0018317005a16f47d8886907d220543998171035715dc2bc841b0846104c02c8c5c82e315e42bb8cd101e232fc12d8317005a16f47d8886907d2205434b88611f0e0284228886511aa218c2e381250c92180c30386bf0e0a0a2c6748cc9062a405a092c5790aee33440788cbf062e31042b4867b0cfa0384145828d199231741888fb504c9038643185c710c23dd430486eb1196222423780e101c609da033c28b0355013e01680030b7a3ec443587e5001e02842b985750c4618a422485670a7e15cc2bc81d301922fec600824520e9003e00185790aee33440788cbf062e31042b4843518ba12f4666800f097e33a2007c5bb00920a3401280a108460ff443088631eea3e1c2e3827904ee114c22786090c0e1bbc07186610c521c24872846e801303040018577044208a42b4857900ce002466e8cd51882081467483e9014216ec0078ccd005a3ec4430886b10c63dd47c387e10fca171c18b804f08a616843138629024a33440788435197e3174024842301fa0a343e39021010609e40b787070e161c243ea8198824b33a466e8ccd0b7600b47d888611f0e028406082210452081402784530c46339431486270b42167c22783170f920fa42bb8575083a11a40b88125081a2f9c025844318b904962dd802d1f62218420281250f8d05c624e84ca824b05c42dd802d1f62219c45888dd188215dc2b4857519b20fcc7f98cc3024a06bc37686c905f606aa0d7c4d71142226c40888c903ba15f42a5404f862e16ec0168fb110ce237443087c907d231042bb85690aea144c28c8cd907e63fcc661825f0d3e06bc3838709102e189c22488cb113e11b426984d7083a013c205446d8ae615dc2bc8c210a862a4a18bc5770af217742ed8cbf01e233420d7c69f0d8a1b243ab82fb19ca06ae9058cc882472a3c2a18c1680672a0c2a18bf0801f15dc2ba8579096233642898437001e33446018bf908062f52007c5770af2484a004c4c50b96019c00187910f1212d400783e50b7a00b400480331b2a369434e8fb110c203ec40b825f1a66168c3b88da10eae251207dc5770af217742ed8cff01e235fa019c02d000616f41f284b50aee15a42bc80a1035e31346d981ab0846243407d886110d6218c3e48f751f0e1f843f285c708a6114407e85190066048c6c180f11a02177402491df04ee45ac30486070dde19840b587090a35048e2ed804b08ce048c20641af805a46dc43c8fb0835712d463c81ad024f110c83d4009896a00246ca862323fe36c2091c60901061c1c384918f22b503ee21185bd008a03ec82b8033851e3df46a540098b3e172c033800f005a000c2de85691f62218443587c9111a1f940d78c4b1b4a00cc63a8423035612a400680090246049c18b866301fa11b407d9057051e3df46a4446d911611b207ec02d03ba03f406443178aea15e48f184cf17c106ae2118c4b005a16f47d888630b8e21847ba87c90b2e15dc2b485790e6a145c0d591e31afe03c467f8049051a477c13b916b0c12415c30386ef0cc205ac38480fb01fa3f2a0d5c7350846312c01685bd1f62218444687c90b420f942b481ab0eba127c90083168ebb15cc2bb875d17d2133e2178d7e862f198c62585730ad22f5c2808c170e0e1c2451b88ca8357198c39a802d0b7a3ec443388dd0b3e150436287070e12231c46588b7146e082c2c3403380ce06bc6d28c4b0b96003c01680030b7a3ec443388dd10c222343e4859f0ae615dc03281ad00661cd421a8d7f083a06ac331875d099e13443eb8541062e1b1251bc88908d91f5e2b9856917ae28bc2808c170e161c240cd87d590061e023aec59f0b2e47ca3a9c49f080a1f1a0d5c4351afe148c67f8443035a1e242b985770f2a143c0d5872a886b15dc2bc8434806706b4032802d0b7a3ec443388b111ba21ac3f28861111a15cc2ba8579094612a4006811b02e200cc6118a370482065c22187f90ffa2f8444c88bb083a161c3ba84d8835f172c033800f005a000c2de8fb110c22234311806f035e37242d18d3e8e9f15cc2ba8c0d22d228b2019c5730aee019401981ad062e1b14364875305ee058c0e980c90a96153e06e9130835f167c03385cb001e00b400185bd1f62218444685130952049c251817102363e1c050844f0c46219c45888dd10d61f942b481af006606b42a786c50d921d4c17b816303a603242a580dd048a161c45b87d723fe314a2a7c1ad0ae615dc18bc7050eb906be03385cb001e00b400185bd1f622184446806f0a26188c2ba81af062e108c5ea431798ca168c64141af80ce172c007859f005a000c2de8fb110c2223428984a3095205c405088630b8e219c45888dd10d61f942cb841b035e417c36286090ea6140c28085730aea30cc51d854706c2436403a80c8835f01bc31180030e160c5c0d78d590b46) (ReplayFast.packedGroup 6 0x1774023892d0322025417b85d505fa03ec0c6801304c5063639291e119f903ee2bb85790855011e2ed85dd031a274421180290fb617642c885990b3616742bb85690af2131c18b84bf09660ff42c986a110c2048444684a70952144c28b80fb2436011c0c7818b09b2228440880450f8e028c28d4047860a17742ed84b30d4212fc2c985990322131c18b8121031a274421180290b220ff4430888d0952145c253886b0fc21fdc39087db0bb215cc2b481410a86011c2fb8a3e860b17742ed84b30d4212fc2c985990322131c18b8121031a274421180290b220ff4430888d0952145c253886b0fc21fdc39087db0bb215cc2b481890a0605040e980470bee00ca023c087010608dc02380450b9a13620c8c5f10356176c2ee875d032224b4147818d13a2108c014809505ee16440c985d1097e12cc1fe85930d4221ac09087f70fc205040ef9011240906362ed85dd01be1d740c68191812a17c417f81aa831b130c4964095831a02544e880df8622406204ac191005e176c2ee818d068a1f6c2ec85910b32166c2ce85d50aee15a42bc8095125a1c8419383fd10c221ac44687f70d6203c4392843500861f5c4648cf114c60c1435081210952129c81c81470f8e06fc0b684d9031e24f406f85cc8d6306440178591031a176c2ee8095125a1c8419383fd10c220cc1a285d90b32175467e8807206e1f5c4648d310d620c14179801d0509232601783fd10c22234419811f20720b940c5832b108212cc44f86a109b2129a403c321065a34c408f82e4864f176c2ee818d084603843eb40958bb617740c685d50aee15e4193841b084610443eb8cfd036e00d404a4327832200bc2ed85dd031a17642eb85910b3217542bb857920be1c242fb832719fa10bc2084327805e0ff443388dd0d96417c1a287db0aee15a42bc80f1100e232441f888b1a620c9c181832d155d222e01783fd10c220cc08f82e522ae40e2403c5750e5e0c4455b47db8aee15e462480f118851f5643288d50c9110ae69880f119e106362ee85db0eba10ac531818d0fae064401386a102421f6a350c5770af234040788d82832317c40d5418d8bba176c3ae85910b321e242b985770f2a17c4403888b031a24b4395870b0a1e106c21f905f13a10636445842b0bb61f5418b85dd0eba130c4e88a630bb610d46c18807024231242ec85910b32166c2ce85690d42106c1fe903910c221ac0c8818d111a1fdc25484a7028e13640df88a110224804187893d8ae615e45b484bf0a86164a350c807024217742ed843519fa015c25f8593127a051c0ef86a10e9d24f62c891c8911710ac53185db086a360c3ea8317100e04842ee875d031205143fa88f311162a6c496488b8b2216648dc48078be206ac017900913a110ae2ee85db0eba17541178795067e1f5418b842b19fa201c013903718e5201e2ee85db0eba1f5418b842b19fa08bc3ca833f0baa40dc3ea83170bb617743ae842b1a62047c3eb87db8326176c2ee85910b3247040a289d10fea130c47991b9125910ae2ee85910baa15dc2bc80f1082210d46788c61083610ac08f8193207227423ebc5770af231cc0788c608fab17c4331c1390cc51d762bb85791a8e03c467a474f8aee15e490147359eea1f6a399c0b105491a662bb8579229918ce3f08874835718cc26786330356132601d85a283d3045424b41ab8006198c31984c900121e243ca872b19d2332438585bb062e00ec29f85730aee15d42bc83f119aa0fa48368ce50406034c0588cc1201233340d58c09151e2f6c60b83f7047607a42818861100e28cc314889b02da1a7434c84d68cc713042644633899200242608c8a8c5309742dc9188899306bc2644627863640522e5c5131a9116961ae85a1a21e0662264c4c90012000c3c887890aee15d42bc8c8b062e339466e803b0b72168467487710eae0fc466a83e90c4625144a38c130a2633647f98cc30d3e169446e8f5f1992168e18882628b43002464584cf8076282a264c00923fe41b46454009801247ec26780092436330415484c8899f132400484c1099d15f68899020899f131400185b92436133c1548d211a360f9425a8d1f2036219c46e857d0d3a14622bed21b1ffe34aa28dcd1d01e233b228cc7570d89134e88983fc899f000c26384ce89a30aa468d44cfa4360aa4695870b1efa345a264c00319ca133c2de85bb099235e2267c0030012339425a8db12436349c26784d10aea15e422d861f0b52134c6bc802d23220fac12e88170d5244ec69d44d386364062264c4c91b9113462bb85790bba176c22444cf883629046c6841d098a35e20d5c1ab083a3342250c42311f9127e0e989f088db1774024828d04ed11266c680f11a15077621191b0835f00fc18d8262801f1dbc2b340098012130400741718c660a9a052c2470f6240a2007c00919aa0294007412587be0b6a052c4bd199a00b400185bd083a0ff443185c710ce237443587e501420c5c29f85730aea15e425f84af19d2336434e80a50c061b1433c874b092e159c07c81d301910296666802d0b7a10741fe886b0fca21843e480a107d20c5c62085730ad215d4382870b0e1233240708c5d0096478c206846909a20494281874f0ea6147c28e89411252247c052412597aa24e43a940e18ae615dc22181b70a1d003e668800f11023332033c5770af2)))) (q (q (q (ReplayFast.packedGroup 6 0x191457e48198bba11b440c860698670f6c8e8871294831e3c3c38a40985b388c714841d1c3930ae0e781c90781302603084e3082d0e661cc82f497d70904377816b0f52161c45d87fd107e23ec194819905fa1c425f3c607103209e25f0c6ef02d63f2a5c5c7a90482161a065c1ef0195034e05781ef01a52dae42b883f22c12da6879888496cf12c48a74b53873a0a9a549c23f15252c6e11d8a3a956f100c26c4a9d9ce238c417e8e4a9537091c5494a978406034254ac42108463d02549c7b114fb42847f64a418abe1dc251ec131095928ee6158586946f1bbc3894a018fba23f24f8d04b0b0d19fe33f871311f6238a4e8c8e50cfd26ee43484a0928f02c4067493da386051a39ac029084601242368735010124b6017869f1f8d24a60b690d892431a7c08f82e68e531ca41fe490da38e11b2467c11f086923261f28920915316f48e048a185fe404a41ac2372001203e2dd91b88a3316fc28c407d851201f2403c23b22b91fd611e91028b9b08ec2e644b38a8612ca1f9c5bd07e51fc61e78fc48fb700b47d847d787963f723aec28d23bd1d3e1f2901a8d7700d47bd400b80163422250c5bd09410ca637783288d6301ec1aa914a8d5f018420946a58446086c10246a18bce105202ec05d046517b635c82f48bb308fc0cc45cd8a86160a2cec239048608fc4a4459b915e22422c9c6730b69147e32287a10d09146e05d852b08c1145e05882a6896f1e1c3c78770896706fc25244a784760792252c23b03cd127e3d491488893369490d8d2a886b1a7c172442b8f52090441a915a87e7107483143ed8aee15d41f643ef8aee2a1a1f6c54318050cb62bb85750d5e12b218cc11b0959078e2b9857903c50c162e8831d04c909a644c88f683af174418c8264815300c40544141862a3e02054c0571151002e2f881ab00de0c1467d841d0be205042de83fd10ce237443587f703ae34040548d05097e34440058d0b04d20bfc9058cf484d31a742b985751f46127c365400b83ae3404037830519f610742f881410b7a0ff4430888d04d202a468284bf1a221a74254832d19fe147428f84a710ca23543e48c4307ce011c31188170016233c31185730ad224e44a085030bda24a2196c06f07ce011c90d91fb19da18a468540a980de0c1467d841d0be205042de83fd10c222347c381d71a0209a462185750af202a467f921b23f60fc46768d0b0552323a054c5730ad215d42bc8513094a30342548bf917aa167c35285030a02114c5168c11015209043d4886c860b04e41108229098612f4682842d086e323c10281df1a0a34443c887890ae615e42488691242a342a0ebc1d7096233ea0ebc305083601bc1f385f10b7a05041fe886711ba21ac3fb8861106615dc2ba83f31fe633c412f849d04d2310c2b484af0966341468882fd0d3e075a182c06f0be212c467d85bd028210742588cfb0aee15d41f98ff319e209a42b984b31a220bf434f903920be062425b42698aee15d4090811f1a02483467841918dc22d520a0c02f035503ee013919280df01bc2dd892d0b7a130c21a406f864e1f5c2f881ab00de03ec0c980df0eb903ee037901900de12c435083ed028224b40c885f103560c1419387d7004e0bdc0a287f10fea20cc44688f3094e1b24385875d060603ec172817308550506261806f82821a8425981410d4215e42bb806f01e210d41f283270fae243443388dd10d6218421185f10356009c2cd84af1a09050621a83270fae17c40d58305028203ec134859d125909a625f85d1086a0f9419387d7121a15e42bb806f01e2218c2e3886b0fee108c2f881ab004e15cc68285170b260624134414182820c3c8854141893a17c40d58139125a05042654269885e143a0a0c3270fae17c40d5814103261d74181806f07de06442bc857701e210d41f2890d10c2011c90584490c5209a467685651401050603783ef032210d41f283270fae243443587f7084617c40d58305004e40e40a082f705fe074c3ae826924161122134c5790aee01bc078843507ca0c9c3eb890d10c2011c3148a3d19d901be21a83e5064e1f5c486886711ba21ac43084230be206ac1828027008e33f4037892d0b36361c25786a10d3a167407d851b20720bdc17f875d065a482c13484490c520af468e451b99fa0c9c3eb85f1035606240c9875d0606146a2cec3e5121a2184446883308460bf48e09039031610aa2cdc92d0fee20cc21a83e5060a04e43ed85770ad215d429f84cb07e612747f9819101f6097c17e81d79182417c81c86cb05ca075c0ed88a50a8e203a037ccfd086a0f9419387d7121a218c2e3886b0fee218421185f10356009c02385d109661a8425f85171b0e164c0c9875d063209ac00a806f03120e1c19680fa80df22342ba857904be1aa403788171afe187c2314593860a40e40a082f703be40443a7451b87be484228bc3270fae108c02387050e424084147875c889315dc2bc8448886b15dc2bc89ba88571aa417284a722c21bc483043058242047c18286a10d7603ea193c443022e2a7218bc31d22ed0c162bb85750236048425686a0832315dc2ba869d0d3e1a847f980fa812b00d413340478be217542ee85db008e1f5c80781ab0bba176c02387d7012a0bdc2ea909f22ee16ac49682ff05fa1d7407d8cfd031b0cb4179801d23c1011e2f881ab0bb6) (ReplayFast.packedGroup 6 0x47063d687a3179d433e2ff868280fb009c03e479b8f521e6a814c23d20512f1e3d38bc69a670d646994ce58cce433a2aec73d0ab931063808ce490db17bc620404f87d6013a415c57110d91d4e1f3875287970f2c415433587a60cd20b3c16b02cd437633b866f05a93b2e76591c121ba2ef28e0c34f06d22e2286ec35716e53ed686e8d1a96e33ed48e0835706d22dc28e0cb81069e2eba350c4770d4144ee89d91c923822ef28e4c36906da28428e3c7a90b05470e3248faf07ed47061b38a32a373068c11951b1833a200640083d6a24b015c8924a41822e29028c7c549231322bc4325143817614c40e850f383be051c00680c894831a2c52050c386d228fa844c239218517a62f48280a0ff2ddc1aa8a149fff1eb483f86849f6b2b545768353158117862f08ac78b92185a520c3b52286290416a8677092204543c98311076a2b1c87991891ffe42247da918f236246dc1548ded9bf60a2c6f651b79bb60a2c6e651b1851e0a2475982a91c7945de4e58ad706a22b0a7ffc311076a462487991431ffe14fc5638115091642248bb8fb52327464c8d1cdd3055237ca8c9d19305523ab41468edca32738e41468e58a31f44ec85f8ecb95f62b5c1a98ac2958f450c18883b505aa0ee415990f3201203e424590891f6a1cd45638df19d96389c1458df09d970a3c1448eca8e6b38547628f1f0e6a3ce27dac5c91f6942262209088a3130b0416a517795ae029457b505fa0be42aa8aecdd308463942861d05f07ad2b1e32c8793158e430c59f90bf22ba2b74562835316154576123915c958f2c3c56f8ac706d642fc4ea515d8476292a8acc07b0339375e6eb841d1bb53d46211841f1ea1453630085ff1485417e845905e9a1b02ac68651438b9e19d2861d0c3211a294a861d08d21862b723e9c0510fa544ee4e58afb06d62b5a892c5e905051cd61468734a23f1a7436544a584761292889c369174d2b1e5638b0ea2232e9c1b38a1ca2072b5454d8ae8a1e70b141da82d4a1cb18042ff8c1a8fbb23f401487dca1c700bc7e34f4d8b8240e259fcb3f1e993ffe3c787871ffd43763d6907c9c3b0d6470e50138f5a090486e4f4da0263d32870c29b1605434e68d85fb20f942862fd8686a13f06fc2a184a6856f0a6c15b5093883e399a846c7ad21b942263c3879320d31b6c39550618f5e1a0484590aaa0bf1ebc342505597360a6c5934feb8a7612b259fd013047e08e44de49f1a24e2cfc876484f8dda3faa421c7a913e2127a3c0c3c70dde0d3416f87811086213c194820f072515662ac8770a09707248544137826e453a13cc05104f13d9e7b390ec8f371eac3cd50378d861e7c121835f120a47448a45029847e08d44ad4a3b8f521bb451d45558aaa1dc2812ce17083e3c820aac155206533b60288cec99ff00c40484bcb848a312a3cdc79f17950e663cd87990f260d0c1198cff07313d062a38f409007200c4754cff8f361e640978cfea0431ebc1ed501f8a862eda192c16b064932fe09f8cbea037179c20c4bc78f521eac5e350178f5630ca3efc3650fbd404e123823b048226d2807c01f05e9400e2f384109e9b285411a8a748b4305b42d04f458c6a117a682cf4d083e3d12442c40308de2214441889b116e485c55b40af815e02b411944d98dda100c68284d889af127426b46378c6e0a92800c0b904653ffe18e87709ecf3d9c8b84ff3803610527f5d0030b0d2d762a08b5c8e231b0c3d48710900f151c84688069fcf18dc1514fdd913e216a7e5c6ed02da468c3894fc5a0d216027dec23907b538760b586ef1c3920de1ae8b6283030cfc19e8181050509ce1b591430d8609ca3efc79f04763ef20b1c7df106d00e601c816294831b945204cbf846a160c45d88b90ffa201465f81989f7b151c36187118e22160a7dac5e10c2919d631686508b2719d42c94d53847a354a2d0c23f027e16827d1c353146d3e6e39b81c10a413e6637687129ebf07241024b1b8476256a478c7a916351c4645d88b911f623c4388877b2049129625285808d6305ac3584d7f81c605cc6bf4c5182da31427a7c73107213d06888917095270dac5494d7f88061bc46bf4e698a1e12ac8a74e23837a2f822aec55d2165354e03b8d529c3b468c3884dad8ada36b26e2c7a90b0d03de00f801d01ed37061748fa89b6f06141a14db182e6135a6d6c3c922b1368682a85829b3b0ddc3954d95848208f44b844a59fce1292319c633010136261d583b505e935fe870846e9aeb1dd455b4d5382da348c7de819c99fb05ac1ac8cfd146d19fe3d3867e9a7305ac86c4d2382da348a699c16b0651349e11d90929a47100c68fc6ed09b1346e3d685869a2f05ac0cc4d0b846a42240cc4d09907e0caa682c21308dd340637783590e2533fe099823299fb3e640ce4cf58f5a4362678c4ab0a1d33b62ef840e99cb06141a04ce18ffa1fd266ace6f1cc610747344cc39c4e3d1c20f8f4e998304cc1cc419f837e20348924195827e06520cdc19f0412066a65fc20f03c90bc61ba82f09963408488983f6991f28745d3836b17b5322e28784af09d12b1e56f8353158d31fe1b68a1698c3017c1424c5f9dba37cc2118ed698a73ce470a84231e3d314611f90d2819702bc0654c4d86223e5a625c7a9147531263228bbe988f19145ee4c43839e0e92620c06305051f763ee8086986b)) (q (ReplayFast.packedGroup 6 0x9e2082c2450209285e3d681bf027e285a87dc0c722691db63d385fd0ed9434e32f908c9f1707f42654f5f9e66108c7084f3f88423cfa6d0c0f51f15060637b833d0b5a0602615c24922812de61248f5e96d311c48f543a198560e848034b3d96d2339250bc23b0a863682502c547047641d2297c52f099527d61ae834b157d18b6316862f0f391b5e50289f506a20d2c5a646cf8d9e1b5c2da49f593ea0d1c50b4a05967a28141ae8b78a0fb170c2de8f3aa03716f42ee8728a00319bc80d4ff786ae2cd2770c5ff0f5a48126e2c2451b8939ae0bc8c609b6f1c046db457d884615f42504e2384a6477a690cf3d1a4239726dec5c91fed36ee23886ae9b5311c47ad4d99817a18f41524d878d26186a6bfc5e51eed341e00980151a0e10526b8c243018e434a6b7c6ed227134ce0b591ab1a6504de09b8fa8886b1b643b842759066096c34f811f102e1f1c13a84348df315dc37c464d8b5619326afc38b1f51353e34e81212319042616182828207040c1058108810f1e9c42b885911f62394043871290230f240b588109a83037487d482d904e20b269bc5bd0846415a690c2a91dc1337615080b5200132b61b78c4098ff1eb483e91f298fb31f45b1836d156931f61b0836515f520de63e8837146531f61af836b13dd31b611f910e8d5304a43544c558f2644941a04c4f8e1639aa521c645181d24e62e085bd0b863d5a3c5c5c50f16193248ec36918fd1f2e521836717991e2e2d785a90c29184e2d785a90c25100637b833e808301042e984008eab1f2c13b4709879a0f4c3c587551a820f443cb8709060a1cac765475586220f441e683810706062438289db07a60f3416982d5013209947cb8263202a35c42d385b718da31540098487091a0a3448e84151abd1c2634982d48d4f17743034699847e090c4a9431f8cce35fa172c03f1ef5026e8048d6f063e000c04d92610d3231f204dc09b18fa40246b7831f000616f40d5802f07fa218466e8d99006a011c1f283051b7a49648178dbb0c46205c2218938813740246b7831f000616f40d5802f07fa21846d483e501360b946cc921b0eaa348465682e784ba027c3e342e5a01235bc18f80030b7a06ac01783fd060a21ac3fb90091ade0c7c0d586631b7a0b94460925c85cb36f418f81ab0136402433182e505fa4972172cdbd24b2219c46e886110661f2418f81ab1b52000c02390091ade16f43318c4f0ae615dc2b490390d921b2c0c482350e0a1c2428784cb085e298c6c38d370816119c23486a705ca388c173431f863e026266ed21b0eaa348465691fb055236ea18fd0091ade498c17b85730aee3f646568d4f19ba0c7c6de85c324b21f6c43388dd0d921c14220926582b6143a6a7c2f71b520c746de85c324b23e94430886b10ce20cc3fb88dd028a1b2418383111a6e353c1ac8434a4c717248048d6f005a3f5c65647d384b61f4a0f4c5730af207a234cc41b083a1a646c3409b8aee15e4024804b0135498620d85770af2108c20f8003101a361a92fc6930005497669b8a630995496e3ed905d223d36a6090811f1b51496634f869d1b5334dc5318da889531a742544fdb8eb21df434046dda3e63f6c81046d18dba1b442da480d8bc610423adc80d0eb514f6112853ca197073c86547418e821d0c2da52578956303292ac5c30fb541de2e19076a4a70af443652519162152a927c4ab17f149362578db8a49700b4227887907f949262ae8c0ca48f15c42b680ab0c561152407c2ff101d49163448516a46b48e491a923ca487128c6b452418166033a464c4070f922322227c5710ada113a91fcca7096a322283bc3fd20ee128e34e856d0ade128a2cdc56d0ade1a7491e859b094548f62b6856b247948ee2b6856f0d3a48ec1ff523d8eae152291dd077094548e62b8856d0c461132203c5710ade101a227c0a1089d48de0ef854aa46b3e1c45552339fb232da354c6a905c948c63118452a25f009404041dd8bba012443081dd1eea44ba0a1c0e3028548be01a8057012548b61378a370526208c481522987a21bdc3ce476d847a01d43b651e9817a47a27adc06324513b8e37a872a850f3d6c1434df59dc63b9c2108df492cf259c03b89c2a45727b403a8978a45317bc20a494b80f601e44a5512b873e44aa35bca4d00ea26da359c6b70d661e72913c3110131487e2f28284a43b08d411b89508d5b28744ca807515c91aae35686ab0f39079e11b80c703cd42c612190b0a42f05440af80eca0f3038c83c512d87b6084c42b87fd2259429612190a4a42b191479c5211848601d4852d0a5020d347e0b68d1ea40b421c7ef512d847a44b267ac07b19e9480e3dc837b20d147ce3d69162a1fb1ecc3b8470d8f4e458c45d88bd11f6239438680878efe1a1a042c08700020212812c5eb0f393ca68128f28a1d3054c0a583d301da08cc0e290e8a143409c16443dd84860f7215dc7a72141050e33390fd02860aea8e8c65f0f4e17ec34388e311d2226c8e851f1a14a04128efc1790371474644484d8a27317ec3894551a3121542869d0b9021122762d3889ca1570164049419f846e031c0cf4a7d8db21caa308c7a721a5183e3d5824714f90356308860f01a9052614d87af0cc2052415c820b042244e20a4c82d1fd2211c4298395040e42aa0a1c889106100160a48005028547261b3834f1405) (ReplayFast.packedGroup 6 0x16943d38c170db241ba2d2c573145e169411a85770ae630140b68575181a06fc60a81991a161ffc93c80088b4b15cc1b08af6886b076c0e9929f251a023409c853f0f221e242ba8db10a8608ec6078a2d0cbe1eb43c08d1b118621748568bb7076a4a441b2908d1822190421a41db811a04e42b9857503b6210c49d901d02ae27dc3d8820d0b4a058494945a59eb205b42ba85a5177e29f61ae8a9a8b4b09042a085a5176d27de32981390ae615e45fd8bb91ff228bc32f823f20c207f42f88009196924ee04684c70a7e02343c8878923fe1dc2439c573145e08fc2bb8c0502da1ebc2d2484f8be2190483048438ae6210c0468139076e194c7fc815f03fa32d47bd8008908715d42bc884f10862fe42a083b71801213e2b98575076e4072421c843011a04e42ba865f0f5a0edc7ac820d02c209049498781211a0d8461a484382ae02323c0c16d22cd08364fb8a2c83b7023409c928d07de2a340ed89b90a0a2a3c54691d10a0629ea0edc57315161eb41f7816d22ce076c0f4d0a314e5076e2b98a8b0f5a09042c388bd11ca0d14946865f253e1e243ca83b525220d944398a8f0be229f2046c53f0f221e24110822903d20814946929f23f2076c546865f0f5a08343b88641011a404c4dc408d8f224a7c3c4853f251a197c3d6820d0ee219042ba8a891b6215a4046905f14e60eac53783c70e6e14144278a8e811b15d45448db1253e4a342b4820b048a091c4af8a73076a0eac9488a6f0e6e023428ac505151d02363768781110a29ac53d808d1c4508362ba8a891b624a7c2b486bd0dca1b649488a8f0dda4a5c8a9884322921454106893aa52f0d8c52742f184820d9442141db8a7e08a411081e9040a47e42ba929f253615cc2bc85430922076c3729291027e140c51641db8a7e08a411081e9040a4a342ba91f90a86303c32f929b03be076c94f87910f121dc465c8641251e417c5db83b507564a4417e813f05fe324451682f1192d47e629f8229044207a4102929f25364a342b985750af2303460a8a8b0cbe076c0ef92970c8247e43b58ca51972144c6548a6319220bf45af83b520be2ee294bd29b0a7e08a411081e9040a15cc5458c15253e1e443c487710dca1b649488c17027e28bc94b80030bf6140c5eb52978a7e08a41108205252e4a7e2b98575253b4a7460c8c0d0a8a2a2a94ed29515221504544529b835615cc2bc844109214a660d587910f121dc494bc6e5013134ee69d82fd1b914a562a1854718254a4e2b9857516bb2d745b252918ae615d4912528f8b6616ac328528d8ae615d42bc8bf917f6150c542528b895a35aa944c049009601ba943c013237946e66b58a631a5d36c61f683ee85eb0d041a1837105e9040611e81008a5f14a429746f18f46436a36fc6f11b61023e00a801b0172023c0d891b88da71b7c36985b4a26703bc07991329037460c147881aa50b0bfc0c98d4ea04b170c3ab87d107fd2d765ae8b5e85730ae43be90e69f1b031c7c648738f5a1a1a02ec06100b9067e2a2819e8f0f031c86241c383860812306c0f30041102e439840a8c171e4c3c3872a820303740b68077105204022c8c60d0b22182a367c5e72049006600c86ce8da30064368474180321d0290bc019242d070e00c81c281ab006406a50e9803243a22c9c0190b25039600c80e485d700641755133803244ca7fdc0191ff53dbe00c8f6e82ff00640bf4021803200822dac0190b694a0e2198616a4d717f404351b1847e46c2478c60111e10fe601683f8a357089c8d54f4184763d02403c23b100d4706377926a9adf1e9c6b74ee184823b820eec28903b9156639e85588dbb091c36e50b181ba42c22d0c7ab0b410bb60e582ec9c470dd47114699848e1a623d8c7b123814a06058912a81db006407648a58ada22925f0c3c917c143ce01590f29e831e8c7a0416784be059a2d0c36b0b4109ce3d28272a2a71ea48a94fa38f563e8a5f5c36517d549fe2e08648a4fb1e8c2c3527991ca49e293dc5fd0d0d49e62f8868687bb1e941ee521181ba4292844c0dd1095419e12190209f33197c8444ab786ce4842484c13f00ea066a450c7a10c8a1d623fdc7fb0ffe20140c1906690971eac85246818536198448486809053100c441889908de1dfc55b42ed85da0e92157c2af1052212a3eac02f0b862282134cf9904d2347a38ec2bd05a91c5638a871d0f39165e2cb87d498ab19c462a4b25805e048459283fc8fa7177c3e95277847608e411b8990991706143808c8aa4eb0b441c452738b3a0f5a84ac7af212949c62e183fca4df1eb48b34f1788423c5a936ce0d083a384a792c41f08463c92834c7b320d13bb62118eec9f0b1bdc1a04a0180522802712c89f22b501fe025807e9c3f08fc810481b9f0a206a70cce191c3e1074712509f827e427a824c24520923712935c60106ae2f2a806c5bd07e6176c80652698aca132a933c16d0bb1498e1b0836d16c5498614d89f082031f9c08040eb8922126c075847aa4bb1e94852525988063392902c7ad0cbe232c45f85cca3f71e941ec51eb847206fc0f25105818e44128d5c2290f39463634882daa2831bdc19e48799f0e21843ed440590f24792094c12907f221847c3888d0f8e11442029178900f1e8c403513988ca343289ac5c111f928065008082a24b08fc1b39020a21f144c67542798bbe))) (q (q (ReplayFast.packedGroup 6 0xbdc32590191afa3e5c0388c868f030024260809a8c97002425f809a8b970bf482d4525851e009c04180fb110913566ae84d519d1144e382812288d73e944308833023e11aa26dcc871b92107c0c98f4c89ab064c643446b8d3e233c2e18fa5025a219c1ac917488d311a4017802918b911a6666802718e1119e220861a886b320c63182a918b110b61a58b7687e30fc41b0835b141d0fc64e4835d15a90fb61db82da878b1a3430b432d8bca185a185cdbd0cc50c26910846285e3108420e8c70806700cc5f642298aee15e4219880c84431a7c81241e38bf617fc52b41dda30a0e0a0edc5bd005e3ec2096cfa5005e476a091c4410a1d0406347878a811b16ac256407183ba1282033c65f0f5a42647f28684801314fc3c8822f0f1215cc3ca8575011a01c4606812316be002424e8a6303b60ebc1dc83b50dca0bc45cd8a8b17721dc40338345025a0cfc60b8b850a0a0d445174067847215cc2ba8c0d0e6e0f1c3c487950202305c1f685730aea30342bc8bfb0aee30142b4837d145e05b403383d6820308e42b98575181a1cdc1e3857917f615dc60285690dda1eac8e6885b10a6214442288c70a4a44f42358b270f0e04020edc0710ae6048c5af800914c612742ba8c0d0af22fec2bb8c050a7e08841148569253e30640b083b3075a1cbc1028bb917361e940e081db145e141460b86ed025a078c1b88b8523f605cc42b885b10a6226c428917309b6119c292412d845e15cc3ca834506a604b20edc3c50ae615d4606872f0af22fec2bb8c05045e15a43ca816d047e019c482834506a204b619f8b8480cf215c42d889b10a2085c26a84690a4900260ed80710ae6048c5af8575181a15dc602808d0a7e1e4411787890f2a0bc41dc83b515162ee4372877100ce04e40ad831306120024517833f02da342c1a88b8480cf15cc03881db0f121e4429f812316be0ee43728771011a192c54584cb025a0c2c2b9857917f615dc6028bd700ce100c66881df19410c2e2b9807102462d7c0ed853f0dca09ae21b84ca83b701c42b9812316be15d4606853f045e088411487950af24a7c0b083b3040a2ee41f8812d06161b8418a8c17067e2e141a985cb1a9504b621684ca82470bdc29f81db024640642658ff50b92198a091c1230f121e4429f81db0ee24a7c17b8221045209ac1028ff50b5604b2135c5770aea40442d591c50959076e17b853f227e048c17b85730aea01c46068579253e2a2c371902304d6076c00a801708ba0cb465285131951076e29f81df2531048e091929f05ee076a178c1bf03822a2c1d88b9a8247023432582f704c9040616789a480131a3c004407180e24a7c2ba808d1b62048c21a8101252214fc3c087910f1215d417886910ee10bc635e86d905e230423c0c57500e2023494f8db1024610d4080929114fa12ec0b6853f0f221e242a182d10d22257c527877100ea0d8436c9145151d04060388575024610d494f83b50976040454d44bba03e29ca21aca1b137104062ba836715ea150c5274071824615d40388101041a10d494983b310860d9c2d244358aea0d842d2410180e2048c1db83b90202082e41b8bbd14220d945a441018a7e01c41a2808d0f221e243ca86d907da1dc2038c071077215d41d9820a80e3048c046853f044208a42ba8579086a3d6410687810a8230040388bdd09762a6c09c8843040a030408082d1135101c621a857500e214044274781886a15d4091820d00e2213c7ac816d18261e042808bd48f031e8c86c807b15e912ee600824102da06643fc889917ba35d43c0443580e214fc3c88789076e2a6c5de86d921f21dc21f6c68f0e55082e54d884280e301c42ba85a5076e078654d8ad680e301c41d981db8a7e082a038c53f0246076c10582f7048e1ea40e98221045215d40b083b9040a3d6410680c118a2420c376807110ae215480b87fd113623ec41385f924ce456c24f82b10eae12ea0edc53f0aea210c1dc820a8247023409184350ffe140c2828a9b15ae2ef45d3860124bd048e0ed877703c202342b98575251a2a2452785050cce048c52d83ed11e20b3453948f19fda216c45f9163059e257a1f6c3ed06d229ca442c04900dd082e110822901324054331820483b7076c3ff84350aee15e4281850515362ed45d98ad7174e2ef430087a90dda28ec1058884821f043c439c031237a024a427cf71183d210e5db8541177d1ffe29f822902ae42a41ef81e28b4b2bf42a08af483c708bc11081e289b3006c0494435868a14fc11782210452055c85481e383c606e20edc1e10a0a2a3c0ed83ed14e60fbe1b48a4e87db4a7c1da92972521076e0f083ef253e141454786ed0f5215d45448a9b14e60ed494881db075629bc6d68a6b1f2e388a0f0c5750a8607845db83ed0a0a30421f6c57515360da457a41e18aea150c0e983ed252a0ed4282929118222bd4376836311e210d20edc15904c502362ba81db03a64a3404681e11b62150c607865f047615d42828c111a3622ec45b889b1106136421ac50317a907862b98c150a0a305c0f080030bfa2bda0f0c5050a06186a046c1db03a64a7c946808d027214fc3c887890ae615d421a8c0d182a28bc0df865f046a16945dc90ad10e6216c5af880b0dca07843b8884f001116962b9843503b6074c9468c150cbe4a7c04681390a7e1e443c483b52522) (ReplayFast.packedGroup 6 0x11a4938886711ba1b2c3a58cc9024221ac3fb804680ff3574007800901361e242b985770f2a12bc260850f1a96332425e87050e561a746a2822921c6107c6a3400380de192c005800f0012026c3c4879500fe12f425784c108d204a4001872b0a0217241148123051205146be8db319d2364468881210b5a0f1426d41458e0a003c0a28ccd19b2334434e841f1f8d051614487950f121cac2e48705001e051467d8d6b0b5a353c30b85bf0d1e35e20a2c00f0b861f549428d831a6a107c18389ec8247192c3ca800b0f12000c39582290a021c1409480090136130425e8469095e01bc00785770af2273c4e689c90ffe100c6688d831ac6170c6a740038252002404d84bd00fe01bc32585730aee143c20d8123000606ac147852513ae1f84385886b094235f2091c57300de15dc09141298012026c26084bd08d212bc03f806f0c96002c00785730aee064c26a81ab199a3364114869d19a2107c2898fc680ff192c00587890f2a321c09480030e56198c385864b190e01bc004809b0ae615dc25e84af0a1e11a463c841b0d3a01fa094c009013615e4220869323cd0386183809880df002c004809b098240ea005c30b2416002c3258311203211a46bc9227000616e4264800b035615dc2ba85790622406464e8d7d2412168c2d385a90b56004c00a801708c6359c0508623251615e42bb84191ac60fac090869d0fa633ec14182bd09a1002e264800a808f1e040a3400ba44e000c2de81ab001e002404d84bf095e002c62c920f197232a4211903903120c44070400ba44e482c001812910d61fdc03784472436489c001920b07ca002404d84bf095e04a443080472512219c46e886b0fee16f40d5802f0016003c090814705ce074c2248311223e0f7c3a583c2808f011c6438c791906318c34e8628825312843a78c8280df489c0d580032416002404d84bf0016048418885bd005e0f94023800f0aee15e40a38145046a07540948c87187e320c63a869d0e9e188c92d8861102e1d443a6825b126601bc498412986221284017812107ca4a2443082e7001e05140c4814703a6002404d84bf01c2369469580a107be1f1c51c825f1a7d0386211800f0d3a0384871400b8622002404d84af097e489c00181ab001e36cc63c84a110c23dd441983df2412168c0ee85a700260c843ae88cf0016478469a406f905601ba070c7051f01037e00b826680ff003c6388fc7190d003e17b90b50a3a4824007851d0b4e1c9400985a2801f147462683f30b4e01fc004809b001e080c28e880d0c9604a42d1801301be47841418d3b19220af41548d1281bf1724001851d0b5615d42bb85a3002e12b413c85790b520054231830b08d2002c12d80df051a038417884231ac503862e4800b0a3a203409085790aea16a42d1801508c616dc32580e1045d037e06f851d101a192c6438c73190631c463a869d0c464032117c51d0b46005c1ef85c90006011c2d585b705ee1e64118822f0f2a182430387050cf20e2c1c182d505ea0d0c1cb82c881c3233446987c9111a21a41fe8d631afa359c7e680e1095109e613c8d8287e7482428e40df87ca0f9c6b1400fa446003a03fc0df0a39003e007851d02520bdc1ef92090b4640542d380130e4a34c46c68ca114720aa468e400f8a3a003c9138002801f003c1f985bb00fd0fce3258dc90252192c69f851d05ee0f7c51c90151a560aa465c407f8a3a01fc6268279825210d421082f70a3a203401385f10aee15d480c91b907e6218443588631eea1f842e38279001648242d185a70b56004c00b91e1095a34d213cc28d04f2466c8bd83210ad110d62bb857518ca483463c407f80fe10d4382851d05ee3eca21ac4350a3a0c2c03f8437088611a420d869d05ee011c09486c511e623bc43485c724e218246978c71051a0f7c28185011eba33ea21ac00923ba026a070c7c904b6148c225875280ff1a7428e880d0e0e0fcc20e886b10ce1f8446e807f0d8a1d2c324407f8a3a203401787050ae615dc28781890a3a0384004809b0aea15e48b791e70ace03e43b792090b46045416785a9002a0a9403f84348e0f0bdc28e81290012026c2b985750af201048b785671a5e1dbc6bc83df022a28e42688c9c8c93147417b902c8ad3062438283868a3b1fe417b82650c961e543c4872b0f1635740948d2d0fb6002404d876f1ab21d2c2d480030aea15dc9068d4b0356174c6a28815024216ec023869d07d631142b985690aea15e422d8d490c463e944308865111a205c46a84a9127e24ac4a189410c9214743839204902b00242b2809a8fb716a4004809b0b9e174c41b82030f16325c6a28d590c96357400185bb008e1e543c4872b0aea15dc0948d2d241a352c34e83eb0af2116c6a487db0c4621a440a89450d86250a41bc5750012026c2b985668f03074c2b341298f020bf43c581290c963572094cc4d0f02075c17e8c87004e489c00182fd05ba097c17b85770aea15e480c9015241635f465c8d3b07ca108c90485a30b4e16a42d58013002a005c23184ad083236946d98d910142188c09447818f161e04664880da44e06aa007c009013615cc2ba800e8fff321c6be841f1b211e2e3c587f985ee02623c8c01305051e2e17b80030cc606ac17f878b060a01bc80c8d7d083a0fcc43587e11f2e0d1426a8525190d1e2e0d582ff0006)) (q (ReplayFast.packedGroup 6 0x1d5c8e1448d84de2df2243c6390e91105631d82a287473c7c72882a91dad0c7e5ed911315c90c3e5af80a516910b4631d809a859f430c50a4047822a0e8c1678693008e0c7c37b87bb091e1234243811705a21a2c1189009061e099413185a70ba2004c3958415068a23ba187c3730aee0c3c1b986e103010e8e18f80470f760b3c34587bf04610c7e08a831f008e123c24682d1112e1414818431f8d26045c8048487091a123c02387bb059e0434168868b02320c7c31684ef12090c7e8048f9123323eac1e7830506360c441d783ad1dc61e64344883686070a84383832682f7000c2b9807e808f123c2468487022a0b3c08b869305a21a2c34a81192012011c0bd826504c63eac2d38013007e1054141862d0606477c186c345112d0c0e1c5864a82f704640868117022a05ec186881f06050c367be830d1f524992181d13b112d05ee804817b030a1c0418f862d1eb60d041818db6863f0e8c8cc417b8636207c287404785a21a4c247848d090e011c18f817b06220e0a48fd1d91a0e099a482c411082623c62d391ac82f7402408b811502f6099413185a7002610543168b71112d05ee8048117022a3b2c18d905102f61abc477c8970c5b1be431682a90c910c7e023900905a21a4c08b8115091e123493a831e91cf0c1c40343d188b6465c22e431f920e228c44b83d10c1237cc1548e14808f0b44167848f091a121c0238fab233213c47658897063e2a6c5de8ad716e62c641d786010f3648b2023c2cf090e402408c869505a21a4c08b848f091a241c93a88a3112e0f447058e13083a011c70643d1912e01ec5198a2f0c1e28421d1c3d1030a1c0403f83a30135233e56a90a315d1231e57b88c1a1462b5a02ec05d16c60da47fb489997ae2f7453d854717ae41045d340478f7e22641e7843511320e7402348a393962bdc57d8a9315ad0cfe1838311067d226615182a10b5e3fca32ac7610c5e195218fcb85180a2c9c18f8bfa912f2e9c54d8bd68ea70db41ac89688e6702e45a946058ea6266a143c0c70c0908b61438732843f087c11681b8910b02e415343c58b8a0f1242ac5c50ca1213e3d3871290871ea43cf8c38906f01bc265482b816611ea40dcf83122d18fe3c6863e902b3c7c70a841f1e4d1ae635c8326878b0f14327480d826212b23dfc63b0f7d18fe31f86fe900f1d1c62147698ed2143a383c01b0e0d1ffe00980ce8ff33ea485747bf873e0a8a388cb4914222ef4120871088931efc22447f18006105a3efc05f04fd1f6e12582048e4f1d8c39347d586e61b4c39547d39396293c09f8ab48df31be46eb842321251e761da83ab04c6099400a84b8870f0c441c34799877e159c25790ca8f2b1bdc1b990688ba71ecc11840cd84c6099400985d28073033401c478b949e27c4568478983560a1237ec23b046e25c237cce5f1cc210846ea43318662026a216cb4b085a28522dac6f90dfa16d23c0c54714c11d4e3a989788ed3137c265475b8076251a3a9c95d1342253c3ef899e8e8b2eac03b8a148e670bc426540198032182a397c70b10351c562d787148e5339943858e608e4f1da404d458b83f6162c12c47258e4a3a646f3841f1d391c963928423083a3792392cde308423a5a37fc6ff0df616d238cc63901351c562d987028e0f007c0c346cf89ca143a362c39d077505c61ce80b902e11ae61ce807e8d671d843b3809a8d571c6c393809a8d1f1ccc2d48fd68cc7138404d44a79ba6394420f8e5280c30184253464b9882143a324ccc3152a386c20e8e208c5b37d43168eed1bed18b620e841f1bf506a632a87390b6906860d081a900fd18268ae8e588c0b06f440345ed8dee1caa2e9c5a70509172e0638a728af313bc85745778f1a1e0c39541f183f207c403f457584923dfa2b9c4e3082515a62de87288a7b06940d9807e822702bc067410b8226042c03f4525837e1cbc3ad45238496071c102422984520bca290c3a3054d147639e81d08397072c03f41cd9df6047c74741cb839a072c01044e78b321afc30244a789ce443222bc21d21a90ade1e8817900fd059e33082b682ab0944074807e827b115c3a1853d08f504ee1b88154809b1cdc11d91c7116e228c47383e9037e148445c8805108a22ec41f83c70f5212cc2538395072647d489480a1027a04ec0b39179123e225c026883922ae1aa2289c0ed0591136e15e8d9881e311c4078405f80be016c03f44d58b7646a2041c04b051e1084041443b8ba610ea268c5bb1ee5020e0c98027010512a62e1906288d30bf446744639182402c938444b817201fa224c6f71b39065611c835d03290d4e6238bd880bb3d945578b6306a62ac2001c00300b910d600186ce811f000c04743f380061c521e2c0030c590d0e0018c2a866b000c7c941b5800606d2193c00319b90c2e00185ec85eb000c87440af800602ba178c0030d650a1e00186aa84f3000c143423380063fc2118c003245108be00187f08453000c35c4131800604c20eec003066906ae0019034828b000c38c414380063fea094c0030e89048e0018f948137000c3ce407f800608ca037c0030d6628f2023c00300ba1052007c26f0285000e193800280130484096400380060024257809a8017170c2e540038016000c6a58009013615d42b9800f0c96002c0018d5d0d3a12f46a285c300de31ac03f841b0982) (ReplayFast.packedGroup 6 0x2d3c54789a7183e44741208f8c999b2bc44b78af7149e43ec57e4ae1874606bc5f68bc907fa218c2e38ae1199a334665c82a91969333624682a913e92b864f58e592366394a1b1cc7d15c227bc1b18a329993464c2464c839906272a661c5971cb132d676e8ed7196a3ab265ccf391e3e3b1465acbc920353286650913a9953011c34591bf194a0b4c289c75b0076144a652cc4919430ecc80a459787fa165c2b44b4f966240fc5d08b4f0536373a4a4c23712a52036122823b12910d964dc8a3512a228bc87d8a2882670d944068132993b3ebc93f4c97a056181a246ce151d8a0a3479c436586ca04ca1a7c6ad091a37ba1a3c34f068e45fa296c52d00fd2fe600e8bf899231b848854c8b890a120c16d4c8792da031c5264c83946631e61ab89fe98eb46641d38faa987f0b3461f8faa939f2bac3228aee8e2b06ac4e745eb9eb617aa151c2cd0f820ea43df82a31fce1c52639c04709252b061f187bf01350d365768ac1069a2aca638c34d15f531ae2f187f0937719dc6d080f5214103ce07990bc83fb07f406845eb9882104435785eb0681207623689bb1039319633b8c428fff105c00d87fe98c70cf4030833a98bb323c61fc2cd074e46625c0cc3f139125564aa835506da2e0262ccafb18a30d645614c49808e0342623c529200d2b3e5748aa9159e2bbc9308a4c988b124c621c0f505911ffe02387ff082d30fe560835915d925564fe895493d727ac8db828f051238f2615c35517112a4e15e82d3074e0a8c54982a093fb0d5c4fe4c1180ea2692301c6031e39303e2e791ee9803026c21a870297f3006c0e8805e8dff1bfc19e4bed8b7a170479c4bc9805200bc6f04a23944617f45124bad9d223c7479d800b1df92cd67908e891ffa3bd2531ce931cfa0aa471749f59dba37cc1468eac93d739646e9828d1c711ae66248bba858f0f8c1f087bf19ee3f9c163809b06721ae2363c2db0d8e0b4a366c76b0ca51b1e08682c88b2b1b342ca86c693d31724823419f8c8a1e840cf412b825636224e2c2cd13bd00e60fe80388c6f17742be436586ca275c1a689c486cb0d94531434793ea0d1a1adc2c10c6d0d3e1ad8b3513d60d3c4f44b3586ce0d5459a4b3b90b223944704b378bc63dda1a4cb37175a0d241b089fc93db2cec9318a2506c627b216ac3cd05a9238632286829143191445088e10d052f1e330908c96772cec5764baf9c221d5c70a46178bc6185a5d6c9c906962b0259bcb3713da0d545594a07986a2be2406d26306c6281a2b3c567101a132a1e9d02107b62f1c61b42d587a60b4e16a82d2955f2ebc2fe8bac92672abc20b43a5874a0bb4499461d87ae029430e88529723011c32942d5808e0b5256fd13721812abe803843483f707ec0f9807e938707dc0f7807e8dcf169c373413396c62b7c5b18aaf06b2270a097c12f02652d4e1aa8b9095c331f44e54347938a0d1c4e347db83921f6a56fc36d15c12ac65588ade8fb7156c3ed4b3b95660d944e449f586c227d238cc7191675116e31a845a968f2d7c5b089ef1dc22c5259dc9ef06ce2d2257acaf521ca2be42fd8afa959318d42304a078692281a531d26306962b224fdc5fd14650d6e1b0835b069227ea44ac7b30e551c661b0835b142118d631a8718833704fc0cd43f194c60fc444a8b468ba7174c1c04b2184621e22570c35713d12ac63008ab117992b7e5588ade923b1df487542eb8dee0baa3e5c7cb13aa2b8456f47cb923a1f2a587c5af0b52185a585d11115c91c5638a809a947b28f48bb4a558cc2404a0f1c1e3154a180452a4af595ca2f6c2fe8bd895c30dac5874ab18bfe17ec570464d951a17f454745b38b661932421c7a52421139e2dd84e688d70bf423542f584920bd226ac02f09a9118e01784628ce71e9c421413d8ce604f20aac3d302a904ee0bc813a914b0c1c1cb85ab0b52403c15341ab84da06aa41cc83911491d5612d8754952b0f246994a7d8f4e420240cc28d1031023e05a808e89b3005426c478b8f162bda51ecfcf147922561b389ec8d53474c44a86a8859f0b3c53e49a98f8e46421afca9515620d7c4d48afa95632b5c1b18bbc952b2ad44d48b4893ef28445a48ba713ee29ca549c5af1513006c14142cf859e0d9c1b68bc894fb2b74585836b13a5298e1f88ab293e72a6c4f9461d981a18745cd4a039e363c8c20f8e1093e74364508442d885a298c4f983471405298e1a8835d167507860f08af6826704cc03f4a57977a1b0c5df478b8f162bf251eca11069e27fa516c7bb0e55286e60b8a9b177914b62968566943309045084a0f964209bc5c049f7827e1c92026c543009916d62da809a91e30a04478827e939f017c14149cd868a2a6a4d4c35b06d22d8a4b4c3671535057637b919c829f053c0ae8020928b1eac1ec46d18cda1b424a1c2b719824132369c66b0cda1b4c305494184da0a040d5c9db035524fe2b28204821707bc085493b886a1fc2291c5230779121e04d82f10a5e121a499c0bb004115ce2b98a0f06d22892301cebd051a382a269c5bd09a6180a498c16b236123be4e98add06a22b12023c691008d1236572848d163920de931883706b60d8c50c4837906e2d8a388d0410e222efa41bc36d06d227aa02ecf6500b9207e36c90fc8f23322c287463984ca098c2d387908ba30a6c568457386da0d9c5d7448f8b82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a43718a390c7e11c4316422f8256037c0be904d0982115c1838a390bd505f60be812b1d9505f634980470ace04ac3cc8c490c12172c3458c530c1219e431b8603060a06bc0be90450552188c11789f5204e09622e5c53f0b12172a095c56718921a4c06f812b0dfa1e2c1da8ac318e22ad23ccc6931892011c2718f6313d62b9237dc503069904ae82690bf0df604ac711478b876a1e7485a8a028b9719ac05285ca8e1339647288dd31c7216f401480490bba325a37ec56718921a4c1da83490c6f011c33c8636869342d41a445678d22159a368c50316e1159e2b386cf89fe037a2b3c6cf0ace037c765835f209a0ba41df46cf8ace31243498047059a187457e896f149e2bdc55586fd15c519ae4d280c71515187661f8a028acf312434980470cf218dc30e8c490d26037c02389eb0cd6159c27b848919163d8c48281868acf180c24689eb060a159c2818f631ebe1d5c507466b8d26312406f80470b1233244f585031ec61e6467781868c3b312434980470cf2187431bc9fd0c121b3a30ec693069117ae169868b0591162e8648ad8889744cc22b40b5816a112a29cc2a91c7d139605790c689c7140c06fc69101bd057657d8c511395037e06f84fd02b90c0e20884130b5e475a0aec15d2276037c241869309c6162c20d815d059a1a2c18185eb187e18b2181c58f02660e9c29c83cd064e2b0427283028b171a4c06f84e302ba12242c58a0315c9162e06f815d091231744f645399906280c62c44e389c613f406f44e3808e0344650815d8d22037c27e815c869f13ec57241878a723c94936417d9ebe2f242718e1708463cea0aec0df0b12120c0ae8693008e19e4654817d18a618241a781870c063d7c01683050ace138c66486231f220962271c75709c50d3e3498ca482fb011c572817d069330fc664418792de2bec56b89cb15da2bc20bec9950d5a2f6c5e89089174d057624480de82531b947e040df82ba05f434980df0f7604a20bec17d02ba0d1c34882cd02fa057434980df0f760c14771872b0de625541a4901504c63eac00984170c5905f60ae869301be1eec0c38129a2823e1437b817d0e564864094839b0da208c20c3c69102ba40540d78187069e30fc0f0434f81be1a4c02386790c6e1d2c622861c830f0c1406f86930f763b8c0ae826504c6005c3958013030e16a42d390150e0a0d3c0238679091a27ac2b382a913ea30fc7d582bf0e660acc03f858b208a283c2808757082e20621f9c75f07e518de56189cb12de2bdc57e816b0de21404572434f8c6e1c2200cc66b0cda00620aec69301be1eec0ae869301be467c1a7463793b631a46a8828d0c6d172e2e5898c869f0d3c51e869107c20e9c1da80df07660b341a786930f7620ac771830318922b842e8caab0ba21e2a570c693140727ac4f9cdf1055227ca1a7c691069e0b4c15980df0d2620ac02386d30e0a2b8450181e095c346fc2894a0385ee159c246860313d60c1c2df874f10ce23748c38dff1dfa207475b4819940620621a7c69107c20e9c06f83b3059a1a4c3dd83051dc60c0c6248501008e31141a74a0f977e2a6c60c49fd949e031c4b749558a02037a415c6e101bd1d4e03b89c68c9713bc116911a8a5b02b441544e3993a0ffa1cfc96b153625c2168cc8d05a2145a06fc69109c60e7c06f864b120d138e3e0839f01be143c620813307661d4c5a780470d261a2c2498c3f02660f3431684dd09c6138423c809b060a06bc1da83e10a5a132a3a9cb4f073e037c6478047059a27b428783b318822e043a989551b9a283c1b689fc91ab1d3c4308f8723ca3cb42118e0e8d9f235472c463d899e2a5c7c545399e3a3c5c705439f8d222b843498b4f188a32d445180df0d26180c5708b4f0c1212343a788611f0e32d416982bf05aa1a2c34a8047092611948f282590c7a409c8f48733073e33c47e985390d9e162c03f4cb595c21a4c5a78ca5987e311630483a3188a0aa479c84231c29311676e84231be52b8606f8897169e1a4c06f80470cf20b3461f81af199233445704b4f8d16037c0238ca505a61d6c6224aed8f5601dc9084ae381b63e323a9c75300ea27f48214753933e1d4c4a74ae193922ba44b68aed155236548848dc481bf1a4406f49f39bda0a3c1448eb291ab374c728802911aa38e2473c21d242e081246ac5dd1cb215a472848199e363ccc7088ec10b7a20621b2cb0d15362b8a06fc3652276037a388c71121464152388cb1905362e4a06fc0df19521a4c20d8679085e2b82344c73f077518761d18cb517da32e45e482a919850c3e47383c281bf0d9489d8693195219e423f8f910d161a541b2841b008e0b5416981e1057e12344f58603060a00b45f683fd10c221947c388d504b2028491886230a2249fc3a580df073e44ac802919484b33cb475f828d1c1d037e12c81af0532026c06f83bd04ca0c3c1cb85a70b561a94276833b0e05159e79d8ec7051a385a187c53f09da0c3a06fc09b035e0c1c1d6856721661a9419d84ed045a132c38184ad0b4e037a2b3c53f03f605942ad861d17722ef43d485668c3b1a6430e4567953627cc5088075131909660d78259077e1e641cf839d0d12026c03f84e5045a159a187c30f0e222ee460b8c19134a40dc602436599521a4c20d80470cf20b3423f842f187e2b841b183b3076a0e9c1b28ccd06da) (ReplayFast.packedGroup 6 0x8be1178ae4840302ec10091aa845f2bec57c8af323a22bc20f1c1e3149a2a0c2fe8a80843f09b44ed91df207a09e2100c53308c1068653f90a314e105d6162833082b72d348208b6e82b308bc2744009822e045402385030a0a186c28284ff0a0600240ab87db04a213c40e987430312011c0ac91df0372115c10f81770d4a159425f84af23ce3edc0ad83ad060e0ecc1c1867f21ba24cc23d91e90c59056e1318265019a00542d385b70b52105c0ad84611b423eac316834d06a637c20adc18706a63c7c7498b251e61056618885030012055c3ed84f10e86098c88582650026005400b85a70b5216ac20b84ad099611841ef804705a636848f3415586ea413485f86b51285053649c814d1e9216fc7a3414d8b7216ec7a540e596ca1e045af4009822a045c27f87d502aa1d0c128804709e2140c282800902b6414410f91df02ea194c8d3928f09223edc3b587670ec21c0c265809b095a11cc29d40098faa0b540048159029a03940d0400984a2055428185050e86062482891df02ee0804165827f06120bdc1da83a7060a0c1c63a80470c362bd42e889eb05de12bc4f9800885df011c30d89eb13e6011c30d8edd05de0aa4629430982aa09448ef905102ee0804165827f1f560554828817504a2477c13285ab05e6140c2d38c09221614143a18189008e186c57a862d06122b944f98bac84030554281804720a2124412891df08ae0b54282861b09e21f543a1818905a643743e88305060e0e0c10086fd1d96061a100c47b040230242d385af04ce0054153912b075e19fc49d47d1808e186c3e88c090fef169c13242ef808e186c07c8bad07462b3c17789eb10d61fdc3f2882b21e63a4c41cc2a91cf920ae76d82a91e690e0e30d88cf16e20e0c5d648199d5e0aa476447eb8fd63de41548ee680133c7479d8f2f00123a423eac11702aa40f40adc15b0f9d1f461af8187112d14c685782c918ca400a184c6f91cc238c4738800b1c95069e2e187d082ab0c441ef8263002613c428182650b4e105c00a85a9034e13fc02383bb0fe203a40aa81cf0faa124209ac135017614c4184480d9e663a440ef8e588fe30f7c169407f85aa01fa3eac46121ba11ea3a1c50300811b3e60b8a7d17f514d68389027054e1d0c29a438387062a6c36740878bf6021a367cab1155d0e0e3ea83830d9d1f5630085fd17dd0e0e2ff8bf0856f0adc1c147c5846a252207bc06f01ee12b22a0c98f132215044c9479d8546074429584ca88bb14c422e41f981a207e408942ef8b7a0fda114c2ef04511e664d18951134a10ac4d347978d3e1bea3c9c691024916762ce89b48f1715ac2b7857118411c468918c1e8e13472483f42eb86e60baa29bc57b0a6d102e017883884eb0bf413a43e787ce102a37ec471123d151637b87d48a4b151429246fb87ce40321a8c35112610d6e46e859482bf0d6c04d415182be054401046e7885e3682368c24110191b3e61b8a9b17991abe0458089004108be3c2822e8d0b091458d468381b62a520e2c07521b102fe0e280be8acf3da46d085668cff16343e243cf8b7a32c2177c3cf05dd145e00185168ce71074701463f8fee001231ec4eb223518de3d083ca8c3b1bb433f460d8a5e401a2f4c77d1ffd172e2158a508b6b1e9c34245b1a202125a2b3c86d04fe17a402d847a8a6f19cc3d187ad187903be077860c8a43198432f8aac8a3b171430b45178a0e13d420944e39fba347a25cd1511621096612c9020892728bc68b8b84871b072429b43498bfa28ea17acc65092d0a8e09a914284b3422c341422f8f1a1e4c3cb85b4840331947b48da083ff055c81941ed84f605e417a903282fb0a040d5873f04da276c140827f0fbe06ac00d801d0a39054e17f814b985a3d447a184211e9102e605c85208257005c00f84b904cd037e095850501bd04ae09580df02ae052c09580df049240f449f804701be04ac8198175043e092481e84571efe054c0a5803b20223dbc2d580b30aba12b431e415382560ee40a5c0df0256055c06f812b049240f4348814b040a07b480a414b81be04ac12491df02a607b40a5821f207a115c7bf903302ee1a4c2ad820300ba106c151817d0c5907b60a980df02560ecc12491df1d95054e06f814b083604ac10f8249207a115c7bf8693030e1fc42d3815303fe037c095903302ea09240a5841b043e40f422b8f7f0d26061c3f885b123be054c17986e70d5e46bc62984651b7605dc0c4855b02fa080430483bd11aa0e347058025166905f63e083a91265054e06f814b083604ac10f8249207a115c7bf8693030e1fc42d790330d5e120c0bb90010766054c10283ad0a2e310c3888c5e82a7037c095814b083609243499033043e40f422b8f7f030e05dc2ad83ad0d2a24ca0a5c12b01be055c0a580df0256092481e8205202a054c27180df025609248ef83b316e1054e06f812b0492052c81e8205202a138c06f812b076613fc44b414b845e05f406f812b04920b4c16a814b23be1b420a5c14b02a607b407681a0845f05f42c480df0a06225a100c203025505f609583b3216a037c09582011c46080c1d9869302fa187437d417d879a037c09582490402115c0f98f7f1c460a8c10183b30d26062433c834919a21c22095c6910d9e1a4c2b3812b045e011c3cc841b1892037c249866f02fa413485f878d208a)) (q (ReplayFast.packedGroup 6 0x3b601a804721563a7c26c8093012e1aec754902f1d56010474d841d012a3eb42d48e351ec603b41548e82863300c4920404f822a110c91740119d2a0f940148423094201c4430886b1cf61f247c384bf1d06097467580ab1a1a144423284051d3e176c025840d009e004426683191d451d6e059803b1f91015667f8cf300a601540f847078db2192a340c225043a08121accdc1215e0cf21abc35713b22b2c1ac8b1286af0d5c5a98a4486af0db41ab8a088bd717ac16d4619805e472a2d2c5a515ed0f16391871707891856004838a86631dbc21b83308a630ed485a4331808e0b542e791ff205e132c00b8330887f1a741f344298b861b2a1c0c3071f2d0ab63d086450e620a6c156435b874e2e8210ac6610c8a0852156c68105160ab44168166816b1c1c05a41a98f560da4619418d81b61ea403c90d682c718bc0d440859f4a0bfc1ad886680fb10a40428eb101f20634188831d060e0c6c76c8ef11da239fc191807d02c611a20c6c18d01323bba0c6c0851d62012407c828d203234dc7724085a0123b9402380851dde17942e4832d0c2a106c38282e51cfe026417b831d060e3bc44968ed0810b02140d78e7e810b40247728423010a132426790151db23bc4183819300163b42042d0091dca108c2de8029001203e472183051de20ff44308833010a0a3c76c920907be0c441c0818d087d02162de842300520ff443587e110c220cc69b83f9010a010c77581930bde3da476c91e1087f0c842348ed0806f00dc21f8fa68853045c6fc44198c36413c06f4405885e3d6a1fcc04b083e44ba07dc42f1b5103c637b8894800b001404c800520323c1c30c8f011e2616f42028e09051e108c07883f909423a1c43581930fc2280407d80431e16494c2f78f6910da04247d4842f0a6110160028f9687f31864780800520323c1c0388eba81e300143e74063806a3e9a002c93f01e21d6c70486191e02001414784411e2500160028f1501e2106c2e0875b1c1223f443587e100c63c2c30c8f0101f6229a078c0631e1610143ad8e09000a3c5430c8f0101e23c4c2dc828f084240247838a010326229a078c93f0b92018c785875b1c12001478a86191e02170420f88fd10d61f8407891fd1d0d03c620f80fb051235fc75d40638eb6382430c8f0100c63aec80480f11e0e037c0388f130b92185a078c0631d761d6c70486191e024024783843300e23c4a031c75b1c120fe472780051e2a186403180f0880b1d6c70483f91c9e001478a86190086012c0248f0b1d7603c67b485ef1f52106423290af083603c42148f0d1e0e101489a475b800a3c5401a83f91c9e34f415482671daa16a482c87330a7a049a1fcc11501a20fe41d982da87f3186401d8f011a7a033c06892870eb602b44e183b31fae3dec2d382d30ce20b241428e6b067228b489d4005800a41b4727400585ee229c34890091e0e25249038e090c323c040c981df000a1fcc43384a107f23c4c20d841f0a3a3c2a4a4cfb71e1d250e47880de8c330c4485a8c4d1c120c444a489431e264064783841f0c31250e4a48311189a38242118942929325249138f1292933c542648e4f0622313470485b920323c1c3f888fd056621847ba82a908da3b5425f8eba92874064783493fa0123c1a30ccf0b0b92178c2198618927300bc0168e34826f31044368136923f049c06f45b18b62126a39ccacd15362b4a331c69907b50fee1fd8f5b01bd158e03b896e83770ee488581ba85b313fc09341c3802e00748df81c283770b642b181bb0f6e1dc439c873d0772122448f804104c6005c31e43ed8a623682113c4e1127506ee0dd848507d906ee11384fb037515462b7856d180507be4f389e313ca47444f041bb892a0ee41db8009037613f41c541bb87720edc1d8891f0b1e158c0f78551040a1a940dd81c907da00245a88b97174e2f645e88a1d17aa197c1ae823f1c3e1cdc84a8853108a44841c98b7d05ba100457a4551822a0fb20f7c91f0ac6163c0f78205077240520f7c4fd05b207bc33183b7123e158c3a581d308ce0b6c2bd811715ea182478e8e911e6600ac5f685508cc70fb41dc83b7001213f410542d9877242d2113c3b9203105c623e8485090624e448f87b70ac60edc1dc8761127e089c0b882d91b42319433b8663215d24fe2c790529273247c2c785630c623d8410283b9231524c68c48fb0924315dc3b8491f82c21f3a2a8c5511f61202611b80c71011235632f8661165d225e004838085df08940e382ee831b16ac2d3818c910f045c442c0352155215689590fc8fab1a3442a449198e61242378c7a30faa1bc2415c8bd0426425a414d1450fab084c89847d1847e1bb41b591ce8f03221c92c477b82da45623a1c23d00ee1eac1b5912d21491c6606e8fa110521f9a37ec7ad210e29f235ac009008e2d1c5a8467f9fbe2c8a0afd12b02bd195e38c8ad713960d7455a4655876e0b4a2dbc3612295162e2c58bb9047e28ba2c5c24714310d0e3728558854b195c08140ed9ede0a9c15280ed068514ee4cf80c7150514ce2c48c7323cd13a6349846689bf0bf449044bf857a2a4c7d54093802e0074049447386f2025a22bc58b157d10d63bf8c4a87f713ac9094383983e191460d43318cea194c94786510caa1acc31884df1fd50c263bd870e85df22141644279886a105a128c04907f5) (ReplayFast.packedGroup 6 0x3e1aa816b01c609bc00787d707d220bc4188821107e2224149829106560c948b08ce50be61dd4351825f23060f2c43786231189041608281630a2504160b18d8703ca0414314822f03de059c08a8117059600240238a3300f6376c2b48e2707a6194c6fd829b07562e7a0b3c59702c6361c0f281050c5208bc08b800902ce28a48e884eb145507be1658b2b022e0b2c004804702ce13ac0f7422f82c6079402384eb045d18a60238af4820b011c57a81048c2f0ed43294555851e3772082c6170b2e079408a81171b0e058c1658009008e155408289ed076a16243298f551cde077c0d78ea68aab2f445728b1d17b629f42aa88de820b361c08285a48c2f07946c38009008e2bd453d81050376185c1d989ec8b2f011c2cb8bd88c2f0d4c2d2c3df1e71165e0238c1b0012011c51882cb1b0e07942cb8163008e169457f861709d62c1a30bc7811a45169608b860102cf01ec1b681668b2f011c594457da01218b22b4c2a918ea37ea2aacfe920f22c0c13682ad85520f7c4f541e582c612420b3c3df1c25058e023816303ca0b2c2428117008e0f7c0b38555076a0ecc1d385690afa0ab460e8b9d182a2a349308b28855b0ab452d8b17165a2c9c3228f40855b01ec7708ff918322e6c1568e148ad300240238bd7143a2f6458e835314a9059e0f282cb090a0024023856917ae28745ec8b1d04820d843308fb5178e346c1a988bb116e19541d587fd1fd229ec5cb8167051a066a2b4c11707be121408a82cb0012011c2b489df146215f41db83a9146a246c506456980f60d8470a8c750ad115f60048047145e277c51889b90cc217fc11d8fb48ad301ec1b091a283cb0b2c2428009008e2bdc55589cb15f219841208569186a3ed468d8af5116e22e41da8845100a19541d58a4f0fa62b440de81e521ce14fc396881e8ad300240238af71556272c52a8af88aab1ad455a451389fa1242272c7a724f50c263b9830889b30c8423440b181623f0a22ec68b09350fb62218054847303d41f6415584a60552084c7b70471016e02d8108881b08ec3e243f9817611721e9c047181d091e123857b167e002434243cd8b72165a1e2cfed07a50cb61e68ac0855f0d84484428985aa139211cc73d0aa908564159144839708d411b82391299068e32b913b0f2a28f2082c105032b011c0b1c5310ca504160828b970a62194c5ee8641059a2c7414d90b5076629ec7b182af22bd04161d390b4819708fc4008194815328c44ef8a35042a2832047c08f0f5e1e9460e408f97761e845df4071a3020412008c42f08e214ca003c011000e12fc73d4007800e37ac0658eab20123a6c0478ea90b9201c4144816280e3402474d80cb1d56001c6f5808f1d52172403880a9083e072a0b1d0091d36032c75580071bd6023c75480490b82415c07c807101523f6416d80991c6a0ecc6434011800e37ac8048e9b01963aac74180111cf6023c7548fd909b1023e02480290b821284211828d0bba218480d9057140215f47ba867d047a38743ae401180e2001c6f590091d3602a409d8ea90942108c43087c91f0e023c0b18e9f0096176c008918282c701c46d4840522723a82047c0071bd602a4038813b011e3aa209dc5c90659023e0658eab051e04ec74a4071800e37ac8048e9b01963aac2e0841b088210bc47e8ea91d3e21842ed804b0f921034008828f051a3a540d18e7a8023032c75590091d36170447e886b0fc2218401485690afa0204500867d01f208f48d2834500e239ec0658eab20123a6c2e083e50c8612fc74182a90c5238d434b803b0022023a065c0cb20da38d2080c3c50201032e0038deb0b9e032c85a828902c63aa2144c0a908820cb49138e7b05123a520b1c0071bd60a3c7c740cb800e37ac2e790091d3602a46738c0f234e4a3c33a86511d06058c30f863102463a8475485bd08461284430886b1f0e1f846868465019603e43c980108197402474d905707f201240658e9e82e3194c24a849b02e23d8a239d1d50ca60a9e0dd849a8397185c74f41b189fa186a065c4051cf502a60e58e83036238d48048e9b000e37ac01480cb0cf23f6475484230ad2406c2ed8e7b1d3e02a443641cba0123a6c0038deb0d263aa42118029019619e425f901b1cf506c634882a91d55032e06580071bd60a3c1468e7b1d2a1a4475581a3897e3a0c09dc2a9099238d2076c4ff092102a602391bf0ce202a428940cb8d263aa2054c2bd1d06011c0548deb01a246fc94390091fae3f6401d90151d36169c75480210846128414280b310c204ec7508f870d5a33ac7c784890a222a5c1dc828f0b4a3a92054c44310e5001e22190091d36001c35d8ea9006a40bc755811705b63e5c855922f08e63a7c73d83b51d2a107414589ce811f49047504007806a40bc75586bb1d5216e433c80ed0836402474d80950b52339c0548e8320b212fc73d85dd011e3a5414585690d4e24e4466868f1eea0acc003408f808e023c1538127011206c40d181ca81533e5c7c780a9000200d48178eab09b200d48178eab0d763aa42dc867901da106c7cb88a70196013c73d828b06462f9a065c6bb1d5220b407640a9806a40bc75586bb1d5203b426c8f97008e3e3c06580a9105b176c2188e9e8153402474d80ed08361aec7548679012a169c6738569051639ec02b81090a7a02a226cc2a91c69))) (q (q (ReplayFast.packedGroup 6 0x4440fe80070d4e21843e48409080e010c45a8dc28d4f00bc34b46a58ae215bc025840910e221f43528cb724721d6c6d146a58ae215bc02584090f92218401286970d4740246bd46978b820ff2347c5710ade012c20f840886670ce419980de815302a44854573872e4132270c4e106da31e2270cc2b14650fc608b800f07e2002451e43f1801e0fc400485012275027e77382a91e8d01f604f80a100f90fc634782d304fa09ec00483f11812105c270833f09de20da200c3b904150fc634780470e3a045400483f1037613f4329861b0afa15ca1f8c1150d1e011c38e800907e210042b284bd008e04ec0238653001218b488843f18e3a1a5c1f84401868a045400481610d4a402418e833f0ed20c1c2004697a012026485a862c8d1f002402383450d1e44ec8a08305060e182c13288a50d8d1a3e1a284e901c24502344ca2706ce2ec2239c11508e5087e10f80de8d0b090c8f8452597a22e9c5ee899501ba1e9486244d1846e14921eecb3b07b9067603b823d117622f43fe8183033a084c26846838efe213a0d4c2430351116e04d873d08b519fe3e790b51d2519a63228ffe8c67478c025863282f7163c0bd46558376185e3448770872706f41c943ed8d22185c8c642d585aa0fb2325c2d50e0d02d616a80b482030b54080405585aa0152113c2d5044d145e16a8516858f0b54163415f85aa057a13cc2d504f105d616a817483f30b540fc40f785aa03da1f9c2d507e5190e16a864a83e30b540f8411385aa044a31bc2d50e2918d616a89328c530b54600462185aa31aa308c2d517f1180e16a8ac8825f0b5409741fb85aa07ea2f9c2d50c69116e16a845a8bb30b5459045d785aa1aca2cec2d5127505ee16a817a890f0b54243410b85aa042a2cbc2d50e4d08b616a822c8a7b0b5429e458585aa1e222bac2d50d5515a616a87de8a770b542ba405f85aa017a037c2d500dd000e16a8002836b0b540da432785aa0c9a185c2d5061502be16a80ae85e30b54178423385aa08ca098c2d50261051616a814482870b540a1412385aa048a04dc2d5013514864af8a8f150a4124545451f859a21b2046c4cb216a0994084808c89a308f486f433585aa0cd225cca1100ea2b5a11ac241046a2a2a21ac6110bf610d2215d0211fda30521f5cbeb16e50c0e2388302879f304457b43cb90c21d3a1e4c03121550d6e169800f05ad06a630081a8832b078c0638c87032a14ea184c3090eb10d263ab8594864b31b42ec41cb839640a42ce42fb8f5e3ef212fc2fb230d09461f581211279085e356807900f625420eac3e50096107c4d441a788460c920c7c5c9166d059e14684d0808b0f9434f8027023e097c231800b0952438c0d3818f10c21e7c419804508d2137c0de8250814716fc34f8027034e12a487187510e9a21840518862813b00bc1f2869f023e059c3a7812d0c321d443a6886110ce08d40ea883311ba11a426f918702d643b43778849109a211c41f821711b60cac04e862104e90c9601781a6856b149c8f440a388c6002c11a883309be06f4234869f023e097c01783e5056a0e543128817008a09442eb8be0808b011405187c6856b1bbc1e4816b023e097c01783e510922134423883f11f6085c46d888b1a0248042eb867b0c420ad433442e7837a45c448a8f6712260b9c0228216810320cc26f4049894221ac3f088611eea108c2ee828d009211b43ae83cf22d61a0c04042ad88460a3480d429389722bba137c69f20d5094640889031a01069e0d39270845f1adc4ae41ef8b9e079631891ec832b17f44ce41678b7e1b2c82e874e82c7045c85d40e39bd2381c71584631c3502a6684882e801f0654082843707be058c05482cb0c72442c08281170882106c00785010012011c518814d01f20d8c51986030bfa384c1288ec2801f058c0548105022e1104885814d059618e43e78fab01c6120408a8009008e09040f281670a02348400781ef188208bc6038c1b22d210ac361813f093a30749348a8c845f346c45b8fe9045e2ffc1a48bf6845f1bf48698b2b055a2c0a0f7cb8717061bf45c4400f97d6306c595800f17fd059e1208b6116b22c5437e800f02ce2d8a0f2c36306c20d540b3c4491671058e071800913960904071810509020b2c0238af915e22aac0b18d1b116e0eac7f490e115a1038e082848b15ee038c0ca80470596045c08a81050916120405483df088210dc7d5910b0c7205345af8c1517f62c9c1b0800f170a112460b85fd02ce0ab476e40e3801204142458a2e815302a4082848b008e305407180a9020a122c0048047145e0f7c1da84410ca63fe457b816786da4552054c3b501c6041424082cb008e02a41208b8b117a23941d3816717fa2ca45c588b71fd22c0c14d8b9c82cf1ea40b38163940e058a0b3c5fd0dfa19fa0b1c521211902a61d3804701c61ea416580090766451c05440e38012038c0b18a3281c704142808afb020a120424582cb008e038c1d383b50882059c0f78537048207942c188b7117a3fa4472822f166630a48708ba4845f235428f8c1e83df30dc5988c3b12360d6a0b3c31d0891038e082848109160b2c0238167076a3fe42808c3716622e3c6128c3b01c618da0b3c1050916059c0b183b503cb0ecc3884167820a120416580470a02090460d8b2b17fe2e242c280e321361f5a0b1c5010209) (ReplayFast.packedGroup 6 0xdc2b684af1ad23e7c448887d01623464923908f1ac90046260810902fe0154088813d000200dc2578011083e320491d8c768023004400080371b1648ec0ac41118212015409e80370222063c257923b1b25063e09e8042822301540bf841b0a660004640841f0846362c6df84790bc630240f891d480ab05fc20d8031022201540d281f882ff16242b7856b02fe044422182d509e22fa20bfc589006e15ac09e907702fe05642178bd682ff00dc09e907702fe12bc66b417f8952218425787c90d1e31da0acc4af1b0104f6014802f18b504260128c9b098232240128001196600bc01b84af2476329a021c9b32471009601b87790ade15ac02185bf021200b491d8fb10606218443387c9116248f40128d931b4e16240088c051b02453c27784f100ae101c5c28c17123228ba012c03700860094084802d0b7e3ec443388b1247a21843e4813d0006063c6c2868f080e31ec6818145822e48ba09ec02d0b7e3ec443388b1247a0c0c2578d96821304240128040821305140218d65021247a41e54109828a359415a8025006e010c0848d69092211c423a84a3112222bc91e8d6d0a5604f422c8d6909462244457923d1ada15bc2b58c051ac235a4251888d11da223c437869d229e13bc0bf821b02b2130427885c9199635cc40783871a8505fe2038cf90ade017c03f921f02fe35cc01a918318dd0ad60218037021235a42518891115e48f42c48d6c821305146b28043000200dc2b782b51ada1d5c1548d19086247a408484ab18150ad60a28d6500860ad41e54145806e010c2b891e510fe22c491e84131ada224c2518d69028a15b4218855f0aa6120c5218c12886315b42b7856b24ae3012209c57123ca21fc458923d1126128c25e8438880f15c42b78cec8087000402190091aed04d60c4907a8007137423884130f1604d42c78002808700dc00080431b5e128c449886724a9010e000924d000200dc2b6856b24aa219c458854b03be12d467140258836000401b8043086e110421784431aee35840a68d7318de00941468cf9097e0f2e1548d18804b15bc3978d43080e1f2446680250ae218cc8d980f90cf204920c7c56d0ad6149c2c48c0c8087010c2b7856b028a11f40c784ab180905162b8856d0ade493c5fb4043883600dc0169077000236bc34b88610f92010c2178d808087106c203868f1b56111463b4001806e41b4021841b089e05142e183cb000200b4925847320ee364c31885cf0ca1000620d85710ade329c83b84a3000200a44478c5710de10c42048c9e879700dc8368043089e05141e585c30ade11543c98c95088210bc2218caf193e1cbc62b44558ae215b42b58548879700dc021844f028a170c2b8856d0ad6115423986530e960f2c28e85498916120461184ab0f1514763188443085e1f542b78793234211f40c785271b6a361463d872f1a9911ce2b8856b08fe12245fd44558d2200dc22781450b86010c20d924b0ca61d2c1e5876f1b2d113e21b8042828b010c01b856f088210bc2218d731ac231bc2dd872f2416350a021c04108aa00dc0a2906d1936010c665844f10fe224c25a924288ab051401b85c30606010c83691ff1911076e08b8c56828b07bc01b906d194601046b2804319a64954430888d094612d46c94043808207bc83680370ada15ac02181451aca3ee46cb845524a9051601b906d03de0104021814510fe113a0a2c043028a16ec181856d112622c47cf8d6903b612bc6b641db8ada15ac91b4043828a326c021886703b5010e348856d11263e7c65388b10ca61d2c02184af195505160a2843b195d05160a2843b1b35115622a886688771a34091c5c50faa469c33a862f0245051621d80a1028a35ca22ac1df24a1051634685c50ae215b465d87d50cea1d2c30f862f0c261154382814510fe350c46e82ff0b2910ee2e18302887312c46d343cb8ada15ac8c79254860721e422742778b8649c47e388630b321f320b8c42f09ba0c0a02bc41d1191010e2b6856b0a9100de01b8dc70086015c65b80bb8d2211ca02bc04300ae15c401b8dc7008609dc1e58da30176363c3488c850ad6107c5eb8bd1090a05c21e5c04300ae09dc6428043006e371c227887b1f0e1a4443788610d1e12846c7851d1b8502ee5b48471016e02ec0bd849084ef00dc9038dc6808700dc6e385cf0ad61a4483681e5196e010c23e84810ca6063c2ae866a831f15b42b58c0c808700dc6e386910086122c9038c850ae247fc0928509000e356c0c98a28808715c42b58bfa806f00dc0218da30eb632dc67782a91a51018e02c843100c5010e021818f1af617049259239196e21f44329063022a07f4003418f910200da021c0370836063c6e18043190a108c35140438836221c01bcd8f006e010c6e1841d084235ec21d8c84808748cc6c780370836010c642841f00af01046bd40439b1e00dc20d85710ade00d421c81171f4e35ec91780431a1e177c20787c9079500de3528c850d561f244308037087235ec3538cb7005a1a5a01bc6a5190a015c68780351b8600dc14585a31ab500de3528c850d561f2446680571a1e177c6e185b9006e21d43ec82770c0e0acc33c835a80af1a94642803500ae110c7d340378d4a321435587c910c2000402180370d2e35ea355c0350ae215bc20484070086370c2228fa68d4f1a9464285710ade)) (q (ReplayFast.packedGroup 6 0x213c480890311fe22fc42e88e503d229cc13c895f0eda47cc4dc8a8b04f611f453e8a8484f32a341278143031a2a1c3768705149e1934427890310ba07a40078a7283d3093c8338e1f03d2257a127c24f14e6050c1418a7b04f20ad40a142838506140c4dc4283854a050a127c3ef028507162418a84831b050c0c68a73038a0dac12789b8838b050c0e28a8b031a183c53941c58286063453981c514f613dc4dc8283008e1d0c4af4283831a29cc0a184f713720dac3d5823f07b6071453d8087151906360e28a7b028606344af804700122a3416a89b90bf60a0c4818823149e01ec14b418d82860c640c68a8b09ee0ad20c6c1c502860c6416a818d14f50c660e28a7b028613ac5458245086a063454642d7828615ec3d490db05ae0c0e4af804715190bae23f8520838b071427c89b8838b13cc54581c512be050c0968a4e838b050c0238a8d001226e438281c509162a2c5c588bb11f6293c1ba84e4838b00244dc814311d222fc5c5848b1515050e0e2895f028607a600489b88287050c1a2837b03d20b9e54d8a7283d30dfc546837b02862a3c1bb8a6b02d60d145278cf505cd07160a1834506f60dfc54687ad151e1b741818a72828707a428a89b906f60dfc5468a8f02860b2c527831914b5050e4af837b06fe2a3428a89b9028629ac0b587ad149e0d540e24143951e07a437b8143068205941bd837f151a15ec28a89b9046a346c45d87fd149e0e1c52d82cb12be01d417585b715220ed4530438786f60dfc5468a8f06333b84173414383d20c641bd837f151a15ec28a89b9046a346c45e818311761ff40f48a4f151e1bdc3d6807521de441c7d08a5b04262a1433b827d0b6e29841758a91240617240a1437f951e07a4527838706f6011c4af824506fe161c93e877715220b3452d80db1ed61f9c1d58fe9214e29ba1bfc387008e257c45e818306fe041a1c3c04712be01e403a8a7b0a1a26e21bfc0db059a296a0f4c1e906f5035606a833486f72a3c27e8a8a86eb2a3c1b686790c9a1a0a184c7a106ea23ec184870f12221dfc4e843758f42238c4878fda8633003c4af4303868a0dfc1bb89b914d6293c03a8d3885d72a3454591f3117a23944708a4f0c9a17fc173c50114f50a0e14182d7951608d421a42d5854a09ec4dc42b593720a961b68a4e84f729ec13d827984f213fc545427b94f62a342fd870504f629ec54685fb0012257c1ba8a6b149e01e48e08a8b05060a864818823052d0a0e6b784eb150d09ee004895f14f62a3430d8a4f00f2384c7cb8009076a0fb490a8a9084f300244af818d151a09e494b8a60831b09141668a4f031a296a13cc3b515221ea4004895f22c622f447285fb11c1093e27b90a3151508762bb8230843722dc45e8845030645b41ca41f983f2041486e41f98a26361a0f8c0f50fe105a60238872829f0a946e2403d807a4052079c47b1b4203ca01ec6930dc2053c0b487bb008e1b4c28084fd092214142968097250e033c012803d01bd053e28084fd0f76011c068928706f605a4248845d0a5a0b4c067814f1b4200f4390871b0aea14bc30141db84f60baa0c7c72b0aee1bdc4a0417f8f561a120b4c047250e140427790af008e0f2420b85a71f3a037c3dd842f02d21a8404d804707be4a042f582d3044a087407a8517092105c6345809a82d31e3437a827882b318042ca413d81361d0430140af8f361c4a022c0450616007c057812e825b1ea403a836d1051046e4dd82d68223122c0824109808e0d6a058c1ab050502be15f82a0814711dc208404585823f9a000c001008901260008048813b0004051409180020b9a02bc0010139015600088128087000488a40378002232a018c7650ebe026a014c05f050900962bb85d880431e1c108910480231c7c2744001860a0002001c5570392093c1024001a012000c0848011004200a405881fd002200840018029006e009402b81111f0e223401884a30162000401b85710ada010c02a8daf02e213746cf9247089a1544692861f2489010e0008db91b4e010c0b88d9680af00840018029006e170c4308fb08063000401b8d8500aa362a012c001006e336c02a8ce2804304240088025000200dc2b6856b193635dc6b68757004222ac0184021804a326c01b80011aee00446b68757021215b42b58021006346ec2a64021916623cc01b888d094635a43e480011aee00446b692351aca000c01081711ac100862b8856f0096478c204840f1ae6106c2ea85990a321c140b44003821200440128001006e000c64d8d771ada31bc91a83191ac9000e09e81090022000c63d802103fa336a010c001002236e4084802f00860c646cb4003827a000401b8003005e01546408001006e00bc02a810900421aec6df4021806200dc01780550002015c6c5844300b202440c481a5036e06cc0578d5700420bfc08d812c800704f40848001006e05fc0ac81fd19c6316c2218c4d247a48bc663859b115622b465e870b0516335c7c385c722f648e4667800319a505fe7ec813c82b307f466f413d806e00440128001196632ac2cd80b1005e48fa084c109022a00940ed410980220094084813c80ab170c02a41098052042209ec1151935044620f868f1f7612a2084c115016300dc2e18025000232cc6558055926248f2008c1090406004401d81088023004408484c11996) (ReplayFast.packedGroup 6 0xb6338866d0cde2a247a2402b9fd221140a1400d95ee28bc1b38bb880170c14016900900c6002c0f785cf240e47f401b802b001a077c0618f1b1db638447958f3704ba18ac7d288611f0e343423280910b860f9401b81cd1df6075413a8f23080a3b02006c02d0b9e47f4348900903de002c0068265006e00ac17b8307076a027416d80f900fa0322006c00b005a173c8fe803700561a44804806303de481c2d9889d0c9e187c132826702020bdc1838013002e0274024907d0c3200347d88121023e0a144308ecf1dee3be47d48f87095a144467540498056382c78e8f211e323b5c77a85bb07d2028412e869f023e41ac88b8321050a3af2006c037005641f430c800d023a047c0e68dff1d6e3bf407e8048813b00dc01587e30fca1fcc4358147023e001492a8ef480c73ee4016400b805a1a447db802d2012018c0f7800b23fe00da005ce411caa18ac0558e5d1ca21a447d288611f0e1144232800b022e110c16c84988017173c7288e571caa390472e8fa510c23e1c88780ab0c56114c43388dd10d6324c21d86090122391c205800a81230c1c13240818f66192a031c6910d9900b6016806320123942031c02d1cb63904312825d03ba02046e9831700c60e040d78d211ca6391c3cb803681030244040802d03ba108c72d84a910c23dd404e81d91c8d027617e809c83bb0fd40168e411cb20b9434986bb0b92026418280e104f200dc6e982f71a42391c2538000805b00b4040c3051a4100b60169009074500b6016830703ba19fc0ee802d060e02641fa808118a63ce470a84a910c23dd40ecc30703b107760168307013202041548df31dba12844308f7503b3099413185a70b56005c66082f306421d74832863900b60cdc16281dd02260f8408c869505b500b60168091034f0aa476785c305fa0afa016c3f501023bfc01682e50d26172413c8467006e2054382823c805b355470a83f51e72314c0168091835e298a016c69f005a0f9417e88f5023e069c2548463047a002c43081d90f3e062c419809109bd020635e86bb1f2e018c1c09009029a06bc17b83a3006e0afc76f8eff1e4e097434f8f3909aa1bec430829f01010afe1548d1500ae3b3a15cc2cd075204da15ac95700f626820fac5e303e909de3858276855b091c93b8a74854b1edc39085890c2d07d62198c0883d707ac0fa807e851b284451889511a8228a2140cc8f143a2f645ed8ba717a60bec0b686ed0fa2215c35e889b09ae132a10bc6ad042e158c4e5427b8f6615620fbc7230e2e04f20f2c94b12cd06365b1813f144905ae0c6820a8227026c1cd830a8217042c0fb8112817b02f429a91e880ab037402a41678ba60e2a0acc3b505a5048e308828480cb08944734037806e019425e8e8880cb019474980371f6e01943488e9280cb01947178115152e00da032c1231d22030432083f502b212844308f7500ca12fc531406580ca05aa0acc0c10c82378408b8a63012a0a942d48443057e1ccc29e809682471a4c22084670b9217841338335002a44ac41c403782ce37840918e93006e38bc8048e89005a056474882d50d2e21847ba82a91cfa12fc0b5ce7701be09ec236416782463a4c01b8e2f20123a2401681591d220b5434b886711ba3a3c18b8f97000e0bdc48b869f050105668048e890d26056420d8ac70bc63a2c20f86bb1bc105660918e93006e38bc8048e89005a3a3c34b88670132237417b84e90e0a1c7c1a4800682471a440ac81231d2105660ac8305000d056601b8e2f0b9e079474680a120123a2474792071bc2128443587e501fa218c2e388611eea0b5432081671cee0a340ac4167a40e37848048e89094221847c385bd0b9e079474683e5097e42d473e825d0c5634342328405060e3a2c74285db21ed056601682ad103a1d740b3916b0cc205ac2da8803033100de15c906d1d1e402474484431bc2106c74982d70d2e219c46e886b0fc221843e48fd91d221d6c746862302b20ad41e6867b0cfa17046629015099e0bdc003842f204a447c13b8e8b0b321bac34d917d236a389401b42d788862f2215cc0bb099e40247448fd91d220b5415c901485ab108c20e8de100c63a2a15cc2f71d263a3c003875720123a242e083f710ce2374214869f060e3a120acd0091d123a3c2e09015099e0bdc003875702b249fc2ff85fd2121056646c88d710d223740ac83f6856b1d5c2678006854b31d4169428187023a1213dc2b306b509e62f19282849f0a042b483a1128108f634f82fd21c507a604d85292009071638488ee82e70ee404c83b902e61b641a283b7031b03c41a34173876e10020a1c1bd05360ae2054c16d047a01dc38c40698152050c12781e9008e257c03489b9031a2a1c0b68a7b05ae354c0e28a8a815301a44dc814303d2011c4af8a4f00ea1c14175848903d101a6127827915160b9c0f4804704f2293c0a1870504f6180453d82eb0286293c13d85f90bee18040f482cd14b6011c13c8a8b12be093c0c68a870dda24ac034828d054a29ac0b991610152210441e86670cca227c47b86df219210fc24f42a580ca0a0e0d78e2284f707a4023895f04f22a2c1228143049e063451d8a8684f307a4023895f149e050c0c68a870dda122453d860100f206a453982cd14b609e45428403167909e624181e982861c14527864d151a093c0c68a870dda)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc3778fa3035217d439c892f0156031421090c909e22c12062c6ef0486473442d87ed10ae20fc425885f0206084c06b80c50eaa0caa057c243239a215c4108a9b158a180403c829680e702cc1b88379068a00240578073157e01e44c14073801213fc0ab86ef019e25ac4c889871246180403987a9189628dc1048207120223dc47c88bf107a2114413857f01560cac194853f05c60ee44c985410e622de41ca80c104e2191c15840cf8dde13fc03c8add0f52458c5e588bb0842226c2788456815f13fc1bc80cf15ba0dc45bb80b30c021bbc1a282a1077202ba067c0b306e20de41a280090f52033c4b589830c020a8451b40cf95ae47045b940b386fa0de427f8bbd068a2a6c60b40ab85c205bc19440919c7638fc716846b1c6d020e188900901be17c4027867901561f04166851f0df20c6c1828307029a063c056828f15f61c2c048808302a102b66ea8ddf1ba2372c385823c8157402402782d30ce20c4417b85f106360c14183814d015602b47328005000e108c0c9905a8107020c7c491b2815b0a3c06f85f10cf21c2c57d87bb0aee08c47b486f90b22234c468886911ba097c2508e48815737546e58ddf08d63742048cc4f1ccd013e80a8c49077241b464c81ef202a0c4402381fd1892133c9438fd70b4e00ec06780ad0766251c2f58285075a0b4c02781ed0b5616a434a868b01661a4c01e82f7018219e4101830702163ea419980ab03b2026c29681870e9214941c68489012212743cc80751c2a382c70881e51c2d07be80a8311008e00ec06780ad18920ecc4a385eb009e4a1c7eb85a7050a0b4c0f6803d227507965e481e483cf1724913900908310796247859f2049077618983150995076621787fe823b1e3408e41d5857a0b1a0e6c5f30401068e36c827a8147179c051415186360c7400340f785e203da0a3c76b0661050e1ea83c482430ba41ac40cb86ba032a08ec785044d044e3d98920820b08a419b8112820313fc004849a81ff00241c440fd87be002a073d0190fee094c16681af1f2e087a068c0c712f5019e4fe84ff1396062404b80d101fe019c1668483020203f457281050d2616242758dd901ce1d5c6ef87f109860fec37c41058312085a080c0ff0d22019a07ec189012e03f2033c0970ca6281c0338ddc81ff025c33c8653140e03f610b8ddc81cf25d458080a91611032648e905e817f27544eb85fb139101c68a68a2280cf27544b9807715d501960f2922b1565017e3d19162805700ac50880c901cd00ae0648a2f00e228d40158a31001e254486680690766405408080c9145e01c451a802b1462003c4a890cd00d2093432280ff141a1cc4839820d0a7e072407e89df040a01940a8805f05e901960648a2f001e25440158a3100e228d407f8a0d0c8a1cc4839853f219a01a407e89df00ca040410680bf088e11640338a28820303245178071146a00ac518800f12a24334034864501fe283439890730a7e08340e4824d204e42cc1c6878d0f061e3c16884b5040903fe0648a2f00e228d40158a31001e254486683a900d103f60648a2f00e228d40158a31001e2544866806912360ea450640d98476151c32286690efa2812064c0c909f62872064c071146a00ac51880fd12a203fc50880c907b901ae03580d9214903fe07e8951005628c40388a3501fe01a490e8645018e1fbc4e540ff80e228d40158a3109fa0ea41d98a33141a27bc2fd87310d86228207ec41b01fa041450840fd805628c42428a290cbe0f5427e8a33057623ac42e913b128903262fd84fd146501c60388a11005628c406481bb00d242b442b88fb01fa287427e84eb146628ac89d8d6e81fb03242458071005603240dd806912a2031c23e828c81cf428c51740c9945e01c48518a1080e30ed40388a110cae405485a8263002a03241c58a9b145e06ec15240c9860a272c0158a310f5e0f64005926b153644ac5198a2f0b1243f2061c3d3001501c61db806900e2031c007895080e30edc1d583df0f7227bc4e5802b146201c416580d1060a02647cb87cf04c627ac00b82c5019a0c2c07889fb153901c61ad802b808e2544055807107560edc5068069018e0b344ef80db053600ac41282aa80e301c451784fd146a030c4f78a330d86039c50e80c9008e272c04b821706c6180470b92271c51039e0388489145d0326061910a80e328d406180ab00e209341d48a0d019214fc10681c9202a1f3c10240c98e62011c4a88245018627bc05587c101ce1af43618a3301920b7416f89ff06ee0b340c040c9808e254412287a30b0622dc42280ab1e9e0a6c4e24071946a01a48a39127117220143d1804712a2031c0f3821100e1030e055804712a2030c51783b507660e9c51a8069050e2832061c489008e254405582cd13be036c10b83b300d20e9c50680ff00561f9a055c0ab145e28440618a332276183a061c0ab0d26284406183450cae28f437b86e11459030e54d8a2e8157011c4a88a110486030c51989cb2276473442d87ed0155030e0238483145212240618a1112a2037450e89cb042e42c485287e70eee220c237840309ea28aa061c693008e254450882431396068c51a87a50a0e28742418a29217242c2055c489143a42c42418a28814302a4579409d801e2e9a048c41b069e231a03ec7f92281018e3de85ec8093169c2d7827d0dfd) (ReplayFast.packedGroup 6 0x23c0048047019e01cc240858b0286216447280a315361b3c57b40a3819e003c04780470245021e54d804280e7023c021800f0012011c54d812300562f5c0438c168087003c0478bb9001200ac007800d1692007c0518565003a028c00f80430db204340048173049601cc05a8241201243f439e809d1a3622ec3fe84cb027207ac0b281988147090403980b500861bdc00f800f001a402408b80090172165c32c8fb50be213042778501014627da05cc01f0f66003c00e800d0db2185a04ec6d9096e1ecc0378131030a07ac3214043808601ce00781088087003c00680090416027405c82411a3622dc42288bb0ffa1eb405a801f001e00340048435229624a40cd8213041e2f0c53b87011eda0ec45e28b9521823f541c782dd00e6010a04ec241001e023c004809d09022ef45d986fd114502e6120800f001a002403d820b086a2bea05ac00f016a0fac5de40b5801e003444b801f003a068c05a800f001a00240238173069607f436b8a1716e902d600f86d90a02059c3d984ef003a068c007800d011e002402381150232002c05a88550aca47a407587630d8a167200fc01f014b003c00680090cad007e007800d0786003c0478009008e162c05c853f003e029435c8bbf177617a483a401f9772007c60c40b9822a003400781f90a45007e0528c151ff2032200ed0b5001b0034372801f001a290490580c30ede175c00e80ba803f003405c8009011e0ed459f8a41008e00ac0348311003a007c89d8a1b024617f407485970239048e60a8a9b17750476023800d003a119c08a8207101903a63749045202e14fc6178bb8801b023c02380e9182a03a405c811d001e023c00480471ff22cfc0068af7177222642ff8258823b03a405c808f0012011c2408ff9001e00340348bb91f322fea074c00f01d202e4034854720820364084c047177503a605c8009001e2bf40748109138225a453c40e9808e03a45e741098172003c57e8009011e2cfc02387b10b0e22f446188e510ba42b40848bb10d72433a084c04709022f0435c90d281f33d0489388b9100a151c69382a913e103a607490410a8e01a2074c047183902e600780e9068a02e404781e081d303a405c80f881d303a4007808f0012003207cc00f118103a610480b9049640240478117008e0f4c074800f021a042416082bd088213a457c9103161e0074177836500fe19140fa881481d30f4c05c9009011e045c004804701f22be4007835b0e3a0acc39a864506ca007445140b9822a0c441f8800b0532058408a87db075a003c1f8808f0012011c015858b01722ee460a8b9b181a2b7c89240b995362eec5c98bb71a361cdc0e08b7a803f023c463401d803a13bc28083b50f661b6c08c801f0f2a41a42bb86f307720ebc05c85850246004c817834281730464520808f0012011c363902702560f4c05a80eb0686074408e401f94820cd439f811909de14041da808f008e007c363902701721884075401f8a02011c09d401d948215d438d84ef0e7a0dcc1da87b314821b6c80480470626165c0ee8643003e007489586c704fe03a408c806e83f304e4086800f011e07ac0b2820282cf07e4305415f816a057a088c3ab075e059a043c0871c3d035e2fd85ff15f5023e08882d3011e13f410c408f84aa045c08a80e9091613f46c3820d0222121400480470b121634275821f011e12d4258806f0fb644ec48280d6843f162424584fd041a011c32980bb0bad023e27e8111001244ec2c4848b09fa0c14020808f099508361608111001213f41068219822200240f7420da276082608a800a840f023c067c00f019d023e18d84c1011d05ee005839d204d023e00782070232043408a808f03d601fc362800a811f00240158117001e081c08684c50272011c0b28223040612142c6848b02f61954047832516922e9c52b8f28840f0c4c30a42038012011c015858b03321ff442b842b177249bc5dd420192d61d4c56a405785fa015a0fec35d069629a20aec4e102b907be188838a83db04fc01b41e780ea16da0f2c7730efa1a1a001c0030c790766287888116cd06a615380818d221b642b286931f82044c39e868b035e40242d18017010106061b6802a82eb089487a416f861e0efa0a3c1470ce638120a3c41f08463c22085c2cd015503fe11f84e32399031603a82af027e1fea05cc63b017101660938443006a3e9c02c8f530d763d5c0a28ecd036e3cf414590091e96107457240c3818a0f4c00480470ca6045400780c302e6002a061c04709020454280848b0012190459f80c30f960b3c85190d31765030e06180c5801e2e441e980470ece1d840a382190446089494780c50a0203fa062c2d3008e05d43638a41073102ee08583d3018a02ec005410b860a411206bc187050201a2062c0c50222033e004913a818b002428787010012241c00483b5026502ce059870b1c4e064c75340b3800e064c715406789fe019c16680ab060e4024027830518ea011c3e184fb012e037c28f88f10302079c348802b0c5a002c1b68bda80cf0b3405583b3076a011c24480668163011c27d90fe815f184405840aba0323e5c31c80de80e7357c1c2406b875a0dc41a284ff001202cc03987ab00d60f6442b88fb153625c44c286011f4501ae03980b306e20de41a28243239a215c47d883f11362a6c3d584ff00d6)) (q (ReplayFast.packedGroup 6 0xb3437280aa808f1a4c02383df076a039a025c7b508fe116a023c3b500960b341d5808107c21fc41db8067011e0244287847f0d221ed42ac80470d16049c07b80df04d61d8c05740918f6a063c48f408f859a1fc41db83e101020eac3da8047026e05f406f84ed012d0206348804b059a0eac02787f100ce12f42588fc1022609ac3df850f026e04cc005404b876a1f3a01ec1471e0a3c0c2108e0080671a443164019803202041ef80668033006401983450a0a0c7c00f828280330204019834500320ecc085401980d2006401e80330012012c4cd894f01f20d844c483a712f1012e00c803d00663f845108361106a2d543f383a7059a21145cc915f163d00f6004896d149a3f84574401980660d1401e8aef076a00644f6403d806600f451383b5068a042a01ec03306c200f41b687c1068a0ed45fa86f7013900f61a289ed16ae006634980f100320fca019c04b174e00cc01e83df006900f601e803307be0ecc15c850e806700cc040803d86ee00f400586f7059a1a2c196403397ae020400480331506023c004895d048a08bc4db804d842a2e2a019c009012202043e086910066253c4cf8b8b117622e441d8805009a18144bc813f213e0c044cc86bd0ab10136004894f133e1ea45c588bb0ffa208404a896d074e143c4c484cd01f20ad4026834313310256004896d033624a44bc8997195a09b414840338122031c11d80810f821a440198095144a371445e818321e20b344ee409580ea2bec5c588bd030643c41668aa880673f84063823b029e040c5fa8afb144a060c06288bd16c616041a1803281230204004808f87be094c166808f04a605e41ef801f00160a24711408f82f212fc2b9832681032e9c025d0a317ae023c24183d50012024404a81cb00960d141eb885b0fda085c04040918122025627f8093a1462f5a048d0a317ae012c1a284830376023c004821717a2210c5ee408f80122652025d0a307aa002402587050f560c7c04880350126265400487ab07aa1c1418f808f042e4292047c3d50e0a0c7c12191cd10ae1ff424180dd143e2b9c03a90b7011d024e0048ae913361a64510866300ea024c55b4091a14602445eb848301d902461ea804b0e0a0c7c85180090396473442d87ed01222ba44cd8a21106a29fa048c04b07aa1c1418f80090396473442d87ed0906085c4ca80819f422f42025d0a30012012c4cf84fd1335012e8518243009600d40488ae917e22884040836700ea2fcc92e87a5012902460258035090606ec27e83d5063e02d2025c09117b6012c85187bb01461a4c39584fd0321028e27e8ae9144229fc2778075019605b45f440918a0a2f6a025d0a30096120c5eb403582f200d2025c0ed0012028c37b83d5063e1c042878483016a1eac04880970dd20c8434885890162074c05c8925129e265c11f827302da1f4407f91cd12f20c945d7804b10ae214c1d68027113621144c4826f22b61cc48b28391014e094205cc009012e090c8e78217175d02d60048afb133e2fd4821884317c502c61ea831f0a1e120c5ed83d50012072c3d591cd10ae1ff44ca83d50012072c5e980a5216e484450f40a58012085a051c3d50dee0c7c380850f0f1a1ba434881bb0396162482281290d7a131c8e78037031a2a0a01ac03503fd0276349919c81232684577824307aa0244513868900ea2adc04ac3db0127084c86840918a0a0f5418f809115362fca048caef09fe120c5138ab701ba2f92047c48309d62f7a043c00905b501ce004849a808714042bc4039938e428c4e940358886007e01c81690d26010c00f81b3035a1a440238035012a282c1c09009046616a439987eb00a601cc2358e4b010b3c441548ed280e73bcc73882a900b1014e7408e3105523a9a01cc31702d20514021801f01621a4402380730072016401a8f9707023e9c826800500a617ac1d983b5074e0214145832314922b1456580f91579021629c8eb480731a44021814502d20c5c01c801f035a4024039870b010e02141c08afb0516024473a82a91cf1021e1c08afb05162064048408580860bfc3858691028a0c5c8048693029a011c33c802f08d63e94042886710c623742e386c90b32139c269828b083a22141c08eb880e7007c0d9804700e600d411940738e6616a404a4045872e0112021c10f003e06cc03980b1092219bc00f804701260694021803501dd01ce0238884808701fc0bd847a8073141400fc047012d0076004898a801f386468284231e7d003650383b515690026047801d014a01cc60b800d16be011c0218009001e162c0a188570ffa1854015801f00d204fc2d08037180a00e40058a391f52124a00fc00d014a023c039804700860024007858b003a050c42988450c2a007c1d881151736002c14c902721824922039c0a5010d007605280431536007c3d98009014a00ac0398043001e00740069009011e011c5af8c151c3e214c42280a30a7e12dc87e861707621cb439e824b173605246068115021a2c9c89090c1170a0a6404e800b0592132c19781ea8147029402180090056011c0478c151c3e214c422885b10a2007c039801d2012028c1d881151736159487e873d181a43047cd8299093a002c7be84ca8147029402180090056011c0478c151c3e216c405800d16be007c00e8069027e47ac0d18c0c80e7007c36c8043001e) (ReplayFast.packedGroup 6 0xbc4368019092219bc023850f1cd21e44380800f01364a7401982b88083130c22481d8805f310406f850f098617b2006c69300e6000e00683a70006019c017811b010100be0068003060e318a006c00300ce00bc115833b04ae1f0c1ad8045001900be001815520f6095c03387c3035e0d6c27e861b001a011419e833b00c216240408da1023602f41d483ab096247540288145005d003663280808007000c0208062800701040d7800d00ce0d6c16282570f8615841168169202a442c001406380ce06c4032806709d642bc00681af1f2e442c711858900c6098c00b910b011a00ba032d1d5001a13ac85781af028a026403b400d89d642bc03381af076a0ecc006817920f640240328145027601ea032c3b300ce13f4017d07b23aa47dc30d807b06a638cc72d8e6f1bba064c038400d82ae0b0c1d991d5076a47dc1d382f709d642bc25f806704ae06bc190807f00ca0cdc37b861b010208e4151900900fa2be457d800d028e1e9c7198e5b1cc639b47378e4d19aa00bc0f1829304ee1aa4268810a80fb019c30d91d523ee01f404a8bd906a639b47378e4d03c617f43548bf5033e03aa04ac1950df101f6033861b028a065403dd1d500a101de047805080cb055c161825700fe0b1427590af00ce1f0c0e68da1010100ce27781d90766475483d83a7195a0b34436841500650136032802b09fe0132032c06509f60132032c087174e028c0268065176a02a42418bb280cb13ac026405fa012037a026c04d0a06017c282804c80bf2ee40518ba7177a013456b80792382053c0398b7300be01a4035803480bf031c051404d8056028c5dc824502ea019402f8bbd22760132032cbb901462b5c015812d0a022ef202fc1750056028c5dc824520f62e9c0108bbf0f4605c402f854f068a195c51e88b7117a2ecc80486f7108a060c083821101b62c6403980df04fa01946d0807d02420b748b28b9280cb1eec37b85f30d261512028c7250df2162403481df001d0086282802b010e019420d86930f661a4436c819105ee185c0c484c107761cfc028868b022207b4010406589fa0072028c34502d500860c88068803b14040c88009003a008452f90a314c900863d981a50db2064430b853f025600840ad869300a204645a580c71fa2216c1eb834501e2141421640518b02410445e811d0306031c7f184a480430084820909d0239008608c8b4b0f5e008200ec0090a022d440048501008e0eac0c881a5003a299408c8937126a2d0c55c8b6f046e031c0de80790bfe1fbc40481030fd21f9c3f68877104221144748427084a079401783ff072a0e4c430829d023e0a5402887c6803b03a40c88245003a29745238a67007301e468d85ff117a31fc0c188e50efa040c86782a904350076122818f018e007445e818302061414032401d8db21ecc68d858116da14fc7df40098a02056428281990ce203543ca83b5032206943a584ef034602540048177038a04a442b885b0ffa1fb400e88cf0342288441a8108803b04ac00e807900ee00e200ec13102021dec0674009a146002400e807b00f2044a00ec01d0341025604a81a10162428c00ecba9031e0072058ca2117560d445bf4095825602540e280b1016a1fa40c187fd10b20f5c50a87f516ed02d609b8102816302c40778351019d0256851819d022a030c05a80950192150c7e286b0833b428c0ce80c7031e040c5ba8adb14261fa41aa8ce0833b292c53489b506aa067425d8580831f031c0c74199876a021a05fc07501d102ae055835a80e301c405f41778e8a02c2048c2fd0121016602c8e2a804b1eec01240578b7e015a000c2fd000105d625c80a282e301dc378415780ce0d6a035c4ff04920f7c03581f3092219bc0ab837107720eb416980f503f614ec0bb869502e211ec4dd8029188e16120b8c55b0c69055e27f849103e2141403581f307be092415b406f8d2a05c2035c157049213fc0358199009e08143da84910cde412c34081a509e201bc0d984c311023f0439d81748367075c265406b89fe0ee40cc83df00d60c320ccc15704920f7c1de81c7099208120c7c1bf0a861292095c12b031d02b605681a91c6102b614780ac831f091c0cc818e835b0f8c082c2c5020906a67308e4b1cb211ac73841a5a3ee0586298816081ef01a406380f683370dc401a4113816a011c089410d95de01d40864199848602e2004c009040101960048064832b002487f4191801206a2068c00901a1063e00482ac8237002408d418d80120f3a0bec009032905ee004845c82e700242f541698012070a0b3c0090b610586004918c829300242064147801227f20a2c0091ec5050e00486d0826f0024335413180120e7a095c00924ed04a60049272824b002409241278012249a091c009130104760048976823300244bf4117801225ba08ac00912d5044e0048956821f00244d7410d80122682085c00912d90426004899a820300244d540ff801226b207cc009134903de00489a681df00244c240eb8012267a074c00912f5039e0048958819f00244a940cb801225d2064c0091305030e004895a817700244b140b98012258205ac009129902c60048990815f00244b240a78012125a051c0091319027600489b0812f00244be40958012263a048c69f103611a2047d07b036e007c080408180121252023c04707be))) (q (q (ReplayFast.packedGroup 6 0x52c324803d01221c92024c3b323a900fe1618307025e0412014c09f0351005e281802a802b0c143ad801905860b1400d900900ce005413182670b4e16a41f081af07c60ed41d380170996146c03f8029067207a200bc2a3090e01fc19c8028802b1d6c033801b07c60f7c1f08017002a006416182c52012069426d803f04ca06b42d48461100e15641e0403f807e005c00a8013076a0e9c183826100d2012409e83390f3a01fa034c2850c1a1612033c01b049a06bc1d9826504c616a400a8f6108c2156c10240659b42006201cc1530e4900965228003147d007e012801f09fe13ac074801f09fa2d8c0158b5b0eda2ad200fcb5f003e074c01280d90072048c072909c807303a401c8b5f003e009484e81a503462d8c39e801b07c614fc3b886bd0e1a17f455a403996be00943d6801f03a600e4912909c8073025c2e688b9100a0344259401f804a006c00f803901ce0edc0914039803e006c03483b71576007c00d806907520edc5a28b5f00ca00e403989f9025a14045b140398072019a00fcb5f0e9603a484280e5003e01ce281802c803f006c1d4801f1682246c58a401f80ca03a400480f500362d7c84286450e960f8468d88bb11721ff4413801f01820ac200fc53f16ba072403f82050056059409c801f032d01965af824501d100ce221800c80631804032400389f613fc03984eb0daa1b8c01985930f6e006c1d5801b0db21d7c0188141000618a438181ab00bd01ce27f855f0f6e06ec8ea8161208a163c27e84fb09d6006c1da83df000604cc0af800a80e3427452c406b90d601ac3ee406f86061914057406b818e18fa033c06717e601ac27f8a2680d701ac577836d17ea019c27e8bf280d7006c1ef810d026a0032033c57b0059019606b8062800300045ec406380022be2030c0010705017e000811a80bb00044f44057800205f2028c00102cd013e0008536809b000457a404b80020d4a023c0010249010e0008a9e8083000407f403b800230da01ac001154900ce0008080805b0004039402580022d82010c0011871006e0008086803300041ad4009814e000600c80090a16000400c800906fa0f7c00d802500d62f5c01083c2804b00642868008803700041ef89cd0099002600d800100320f7c02680250012140c0494025800200ec00c400980020f7c1a28008803713fc00cc019004a13f400083df0035007e05f8ab4803700ac0008345009a007c026858b005600041a2801a804b07bc000401f9536063200cc3df0003009400c80470002106c00f806100be40240278693059a00b447884bf01560e9c2e8800b07c20c14183831b015a477c0c080f6805b006416680470f82018402f804f07520ecc12681d5049e00d41b180fc80330064012c5010001006600080190a0644ea00cc04d153601840068019009a000423f801f17f603e40c68c1701ba00ac0bf8035026d00660268001003e018402f826d0032003454d80f9031a2e14121802b0a1a13e460b8c0516d6473200cc0011d96143451e40018002018402f801f0922159c0018019005a42bc0c28701001a010c012402d9b420b4a00cc00100c2007c248817b014a0064225847a80330064000806100be007c2488567014a05e400190af0e021414012c33f06bd0066030805f0002402400f849102f6159c00c8025009e494c005402581e6061a00fc0610906019c244801f001a13fc052401f89fe01340158b0b22760d9c27a8af10142045a00dc3d710b61fb454d91b1223203e2004c04d00d22a6c57b80f900f20102000c0010f76018c804806101be002401680cd0132442c10e4009a012000403180df005a007c00480150036282c012400980ae018c000900901be00b400f82d3009e1a4407d80510c5a1eec005804b1416099c0ed85ad0b523184230845f08fe120c8188033001205ba025c0630002402406f802d003e004c1828024803f17947bd85c9002a07da000c4e900c601840288057003e402406f80fb009e002c348862d000244ec0cd8eca808b3bcc1548f5680030c1c18e81af2012013c34880450106376c7228e611c6239c40008e4a803f018c02b8051009e002c105805d0d22007c025831f09fe1a4c24884710af9012e281820a803f0144031803500ae0eec1e1873f05da05e400f808b01123154357804b074a02dc19b817280c7015c028804f0d2240246268311244e099413185a9002a117c23f847108ea18b400c80cd02e5015e16687f100ad0186221801e80af0b34804805708860b34804805708fe0f443e080df07c206bc182852f0c6e0fe4295826a80af007c001894280a336641668f9108fe409c8f48747039e11d42418cef09b601bc02881b50e3639a41c44051803e017a022c14701ee0da4026401f82c6007a020c04d182e03e43d58d708077140c035403380d607fa017c443011d003600690091c15003600681a51c2900360d783f5001a0c1470b400d806e382c633800d1ba6468c14c80571bfe0c1c4528264801b00bc7ec800c805f00ec01b8e0b099e385c7d288611066034c0278267010e40542d383e1060e00a426c8dfe801b37bc70985dd04b6382c2e083e50c4e40543ad8bc9099e383c70b862307fe218440b869f060e37fa001c00300e606bc006825302f2007c0dc400d8f82003401786f719221caa017c003001a1f0402082cd20f6) (ReplayFast.packedGroup 5 0x5c221801d001619140238441000d005e11b81490a1a043a005c0130016140428180248017004c00284fb003213b401080c5003e0e9c0058016804314040874017818e031400f83b518622e8c613816d002d007627d8af6802f0f1c0de80548027005c00284fb09da003c0098021003a2c3400c83ab001100763d382350bfa0db40138101013a3f2c09f801c804f0db42fe87a7018a01d43b6801f006633f41b78b8c804300840208063018a00761da801e80270074020806300ea0db4009401d8f3e106c3228af70bfa0db4009830900ea01b436086bf024e0404134861d0cbe196c32e83e6800b13ec0024011954e0694221841b15f600d405d89bf0c8a01d4003843d0022038417280e2800b003c00285031379001600780b9008613b454c8a53088601d43b68aa10026003c0218a53000a0d141b08355003a29b455191410c8a0384003401387be00ca004c00b0011003e00083a90032002c27d80088003000400c400b8002001463290270dcd000e000803308360acc0d280051e3e3b1479c85bd121a0ff2000c01b07be00b400580010e0a361c8048305035e000c13285a709d6004a001c02d0b1206bc1829009005e002c00080290e0a361c0d282f7060e000c0068f39006e3c7479d8efd1e66009c1104003860e0e9c01684ff060a002c00081af0e0a1624002800300be318c0ae4003a012002c3828d87005e000c0d284eb120a1924007814b007a1d5c190835680030004018804a8003002c382801b1b0e00040d28039007e2b942fe85a4807f002c382801b1b0e0694002803f069a27b40aa80f501d900e600587051b0e0694002803915ca00fe0178df08073006c00587051b0e06941ef83b31e72015c8ea8e5a8063000c01640298e0a00c200ac0630c8a2bdc03880ca802700bc00f82630026105c01c81868017002c27e802c8017006c1ef8afb1b0e00b4001802f00c2001e0d280051be21232002c015000647dc00a801b04ae1f0c0d784fd00ba006480484bf000601241828047007e002c6908005000e0be400f83b3008a03dc0308e728017402400a8049008e006c27e805d060a1f0c00c8257007e06bc25f800b00a600a40d48051034e3ce2005c047002a13f425f802f00060124005804d0e1601842aa8afa809b00540248047003613f425f800b0e16013407b8afb0a120ecc931802a808b0c1c022870b00a600a40d4805188d60212022c307005e0bdc0a88005023e011402880591bbe22a43944059829a0aa405980591e960a3c211806b0941014677488a91bf901160228e70802b01942f7805b1fde00540284065802a01940044049a02a012400d403d801e)) (q (ReplayFast.packedGroup 2 0xf7c27680050a02003c2218099203200641318023001614fc265849d005631f40068037000604fc008806f00ea172a005c04f0286160c45d87fd00560064027801f0af631f40068037197e000c0c5806f03ce0052004c007074e442a003c0050af6002400c400589f6004c00285010075001600284fb0026) (ReplayFast.packedGroup 0 0x36000428181af0012001c1d3801f0756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28394 : (runProg 6 (evenMask 217) (s28394,get4 s28394 0) p28394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 Z716 94),Z4986,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1761 u102 102),(R (R Z5795 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2667,Z6808,Z2667,Z2667⟩⟩,⟨⟨Z164,Z3668,Z164,Z164⟩,⟨(R (R Z965 u81 81) u84 84),Z5154,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2063 104),Z6023,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2881 u24 24),Z7079,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z375 u40 40),Z3863,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5291 u84 84),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6272,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3063 127),Z7577,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4825,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1441 u84 84),Z5615,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6579,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3510,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z746 79),Z5017,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1828,Z5824,Z1828,Z1828⟩,⟨(R u49 Z2701 49),Z6854,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3724,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5188,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2102,Z6068,Z2102,Z2102⟩,⟨(R u49 Z2926 49),Z7151,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,Z5471,Z1341,Z1341⟩,⟨Z2318,Z6336,Z2318,Z2318⟩,⟨(R u108 Z3113 108),Z7651,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4867,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1483 94),Z5703,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2520 49),Z6624,(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3578,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z765 15),Z5053,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5882,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2753,Z6934,Z2753,Z2753⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R u88 Z1159 88),(R Z5237 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6112,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2976,Z7339,Z2976,Z2976⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4605 u38 38) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1392,(R (R Z5523 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2351,Z6454,Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z7739,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4920,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5731,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2547 49),Z6704,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z910 82),(R (R Z5106 u38 38) u102 102),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1922 u102 102),Z5968,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6998,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3827,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1247,(R Z5266 u84 84),Z1247,Z1247⟩,⟨(R u108 Z2223 108),Z6160,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u106 Z3007 106),Z7433,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z504 106),Z4764,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1408,(R (R Z5556 u38 38) u102 102),Z1408,Z1408⟩,⟨(R u106 Z2387 106),Z6535,(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u94 Z3212 94)⟩,⟨⟨(R Z692 u30 30),Z4958,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5763,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2621 113),Z6736,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z727 15),Z4990,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,(R (R Z5805 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2671,Z6817,Z2671,Z2671⟩⟩,⟨⟨Z176,Z3686,Z176,Z176⟩,⟨Z978,(R (R Z5160 u38 38) u102 102),Z978,Z978⟩,⟨(R u104 Z2073 104),Z6031,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7108,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3873,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1320 94),(R Z5302 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 Z2286 108),Z6284,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3082,Z7602,Z3082,Z3082⟩⟩,⟨⟨Z565,Z4839,Z565,Z565⟩,⟨(R Z1445 u84 84),(R (R Z5623 u38 38) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6592,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z750 79),(R (R Z5021 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1845 104),Z5835,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2717 49),Z6882,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3741,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u22 Z1086 22),(R Z5212 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2108 u42 42),Z6080,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2932 49),Z7171,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4085 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5478 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2329,Z6347,Z2329,Z2329⟩,⟨(R u108 Z3117 108),Z7659,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4875 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1529 94),Z5712,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2526 113),Z6660,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z785 79),(R Z5060 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1885,Z5918,Z1885,Z1885⟩,⟨(R Z2774 u38 38),Z6961,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3771,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1181,(R Z5245 u84 84),Z1181,Z1181⟩,⟨(R u106 Z2182 106),Z6124,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2989 u42 42),Z7360,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),Z4733,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1396,(R (R Z5533 u38 38) u102 102),Z1396,Z1396⟩,⟨(R (R Z2369 u38 38) u42 42),Z6464,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3175,Z7767,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),(R Z4927 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5748,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6712,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3318⟩⟩,⟨⟨⟨Z147,Z3639,Z147,Z147⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5116,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1990,Z5982,Z1990,Z1990⟩,⟨Z2829,Z7007,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z334 79),Z3831,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1262,(R Z5273 u84 84),Z1262,Z1262⟩,⟨Z2241,Z6168,Z2241,Z2241⟩,⟨Z3018,Z7452,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z517 15),(R Z4771 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1412,Z5562,Z1412,Z1412⟩,⟨Z2401,Z6547,Z2401,Z2401⟩,(R u94 Z3219 94)⟩,⟨⟨(R Z697 u30 30),Z4966,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5775,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6746,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z732 15),(R (R Z5003 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,(R (R Z5809 u38 38) u102 102),Z1812,Z1812⟩,⟨Z2684,Z6825,Z2684,Z2684⟩⟩,⟨⟨Z189,Z3701,Z189,Z189⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5164 u38 38) u102 102),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6052,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7115,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3877,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u94 (R u82 Z1325 82) 94),(R Z5311 u84 84),(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨(R Z3094 u44 44),Z7630,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z577,Z4855,Z577,Z577⟩,⟨(R Z1469 u30 30),Z5652,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2509 49),Z6600,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z755 79),(R (R Z5026 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1851 104),Z5859,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2732 113),Z6898,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3746,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),(R Z5224 u84 84),(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6092,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2947 113),Z7299,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4389,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5504,Z1376,Z1376⟩,⟨Z2339,Z6416,Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z7676,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z608,Z4900,Z608,Z608⟩,⟨(R u94 Z1536 94),Z5716,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2531 113),Z6668,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),(R Z5067 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1894 u38 38),Z5942,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6972,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3797,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1228 88),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨(R u106 Z2994 106),Z7415,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4742 u38 38) u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1400,(R (R Z5542 u38 38) u102 102),Z1400,Z1400⟩,⟨(R (R Z2374 u38 38) u42 42),Z6482,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3188,Z7795,Z3188,Z3188⟩⟩,⟨⟨Z669,(R Z4932 u84 84),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5753 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6718,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3324⟩⟩,⟨⟨⟨Z155,Z3645,Z155,Z155⟩,⟨Z925,Z5138,Z925,Z925⟩,⟨(R u104 Z2004 104),Z5992,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),Z7035,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1283 u81 81),(R (R (R Z5277 u38 38) u84 84) u102 102),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6244,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3037 63),Z7467,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4780 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1423,Z5598,Z1423,Z1423⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6558,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3224⟩,⟨⟨Z706,Z4974,Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5784,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6777,Z2647,Z2647⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),Z5010,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R (R Z5813 u38 38) u102 102),Z1817,Z1817⟩,⟨(R Z2697 u84 84),Z6844,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z193 u84 84),Z3716,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1023,Z5179,Z1023,Z1023⟩,⟨(R u104 Z2081 104),Z6062,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2914 49),Z7134,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3881,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u82 Z1329 82),(R (R Z5455 u38 38) u102 102),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2303,Z6311,Z2303,Z2303⟩,⟨Z3106,Z7644,Z3106,Z3106⟩⟩,⟨⟨(R Z588 u44 44),Z4863,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1479 94),Z5668,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2515 49),Z6616,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3561,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z761 15),Z5047,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1856 104),Z5870,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2743 113),Z6920,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R Z5231 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2168 106),Z6100,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2956 113),Z7323,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,(R (R Z4553 u38 38) u102 102),Z459,Z459⟩,⟨Z1387,(R (R Z5512 u38 38) u102 102),Z1387,Z1387⟩,⟨Z2344,Z6440,Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z7685,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z612,(R (R Z4912 u38 38) u102 102),Z612,Z612⟩,⟨(R u94 Z1545 94),(R (R Z5721 u38 38) u102 102),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2542 49),Z6695,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z810,(R Z5072 u84 84),Z810,Z810⟩,⟨Z1912,Z5956,Z1912,Z1912⟩,⟨Z2806,Z6979,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3816,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5262 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2214 u44 44),Z6148,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3003 106),Z7426,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z500 106),Z4754,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1404,(R (R Z5551 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u106 Z2380 106),Z6488,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R Z3199 u30 30)⟩,⟨⟨Z682,(R Z4936 u84 84),Z682,Z682⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5758 u38 38) u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2596 49),Z6727,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3328⟩⟩,⟨⟨⟨Z160,Z3661,Z160,Z160⟩,⟨Z941,Z5147,Z941,Z941⟩,⟨(R u104 Z2010 104),Z6008,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,Z7066,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3859,Z353,Z353⟩,⟨Z1291,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1291,Z1291⟩,⟨(R u108 Z2277 108),Z6255,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3056 127),Z7572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4816,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1432,Z5605,Z1432,Z1432⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6564,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3235 63)⟩,⟨⟨Z712,Z4978,Z712,Z712⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5791 u38 38) u102 102),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2662,Z6785,Z2662,Z2662⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z717 94),Z4987,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1770,(R (R Z5802 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2668,Z6809,Z2668,Z2668⟩⟩,⟨⟨Z165,Z3680,Z165,Z165⟩,⟨(R (R Z966 u81 81) u84 84),Z5155,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2064 104),Z6024,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7081,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3864,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u82 Z1316 82),(R Z5298 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6279,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3068,Z7588,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4827,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1442 u84 84),(R (R Z5617 u38 38) u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2477 u44 44),Z6580,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨(R u79 Z747 79),Z5018,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,Z5828,Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6855,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5189,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2104 u42 42),Z6071,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2927 49),Z7162,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4007,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1343,(R (R Z5473 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2319,Z6340,Z2319,Z2319⟩,⟨(R u108 Z3114 108),Z7656,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z599,(R (R Z4870 u38 38) u102 102),Z599,Z599⟩,⟨Z1493,Z5704,Z1493,Z1493⟩,⟨(R u49 Z2522 49),Z6627,(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R u15 Z766 15),Z5054,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5890,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u22 Z2757 22),Z6938,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u22 Z255 22),Z3764,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u88 Z1161 88),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6120,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z2978,Z7340,Z2978,Z2978⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4613 u38 38) u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1393,Z5528,Z1393,Z1393⟩,⟨Z2352,Z6455,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z7740,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4923 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5741,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u49 Z2549 49),Z6707,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z5109,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1923,Z5972,Z1923,Z1923⟩,⟨(R u63 Z2820 63),Z6999,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,(R Z5267 u84 84),Z1248,Z1248⟩,⟨(R u108 Z2224 108),Z6163,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u106 Z3008 106),Z7444,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z506,Z4766,Z506,Z506⟩,⟨Z1409,(R (R Z5557 u38 38) u102 102),Z1409,Z1409⟩,⟨Z2390,Z6536,Z2390,Z2390⟩,(R u94 Z3213 94)⟩,⟨⟨Z693,Z4960,Z693,Z693⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5766,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2623 113),Z6738,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3456,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u15 Z728 15),Z4991,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,(R (R Z5806 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2672,Z6819,Z2672,Z2672⟩⟩,⟨⟨Z182,Z3688,Z182,Z182⟩,⟨Z979,(R (R Z5161 u38 38) u102 102),Z979,Z979⟩,⟨(R u104 Z2074 104),Z6032,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7109,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3874,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1321 94),(R Z5308 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 Z2287 108),Z6288,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3086,Z7604,Z3086,Z3086⟩⟩,⟨⟨Z567,Z4849,Z567,Z567⟩,⟨(R Z1446 u84 84),Z5627,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u108 Z2493 108),Z6595,(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),(R (R Z5023 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z1846 108),Z5853,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2719 49),Z6883,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3742,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),(R (R (R Z5213 u38 38) u84 84) u102 102),(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30)⟩,⟨(R u106 Z2110 106),Z6087,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2940 113),Z7172,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4153 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z5479 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2330,Z6348,Z2330,Z2330⟩,⟨Z3119,Z7663,Z3119,Z3119⟩⟩,⟨⟨Z605,Z4890,Z605,Z605⟩,⟨(R u94 Z1530 94),Z5713,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2527 113),Z6663,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z786 79),(R Z5062 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1886,Z5922,Z1886,Z1886⟩,⟨Z2790,Z6968,Z2790,Z2790⟩⟩,⟨⟨(R Z294 u86 86),Z3773,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1216 88),(R Z5246 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2187 106),Z6131,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2990 u42 42),Z7395,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z486,Z4737,Z486,Z486⟩,⟨Z1397,Z5538,Z1397,Z1397⟩,⟨(R (R Z2370 u38 38) u42 42),Z6472,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3177,Z7768,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4928 u38 38) u84 84) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5749,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6713,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3319⟩⟩,⟨⟨⟨Z148,Z3641,Z148,Z148⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z5118 u38 38) u102 102),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1993,Z5984,Z1993,Z1993⟩,⟨(R u127 Z2834 127),Z7008,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1264,(R Z5274 u84 84),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6234,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3019 63),Z7453,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4773 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,Z5572,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6548,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u94 Z3221 94)⟩,⟨⟨(R u94 Z703 94),Z4968,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5779,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6747,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),Z5007,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1813,(R (R Z5810 u38 38) u102 102),Z1813,Z1813⟩,⟨Z2694,Z6826,Z2694,Z2694⟩⟩,⟨⟨(R Z190 u84 84),Z3703,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z992 u18 18) u24 24),Z5166,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6053,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7116,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3878,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 Z1326 94),(R Z5312 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2300,Z6300,Z2300,Z2300⟩,⟨(R Z3096 u44 44),Z7631,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z579,Z4858,Z579,Z579⟩,⟨(R Z1470 u30 30),(R (R Z5654 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2510 49),Z6607,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z757 79),(R (R Z5027 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 Z1852 108),Z5864,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2733 113),Z6899,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3747,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R Z5225 u84 84),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6095,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2952 113),Z7304,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4397,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,Z5506,Z1377,Z1377⟩,⟨Z2341,Z6420,Z2341,Z2341⟩,⟨(R u63 Z3136 63),Z7682,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4904 u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 Z1538 94),(R (R Z5717 u38 38) u102 102),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2534 113),Z6672,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z790 79),(R Z5069 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1896 u38 38),Z5946,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6973,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3799,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5254 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2210 u44 44),Z6139,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2995,Z7420,Z2995,Z2995⟩⟩,⟨⟨Z496,Z4747,Z496,Z496⟩,⟨Z1401,Z5546,Z1401,Z1401⟩,⟨(R u106 Z2375 106),Z6484,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3189,Z7796,Z3189,Z3189⟩⟩,⟨⟨Z671,(R Z4933 u84 84),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5755 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6719,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3325⟩⟩,⟨⟨⟨Z157,Z3649,Z157,Z157⟩,⟨Z926,(R (R Z5139 u38 38) u102 102),Z926,Z926⟩,⟨(R u104 Z2006 104),Z5996,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),Z7036,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3848,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u81 81),(R (R (R Z5279 u38 38) u84 84) u102 102),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 Z2273 108),Z6246,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3049 127),Z7487,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4781 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1424,(R (R Z5599 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6559,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u94 Z707 94),Z4975,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5785,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2654,Z6781,Z2654,Z2654⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),Z5011,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,(R (R Z5814 u38 38) u102 102),Z1818,Z1818⟩,⟨(R Z2698 u84 84),Z6846,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z194,Z3719,Z194,Z194⟩,⟨(R u22 Z1025 22),Z5181,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6063,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u49 Z2917 49),Z7136,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨(R u94 (R u82 Z1331 82) 94),Z5462,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨Z2304,Z6312,Z2304,Z2304⟩,⟨(R u108 Z3107 108),Z7648,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4864,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1480 94),(R (R Z5676 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2516 49),Z6619,(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3566,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z762 15),Z5049,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1857 104),Z5871,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2744 113),Z6922,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R Z5234 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2169 106),Z6106,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2958 113),Z7331,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,Z4573,Z460,Z460⟩,⟨Z1388,Z5517,Z1388,Z1388⟩,⟨Z2345,Z6444,Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z7686,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4916,Z618,Z618⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5722 u38 38) u102 102),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2543 49),Z6696,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5093 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),Z5959,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2808 63),Z6980,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3820,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5263 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2215,Z6155,Z2215,Z2215⟩,⟨Z3004,Z7430,Z3004,Z3004⟩⟩,⟨⟨(R u106 Z501 106),Z4757,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1405,(R (R Z5553 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u106 Z2381 106),Z6491,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R Z3200 u30 30)⟩,⟨⟨Z684,Z4955,Z684,Z684⟩,⟨(R Z1629 u30 30),(R (R Z5759 u38 38) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2597 49),Z6728,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3351⟩⟩,⟨⟨⟨Z161,Z3663,Z161,Z161⟩,⟨Z960,(R (R Z5148 u38 38) u102 102),Z960,Z960⟩,⟨Z2029,Z6015,Z2029,Z2029⟩,⟨Z2860,Z7067,Z2860,Z2860⟩⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,⟨Z1292,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6256,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3057 127),Z7574,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4817 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1433,Z5606,Z1433,Z1433⟩,⟨Z2454,Z6567,Z2454,Z2454⟩,(R u63 Z3237 63)⟩,⟨⟨(R u94 Z713 94),Z4980,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1735 u38 38),(R (R Z5792 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,Z6790,Z2664,Z2664⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z719,Z4988,Z719,Z719⟩,⟨Z1783,(R (R Z5803 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2669,Z6815,Z2669,Z2669⟩⟩,⟨⟨Z166,Z3683,Z166,Z166⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5157 u38 38) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2065 104),Z6027,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7095,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3866,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1318,(R Z5299 u84 84),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6280,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3071,Z7594,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4834,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1443,(R (R Z5621 u38 38) u102 102),Z1443,Z1443⟩,⟨(R Z2478 u40 40),Z6587,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z748 79),Z5019,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5833,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z6878,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3737,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5190,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2105 u42 42),Z6072,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2929 49),Z7169,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z423 1),Z4009,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1362,(R (R Z5475 u38 38) u102 102),Z1362,Z1362⟩,⟨Z2321,Z6343,Z2321,Z2321⟩,⟨Z3115,Z7657,Z3115,Z3115⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4872 u38 38) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1499,Z5705,Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6628,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u15 Z767 15),Z5056,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1863 104),Z5906,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u22 Z2768 22),Z6943,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u22 Z259 22),Z3765,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u88 Z1162 88),(R Z5243 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6121,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2986 u42 42),Z7341,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4617 u38 38) u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1394,Z5531,Z1394,Z1394⟩,⟨Z2358,Z6456,Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z7763,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4924 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5745,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z6708,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3316⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5111,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R u63 Z2821 63),Z7000,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1259,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1259,Z1259⟩,⟨(R u108 Z2225 108),Z6164,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z3010 106),Z7445,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z512,Z4767,Z512,Z512⟩,⟨Z1410,(R (R Z5558 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u106 Z2393 106),Z6539,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u94 Z3216 94)⟩,⟨⟨(R Z694 u30 30),Z4963,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5767,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6739,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z729 15),(R (R Z4993 u38 38) u102 102),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1789,(R (R Z5807 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2673,Z6820,Z2673,Z2673⟩⟩,⟨⟨Z185,Z3697,Z185,Z185⟩,⟨Z980,(R (R Z5162 u38 38) u102 102),Z980,Z980⟩,⟨(R u104 Z2075 104),Z6038,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2897 104),Z7110,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3875,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u82 Z1322 82),(R Z5309 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u108 Z2288 108),Z6290,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3092 u44 44),Z7611,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z568,(R (R Z4850 u38 38) u102 102),Z568,Z568⟩,⟨Z1447,Z5639,Z1447,Z1447⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6596,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z752 79),(R (R Z5024 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1848,Z5855,Z1848,Z1848⟩,⟨(R u113 Z2727 113),Z6885,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3743,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30),(R Z5214 u84 84),(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30)⟩,⟨Z2135,Z6088,Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z7295,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4169,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R Z5480 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2331,Z6404,Z2331,Z2331⟩,⟨Z3124,Z7664,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z606 108),Z4898,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u94 Z1532 94),Z5714,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2528 113),Z6664,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u79 Z787 79),(R Z5063 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z5930,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2800 u102 102),Z6969,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3793,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1217 88),(R Z5247 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2189,Z6132,Z2189,Z2189⟩,⟨(R Z2991 u42 42),Z7397,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z489 106),Z4740,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1398,Z5539,Z1398,Z1398⟩,⟨(R Z2371 u42 42),Z6479,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3182,Z7791,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),(R Z4929 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5750,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z6715,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3320⟩⟩,⟨⟨⟨Z149,Z3642,Z149,Z149⟩,⟨Z917,Z5123,Z917,Z917⟩,⟨(R Z2001 u40 40),Z5990,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),Z7025,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,(R Z5275 u84 84),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6236,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3024 63),Z7458,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4774 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,Z5578,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u94 Z3222 94)⟩,⟨⟨Z704,Z4969,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5781,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6764,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z738 15),Z5008,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1814,(R (R Z5811 u38 38) u102 102),Z1814,Z1814⟩,⟨(R Z2695 u84 84),Z6827,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z191 u84 84),Z3704,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z993 u18 18) u24 24),Z5167,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6055,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7117,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3879,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u94 Z1327 94),(R (R Z5422 u38 38) u102 102),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2301,Z6301,Z2301,Z2301⟩,⟨(R u108 Z3100 108),Z7632,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z586,(R (R Z4859 u38 38) u102 102),Z586,Z586⟩,⟨(R Z1471 u30 30),Z5661,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2511 49),Z6608,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3559,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z759 15),(R (R Z5028 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z1853 108),Z5865,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2738 113),Z6900,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6096,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2953 113),Z7306,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4405,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z5510,Z1381,Z1381⟩,⟨Z2342,Z6428,Z2342,Z2342⟩,⟨(R u63 Z3138 63),Z7683,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4910,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1539 94),(R (R Z5719 u38 38) u102 102),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6691,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z793 79),(R Z5070 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,Z5954,Z1897,Z1897⟩,⟨(R (R Z2804 u86 86) u102 102),Z6974,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3813,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5258 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2211 u44 44),Z6140,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u106 Z2997 106),Z7422,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z497,Z4749,Z497,Z497⟩,⟨Z1402,Z5547,Z1402,Z1402⟩,⟨Z2377,Z6485,Z2377,Z2377⟩,⟨Z3191,Z7849,Z3191,Z3191⟩⟩,⟨⟨Z676,(R Z4934 u84 84),Z676,Z676⟩,⟨Z1606,(R (R Z5756 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2594,Z6721,Z2594,Z2594⟩,Z3326⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,⟨Z937,Z5144,Z937,Z937⟩,⟨(R u104 Z2007 104),Z6000,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2849 127),Z7053,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1286 u81 81),(R (R (R Z5280 u38 38) u84 84) u102 102),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u108 Z2274 108),Z6248,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3050 127),Z7568,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4783 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1426,Z5603,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6560,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u94 Z709 94),Z4976,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,⟨Z2655,Z6783,Z2655,Z2655⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),(R (R Z5012 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,(R (R Z5815 u38 38) u102 102),Z1821,Z1821⟩,⟨(R Z2699 u84 84),Z6847,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1031 22),Z5182,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2083,Z6064,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z7142,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R (R Z5464 u38 38) u102 102),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩,⟨Z2312,Z6316,Z2312,Z2312⟩,⟨(R u108 Z3109 108),Z7649,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4865,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1481 94),(R (R Z5677 u38 38) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2517 49),Z6620,(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),Z5050,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z1858 108),Z5872,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2745 113),Z6929,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R Z5235 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6107,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2965,Z7333,Z2965,Z2965⟩⟩,⟨⟨Z470,Z4581,Z470,Z470⟩,⟨Z1389,Z5518,Z1389,Z1389⟩,⟨Z2347,Z6446,Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z7687,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4917,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5723 u38 38) u102 102),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2544 49),Z6700,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5103,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),Z5960,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),Z6981,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,(R Z5264 u84 84),Z1235,Z1235⟩,⟨(R u108 Z2217 108),Z6156,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3005 106),Z7431,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z502,Z4758,Z502,Z502⟩,⟨Z1406,(R (R Z5554 u38 38) u102 102),Z1406,Z1406⟩,⟨Z2384,Z6492,Z2384,Z2384⟩,(R Z3201 u30 30)⟩,⟨⟨Z686,Z4956,Z686,Z686⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5760 u38 38) u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),Z6729,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3352⟩⟩,⟨⟨⟨Z162,Z3665,Z162,Z162⟩,⟨Z961,Z5152,Z961,Z961⟩,⟨(R u104 Z2061 104),Z6016,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2870,Z7070,Z2870,Z2870⟩⟩,⟨⟨Z364,Z3861,Z364,Z364⟩,⟨Z1298,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6260,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3061 127),Z7575,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4821,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1436,(R (R Z5608 u38 38) u102 102),Z1436,Z1436⟩,⟨Z2470,Z6568,Z2470,Z2470⟩,(R u63 Z3238 63)⟩,⟨⟨(R u94 Z714 94),Z4981,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1736 u42 42),(R (R Z5793 u38 38) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,Z6792,Z2665,Z2665⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z726 15),Z4989,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,(R (R Z5804 u38 38) u102 102),Z1786,Z1786⟩,⟨Z2670,Z6816,Z2670,Z2670⟩⟩,⟨⟨Z167,Z3684,Z167,Z167⟩,⟨(R Z969 u81 81),(R (R Z5159 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2066 104),Z6028,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7106,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3868,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R Z5300 u84 84),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨(R u108 Z2285 108),Z6282,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3073,Z7596,Z3073,Z3073⟩⟩,⟨⟨Z562,Z4838,Z562,Z562⟩,⟨(R Z1444 u84 84),(R (R Z5622 u38 38) u102 102),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6588,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z749 79),Z5020,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5834,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2712 49),Z6881,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3739,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5192,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2107 u42 42),Z6079,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2930 49),Z7170,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4033,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1363,(R (R Z5477 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2326,Z6344,Z2326,Z2326⟩,⟨(R u108 Z3116 108),Z7658,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4874 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 Z1527 94),(R (R Z5708 u38 38) u102 102),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2525 113),Z6659,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z768 15),(R Z5059 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z5914,Z1871,Z1871⟩,⟨(R u22 Z2771 22),Z6959,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3767,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1167,(R Z5244 u84 84),Z1167,Z1167⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6123,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z2988 u42 42),Z7342,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4620 u38 38) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1395,Z5532,Z1395,Z1395⟩,⟨Z2364,Z6460,Z2364,Z2364⟩,⟨(R u127 Z3166 127),Z7766,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4926 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5747,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6711,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3317⟩⟩,⟨⟨⟨Z146,Z3637,Z146,Z146⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5112,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1989,Z5981,Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z7006,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1260,(R Z5269 u84 84),Z1260,Z1260⟩,⟨Z2235,Z6166,Z2235,Z2235⟩,⟨Z3013,Z7450,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z513 15),(R Z4770 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1411,Z5561,Z1411,Z1411⟩,⟨(R Z2398 u102 102),Z6540,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u94 Z3218 94)⟩,⟨⟨(R Z695 u30 30),Z4964,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5774,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6745,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z731 15),Z5002,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,(R (R Z5808 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2678,Z6821,Z2678,Z2678⟩⟩,⟨⟨(R Z188 u84 84),Z3699,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z990,(R (R Z5163 u38 38) u102 102),Z990,Z990⟩,⟨(R u104 Z2076 104),Z6040,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2898 88),Z7114,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3876,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u82 Z1323 82),(R Z5310 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u108 Z2293 108),Z6291,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3093,Z7629,Z3093,Z3093⟩⟩,⟨⟨Z576,Z4854,Z576,Z576⟩,⟨Z1465,Z5648,Z1465,Z1465⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6599,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z753 79),(R (R Z5025 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5856,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2731 113),Z6889,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3745,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5222 u84 84),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6091,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2946 113),Z7297,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4239 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨Z2338,Z6412,Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z7675,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4899,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1533 94),Z5715,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2530 113),Z6667,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),Z5938,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2801 u86 86),Z6970,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3794,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1218 88),(R Z5248 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2203,Z6135,Z2203,Z2203⟩,⟨Z2992,Z7411,Z2992,Z2992⟩⟩,⟨⟨Z491,Z4741,Z491,Z491⟩,⟨Z1399,Z5540,Z1399,Z1399⟩,⟨(R (R Z2373 u38 38) u42 42),Z6480,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3183,Z7794,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z660 79),(R Z4931 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5751,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6716,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3323⟩⟩,⟨⟨⟨Z150,Z3644,Z150,Z150⟩,⟨Z922,(R (R Z5129 u38 38) u102 102),Z922,Z922⟩,⟨(R Z2002 u40 40),Z5991,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),Z7034,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3843,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u81 81),(R Z5276 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6242,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3025 63),Z7465,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1421,Z5581,Z1421,Z1421⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6556,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u94 Z3223 94)⟩,⟨⟨(R u94 Z705 94),(R (R Z4970 u38 38) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5783,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6767,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z5009,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,(R (R Z5812 u38 38) u102 102),Z1815,Z1815⟩,⟨(R Z2696 u84 84),Z6828,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z192 u84 84),Z3706,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z996 u18 18) u24 24),Z5178,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6056,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2912,Z7128,Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3880,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u82 Z1328 82),(R (R Z5445 u38 38) u102 102),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2302,Z6304,Z2302,Z2302⟩,⟨(R u108 Z3105 108),Z7643,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4862,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1478 94),(R (R Z5663 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2514 49),Z6615,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z760 15),Z5031,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5869,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2739 113),Z6919,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),(R Z5230 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2167 106),Z6099,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2955 113),Z7320,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4407,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5511,Z1382,Z1382⟩,⟨Z2343,Z6436,Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z7684,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4911,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1542 94),(R (R Z5720 u38 38) u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,Z6692,Z2541,Z2541⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z794 79),(R Z5071 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1911,Z5955,Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),Z6978,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3814,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5259 u38 38) u84 84) u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2212 u44 44),Z6147,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3002,Z7424,Z3002,Z3002⟩⟩,⟨⟨(R u106 Z498 106),Z4750,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1403,Z5550,Z1403,Z1403⟩,⟨Z2378,Z6487,Z2378,Z2378⟩,⟨Z3194,Z7852,Z3194,Z3194⟩⟩,⟨⟨Z678,(R Z4935 u84 84),Z678,Z678⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5757 u38 38) u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2595 49),Z6722,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3327⟩⟩,⟨⟨⟨Z159,Z3654,Z159,Z159⟩,⟨Z940,Z5146,Z940,Z940⟩,⟨(R u104 Z2009 104),Z6007,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),Z7056,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3858,Z349,Z349⟩,⟨Z1288,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1288,Z1288⟩,⟨(R u108 Z2275 108),Z6254,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3051 127),Z7570,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4815,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1427,Z5604,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6563,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u94 Z711 94),Z4977,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5790 u38 38) u102 102),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2656,Z6784,Z2656,Z2656⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z745 79),Z5013,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,(R (R Z5816 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2700,Z6852,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3722,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1032 22),Z5187,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2096,Z6067,Z2096,Z2096⟩,⟨(R u49 Z2921 49),Z7144,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u82 Z1334 82),Z5469,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2313,Z6328,Z2313,Z2313⟩,⟨(R u108 Z3111 108),Z7650,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4866,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1482 94),(R (R Z5678 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2518 49),Z6623,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3575,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z764 15),Z5052,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z1859 108),Z5874,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2750,Z6931,Z2750,Z2750⟩⟩,⟨⟨Z244,Z3762,Z244,Z244⟩,⟨(R u88 Z1158 88),(R Z5236 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6108,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2966,Z7335,Z2966,Z2966⟩⟩,⟨⟨Z471,(R (R Z4589 u38 38) u102 102),Z471,Z471⟩,⟨Z1390,Z5519,Z1390,Z1390⟩,⟨Z2348,Z6448,Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z7737,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4919,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5724 u38 38) u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2546 49),Z6703,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5104,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),Z5966,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z6992,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3826,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1236,(R Z5265 u84 84),Z1236,Z1236⟩,⟨(R u108 Z2218 108),Z6159,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3006,Z7432,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4759 u38 38) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1407,(R (R Z5555 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u106 Z2386 106),Z6534,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u94 Z3210 94)⟩,⟨⟨Z689,(R (R Z4957 u38 38) u102 102),Z689,Z689⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5762,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2610 49),Z6730,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3357⟩⟩,⟨⟨⟨Z163,Z3666,Z163,Z163⟩,⟨(R (R Z964 u81 81) u84 84),Z5153,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2062 104),Z6020,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2880 u40 40),Z7074,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3862,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1304,(R Z5289 u84 84),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6264,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3062 127),Z7576,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4822,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1439,Z5613,Z1439,Z1439⟩,⟨(R (R Z2475 u40 40) u44 44),Z6572,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u63 Z3241 63)⟩,⟨⟨Z715,(R (R Z4982 u38 38) u102 102),Z715,Z715⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5794 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2666,Z6806,Z2666,Z2666⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28394 ok28394)

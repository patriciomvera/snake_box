import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s26920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 13959397388) (lf 57349)) (node (lf 1324114369164140550) (lf 117659824472080) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 2007237) (lf 136353133527160) (lf 2007237) (lf 2007237)) (node (lf 8389615675) (lf 127556167467050) (lf 8389615675) (lf 8389615675))) (node (node (lf 40133852209157) (lf 878301993364799516) (lf 1044916484390486036) (lf 40133852209157)) (node (lf 100617327796375) (lf 963869286505037848) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 117655261069376) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 122609506762822) (lf 3162371) (lf 3162371))) (node (node (lf 14161436819) (lf 123158390014048) (lf 882803390747803698) (lf 14161436819)) (node (lf 1459205866317692932) (lf 900818891990171676) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66528037642343) (lf 12818571306) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326251) (lf 134155384815724) (lf 3326251) (lf 3326251))) (node (node (lf 14698111123) (lf 136353133650040) (lf 1098992671576195142) (lf 14698111123)) (node (lf 120410416455883) (lf 123151745286190) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 12818677772) (lf 16846315699) (lf 16846315699)) (node (lf 3490135) (lf 945870280084570120) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 12080930832) (lf 747678909252026388) (lf 1597575)) (node (lf 1342130966965346314) (lf 112163608395792) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1843415) (lf 112162400370742) (lf 1843415) (lf 1843415)) (node (lf 70926889558125) (lf 122607492628530) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2885902347) (lf 1116999920441557020) (lf 882796792604295206) (lf 2885902347)) (node (lf 12416639157) (lf 7379535382582227583000) (lf 12416639157) (lf 12416639157)) (node (lf 1892581) (lf 8043708267617806041160) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 945866978798223434) (lf 3326217) (lf 3326217))) (node (node (lf 1677910035) (lf 1008913531129298998) (lf 8560172056890246201400) (lf 1677910035)) (node (lf 98530627489893313900199942) (lf 1134992876326354972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742763) (lf 105012487602184) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 7305577260705321746440) (lf 3359035) (lf 3359035))) (node (node (lf 270363) (lf 1117012567442522202) (lf 9003056054142271029322) (lf 270363)) (node (lf 13758972100) (lf 963883575726948398) (lf 13758972100) (lf 13758972100)) (node (lf 139104933028069) (lf 1004411578487455764) (lf 139104933028069) (lf 139104933028069)) (node (lf 3490145) (lf 828743699054886924) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 13087146000) (lf 9002812830075578630164) (lf 4630683653)) (node (lf 100617462112403) (lf 1135030259721961488) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711950489) (lf 963870383332311094) (lf 16711950489) (lf 16711950489)) (node (lf 909407) (lf 105015709237304) (lf 909407) (lf 909407))) (node (node (lf 3154255887) (lf 119857706909742) (lf 1098969576328888358) (lf 3154255887)) (node (lf 12550824091) (lf 963882480644571160) (lf 12550824091) (lf 12550824091)) (node (lf 7852597349) (lf 981897982155374670) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 14966980716) (lf 3293461) (lf 3293461))) (node (node (lf 7896026202252887867526) (lf 109955995164736) (lf 1044936275599786040) (lf 7896026202252887867526)) (node (lf 57729259970569) (lf 8043744272225569259548) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 74772965220360) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 74774038790152) (lf 3260741) (lf 3260741))) (node (node (lf 1237135) (lf 819738698689216528) (lf 9003056058540317540434) (lf 1237135)) (node (lf 8781650092566125297862) (lf 1135043453861691438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 1098959680724262932) (lf 7986798647) (lf 7986798647)) (node (lf 3285391) (lf 1098969576328445964) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79187223900077411688054791) (lf 112163273506840) (lf 8560181044298291658772) (lf 79187223900077411688054791)) (node (lf 1098979476296319124) (lf 837753097467314200) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 112163608395840) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 1004418178778546244) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1224996691971784712) (lf 102266661527610) (lf 1044943972181000234) (lf 1224996691971784712)) (node (lf 1564855) (lf 1008889886931681304) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 8265123242996786741326) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 127556167467100) (lf 3490079) (lf 3490079))) (node (node (lf 12416393365) (lf 963880284506996808) (lf 1044949475913433156) (lf 12416393365)) (node (lf 114912455598217) (lf 123157382692910) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990771) (lf 122607492284428) (lf 1990771) (lf 1990771)) (node (lf 3293515) (lf 936856483759947784) (lf 3293515) (lf 3293515))) (node (node (lf 10805813401) (lf 981870486713761808) (lf 10805813401) (lf 10805813401)) (node (lf 63227757748243) (lf 123157382692928) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621122665) (lf 122606687322150) (lf 70926621122665) (lf 70926621122665)) (node (lf 3473785) (lf 1098979471933243404) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155655) (lf 10939293760) (lf 1044950569250865164) (lf 155655)) (node (lf 1515687) (lf 100059853537296) (lf 1515687) (lf 1515687)) (node (lf 134154513055892) (lf 117659824685142) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255135803) (lf 134155384815658) (lf 8255135803) (lf 8255135803))) (node (node (lf 9740205143286557491204) (lf 900827138327379996) (lf 9003056024455457079316) (lf 9740205143286557491204)) (node (lf 9076653869361651925142) (lf 1135006072345427992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922144) (lf 123152819290176) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3227907) (lf 108864469696582) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496389) (lf 136351522422851) (lf 8560181060790966075442) (lf 15944596496389)) (node (lf 13758963909) (lf 1116991674104348700) (lf 13758963909) (lf 13758963909)) (node (lf 62129454227529) (lf 122608834625599) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457327) (lf 891787497707765768) (lf 3457327) (lf 3457327))) (node (node (lf 1286173) (lf 1135020366734786638) (lf 108858899660870) (lf 1286173)) (node (lf 129206375243915) (lf 112163608395822) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727597867123) (lf 134155384815628) (lf 68727597867123) (lf 68727597867123)) (node (lf 3440987) (lf 1098992667415445512) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 102265520603152) (lf 909808493555695636) (lf 1335443)) (node (lf 11142112669538808283150) (lf 1117002666804314128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101255881) (lf 1116992771199598646) (lf 15101255881) (lf 15101255881)) (node (lf 114852675792889672658419804) (lf 1098983324385181746) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13624369291) (lf 13087703086) (lf 936857585284857894) (lf 13624369291)) (node (lf 16711622839) (lf 112160387104792) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 8265105225299742343240) (lf 1876131) (lf 1876131)) (node (lf 3260685) (lf 1044946177043005514) (lf 3260685) (lf 3260685))) (node (node (lf 3691175955) (lf 1135007172595253302) (lf 891813887463702584) (lf 3691175955)) (node (lf 127007486189767) (lf 8265042150715703230492) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 1004403881100640264) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 8559955857719852957704) (lf 3522875) (lf 3522875))) (node (node (lf 188431) (lf 123158389456992) (lf 115462680445010) (lf 188431)) (node (lf 43435743043599) (lf 1008923970718318638) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549861) (lf 122609506353172) (lf 16980549861) (lf 16980549861)) (node (lf 3195235) (lf 114359141564428) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221666949) (lf 138551552344080) (lf 936849887495389204) (lf 13221666949)) (node (lf 8929061901273753084066) (lf 810733705034432536) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626206978123) (lf 9298276005921082507318) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 122607895412792) (lf 2105583) (lf 2105583))) (node (node (lf 3154239495) (lf 123158389325870) (lf 97863783039018) (lf 3154239495)) (node (lf 2072763) (lf 1117004867975446552) (lf 2072763) (lf 2072763)) (node (lf 7315693637) (lf 1117010369023246422) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 115461539463250) (lf 3473689) (lf 3473689))) (node (node (lf 18143619751945) (lf 113260637044800) (lf 9003056044246666379320) (lf 18143619751945)) (node (lf 1477237857281671176) (lf 9150566931048665137180) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449960495) (lf 1044940126038065160) (lf 7449960495) (lf 7449960495)) (node (lf 3211591) (lf 801715506637062152) (lf 3211591) (lf 3211591))) (node (node (lf 8191210140627507527822) (lf 927825091356721168) (lf 134148204101724) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 927841590876684342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 1004400584578973734) (lf 16712130791) (lf 16712130791)) (node (lf 3482023) (lf 891810587452260364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 981891931351760920) (lf 909808494763917332) (lf 13355786375)) (node (lf 65424767508531) (lf 927825091356901400) (lf 65424767508531) (lf 65424767508531)) (node (lf 1567320846489067610) (lf 109958679560256) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067553) (lf 1044942878508122180) (lf 8658067553) (lf 8658067553))) (node (node (lf 1812111379) (lf 13087703104) (lf 13959397418) (lf 1812111379)) (node (lf 1441222253865320480) (lf 9298275989428408090648) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6912794663) (lf 9298140915524447191126) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 7248535644) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 1008916280780783688) (lf 945863681135755332) (lf 1269787)) (node (lf 15638077641) (lf 1116992771199516718) (lf 15638077641) (lf 15638077641)) (node (lf 7852679219) (lf 107758515421196) (lf 7852679219) (lf 7852679219)) (node (lf 3457359) (lf 882780301003620360) (lf 3457359) (lf 3457359))) (node (node (lf 1368227) (lf 102258474074128) (lf 1368227) (lf 1368227)) (node (lf 12470512453668770955282) (lf 112163609280584) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259515496) (lf 1098983323579875366) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3219847) (lf 1044942872669356044) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 138549404860483) (lf 7248510988) (lf 1106053)) (node (lf 15637733513) (lf 900822184887795728) (lf 15637733513) (lf 15637733513)) (node (lf 65426780905495) (lf 123157382824032) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980598971) (lf 891817741525762098) (lf 16980598971) (lf 16980598971))) (node (node (lf 900803497552822404) (lf 927848736091652124) (lf 114360349704230) (lf 900803497552822404)) (node (lf 35737953558553) (lf 918834389742698520) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 1135043453861691456) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 1044943972181205062) (lf 3318163) (lf 3318163))) (node (node (lf 1243008891726479364) (lf 100066497396790) (lf 1044949474705473586) (lf 1243008891726479364)) (node (lf 13758931077) (lf 9150422815860589019164) (lf 13758931077) (lf 13758931077)) (node (lf 13282196222757368004680) (lf 115461539487826) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195187) (lf 1044909887320064008) (lf 3195187) (lf 3195187))) (node (node (lf 51129505521685) (lf 1008923977362178134) (lf 1098987168515063878) (lf 51129505521685)) (node (lf 8634004080183119200394) (lf 1008916274136809518) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1675407239156768882) (lf 1004400583371014164) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3277149) (lf 9002956938666584981512) (lf 3277149) (lf 3277149)))) (node (node (node (lf 872488965) (lf 13691543568) (lf 6789203541226405904404) (lf 872488965)) (node (lf 1466419) (lf 13691125776) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 9150485880549023481910) (lf 1843401) (lf 1843401)) (node (lf 17249050869) (lf 891817741928415288) (lf 17249050869) (lf 17249050869))) (node (node (lf 9887580933094851559428) (lf 107214866432046) (lf 9002902911963730853926) (lf 9887580933094851559428)) (node (lf 1116994424628740248) (lf 1116976278525181976) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892515) (lf 9298140907827865796680) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 115462681124946) (lf 3375377) (lf 3375377))) (node (node (lf 10268893331) (lf 112162669617210) (lf 909828287046959160) (lf 10268893331)) (node (lf 7896134315035445444742) (lf 963882480913006620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 891817738707189768) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 7748380183268449107976) (lf 3440961) (lf 3440961))) (node (node (lf 1319063) (lf 136352529055856) (lf 134154378182748) (lf 1319063)) (node (lf 100949364644899552838074382) (lf 1008926169741606958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 81370236551188) (lf 2023543) (lf 2023543)) (node (lf 3211625) (lf 81371108376588) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1543577607) (lf 819744752580083736) (lf 9002839851673342902292) (lf 1543577607)) (node (lf 12416622771) (lf 918820096091324440) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357895706) (lf 102262098100282) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 891820484734795844) (lf 2056431) (lf 2056431))) (node (node (lf 13892706443) (lf 136350381572142) (lf 891820483057057834) (lf 13892706443)) (node (lf 2072733) (lf 9298086838244058185752) (lf 2072733) (lf 2072733)) (node (lf 827461) (lf 1135026966556016730) (lf 827461) (lf 827461)) (node (lf 3375389) (lf 1044950569250971730) (lf 3375389) (lf 3375389))) (node (node (lf 84626873552489231146975240) (lf 10939662400) (lf 7748524331441874059332) (lf 84626873552489231146975240)) (node (lf 110514274869385) (lf 1134992876326748188) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 1098953083654496264) (lf 16040911055) (lf 16040911055)) (node (lf 3375433) (lf 7305739390291907379208) (lf 3375433) (lf 3375433))) (node (node (lf 4362346525) (lf 1116976278524854288) (lf 4362346525) (lf 4362346525)) (node (lf 123709085556937) (lf 102266661503034) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781975) (lf 1004410480183771174) (lf 16577781975) (lf 16577781975)) (node (lf 3277173) (lf 97863783038988) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355901063) (lf 1116999920173121560) (lf 945870280889876500) (lf 13355901063)) (node (lf 30239992635415) (lf 83570400280600) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 119860458373184) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 107764958199876) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570224147) (lf 13691682979) (lf 7248511018) (lf 5570224147)) (node (lf 614467) (lf 927827290380156956) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1135026961187209306) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 127556167499880) (lf 3162407) (lf 3162407))) (node (node (lf 6107144219) (lf 1135017068199903304) (lf 1044942872938086468) (lf 6107144219)) (node (lf 8560226109437932765320) (lf 1008908577555300398) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7718199347) (lf 111063492804620) (lf 7718199347) (lf 7718199347)) (node (lf 3227987) (lf 7748524298456525225992) (lf 3227987) (lf 3227987))) (node (node (lf 19596607492) (lf 123151745138704) (lf 19596607492) (lf 19596607492)) (node (lf 14698569875) (lf 1008916279774150728) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710125199416) (lf 122608700391466) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 3441021) (lf 108857825738764) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 89620666875920) (lf 134148204101644) (lf 1597573)) (node (lf 127555698213000) (lf 117653516058640) (lf 127555698213000) (lf 127555698213000)) (node (lf 12618104422856248573974) (lf 837769590544482358) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 945860937054306354) (lf 2072701) (lf 2072701))) (node (node (lf 2885787659) (lf 1008895937198424092) (lf 828753597075750950) (lf 2885787659)) (node (lf 1405158271937331224) (lf 819738702581776408) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942183) (lf 1008918480139583560) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 1098987173548294214) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 927841589735833654) (lf 7305793459875714990136) (lf 10537312389)) (node (lf 56630687899719) (lf 981870486714056732) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 860268901815189512) (lf 1925227) (lf 1925227)) (node (lf 3473719) (lf 666607514460258312) (lf 3473719) (lf 3473719))) (node (node (lf 85837127537679366701088780) (lf 1008926174237950042) (lf 9002956974950468698186) (lf 85837127537679366701088780)) (node (lf 114362968260804) (lf 119860458373166) (lf 114362968260804) (lf 114362968260804)) (node (lf 139104933028083) (lf 882810540257738772) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375457) (lf 1044909887589253128) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 119859854393360) (lf 936846588960456724) (lf 1409392645)) (node (lf 1378164162030911539) (lf 1117010363385823248) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 1646745) (lf 1008918478931623990) (lf 1646745) (lf 1646745)) (node (lf 1056879) (lf 114362028589112) (lf 1056879) (lf 1056879))) (node (node (lf 1206980094371930116) (lf 13691543598) (lf 1098992669428711462) (lf 1206980094371930116)) (node (lf 67623924949019) (lf 8265042148516679974936) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990851) (lf 1117002666804641864) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 14966980700) (lf 3522833) (lf 3522833))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 114361558204472) (lf 14429642899)) (node (lf 1646665) (lf 1117004868243882012) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868458) (lf 122609506254856) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3547567) (lf 891787497708011528) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 1135043458626453624) (lf 1044950569250947154) (lf 1269911)) (node (lf 114912858267791) (lf 1117015860944044078) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147447) (lf 81371108990996) (lf 8121147447) (lf 8121147447)) (node (lf 3195245) (lf 882796790993436684) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764852231) (lf 83567380529176) (lf 8560172037099036901396) (lf 4764852231)) (node (lf 134702322573461) (lf 9150287705672744402968) (lf 134702322573461) (lf 134702322573461)) (node (lf 999919527894007962) (lf 8265042167208377647162) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023647) (lf 114362363404356) (lf 2023647) (lf 2023647))) (node (node (lf 18143082815497) (lf 100067639058486) (lf 107759387836458) (lf 18143082815497)) (node (lf 516155) (lf 8265123213309972791320) (lf 516155) (lf 516155)) (node (lf 134155989721284) (lf 136353133035632) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359007) (lf 122609640243282) (lf 3359007) (lf 3359007))) (node (node (lf 10330428900450345598984) (lf 136352529055808) (lf 9002902928456405270596) (lf 10330428900450345598984)) (node (lf 15638012103) (lf 12080119854) (lf 15638012103) (lf 15638012103)) (node (lf 1657386792662171752) (lf 122605478772748) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539273) (lf 828737105475076104) (lf 3539273) (lf 3539273))) (node (node (lf 6509830169) (lf 85766202163216) (lf 6509830169) (lf 6509830169)) (node (lf 123159329751240) (lf 109963242963008) (lf 123159329751240) (lf 123159329751240)) (node (lf 2039929) (lf 945860936248999974) (lf 2039929) (lf 2039929)) (node (lf 3342711) (lf 945857082320945164) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13745036271623) (lf 107212853067804) (lf 1098992668220751892) (lf 13745036271623)) (node (lf 93696104730989123407855638) (lf 98966247571480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 138552156323904) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 1098986069003329604) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013707411) (lf 119858848358490) (lf 7305793456577180106802) (lf 12013707411)) (node (lf 1663171) (lf 85769423536156) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 9298276029010826690656) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 1099005860212703327) (lf 3326247) (lf 3326247))) (node (node (lf 6107127819) (lf 117661435977814) (lf 8560199086184591867974) (lf 6107127819)) (node (lf 12175328519692063694914) (lf 13690732590) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662515) (lf 6174531596) (lf 16443662515) (lf 16443662515)) (node (lf 3359063) (lf 7748542312855034740744) (lf 3359063) (lf 3359063))) (node (node (lf 30239724199943) (lf 102266661453840) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728661) (lf 117661435854934) (lf 1728661) (lf 1728661)) (node (lf 2056315) (lf 14966980650) (lf 2056315) (lf 2056315)) (node (lf 3383707) (lf 945866977925742604) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 127557308317708) (lf 90117)) (node (lf 12282290311) (lf 123157382692880) (lf 12282290311) (lf 12282290311)) (node (lf 1613973) (lf 138552156782716) (lf 1613973) (lf 1613973)) (node (lf 8255332443) (lf 127558314950698) (lf 8255332443) (lf 8255332443))) (node (node (lf 40133852274697) (lf 837759151358033948) (lf 81371108966420) (lf 40133852274697)) (node (lf 135801968418983) (lf 1008905282778824728) (lf 135801968418983) (lf 135801968418983)) (node (lf 70925010313249) (lf 1117010363385823296) (lf 70925010313249) (lf 70925010313249)) (node (lf 3187075) (lf 945864786217418822) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 12080930928) (lf 9002893911361545863218) (lf 7748434236364146507923)) (node (lf 11953940559313576148996) (lf 112162266906652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243913) (lf 105015306608690) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359023) (lf 666607512983797768) (lf 3359023) (lf 3359023))) (node (node (lf 14698111115) (lf 138552156643452) (lf 945864779573641286) (lf 14698111115)) (node (lf 129206509478091) (lf 7516717102) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 134148203733004) (lf 16309182643) (lf 16309182643)) (node (lf 3539287) (lf 114358336847880) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1204363) (lf 13087703056) (lf 9002758786880050085908) (lf 1204363)) (node (lf 25841409253391) (lf 927851479636181008) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761481) (lf 927841584031465526) (lf 1761481) (lf 1761481)) (node (lf 70926889558109) (lf 1044940128856637490) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5033385995) (lf 1134996726765027356) (lf 8560172046994641551398) (lf 5033385995)) (node (lf 101717107974297) (lf 837753101091291160) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925349) (lf 8265069196502723313736) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 111063492952138) (lf 3178765) (lf 3178765))) (node (node (lf 1677910023) (lf 100066497790006) (lf 882806689282687032) (lf 1677910023)) (node (lf 98531217785703672605851654) (lf 918844285615931420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960523) (lf 122604673646600) (lf 7449960523) (lf 7449960523)) (node (lf 3391803) (lf 7453151213295266594824) (lf 3391803) (lf 3391803))) (node (node (lf 270359) (lf 1135026963804553306) (lf 1098989367538319434) (lf 270359)) (node (lf 13960323268) (lf 1008919572671741998) (lf 13960323268) (lf 13960323268)) (node (lf 16980582645) (lf 909832138022010900) (lf 16980582645) (lf 16980582645)) (node (lf 3514795) (lf 882786895388639244) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 136350381572112) (lf 7231952420594004721684) (lf 565253)) (node (lf 133602945179827) (lf 136347495825424) (lf 133602945179827) (lf 133602945179827)) (node (lf 1117015867253129368) (lf 1008906379606097974) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 115457138689183988937637950) (lf 122607895281720) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301739535) (lf 119859854393390) (lf 9003056034351061729318) (lf 5301739535)) (node (lf 1126004372998078618) (lf 981896879154085912) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 1008919579919646798) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 134154378797172) (lf 3326229) (lf 3326229))) (node (node (lf 1253401) (lf 13691543616) (lf 101162318266424) (lf 1253401)) (node (lf 1477237857281687620) (lf 8265105201110486532124) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584211023) (lf 105012488011784) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 1098953083654062088) (lf 3293509) (lf 3293509))) (node (node (lf 1564823) (lf 837753097467133968) (lf 1098993765584830546) (lf 1564823)) (node (lf 8191291231262545068174) (lf 837769598329110582) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986667575) (lf 1099000914557960212) (lf 7986667575) (lf 7986667575)) (node (lf 3375473) (lf 101158828195852) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597689991) (lf 927831143637172248) (lf 891794097328144404) (lf 9597689991)) (node (lf 1499191) (lf 83567179055128) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 927851479636181056) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 107764958068804) (lf 2105473) (lf 2105473))) (node (node (lf 1224996691971768328) (lf 107214867431482) (lf 1098987168514752554) (lf 1224996691971768328)) (node (lf 1441187619047669792) (lf 9150593950447406153752) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047274535) (lf 9298140911126400680014) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 127550328922204) (lf 3522847) (lf 3522847))) (node (node (lf 10805780617) (lf 981894680869027912) (lf 114362363510852) (lf 10805780617)) (node (lf 15638012101) (lf 136351522422830) (lf 15638012101) (lf 15638012101)) (node (lf 7986913395) (lf 105015708942348) (lf 7986913395) (lf 7986913395)) (node (lf 3342667) (lf 7748515291257270468616) (lf 3342667) (lf 3342667))) (node (node (lf 15100813469) (lf 1008892084880637968) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668972421186) (lf 12080513088) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122617) (lf 1044957720237375526) (lf 70926621122617) (lf 70926621122617)) (node (lf 3506553) (lf 891820483057057804) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 13691543619) (lf 115455969345548) (lf 155659)) (node (lf 1368201) (lf 900819985864507408) (lf 1368201) (lf 1368201)) (node (lf 1761367) (lf 1117010367412633686) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 1004403883919212594) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268778631) (lf 112161126055964) (lf 1098959680724369428) (lf 10268778631)) (node (lf 9076653869361651826838) (lf 6863008534118911098904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821457) (lf 1117015860944044096) (lf 17248821457) (lf 17248821457)) (node (lf 3260675) (lf 108858027245638) (lf 3260675) (lf 3260675))) (node (node (lf 10182728842672787832836) (lf 138550546030716) (lf 891810590002561074) (lf 10182728842672787832836)) (node (lf 15369576645) (lf 819740898383806492) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 108864469721158) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 114358336192520) (lf 3506479) (lf 3506479))) (node (node (lf 15944730714125) (lf 1135020368882270286) (lf 1098987168514932806) (lf 15944730714125)) (node (lf 129207314800843) (lf 927851479636181038) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867109) (lf 860278798225293332) (lf 68727597867109) (lf 68727597867109)) (node (lf 3490139) (lf 945830694713180168) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 107214866432016) (lf 114359141744660) (lf 1597587)) (node (lf 11142328850567594852390) (lf 1135017065582231568) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16711950551) (lf 1135007169977516086) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227619420) (lf 1099000916571226162) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 111061010333835) (lf 100066497314862) (lf 7748524314949199642662) (lf 111061010333835)) (node (lf 12416622745) (lf 927825091357048856) (lf 12416622745) (lf 12416622745)) (node (lf 1925351) (lf 963880278936961096) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 111063493083210) (lf 3293453) (lf 3293453))) (node (node (lf 5838659603) (lf 1135014320695902262) (lf 8560181064089500958776) (lf 5838659603)) (node (lf 113812943986823) (lf 900805694897848348) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 882810539452432392) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 666607518889443336) (lf 3350935) (lf 3350935))) (node (node (lf 778255) (lf 1117015865977405536) (lf 1098993771758911570) (lf 778255)) (node (lf 61028197523471) (lf 117655261069358) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980549813) (lf 945860935041040404) (lf 16980549813) (lf 16980549813)) (node (lf 3309923) (lf 945837291111350284) (lf 3309923) (lf 3309923)))) (node (node (node (lf 107762072748165) (lf 878287699444989976) (lf 828743701471100948) (lf 107762072748165)) (node (lf 8929043885775664726162) (lf 6715317487938654404632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398212635) (lf 900822184887844922) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 1098983324787834936) (lf 2105567) (lf 2105567))) (node (node (lf 5301723143) (lf 10939662382) (lf 882806686598234154) (lf 5301723143)) (node (lf 16980074653) (lf 7896134288639582126104) (lf 16980074653) (lf 16980074653)) (node (lf 893029) (lf 1135024767532761174) (lf 893029) (lf 893029)) (node (lf 3490073) (lf 115455097012306) (lf 3490073) (lf 3490073))) (node (node (lf 31338296188949) (lf 117658683621440) (lf 1098979471933669432) (lf 31338296188949)) (node (lf 114912455614661) (lf 1008892085954936860) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927727) (lf 105012488142856) (lf 7449927727) (lf 7449927727)) (node (lf 3260743) (lf 8560090965708674318344) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 981868287690473488) (lf 1099005860212736104) (lf 1318945)) (node (lf 114912858317001) (lf 1008906384169500726) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130743) (lf 1004403883113906214) (lf 16712130743) (lf 16712130743)) (node (lf 3506545) (lf 945853783786012684) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11208351879) (lf 1008895936929988632) (lf 8560199058696801173524) (lf 11208351879)) (node (lf 31339772698647) (lf 963853888912736280) (lf 31339772698647) (lf 31339772698647)) (node (lf 1567305453124927516) (lf 1117002666804314176) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067521) (lf 1044942872669577284) (lf 8658067521) (lf 8658067521))) (node (node (lf 3422724115) (lf 109963243708488) (lf 127557308317738) (lf 3422724115)) (node (lf 1597507) (lf 85766202310684) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 1117010363386036310) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 134153237332060) (lf 3260709) (lf 3260709))) (node (node (lf 1946378259) (lf 109958679560259) (lf 1044942872669552708) (lf 1946378259)) (node (lf 14027399305) (lf 102258876825646) (lf 14027399305) (lf 14027399305)) (node (lf 7986896947) (lf 122608700391436) (lf 7986896947) (lf 7986896947)) (node (lf 3490127) (lf 9002893888271801679880) (lf 3490127) (lf 3490127))) (node (node (lf 1466531) (lf 4295344144) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 927851486481334344) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515448) (lf 1098969576328912934) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3375485) (lf 107759387836428) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 89620398407696) (lf 134148203970572) (lf 1138821)) (node (lf 1515657) (lf 109955995140112) (lf 1515657) (lf 1515657)) (node (lf 12618104422856248672326) (lf 1117015864970772576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315739) (lf 1004411580500721714) (lf 16846315739) (lf 16846315739))) (node (node (lf 1138699) (lf 963877533110681628) (lf 801731999311478822) (lf 1138699)) (node (lf 66524816023607) (lf 7600878297068635340824) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 927853686846767176) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 108864469827654) (lf 3326211) (lf 3326211))) (node (node (lf 1243008891927830532) (lf 107214598045750) (lf 1044932977064902706) (lf 1243008891927830532)) (node (lf 8412634141899923931268) (lf 900805692213428252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016103) (lf 14966030399) (lf 16712016103) (lf 16712016103)) (node (lf 3277107) (lf 74774038544392) (lf 3277107) (lf 3277107))) (node (node (lf 51129505521677) (lf 117660831318102) (lf 1044949476316086346) (lf 51129505521677)) (node (lf 8634058123378647646346) (lf 1117002666804314158) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1675405039932162148) (lf 860288693830090772) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3293533) (lf 1044909887320719368) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1409359877) (lf 113260637044752) (lf 7231925398996240449556) (lf 1409359877)) (node (lf 32439284424723) (lf 136353133035536) (lf 32439284424723) (lf 32439284424723)) (node (lf 2040033) (lf 9298059833138968330294) (lf 2040033) (lf 2040033)) (node (lf 140754468946164) (lf 1004411580903374904) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1206973497100812292) (lf 10939269166) (lf 909818390368567334) (lf 1206973497100812292)) (node (lf 1531963) (lf 1134990677303099416) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1008916275210747976) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 13959397439) (lf 3440913) (lf 3440913))) (node (node (lf 10268893319) (lf 927843788759089210) (lf 945870283305795640) (lf 10268893319)) (node (lf 8486430125394151096454) (lf 981896879422521372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 1004411577682149384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 747672311108517896) (lf 3473729) (lf 3473729))) (node (node (lf 1319055) (lf 138549404860528) (lf 127557308350568) (lf 1319055)) (node (lf 114912858300615) (lf 1117012562409111598) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147507) (lf 122605479362580) (lf 8121147507) (lf 8121147507)) (node (lf 3260777) (lf 1098959680723648524) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2617319431) (lf 878301993096364056) (lf 7305793440084505690132) (lf 2617319431)) (node (lf 134702591025331) (lf 8043483061248158040088) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 1116994970222854202) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056415) (lf 1004411581708681284) (lf 2056415) (lf 2056415))) (node (node (lf 13892706439) (lf 136352529055790) (lf 114362363183146) (lf 13892706439)) (node (lf 138550948823196) (lf 963853890657894424) (lf 138550948823196) (lf 138550948823196)) (node (lf 16443580645) (lf 123158993436768) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 1044957723190165586) (lf 3391773) (lf 3391773))) (node (node (lf 10330320810210796666888) (lf 7516741696) (lf 891820484533469252) (lf 10330320810210796666888)) (node (lf 14027399367) (lf 9298275991627431346204) (lf 14027399367) (lf 14027399367)) (node (lf 131407344877774) (lf 1099000913752653832) (lf 131407344877774) (lf 131407344877774)) (node (lf 3424585) (lf 936849886690082824) (lf 3424585) (lf 3424585))) (node (node (lf 6509830173) (lf 1134990677302771728) (lf 6509830173) (lf 6509830173)) (node (lf 1008921229322191048) (lf 900822192135667770) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 1004411579695415334) (lf 16577781943) (lf 16577781943)) (node (lf 3309941) (lf 1098976173398310924) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13356032135) (lf 1134996726496591896) (lf 114359142154260) (lf 13356032135)) (node (lf 65424633258023) (lf 1116976278525034520) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 123158993305664) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 107759388057668) (lf 8657969249) (lf 8657969249))) (node (node (lf 3422773267) (lf 113261778591822) (lf 1099005860212703274) (lf 3422773267)) (node (lf 680003) (lf 963856087935991836) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 9298276025712291807322) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 127550597431391) (lf 3211559) (lf 3211559))) (node (node (lf 3959644179) (lf 1135017065582231619) (lf 9003056050843736145988) (lf 3959644179)) (node (lf 1663051) (lf 102262098051118) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 115461539381260) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 891787499184635912) (lf 3277139) (lf 3277139))) (node (node (lf 19596607492) (lf 136347495284752) (lf 19596607492) (lf 19596607492)) (node (lf 8929206034056095482002) (lf 1117002670831239240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114409) (lf 122608834625578) (lf 16712114409) (lf 16712114409)) (node (lf 3506557) (lf 1044943972181000204) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 107212852920336) (lf 6789149498030877360148) (lf 1138823)) (node (lf 32438747488267) (lf 123151745286160) (lf 32438747488267) (lf 32438747488267)) (node (lf 14430134471) (lf 7379535399074901999670) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084845) (lf 1004418177570586674) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5033271307) (lf 1008913529384468508) (lf 9002839861568947552294) (lf 5033271307)) (node (lf 1405189058732695606) (lf 9150404799263056248856) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942187) (lf 112163608723528) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 1098987168514957382) (lf 3211529) (lf 3211529))) (node (node (lf 12147990677) (lf 963877534855512118) (lf 936856486981173304) (lf 12147990677)) (node (lf 47834057990151) (lf 1008892084880932892) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 666607518017028104) (lf 7449976939) (lf 7449976939)) (node (lf 3506487) (lf 6567707497755597504520) (lf 3506487) (lf 3506487))) (node (node (lf 10478164982626875818004) (lf 1008926176385433690) (lf 1044946171204436042) (lf 10478164982626875818004)) (node (lf 114362968260804) (lf 123158993305646) (lf 114362968260804) (lf 114362968260804)) (node (lf 136905641320629) (lf 882786897200971796) (lf 136905641320629) (lf 136905641320629)) (node (lf 3408225) (lf 9003056017858387312648) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106501) (lf 123156241842192) (lf 801722103706828820) (lf 106501)) (node (lf 1378164161762451474) (lf 1008926169741606928) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 2039961) (lf 112162400763958) (lf 2039961) (lf 2039961)) (node (lf 1007735) (lf 122609506648120) (lf 1007735) (lf 1007735))) (node (node (lf 1171471) (lf 113260637044782) (lf 945847188461338662) (lf 1171471)) (node (lf 67623924883483) (lf 900803495874592792) (lf 67623924883483) (lf 67623924883483)) (node (lf 8929278100447367282850) (lf 1135017065582559304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 127557309030504) (lf 3178773) (lf 3178773))) (node (node (lf 12282159239) (lf 102265521045562) (lf 945857082992246840) (lf 12282159239)) (node (lf 57729259987013) (lf 1135019266753396764) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441399517284) (lf 945860934235734024) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178821) (lf 114358336438280) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 702645106632753168) (lf 115455969427538) (lf 1269903)) (node (lf 131405666967695) (lf 1135030259721961518) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896983) (lf 122605479493652) (lf 7986896983) (lf 7986896983)) (node (lf 3244397) (lf 891803990382395404) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617434119) (lf 107212584779800) (lf 882786898073387028) (lf 2617434119)) (node (lf 12416622741) (lf 9297861658262689251352) (lf 12416622741) (lf 12416622741)) (node (lf 1126021967331868826) (lf 1008918479200059450) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023615) (lf 122609506746436) (lf 2023615) (lf 2023615))) (node (node (lf 10035172900632860393480) (lf 100067638272054) (lf 1098986069003108394) (lf 10035172900632860393480)) (node (lf 516151) (lf 981868289167409176) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 138552156323952) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 1098993770618060882) (lf 3408159) (lf 3408159))) (node (node (lf 10330428900450345582600) (lf 138549404860480) (lf 936859786321412164) (lf 10330428900450345582600)) (node (lf 13490512009) (lf 109963242962990) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200723052) (lf 122606686879756) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162443) (lf 9002839845076273135624) (lf 3162443) (lf 3162443))) (node (node (lf 4362346513) (lf 900805692213133328) (lf 4362346513) (lf 4362346513)) (node (lf 123159329734856) (lf 13691682880) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528440393833) (lf 945847187588923430) (lf 66528440393833) (lf 66528440393833)) (node (lf 3375481) (lf 101161244229644) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40133852209159) (lf 98966986522652) (lf 945837291782946836) (lf 40133852209159)) (node (lf 93696104730989123407757334) (lf 900818891721736216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 963883575726948416) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 1099000917779185732) (lf 17249050849) (lf 17249050849))) (node (node (lf 12013723795) (lf 119859855130714) (lf 936856486578520114) (lf 12013723795)) (node (lf 1728707) (lf 1116978477548290076) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1135043453861691504) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 1099005867393450088) (lf 3162411) (lf 3162411))) (node (node (lf 6107389979) (lf 123158993854560) (lf 945870284245319750) (lf 6107389979)) (node (lf 12175256455500754599946) (lf 113254932676654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880275) (lf 12818546700) (lf 16577880275) (lf 16577880275)) (node (lf 3408215) (lf 909801897694150664) (lf 3408215) (lf 3408215))) (node (node (lf 56628003266567) (lf 12080119824) (lf 56628003266567) (lf 56628003266567)) (node (lf 16443400389) (lf 119860459110490) (lf 16443400389) (lf 16443400389)) (node (lf 8389615731) (lf 122609640030250) (lf 8389615731) (lf 8389615731)) (node (lf 3408255) (lf 111056849027084) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 10939293712) (lf 134154378182668) (lf 155653)) (node (lf 15503646887) (lf 12080513040) (lf 15503646887) (lf 15503646887)) (node (lf 2007189) (lf 1117005969366122574) (lf 2007189) (lf 2007189)) (node (lf 8255332411) (lf 12818677802) (lf 8255332411) (lf 8255332411))) (node (node (lf 9739988966106397196292) (lf 89620667170844) (lf 1098959680724238356) (lf 9739988966106397196292)) (node (lf 7010591510958326464662) (lf 98966247964696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 1008926169741606976) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 945864779774967878) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 12080513091) (lf 936857586090164274) (lf 1220629)) (node (lf 11953940559313576148996) (lf 981883685282988060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755017) (lf 122608700391487) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408175) (lf 828737101985054728) (lf 3408175) (lf 3408175))) (node (node (lf 14698373275) (lf 1008919577168183374) (lf 945864780647383110) (lf 14698373275)) (node (lf 113813212455051) (lf 136347495432238) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224480056519836713138) (lf 134153237331980) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359067) (lf 1044949471886901256) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 100066497314832) (lf 828743699055067156) (lf 1335435)) (node (lf 61026049810471) (lf 981894675969933328) (lf 61026049810471) (lf 61026049810471)) (node (lf 2040023) (lf 1008906378532094006) (lf 2040023) (lf 2040023)) (node (lf 70926889492573) (lf 105015306715186) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5033517067) (lf 1135014318951071772) (lf 882796793678037030) (lf 5033517067)) (node (lf 136901614297269) (lf 9150422813661565763608) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990885) (lf 9150512912042392404040) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 111057050501194) (lf 3195149) (lf 3195149))) (node (node (lf 3691192343) (lf 107214598438966) (lf 9002893914660080746552) (lf 3691192343)) (node (lf 98531217821732469624815622) (lf 7600959364060951412764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255266891) (lf 860285394489851912) (lf 8255266891) (lf 8255266891)) (node (lf 3473723) (lf 936830095480487944) (lf 3473723) (lf 3473723))) (node (node (lf 270351) (lf 1135026965952036954) (lf 115462680313938) (lf 270351)) (node (lf 1695823) (lf 1117005965339246638) (lf 1695823) (lf 1695823)) (node (lf 136905641205941) (lf 1004413777510744084) (lf 136905641205941) (lf 136905641205941)) (node (lf 3539297) (lf 891794094777597964) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000343173) (lf 136352529055760) (lf 7305739396888977145876) (lf 10000343173)) (node (lf 133602810945683) (lf 1135043453861691408) (lf 133602810945683) (lf 133602810945683)) (node (lf 1794139) (lf 9150593966940080570422) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 1044940129259290680) (lf 2105595) (lf 2105595))) (node (node (lf 3154239499) (lf 123156241842222) (lf 1098969576329019430) (lf 3154239499)) (node (lf 1532085) (lf 1008918476918358040) (lf 1532085) (lf 1532085)) (node (lf 860261) (lf 981902380201885782) (lf 860261) (lf 860261)) (node (lf 3375385) (lf 134154378182751) (lf 3375385) (lf 3375385))) (node (node (lf 13745439023113) (lf 13690757184) (lf 1098979471933538360) (lf 13745439023113)) (node (lf 1477220814650114056) (lf 963856089681149980) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584210991) (lf 74773166784520) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 7231925392399170682888) (lf 3342661) (lf 3342661))) (node (node (lf 1826967) (lf 83567178874896) (lf 127550597431388) (lf 1826967)) (node (lf 8781650092566125297806) (lf 100067638247478) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113038991888536552793096246) (lf 122606686912550) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3441009) (lf 107756703268876) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10134560903) (lf 963859940656201752) (lf 9002902902068126203924) (lf 10134560903)) (node (lf 31339772796967) (lf 900803493190025240) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 963880277192015936) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 107758515617860) (lf 8658067577) (lf 8658067577))) (node (node (lf 1204243) (lf 12080930880) (lf 111056849027114) (lf 1204243)) (node (lf 1441222253865320504) (lf 9298167903037351002136) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7986798663) (lf 1117005965339525198) (lf 7986798663) (lf 7986798663)) (node (lf 3178789) (lf 127558314950748) (lf 3178789) (lf 3178789))) (node (node (lf 12416393353) (lf 981894683016511560) (lf 1098992671441977412) (lf 12416393353)) (node (lf 13490495625) (lf 100059853537326) (lf 13490495625) (lf 13490495625)) (node (lf 8255348851) (lf 122607894986764) (lf 8255348851) (lf 8255348851)) (node (lf 3359055) (lf 882780299929878536) (lf 3359055) (lf 3359055))) (node (node (lf 15100813465) (lf 1116978477548142608) (lf 15100813465) (lf 15100813465)) (node (lf 12470404365078690807826) (lf 136351522422848) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 105014501408806) (lf 66528306077753) (lf 66528306077753)) (node (lf 3539321) (lf 114362363183116) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 113260637044803) (lf 1098993765584617484) (lf 548883)) (node (lf 1908903) (lf 1008906378532012048) (lf 1908903) (lf 1908903)) (node (lf 65426781003847) (lf 1135024765922148438) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 882810542271004722) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268778629) (lf 112163273539612) (lf 882796790993469478) (lf 10268778629)) (node (lf 9076653868811560468630) (lf 819738699360550936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206689) (lf 1135030259721961536) (lf 15101206689) (lf 15101206689)) (node (lf 3285391) (lf 122608834805830) (lf 3285391) (lf 3285391))) (node (node (lf 1243008891927830546) (lf 138551552802940) (lf 909824987438334002) (lf 1243008891927830546)) (node (lf 13490495621) (lf 7379517370382741323804) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860044900) (lf 111063492976714) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 945830694041518088) (lf 3522863) (lf 3522863))) (node (node (lf 51129237069845) (lf 981902377450422358) (lf 1044943972449714246) (lf 51129237069845)) (node (lf 8634058124478226456770) (lf 963880277192015918) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724936103172250681444) (lf 1004393986301149204) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3539291) (lf 8560235080896750436360) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 10939269136) (lf 81370034814996) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 117661435084816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101255833) (lf 918844287360761910) (lf 15101255833) (lf 15101255833)) (node (lf 14020102025499227553884) (lf 882810542673657912) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 15944059559947) (lf 107214597963822) (lf 891803991859052582) (lf 15944059559947)) (node (lf 16711622837) (lf 1008889885857677336) (lf 16711622837) (lf 16711622837)) (node (lf 1990887) (lf 9298122893429356281928) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 1098989372571549770) (lf 3326221) (lf 3326221))) (node (node (lf 5838659591) (lf 102265520652346) (lf 891813888537444408) (lf 5838659591)) (node (lf 127008023109831) (lf 9150485866255372320796) (lf 127008023109831) (lf 127008023109831)) (node (lf 137454927306954) (lf 882780300131205128) (lf 137454927306954) (lf 137454927306954)) (node (lf 3375425) (lf 9002677715489687502856) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572614215221262) (lf 1135030262339436640) (lf 127557308317788) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 1117010363385823278) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443547829) (lf 1004418175557320724) (lf 16443547829) (lf 16443547829)) (node (lf 3342691) (lf 81370034634764) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1105927) (lf 89620398587928) (lf 8560117993903508357140) (lf 1105927)) (node (lf 8929061900174174208146) (lf 702645109048705048) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626072694811) (lf 112162668806202) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105535) (lf 1099000916973879352) (lf 2105535) (lf 2105535))) (node (node (lf 5301985295) (lf 7516741678) (lf 101161244229674) (lf 5301985295)) (node (lf 1482909) (lf 927825093638864920) (lf 1482909) (lf 1482909)) (node (lf 7852564549) (lf 1008926176989413466) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 122609640112210) (lf 3522841) (lf 3522841))) (node (node (lf 31337759285257) (lf 119857706909760) (lf 7453376426261984362564) (lf 31337759285257)) (node (lf 13490512069) (lf 9150593952646429409308) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 122604674187272) (lf 7449731119) (lf 7449731119)) (node (lf 3293511) (lf 801715507710803976) (lf 3293511) (lf 3293511))) (node (node (lf 2214830105) (lf 1008889885857349648) (lf 2214830105) (lf 2214830105)) (node (lf 123709085573325) (lf 100067638640694) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577880279) (lf 882810541465698342) (lf 16577880279) (lf 16577880279)) (node (lf 3539313) (lf 97862709297164) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 909808495837659156) (lf 13355835527)) (node (lf 65424767508519) (lf 981868287690653720) (lf 65424767508519) (lf 65424767508519)) (node (lf 1567320846287716380) (lf 1135017065582231616) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658034801) (lf 1044957722250641476) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570207763) (lf 109963242963011) (lf 134154378182698) (lf 5570207763)) (node (lf 565315) (lf 900805692213280796) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1008926170815397978) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 134148203995228) (lf 3309861) (lf 3309861))) (node (node (lf 1946378251) (lf 109964249923656) (lf 107759388033092) (lf 1946378251)) (node (lf 128107132035209) (lf 900822184887795758) (lf 128107132035209) (lf 128107132035209)) (node (lf 8255332435) (lf 108864469516300) (lf 8255332435) (lf 8255332435)) (node (lf 3539279) (lf 7453376393276635529224) (lf 3539279) (lf 3539279))) (node (node (lf 2392068) (lf 109955994992656) (lf 2392068) (lf 2392068)) (node (lf 14430134419) (lf 963880283500363848) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 1099000915765919782) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 3391869) (lf 1098986069003108364) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 83567380201488) (lf 127550597431308) (lf 1204357)) (node (lf 1908921) (lf 13690732560) (lf 1908921) (lf 1908921)) (node (lf 12617996332616565440534) (lf 136351522422896) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846250203) (lf 909832140035276850) (lf 16846250203) (lf 16846250203))) (node (node (lf 1006739467) (lf 981874339434151964) (lf 7453313359374526644262) (lf 1006739467)) (node (lf 66524279136281) (lf 7896026202248525037592) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 963882483865796680) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 108858899685446) (lf 3350935) (lf 3350935))) (node (node (lf 10537345173) (lf 900827140072210486) (lf 97863783383090) (lf 10537345173)) (node (lf 1630279) (lf 112160655540252) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 105012487356424) (lf 16712016101) (lf 16712016101)) (node (lf 3359031) (lf 1098953083653816328) (lf 3359031) (lf 3359031))) (node (node (lf 51129237020685) (lf 1117010368419266646) (lf 945866978596896842) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 1135017065582231598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675407238955417700) (lf 1004403881905946644) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3342685) (lf 74774039199752) (lf 3342685) (lf 3342685)))) (node (node (node (lf 73733) (lf 117660831105040) (lf 7305712375291212873748) (lf 73733)) (node (lf 63225878470707) (lf 1117005965339246608) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843353) (lf 963882482657837110) (lf 1843353) (lf 1843353)) (node (lf 1056891) (lf 909832140437930040) (lf 1056891) (lf 1056891))) (node (node (lf 1206980094371930122) (lf 4496818222) (lf 114360350113830) (lf 1206980094371930122)) (node (lf 32439015923739) (lf 918844285347495960) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 9150593976835685220424) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 13960208476) (lf 3457297) (lf 3457297))) (node (node (lf 12282175639) (lf 981886984287633466) (lf 114361558073400) (lf 12282175639)) (node (lf 8486466154191170060422) (lf 1008918477186793500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 909832137216704520) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 9002758780282980319240) (lf 3506497) (lf 3506497))) (node (node (lf 1564833) (lf 138551552344176) (lf 1099005866386817128) (lf 1564833)) (node (lf 131405666967755) (lf 1135026961187029038) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147495) (lf 1044940126843371540) (lf 8121147495) (lf 8121147495)) (node (lf 3309929) (lf 801731996492808204) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764803079) (lf 837759151089598488) (lf 936856484565254164) (lf 4764803079)) (node (lf 12148170901) (lf 8264843990133075312664) (lf 12148170901) (lf 12148170901)) (node (lf 138003407790235) (lf 918844287629197370) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 909834883244310596) (lf 2056383) (lf 2056383))) (node (node (lf 113259295359110) (lf 138549404860462) (lf 107758314094634) (lf 113259295359110)) (node (lf 1564735) (lf 9150548914451132366872) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 1117015866581385312) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 115461539594322) (lf 3490077) (lf 3490077))) (node (node (lf 10330428900450345598996) (lf 136350381572160) (lf 8560181070686570725444) (lf 10330428900450345598996)) (node (lf 128107132035271) (lf 100067638165550) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856946281) (lf 105013292728332) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457353) (lf 828737104401334280) (lf 3457353) (lf 3457353))) (node (node (lf 2214797329) (lf 85764994203664) (lf 2214797329) (lf 2214797329)) (node (lf 114912791199944) (lf 102266661896250) (lf 114912791199944) (lf 114912791199944)) (node (lf 16577650871) (lf 1004413778718703654) (lf 16577650871) (lf 16577650871)) (node (lf 3342709) (lf 882806686598234124) (lf 3342709) (lf 3342709)))) (node (node (node (lf 7305658333200028598407) (lf 1135014318682636312) (lf 1044949472692207636) (lf 7305658333200028598407)) (node (lf 65424633258007) (lf 1134990677302951960) (lf 65424633258007) (lf 65424633258007)) (node (lf 778327) (lf 13691125824) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 122608700719172) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570256915) (lf 113262785364046) (lf 134148204101674) (lf 5570256915)) (node (lf 1614019) (lf 981870486713909276) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1117015860944175200) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 127558314983528) (lf 3227943) (lf 3227943))) (node (node (lf 6107127827) (lf 1135017070347386952) (lf 1098986069003436100) (lf 6107127827)) (node (lf 58829979639883) (lf 1116994970222805038) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 115455096930316) (lf 16846332147) (lf 16846332147)) (node (lf 3293523) (lf 891787500258377736) (lf 3293523) (lf 3293523))) (node (node (lf 19596607492) (lf 138546786975760) (lf 19596607492) (lf 19596607492)) (node (lf 1728709) (lf 1135017069340753992) (lf 1728709) (lf 1728709)) (node (lf 16712114361) (lf 111063492804650) (lf 16712114361) (lf 16712114361)) (node (lf 3539325) (lf 108858899480588) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 10939121680) (lf 7231871355800711905300) (lf 1204359)) (node (lf 58827831894059) (lf 7516717072) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116066455) (lf 9150422830154240180278) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084829) (lf 97862709403698) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 2885804043) (lf 89620667564060) (lf 936856485773213734) (lf 2885804043)) (node (lf 1405189058262908952) (lf 9297978751853001097240) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942147) (lf 1117004871196672072) (lf 942147) (lf 942147)) (node (lf 3227913) (lf 1099000917913403462) (lf 3227913) (lf 3227913))) (node (node (lf 6641530511650192507012) (lf 981884785264377910) (lf 7748515317645549535288) (lf 6641530511650192507012)) (node (lf 56630687883271) (lf 85769423683612) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255283307) (lf 1004384089891045384) (lf 8255283307) (lf 8255283307)) (node (lf 3211577) (lf 6789068426640514777096) (lf 3211577) (lf 3211577))) (node (node (lf 10478164982626875817996) (lf 119857707090010) (lf 111057922916426) (lf 10478164982626875817996)) (node (lf 114362968260804) (lf 136353133035566) (lf 114362968260804) (lf 114362968260804)) (node (lf 16980549875) (lf 1004410478975811604) (lf 16980549875) (lf 16980549875)) (node (lf 3440993) (lf 1098953083654602760) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 123158389325840) (lf 8560090972305744085012) (lf 4630618117)) (node (lf 1378164162030886930) (lf 1135026961187029008) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 16711950537) (lf 1117004869988712502) (lf 16711950537) (lf 16711950537)) (node (lf 1007727) (lf 945860937456959544) (lf 1007727) (lf 1007727))) (node (node (lf 1140973579) (lf 113262784528430) (lf 1044926379995136038) (lf 1140973579)) (node (lf 11585104751532957909018) (lf 9150485864056349065240) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 9298276015816687157320) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 13960208492) (lf 3195157) (lf 3195157))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 8560235107285029503032) (lf 14429642887)) (node (lf 40136939708425) (lf 7896134290838605381660) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441600868452) (lf 945830694914506760) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3195205) (lf 74772965048328) (lf 3195205) (lf 3195205))) (node (node (lf 1564827) (lf 83565970915344) (lf 1098993765584699474) (lf 1564827)) (node (lf 131405532717255) (lf 136347495825454) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896951) (lf 1098959680724000788) (lf 7986896951) (lf 7986896951)) (node (lf 3260781) (lf 91265639432204) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4764917767) (lf 900827138058944536) (lf 9002893894868871446548) (lf 4764917767)) (node (lf 16443187381) (lf 98966247424024) (lf 16443187381) (lf 16443187381)) (node (lf 1126021967331803290) (lf 112162669199418) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1958111) (lf 945863686705791044) (lf 1958111) (lf 1958111))) (node (node (lf 1224988445433233416) (lf 107214598996022) (lf 114362497417258) (lf 1224988445433233416)) (node (lf 516143) (lf 9150566928849641881624) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 8265105228598277226574) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 1098993765584724050) (lf 3440927) (lf 3440927))) (node (node (lf 10268893321) (lf 112163609141320) (lf 909834884116725828) (lf 10268893321)) (node (lf 14027399365) (lf 13691682862) (lf 14027399365) (lf 14027399365)) (node (lf 1657395039200723048) (lf 12818137100) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3244363) (lf 7305793433487435923464) (lf 3244363) (lf 3244363))) (node (node (lf 6509830161) (lf 112160655245328) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 113261777895488) (lf 1728595) (lf 1728595)) (node (lf 66528440393785) (lf 1004418176765280294) (lf 66528440393785) (lf 66528440393785)) (node (lf 3424633) (lf 1044936275599491084) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13745036271621) (lf 107214464581660) (lf 8560235087493820203028) (lf 13745036271621)) (node (lf 101717107957927) (lf 112162266873880) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 113257214492736) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 909835989198389318) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 123157383241824) (lf 882803389674061874) (lf 12013756563)) (node (lf 1613893) (lf 1134992876326207516) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 122605479125012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244331) (lf 134153237332076) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957988797898440714) (lf 13691543664) (lf 1044949476047650886) (lf 85232590957988797898440714)) (node (lf 12175328513094792527882) (lf 117653516058670) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 14966030348) (lf 16577880243) (lf 16577880243)) (node (lf 3424599) (lf 8560199052099731406856) (lf 3424599) (lf 3424599))) (node (node (lf 56628540137479) (lf 109963242962960) (lf 56628540137479) (lf 56628540137479)) (node (lf 14161584277) (lf 123158993993824) (lf 14161584277) (lf 14161584277)) (node (lf 8389615723) (lf 12818546730) (lf 8389615723) (lf 8389615723)) (node (lf 3441023) (lf 1098989367538040844) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 10939293742) (lf 115454895603724) (lf 548869)) (node (lf 1035927981061849222) (lf 136351522422800) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443285653) (lf 1135020367875637326) (lf 16443285653) (lf 16443285653)) (node (lf 8255266875) (lf 134153237332010) (lf 8255266875) (lf 8255266875))) (node (node (lf 9740205138888510980100) (lf 900809546141335580) (lf 1044916484659019796) (lf 9740205138888510980100)) (node (lf 9076653869361651925158) (lf 1116991673835913240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 1135026961187029056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 1004418178912763974) (lf 3219847) (lf 3219847))) (node (node (lf 15944596496403) (lf 13087703152) (lf 891810588928819250) (lf 15944596496403)) (node (lf 1459221259480481796) (lf 1008905283047260188) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 107764958093380) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440943) (lf 882780298318807048) (lf 3440943) (lf 3440943))) (node (node (lf 8043618171440365453450) (lf 113260637323342) (lf 1044943972181180486) (lf 8043618171440365453450)) (node (lf 129207314784459) (lf 138546787123246) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 134148203995148) (lf 2007157) (lf 2007157)) (node (lf 3391835) (lf 114358336978952) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 107214597963792) (lf 882786895388819476) (lf 1597579)) (node (lf 61026049777679) (lf 109958679560208) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761433) (lf 100063074844726) (lf 1761433) (lf 1761433)) (node (lf 68727329366109) (lf 122607492759602) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624270987) (lf 12080930862) (lf 9002893904764476096550) (lf 13624270987)) (node (lf 12416639129) (lf 900803493190172696) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 8043744296414825070664) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 122609103241290) (lf 3244301) (lf 3244301))) (node (node (lf 5838675991) (lf 1116999922186387510) (lf 936857586492817464) (lf 5838675991)) (node (lf 98531217821735768159698950) (lf 8043681221830785957916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266859) (lf 1004400582565707784) (lf 8255266859) (lf 8255266859)) (node (lf 3506491) (lf 666607517815701512) (lf 3506491) (lf 3506491))) (node (node (lf 221199) (lf 123156241973344) (lf 1044950576230367314) (lf 221199)) (node (lf 61028197556295) (lf 1135020364117164078) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114357) (lf 114362028294164) (lf 16712114357) (lf 16712114357)) (node (lf 3162467) (lf 909808493555515404) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221568645) (lf 138549404860432) (lf 7453313349478921994260) (lf 13221568645)) (node (lf 6863008549520194945170) (lf 702645107840745496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398278219) (lf 1116992771199991862) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 105015709368376) (lf 2105591) (lf 2105591))) (node (node (lf 5301723147) (lf 123151745310766) (lf 882803388063301674) (lf 5301723147)) (node (lf 1532061) (lf 112160387498008) (lf 1532061) (lf 1532061)) (node (lf 7852630117) (lf 1008923977966157910) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 134155385569396) (lf 3424537) (lf 3424537))) (node (node (lf 31337759301641) (lf 13691805760) (lf 1044936275868319800) (lf 31337759301641)) (node (lf 1477237857281687560) (lf 981870488190664732) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449960527) (lf 122604674056200) (lf 7449960527) (lf 7449960527)) (node (lf 3162439) (lf 7305712368694143107080) (lf 3162439) (lf 3162439))) (node (node (lf 1564815) (lf 112160386777104) (lf 1099005860212703324) (lf 1564815)) (node (lf 8781650092566125265038) (lf 900819993112412214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130803) (lf 860285396503117862) (lf 16712130803) (lf 16712130803)) (node (lf 3457393) (lf 7248101388) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11208302727) (lf 963877532842246168) (lf 7748542319452104507412) (lf 11208302727)) (node (lf 31339772796951) (lf 112160386957336) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 1008916274136809536) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 122608700588100) (lf 8658067569) (lf 8658067569))) (node (node (lf 1543675923) (lf 12080144448) (lf 1098989367538040874) (lf 1543675923)) (node (lf 11806492703664705568800) (lf 1116976278525575192) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 8265123247394833252438) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 12818677852) (lf 3195173) (lf 3195173))) (node (node (lf 6789122479188201341064) (lf 1008916278633300040) (lf 8560235113882099269700) (lf 6789122479188201341064)) (node (lf 128106595131529) (lf 900819985864507438) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679251) (lf 107764957872140) (lf 7852679251) (lf 7852679251)) (node (lf 3440975) (lf 8560172030501967134728) (lf 3440975) (lf 3440975))) (node (node (lf 123156108116120) (lf 1134992876326060048) (lf 123156108116120) (lf 123156108116120)) (node (lf 12470512451469747699730) (lf 138550545711168) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 70926621024313) (lf 122606687453222) (lf 70926621024313) (lf 70926621024313)) (node (lf 3187075) (lf 107758314094604) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 9518817189505810874372) (lf 123156241842243) (lf 127550328897548) (lf 9518817189505810874372)) (node (lf 12416508041) (lf 1116992771199516688) (lf 12416508041) (lf 12416508041)) (node (lf 47834326425623) (lf 1008926175378800730) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 1004410480989077554) (lf 16980599003) (lf 16980599003))) (node (node (lf 13490135177) (lf 927831143905607708) (lf 891803990382428198) (lf 13490135177)) (node (lf 1515577) (lf 7379517368183718068248) (lf 1515577) (lf 1515577)) (node (lf 1153045214564843680) (lf 136347495825472) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293443) (lf 1044943978019749958) (lf 3293443) (lf 3293443))) (node (node (lf 1243006692703223812) (lf 878304194132918326) (lf 114361155420210) (lf 1243006692703223812)) (node (lf 15369609413) (lf 9150404801462079504412) (lf 15369609413) (lf 15369609413)) (node (lf 13282160193960349040712) (lf 13960208479) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 74772964802568) (lf 3162419) (lf 3162419))) (node (node (lf 18143888187405) (lf 981902379597906006) (lf 9003056051943247773766) (lf 18143888187405)) (node (lf 8043708269824413548682) (lf 981894675969933358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724936103172250681444) (lf 122605478952980) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3244381) (lf 945830695786921992) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1089541) (lf 109964249595920) (lf 81371108556820) (lf 1089541)) (node (lf 11142328850567594819598) (lf 123158993305616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430052505) (lf 8265042165009354391606) (lf 14430052505) (lf 14430052505)) (node (lf 16980599029) (lf 1004410481391730744) (lf 16980599029) (lf 16980599029))) (node (node (lf 15944059559941) (lf 102265520603182) (lf 891803992932794406) (lf 15944059559941)) (node (lf 16711622809) (lf 83570400428056) (lf 16711622809) (lf 16711622809)) (node (lf 1892547) (lf 8265123239698251857992) (lf 1892547) (lf 1892547)) (node (lf 3162383) (lf 1098989367538212938) (lf 3162383) (lf 3162383))) (node (node (lf 5838921751) (lf 900827140340645946) (lf 909828285973217336) (lf 5838921751)) (node (lf 8486466157489772093634) (lf 9298059818845317169180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 1004410478170505224) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 7231871349203642138632) (lf 3408193) (lf 3408193))) (node (node (lf 1319067) (lf 1135030264486920288) (lf 13959528540) (lf 1319067)) (node (lf 12322920488879339913230) (lf 1135024762163740718) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298276040563618513076) (lf 105013293318164) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3178857) (lf 1044916484389896204) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1006706695) (lf 107214464548888) (lf 828743702544842772) (lf 1006706695)) (node (lf 8929061901273685835922) (lf 7379400274593406222360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 981886979388473402) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 891820491177246788) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723237347941498886) (lf 13087146030) (lf 1098979471933243434) (lf 81605370723237347941498886)) (node (lf 2072757) (lf 9150512885654113337368) (lf 2072757) (lf 2072757)) (node (lf 958565) (lf 1117012568046501978) (lf 958565) (lf 958565)) (node (lf 3244315) (lf 1044950575089516626) (lf 3244315) (lf 3244315))) (node (node (lf 31338296188937) (lf 123156241842240) (lf 936857587298123844) (lf 31338296188937)) (node (lf 128106595147973) (lf 1116978477548830748) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 1098983321566609416) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 7231952413996934955016) (lf 3342663) (lf 3342663))) (node (node (lf 2214830097) (lf 83570400100368) (lf 2214830097) (lf 2214830097)) (node (lf 123709085573321) (lf 1116992775226589238) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880247) (lf 882796792805621798) (lf 16577880247) (lf 16577880247)) (node (lf 3195253) (lf 1044932977064558604) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11208417415) (lf 107212585173016) (lf 9002920916466635718676) (lf 11208417415)) (node (lf 65424767508503) (lf 1008889885857529880) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826911) (lf 117661435084864) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 107759387836479) (lf 8658034785) (lf 8658034785))) (node (node (lf 3422740499) (lf 109964250480712) (lf 115454895603754) (lf 3422740499)) (node (lf 581699) (lf 112160655392796) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 9150593986731289870426) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 134155384815708) (lf 3326245) (lf 3326245))) (node (node (lf 3959660571) (lf 1117002671837872200) (lf 1098986069003305028) (lf 3959660571)) (node (lf 15638012041) (lf 112162668757038) (lf 15638012041) (lf 15638012041)) (node (lf 8255332403) (lf 122608834625548) (lf 8255332403) (lf 8255332403)) (node (lf 3162451) (lf 936857583271591944) (lf 3162451) (lf 3162451))) (node (node (lf 2392164) (lf 117653515911184) (lf 2392164) (lf 2392164)) (node (lf 16309248211) (lf 981894682009878600) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259417144) (lf 107764957872170) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 3416479) (lf 114362497417228) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 107212584452112) (lf 1099005860212703244) (lf 1335429)) (node (lf 1908873) (lf 113254932676624) (lf 1908873) (lf 1908873)) (node (lf 12618104422856248672278) (lf 1135043457619820664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 114362028539954) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812045835) (lf 981891931620196380) (lf 7748461264554416341030) (lf 1812045835)) (node (lf 66524816023577) (lf 8264961083723387158552) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 981896882375311432) (lf 876647) (lf 876647)) (node (lf 3457287) (lf 122608834936902) (lf 3457287) (lf 3457287))) (node (node (lf 12147957909) (lf 112162401181750) (lf 1098976173398655026) (lf 12147957909)) (node (lf 47834058006599) (lf 963856087936139292) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 666607515869544456) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424567) (lf 6124985639985762959368) (lf 3424567) (lf 3424567))) (node (node (lf 10477894764999764770828) (lf 1135024766928781398) (lf 945866979670638666) (lf 10477894764999764770828)) (node (lf 114912724082885) (lf 117661435084846) (lf 114912724082885) (lf 114912724082885)) (node (lf 1675407239156768868) (lf 882786895388991508) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3318163) (lf 1098953083654471688) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 119857706909712) (lf 7453286327881157722132) (lf 4630585349)) (node (lf 63225878437907) (lf 117655261069328) (lf 63225878437907) (lf 63225878437907)) (node (lf 2040009) (lf 981896881167351862) (lf 2040009) (lf 2040009)) (node (lf 1056887) (lf 1004413779926663224) (lf 1056887) (lf 1056887))) (node (node (lf 1206980094170578948) (lf 109964249595950) (lf 1044949473900167206) (lf 1206980094170578948)) (node (lf 67623924949035) (lf 7600959361861928157208) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 9298167929425630068808) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 13959422044) (lf 3490065) (lf 3490065))) (node (node (lf 12282159251) (lf 1008908582051905594) (lf 1044949475108126776) (lf 12282159251)) (node (lf 8486466157489704943750) (lf 112160655933468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 114362028195848) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522881) (lf 882780298319052808) (lf 3522881) (lf 3522881))) (node (node (lf 1826977) (lf 1135043456478969976) (lf 134154378182764) (lf 1826977)) (node (lf 114912858300559) (lf 123152819290158) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147479) (lf 105013293449236) (lf 8121147479) (lf 8121147479)) (node (lf 3178861) (lf 828753594659684364) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2617368583) (lf 89620398735384) (lf 882786896999645204) (lf 2617368583)) (node (lf 16443154611) (lf 702645112269930520) (lf 16443154611) (lf 16443154611)) (node (lf 1126021967331868874) (lf 8043681238323460374586) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023663) (lf 1004413780731969604) (lf 2023663) (lf 2023663))) (node (node (lf 9346855575561) (lf 138551552344110) (lf 1044942872669356074) (lf 9346855575561)) (node (lf 532543) (lf 9298122867041077215256) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 1135030265090900064) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 115455969452114) (lf 3522845) (lf 3522845))) (node (node (lf 10330428896601853558792) (lf 136347495456832) (lf 891820485607211076) (lf 10330428896601853558792)) (node (lf 114912455614601) (lf 102266661453870) (lf 114912455614601) (lf 114912455614601)) (node (lf 70926084186217) (lf 81370235961356) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490121) (lf 8560117987306438590472) (lf 3490121) (lf 3490121))) (node (node (lf 4362346521) (lf 98966515712016) (lf 4362346521) (lf 4362346521)) (node (lf 123159329751244) (lf 1116994974249844794) (lf 123159329751244) (lf 123159329751244)) (node (lf 9150697582724241866934) (lf 122609506500646) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3252619) (lf 114361557778444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 89620667023388) (lf 114359142285332) (lf 1122313)) (node (lf 65424633159703) (lf 819754098428919832) (lf 65424633159703) (lf 65424633159703)) (node (lf 778319) (lf 136353133035584) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 1098986074036666436) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570453523) (lf 117660831875158) (lf 7231952437086679138354) (lf 5570453523)) (node (lf 1630403) (lf 1008892084880785436) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1135030259722092640) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 1099005865245966440) (lf 3309863) (lf 3309863))) (node (node (lf 3959644171) (lf 117661435715670) (lf 936859786455629894) (lf 3959644171)) (node (lf 50033081278475) (lf 109955995140142) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 122609640030220) (lf 16443662547) (lf 16443662547)) (node (lf 3342675) (lf 9002902895471056437256) (lf 3342675) (lf 3342675))) (node (node (lf 1368103) (lf 100067638165520) (lf 1368103) (lf 1368103)) (node (lf 2007251) (lf 113263389343822) (lf 2007251) (lf 2007251)) (node (lf 9445854497302812360888) (lf 13960208426) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 3359103) (lf 1098987168514752524) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 13086605328) (lf 747678908178284564) (lf 1335431)) (node (lf 1342130966160039946) (lf 136347495432208) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 9076798001593970114710) (lf 900819985864589366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 105015306584114) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5033287691) (lf 107212853608476) (lf 7748515307749944885286) (lf 5033287691)) (node (lf 1405189058732695576) (lf 837753097870065688) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 13060808272824844976194) (lf 7896134315027861192776) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293449) (lf 945866985240674378) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 981891933365026870) (lf 882806688208945208) (lf 1237015)) (node (lf 98531217821735768226848834) (lf 1116978477548437532) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742795) (lf 1004393985495842824) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 7231790284410349322248) (lf 3277113) (lf 3277113))) (node (node (lf 87971467575444) (lf 1117012565295038554) (lf 1098989367538188362) (lf 87971467575444)) (node (lf 13960323274) (lf 138552156323886) (lf 13960323274) (lf 13960323274)) (node (lf 16443662517) (lf 891817739512496148) (lf 16443662517) (lf 16443662517)) (node (lf 3473761) (lf 801722100888010764) (lf 3473761) (lf 3473761)))) (node (node (node (lf 172037) (lf 10939662352) (lf 801722104780570644) (lf 172037)) (node (lf 102816619602099) (lf 1117015860944044048) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101141145) (lf 9150512902146787754038) (lf 15101141145) (lf 15101141145)) (node (lf 974959) (lf 1004418177973239864) (lf 974959) (lf 974959))) (node (node (lf 1140973575) (lf 117658683621422) (lf 91266713616422) (lf 1140973575)) (node (lf 11585104751532957843482) (lf 9298059816646293913624) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315726437) (lf 963883583645859918) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 13959528543) (lf 3277077) (lf 3277077))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 945857084065988664) (lf 14429905047)) (node (lf 57729259986953) (lf 8265069172313467502620) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1004418174752014344) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 1044909887320309768) (lf 3227973) (lf 3227973))) (node (node (lf 1826971) (lf 98966247243792) (lf 1044950569519480914) (lf 1826971)) (node (lf 131405532684431) (lf 138546787516462) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798679) (lf 1098983322371915796) (lf 7986798679) (lf 7986798679)) (node (lf 3342701) (lf 91266713174028) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4765048839) (lf 112161126023192) (lf 936857584076898324) (lf 4765048839)) (node (lf 16443154581) (lf 819738698689396760) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956382669815962) (lf 9150566947541339553850) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 945863680263340100) (lf 1958079) (lf 1958079))) (node (node (lf 1224996691971784716) (lf 102266662314042) (lf 945864778902454314) (lf 1224996691971784716)) (node (lf 1564859) (lf 9298140881439586730008) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 963883577471844430) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 1099000918718709842) (lf 3473695) (lf 3473695))) (node (node (lf 10268876937) (lf 112163609403464) (lf 114362363379780) (lf 10268876937)) (node (lf 128107132035269) (lf 117659824472110) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657395039200706664) (lf 105015306240012) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3260747) (lf 7453367386077380771848) (lf 3260747) (lf 3260747))) (node (node (lf 6510092321) (lf 963856087935844368) (lf 6510092321) (lf 6510092321)) (node (lf 50033618214931) (lf 117659824472128) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440295481) (lf 105014501277734) (lf 66528440295481) (lf 66528440295481)) (node (lf 3449251) (lf 101162317971468) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133315338245) (lf 819744752848519196) (lf 945837292856688660) (lf 40133315338245)) (node (lf 135802102669491) (lf 927840489486008344) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 1117005965339246656) (lf 1827023) (lf 1827023)) (node (lf 141304157634784) (lf 114362498408518) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14161240211) (lf 123157382692931) (lf 8560172053591711318066) (lf 14161240211)) (node (lf 1459221259681833026) (lf 98966516006940) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1908841) (lf 122606687084582) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 134148204101727) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 136353133387896) (lf 114362497728582) (lf 14698127515)) (node (lf 12175328519691862294538) (lf 119852807749678) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315731) (lf 127556167467020) (lf 16846315731) (lf 16846315731)) (node (lf 3473751) (lf 9002920909869565952008) (lf 3473751) (lf 3473751))) (node (node (lf 1324114368627269638) (lf 13691682832) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 16443400341) (lf 13691682928) (lf 16443400341) (lf 16443400341)) (node (lf 8389615707) (lf 14966030378) (lf 8389615707) (lf 8389615707)) (node (lf 3473791) (lf 115462680231948) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p26920 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5c17342e585ae0b92171c2d705c51e2e17b91d08e73010418043e785e60f9a190c2ef06410c8e1778322864f0bbc19343e385e60f8a1f2c2f307c911462398450875b11dc1d646af8e721aba39bc7390e6d1ca639c87288e1b1ce438646cd8e721b3235cc7390d7106b63d181ac8dab1e8c36a476b8f461daa3abc7a30f151ade3d186b68e571e8c3ab46cb8f461b2a007c72b001d1bbe39586ee8d5b1cac35646a18e561a82347c7970d1d1e4e3cb87928d571e5c35547758f2e1dd2030c7c900c11f1e3e487c68ed31f243b447558f921d52384c7c90e111df63ef877c8ea71f7c3a947c18fde1fb23c3c7ef0f0d1c8e3f787228dc31fe437046938ff21a4a3c2c7f90f091de63fc87788ecb1fe43b247218ff21c8238ac7f90e291eb63e087d08f231f043c8471f8f821c7a0bec7d702f91e3e3eb878e8ebb1f5c3ae46a78fae1a9a38ec7e90e391b7e3f386de819f1f9c06746818fce1a023b7c7e70edd190e3ff86428f57200c32147a98ff6190a3d3c8010c851b8e3fe86428dc31fdc32145c58fb2171224fc7a9093d1b7e3d3849e8dbb1eb424f46d98f56127a0d6c6e103591b3e36f81ac8d5f1b8c0d646978dba06b2349c6d9035905f6367817c819f1abc06740618d2e0182007c693001d1a3e347800e8d171a2c00746898d12003a342c685001d1a06340800e857b0b6415e42bf85b20afa227c473089d104e23a8412882f11d420b441588ea105220cc47508310ec623b83b0875f11dc1d7437b85e20dea1bfc2f106fd0de6178837887d30bcc1f4448588e21212939c1df24e514e623d8538a4ff077424351cd8cee4732264c529099148e62c19238a3f70bb48fd527d89964832913c2d9244d487e177921ea44b0bd491243c988fe0f22189c2f50625115e23d8456872b0be41ca438f85f20e3a1c6c2f907190f0e23f83c2878311fc1e043c788fe0f1a143c2e1050d0a2e170828a851b0b8414642c385be0b0a103c1e9040d091e0f58246849707ac12543f385f60fca19ac2f70669107e23e841e850b0b84142428985c20a22127c1eb049d09260f58248849b07ac126433385ee0cca197c2f7065d0cc617b833087230be41c8439385f20e4a22fc47b08bd116e23d845a88b311ec22c445d88f61172247c479091d0cde17b8336a4070b84901527b89a616ba93cc79d0d8f1f7c36346db8db606b2924d24906091e063d187808e2f1f7c38b52778b260c143a187d2a4eb1b043e944f989f213c42fb433780e613ec19b430585da0c12939c4710cee1212938c1d124df05bc0cd46d783a61e940cd87390dad49b60ef9262891311c4244526b85c204d414252698f3a1f763ef87dca4cf191c3278632a4cb0bb4020810f24920c12931c4710cee121491482e8a4c306bc0dc8166a4bf148404c849f043e1eb4380c72b0e0149760db81c502cd13d627c84f50cc107860f081668d3f1e5c34f51e58aba1c0e8f28702a4b70304117525989ce15ac139849f04021a543d652578986144292ac09904412f3e1a084c3060929de53b9255178a0a5c5e7525585220a545f24a77950e29dc1498a78a4a7199c31551db85e214a48ed84c8a4a300f418344c9814a0882183c4c9060d1d0e3cb8742a49f03b401f91f7249b47bc08746c18f2e1b020f9c6eb03e5492e176819523f6488c924c7450d871cac36152478a8a0b74060822ca48b19ac173448788e219cc243430385da13241815243806a07d2920c4cb0a420264906821f247f1bec372523d85ee11fc23e83368e1f1f9c387523b899e132c8ba523982020fca13cc2db04f1473616b91cca46f00dc18152358ff21c0a919c79b0da71fbc36952318aba48be8f28764a45b183430584baa45715142ae52298e6a1e863d187a0a44f18240bd82bca44b01241895211893e484429d522381d60442910c4c503e5487e274805f064948760f8921b810e4866373869b8fd21a6a90bc73b060948563dd86e8a4271de43fc86c485ff0bb417f52118f6e1f9c3d3520f8c4e1652906c03b03e9482e28f8536a4130bb418352078a4214da3ddc7d70f751a463a18691240b1bb40f8468d8d1a1f442ca52038baa04fc1445201874a0f528ffc195016d1d6e3ad87e70dc947f601e84d103e147ee2668041060d47e60768110a3ef133c0fa51f583a606b424286d90ff21e628f9c2f30ace03b41f451f1822247be37586bf8f821afa8f6c0b70eb61f9c35151eb824e16dc0ac85ef23bf1b2c3d187e28a7b0b6c09285b904f617bc38a87f90fb514e6307845a892714f424985388f9f147c29d468789821a6c34f86870d221f3c3da859309321442003c0070006477a37cc1350546059a1e2c47f07891a5634a86f8a3d31bdc3a6c7970e99479e321855d0fee47963fc87c28e8f1f9c3ad46838d061d1a37dc7e70df5478e313853aa3bb14848ee47738d1a1dca8f0c4e106451ec634387b08e271a3438947498d0e1d228efc51f06f947763db853aa3b70df437e86fea3b314ec8ebc75b0fce1eda3b0c6670ab91bce3f486f28dfb1a443b046f18fce1bc235ac7d70df904f63cf81398f921ad209bc139027a00b2099c13b026e00b2098c133026200b28eac0c101c1474e39087f90fd50ba616b82e8a3a30cd41e5833680df192c32482f705f20f22035c06b00de0722180c2ed0601473e01a803f00763c0a8e6c1df05cd) (q (ReplayFast.packedGroup 6 0x43c93a8592a74715e412453a1813202da9cfc52124a94e7635386e8a73706540885399821e47bc91053978bb20ac29cac33f09c201541925393807e4dd29c8c64d0cb610042fb538f8676138492b538d89a24e2e021938983ea4e1e37693858e864822180c04306014e0e2778334a7032f1c53d829117b14dfe2018dcca6fb1eb42c9537b8b264de63d686eaa6ef02dc30c818905a54dd608781f38d7e07ca9b9c5690b254dc62c9936f8faa4db637781f4a6d715142ad536985b2180437052c98cea076c9644bf580fe2fac5fa8bd917a62fb433684770a860b5c0ed86010b6e4a8c9b3c7370f554d9602185818d220bfa2bec5810af94d8e300862ca6c300fc0f6535f8b6e17a260bc0cd182d4c7e0ee80c3263e12229aec08926b748640fa535983b24d5e0aa86c70f3a12229aac1850c2e116a91bc669246d4a8695082e6a6a705bc9a8c60105794d3e2e9828ca69b19a42308484a69719dc9a352e583ba4b929a4c30908114d1e0ee8488a68b049c2db8416a6871bbc36e5341826600b41208288a67f0a5409285b904f54cf609f841e94b7118452d533b8b6e17aa584c66f03b22c2299cc46506fd4bae04192eaa66f0afc99982e8a66b0afc999c7230e5d4a7e0ef929ea583182496046398c720ba2998c1db248e19d491a932f8e5a0b9a996c30907020e62973c6e125cd4cae09e80dea65304bc2e181ad0e3609e2993c1dd25c74b8c07051f588e2049c8fa8488a64b014c100532381060562984d30903354c860228090a63f0eb498ec7690f3d4c6e0d382bca63303e412353178f821c1291bc485246e18aa98ac0c301822e92989c3f308114c4617d82f908b14c2e1c0930a8f731ee43b3530f8d5e1db2986c07701c14c2e322864908ba06ec1e253098daa1c9a983c7230e094c1602984e323c14c0e1d783ad09c230141bf530182e60af297fc22100a64bf634786fea5f748dc24252f98d8e1cc417352f789ee0cd2957c60f255d4bd633d848ea5e71df43ce52f185d20674977c6d50e694b9606180de8e274b94182468b8246048411d87130d154bae0928158a45f48bc1d652e78f86156a962d2e701c14a4635687be8b9b17343304c178a9a0eb22bec57d0cc130562a6822c98271444605c7b10dcd301637e86d898031a0437281f497e7030406f4be58cd212125ebc16f0c020afa5b1c66b150f0ba43168a078f821cba03fc07f1801242637187b98efa106203fcc13182a1ee403f867b25722f94503867503b63014951407f940e01fc0ed8be48d4b020c070407f982a305c33387b903122f9495187350e5a1ccc35b92350f8e01fc5438b630a8a4b2c3cb92470fce156c2ae807d0106026429884e3016e14443d886a480ff1ee46098c15182e199c5f292a30e661f1c39692350e6a1adc1638bd70c020b5c0c48909087210b45f98c0b08ea2d8c2a292cb0f2e491c3f3855b0dc201fc04c821d09ce14c42dd80b70d5a1b72602c7330f8e1cd43b586b718094a2e0bf92aea4f34a442ad4c13982a304c3398a0703ba2f9497492a29613122493c8158823304640cf47b9982a281c60092eb18264b1433d8b0917ca19d495287350d6e1dac39987c72516123c0f28a870e5a48d430c82c917ae2d8c2a292c70f2e491c3f3855d0106087427184bf0a7614443d887b8a517073c602cc0525154bae9758c14a5db0dcc1d652eb961219cc0e98be5254a4ba639a87a109114b9e36386b2a5cb1bbc3a252e3827a1222970d2350d614b7e0e08166a5bb0b9c9478158a5b704cc14552d9819a0eba962cc1716122f941698a0716c63054159854501824a943969235045a074433592c5259614bc29892550df64b5e37281eea5ab07442339262a5a7185c22f52d18b8604bc20c52cf8c0205bc16c84670cd2074c23887990f361c8436987c1057e0af40cd819d0c5a18ac3ff80990a4215a407585370f6e1bec38786df043e08ec2e0854b0dc14a762a1929c980b0f441e68bf3180a150c966c0c3075e0cfc2ae52cb81824b2617492a101bd4b1e2a292c5a54a4a4c2ad52c38d8e0552960c17b08a14afe1c08458a57b049c0ac52bb8cd60ba295cc1e3091d4ade2a183aca56b13ec19a52b382e21194958c5ff08a14abe1c0845ca55b132c93e92aba42a14ea954c7cb0ab94a9e1c0855f830a185c22e45598abe18e42ac52a583a24a8e33a82e8a5431adc39a529f8cee0ba294ec0c307594a6e09c80e0a5331f1c2ae52978c1e117294ac543062e0eba949c7370f994a469438488a51f1b2c39a528d862e0d1a945c0e1018630141e68c00a5131214943c7a10f954a168ea80e0a5071d94358528188420cd292dc54d045d492e07091d50ab94916088800b016d48de3e0879aa44749fc90ec13d01c1485e38086dca41f1b843cc51f58d261e62032c06300ca07228f0c68f0db1476e0d687a6a3ab1ae43e651d1818603825e7c66908ce1212401c7290f492006080858304991ffe31584c70c591ff626692168ff711c48fa47f9806a487229ec2950a791fde263920e8fdf131c8f147ed806e2f3a3f4c0a523b51f9e16e925a8fbf0b5c922430785da0c1a3ecc2ed246d1f5e020924a8fa30bbc8f047c9807e47da3d1c041244508b616e822c8f2f076c8ea431f85de0c7a192c2ef064909ee16d827a845f0b74117422985ba08a21bec2f106f908ae16e822a85cf) (ReplayFast.packedGroup 6 0x1bb437386830d3e1d0c3d88e8f1a0e393c6b393ed27d60bbc2708e9f27be0c94043851103aa049c34080d701e603dc357878326893a0e9fa8e29998213140f893f5198213146c593c70dda1d0c7148e831b1538a67148304a7eb362c1058e01806a00ec68a4cc19b16082c6608e011de1479604d837c9d1f00d474783049c0333049f98d7f0996352401a8e0103e2026437286ed0dd21bec35587bb043e02cc29b853b0a8a199c8f287e6a7e7148470053f189c2143a9f7c0b725221f3a9f6cd2b00aa393a9f5cd2b067e393a9f4c6ff0d564e82747ccc11b164f1c1a0833d1d1d4f9e313937e897b362c10684bca7cb307c14a8c6aa7c717cc28b4edb81da0b7c17093b3049e15e476d53e18886159c2ec8592a7bf02646f753db8e9a1b6290bc68d0e951a462949217099112f625e869127ab13142688e68a7a70d0492b46919b1612f434853cd8ed21dfa9cbc2df05c203e412751df824e4cec8ef8154a5af4dac38187e69d53169c2fb4d31808634c40fa4e9f80aa022271ac03f029a4d7270cc5d914ee0ac4716471382864e5a348c691278e1c4c7278e6909c2082c695833f006a07d437387b10a2217941048e2c9a631b9c3d8938e8e2738649e387131d26010c0fa86ed0e860c1a389c0431c691a469e382df05c234c474f8ea9279a1c4c00e8067049e15e473b8e990d22353a389d2d7279a4f1c16f82e1040e12b412780f90e2639dc7278d9904a607bc01f8e2d0dda1a7c1058d2b279f01540a680888e27010c3899220a79b4f1c70693cd1c214b5e9e392d7265e4f049e6c04303e2388c692c20b1a494f0616f82e10492091c256801d040d4cbe16f82e11cee4e8c70652d785be0b8470893a31d313aa69e38ea91c9e0cfc7414ea9a78e38a619d83411c513a7e7348e199de20bb402181f50dda1d0c9288d7e9a6334c4734820b1a924f1c747833d008638640f84dfd813202ca698cdfd1a623a0e1058d2a9c97082c69a4d3180864f1c1058d311c6b0cec2c04e29841634c26fed3c71bfa393c1a093649c470cfc70cc6ed0e861f626fec33f05de0b5401a86911a0e39c429e8dee8fdb10c41ea4691806a0bbc34887ec958300d437292208a7b138402a852103e21b9437686e70d061b7c34f87b10fa20c942b8856f0ad6022428785110a864d1433687810f4d12f66c593c7158212f426a84d705c21284103806705be128c00d84a5003a093c71a804d0a7a37f474c8e93279200d474483930c4e4dfc73e453d9dee388c1fa84031d9e14f46da4dfd9c52381c70280351c3237f491093790fed38a619f84e105de00d47258e291dfa0fd42908edb03e215c49a14e4b89c20bbc70c92210dca1a0c36f87d10a5214841d283911d5538662b4856707ea386271acd4f1a9634c46a48d211a4a148417784e10ad21b7c96b4e318a421b7a660c20d1b152b066c582e1158213c41b18207185b00441894ac19582330421c8ac119822b046c593c706ca0d740e3865f078e0fd49e4843708624f046168d3499834894189802f008e0fd46a48d191a2a34ec6a1922101da06548f84c938a520df261bcac9186b30d461e4ac19b164f1c32f81c715820d741e38c3727924f0262ac4ab072130de560835d06c6362c1fa840308724f2421b8431192630b61708c2d18e22b0c6668ccf18aa30da649cda31d5238d474f4c5583b219bc149933f0e2a4cba616ceb5088e3ac2560cac100ee362c9e382df0cbe071c16a81b5037a0b8491283130022004c00a802f07ea4f24103819f095612b42788393049e4f341e493cf1c6233046308c55171230b464b8b23192604bc0bd81d10a9a03349eb870b045d38c60da81bd033e3a247418e45088e2cca660c317067e330476784471dc12b066c593c7036a06f45608439244a4f242138435033e331464a8cc7041a2cc4722846327a530d6148829518ed2b066c593c703860b8432d83f50806100420f8c6f186a2b04148820d041238c2722cd6d27aa367a718ce451c7a364c7188e4b067e138407680550ace4f6a9eec0ed0ace0f9a9edc32507ce1dcc3a54c13898a304c91053d9806a48829ebc477019a06b24e0c9c1052627129ccc0eb27314f560ca8e88a7a70cfc77053d1899e3bda9e7cda31cfa37d469a8e1505de026402a80eb27964d829e6cd7f1aaa35b46af8d711a2a357417780eb00aa029491093cb8d1e1bb29e4c655037a0fd422d4e3581da08249e18e34a78f0b849e2c4fb00e6081a9e1c03f029a4e629e0c2e1071a0e3c255801b040d4efe30c8594a6ff132c0fa92150f9d4ce604d9339016d371e26a835f2449362e6e38d8b271a4dfa9dec4d127114bbe977819aa777026c9c2c6ed0d5602da6f4c4e1063d379603483349bbf0294294837e9b9b026c05b4dc79bbe37346f487c91b9a37a46e386eb0f5a37926e6c03f08023734268920509a200fc9c24de58fee37929dcc6eb276f1eb42c753b585c22d965b2829514c5376635f86eb26c1371e2b48dd91b8d14f62b4803f03ea1b9438780eb04761bac3d6924f0b2a164c332853ca7670b7c17081018202160c127436786ce4ec602383129bb30b7c17085610ace093c0808dd8a75f1eec29a53ad83da4eae9ce80b2984f323c14a8c26a7531514115870d0f554e9e16a8147029e4ea414a8b85274e287a9d4c2d505c22d9450493a78182491c38486cea74b))) (q (q (ReplayFast.packedGroup 6 0x35060e98a5b09092d0623e847b08c2119c5a046a781da159c8f0469d8d4e1a7268dc6750a86076c68bca5505cd2a1e339927f14b74a1c2ae4a55a5321cca503ca070c55294e23e847b01ca03b40758d771ac2160c1f947f385f648e23f8c4c30b011ea66b783371ab516d603483308adf16dc0938671052e0b9c39886c70efa1f740ac854b88320cfc2f744518cd617fc54343358ade180411e41fb80e64ad2096ca5314b62952030c2a7051500be03093f5025a07ec19a856706220c34023802f002649f48f886e5032a1d1c3b783e9088a0e4c7bd93971f050cd6017812d27ea133c0fd8567008e0bcc3e4924f0dca1bb4375876f0d821eb41f483e723f216542c98473024e063c0c581950cca17fc2db862d0fe21fcc3be87570832114404d868f00b235040d6431d80be07fa0fdc0130092011c030812d27ea133c2b38311005e07c4372876f07d211141c98f23088e3c9a096d3f501da011c0248567099e00bc0fa86eb0f5a165479586271e4d01869fa812d046200bc02480470a32159c17984cf00c207d407680f50dca1bac68d8d171e563c6437d86df0f5a490492a85950b26152c30086650b6a1ea439182bc825b011c024806101ee03b478d4061899e00440178047061a159c0fa86eb0f5a164c2ca86650dd21eec28c82f30dca1b7c3b784ab07d20f9c239840b0bfe0cd47a087ef1e7a16fc04c92410d020b742a5812d019207ec18e80610c853d067a08f7501320c7434053f5808e00bc0248f2d01da3e748f881951f2d4fb604d80ed032a111c08886bb0e8e1dbc1bf93eb89360fa29e3c4cb03e1481635592048d531afc35451f1a3e249f29e0c76f0d754ed63f787bd0f5a159c3fb53a98c1e115a9d3d1f103e94e5e90092f0a6db026c059533d85e603d404b8680a673189c23452f1813648fa96bc4e1067e0154191523f8a3e0df28fec4e326491a5634a86dca3b3138419f85109db71b0c0874ed58a4207c491f92549d7b493493e4eb18baa4cf2755c4a309420ecc1998e9380360e42747c09b0a3e47641be4e89807600d47834e838de61b9a73fc4d11cfb010c0fa4e4f899e15a40fa823b0e1e1b92722d2bb0d261cb271cc1d125e138a607b857107d138969eb87a69c47099414e4e1f8e6e1f9270bc7ad0f79385633885eb0fca1cdc173409d8ce20b9a007c09d00ae003a708c44707d1381634086ba9bef05346fb4e018de207fa6fbc34124c937d61188df509a2133c99782571ced37d69c58d669b171bbc3e44d71895a129428b4cc181ca3b6a52fc053029a02123ecc293052e297a2f3c3410fb112f62f28592838f005400e809080cf33042628067006a12f40e392210dda1d0c7478d66838f12f403381c7198213146c593c70bce38447068e2323f9179e25e8067006a01dc66084c51b164f1c9d992210dca1bb434187431d1e393c9f693eb27be39c472e8def05de1384192868f0a42179a69dc7451a4b1bbc91045e787c21b7a25ec067006a179c0e38cc1098a12f41cb8d251c4a357c70a8e1f0a3e026c0f886e50dda1ba43a386ab1a6b1eec7494d25897a179c1cb8067006a33046c593c705be0b849d992210dca1bb43a386ab1a6a4e5c12780e51a4a34ec178809b0d1e02dc02a8e449a7712f42f383972766019c01a8cc124421b943a38d351a4a4e5c37686ab1bea3a8c6fb8da29a6b019c01a8cc124421ba43dd86e50e8e4ecc25e85e7072e15842bc8d251a7634d46fa8ea31d5a35b629087ee9a773b547558ee71c0a026c2948e389a6b1ba43dd86ed0d561b943a38067006a33042628d8b278e0bc428f809b06fe14ec36f80b708ca13847444d259b0235cc6b88d7b1aba147c0528e3880cf362c1708d251a6a34ec9cb84ad040e019c7004d3b807600fc6aa4d359b1634949d985e7198212f491086e50e8e38a41cb8d6d1c2e082c69d8d151a6a350c725c09b1c73111c1bf4e178a3e392a6b6ccc124421bb43558e051ada36047738df7832a4e82692c1c71a4a362a6b6c1c71b160b847128d4b1b6e019c9cb84ad040d179e75e8d8b278e39fc6fb85210bcd2fd60f792150a6d2b0637781ee8bcf362c0e38e1727824ecc7588cc109c20bbc26281ef0dca1bb436f869f0ac2159c9cb8ec31b4e094c105803f1c7234dc0a6833f1d3d14f629b82b9a6da1efa0e3cac127ea33042628d8b05be0b54170820b038e08240f886e50dda1b9c341869f0f622fd417784e11a1e34dc71c833f00aa022429e85110a1e0c940a18297052a17642db85e7276a4e9c60c82b927512fd66c581c7278e39fa0e3cac11d064fd466084c5097a362c9e3839703e2071c37286ed0dd235b473e8e890e8e1aac3dd8bf49d270dfc05b84650f9d071e6c5820b15824fd466084c503e2071c7498d14838f4fd466084c503e21bb434f833f00aa071c0434e938dd21eec37686ab0dca1d1c25e8e83072e4fd466084c51a8634d45fac7cf0a3e4ce20e3cd8b04124fd466084c503e21b9c3d886e50d06138419f80550a22143c19285d90816197c6c593c7038e12f47418397079208c432a82df0c9a0d7420084030c6609845fa4ac19d064fd466084c51b164f1c1708e9309c2082c6a5833f00aa2b040f886830dda1b9c191869f0f62021c288850f0cda150c75e92d706ba08245b38b770526391a741d3f5198213146c593c705aa3a0c03b81f10dca) (ReplayFast.packedGroup 6 0xce436c804324ed301623e847f1c660cdc6e547a988fa11fc3d4458d806a16325a8c47d08fe16d2350c40508251636029935c84fb09f4124441381963562207c4bf1c610e6e3508b508637189c2c640f38ace164a065c0cb1c06131401d839b01e636ec18d8413081e3b641fe8e75060a3bd43a2441388fa11fc27184e10825103e23d847f098a34d42078519071a0c6c01d81f10dda1d0c1828e75072e3b0259ec0230239103e17986fb0dbe49542b885670566389c12c8f0086370ce493a8e970676100c73a40f38736032c701831b081e03ca380c0530ff103ce6d682f31ac214842628d350dbe03cc2b88d9081e736a41798d610a42131423d847f0df61b7c9cf85610ace0acc6e18257049a008c1c783971b3a03cc9b2440f8636032c70193f5081e3674292c3971b51103e01d84c5081e0c14079c0f30676368218dc39b0e023c64701803b098a1f3c37687430636149472d4701873600ec70184c50e0248149d0470181960e6c290803b1c06131423c847b08fe1c041cb8b3d0a761f3c376874307b20ce41828e671ada11942338e7b04be303a59ec03b098a0ae2380ce030a4a0e8a350ccf108c633da292c03b098a3ae415c8d6d080e3b1a1cdc0cb1b1e380c01d84c508f611fc1cd93f5071e0e346fd801b0a3212ac179923d1be613843e786e50dda1b7c3a18567241238242038df08737380c1cd83971bf10e6e01d84c5073637c207cc0f90239148e3a392f08907138c02981fe88273a5c19b8de6875312642c9431b860a064e1a0833b1d02188c69c412b83be19dc173922924e504a623c847d06d6059422140f388fa11fc19c8341066201a468e40cb9c0611f40db81bf08de11fc38080cb1b66369467e819f1b860bc404d84c11a4a367401e92090e761d1439e86f10e8e1a8435687b11ac2104c1bf85230a4a03cc6d083370c46363468e80530682338434092570112080409485db0bca1784602815481e7370c6d98d9d098200f4904873b0e8e026c0db81bf033e104c1bf85250a46126c1bd8d610d060bc423e847b06760ea46d4812b01e60c94653805506d63472079c4c1007a482439d831b01e61a02095c3dd081103ce09584c1007a48243a087910f5a33f423e846f08f636b417d92391b2203cc0c985b70b25064e20b87830efa1abc3718193090611aa209cd61098200f490487410f5a1cec34182f119fa11f4237847b088e11246d682fb247236442b493730bb6178436f852306ea1e9c3c08b3d0826105c19d805d06452cf623c847d08fe33742318b3c9ac311f423f84e309c2363419b8da09a4b370c6928e0299ab2ce42318cd49a4b13041fa8dad0ace36a41ae8d611b4213846924d6188fa11fc19784db1a4b1bf428f8dba8197100c0654d05a61e0eb2670c03d032603640584c058d9a1eaa311c47d08fe35821cdd2090e8a1bbc01e922081971c041cd80cb007a380c2618d3b24111876061932681970fe4701847908fa395c73d8e610982159c30e85d90bca38bc0b084430c461b6406586fd85e2301472546d988fa11fc27184e11ba20cdc729462386d6396a065cd051c06176c2f0803b0ace34bc0658d250eed032e291846f0a4a1e9c3c087a10672111c04d847908f611fc1f183e9001204ac07a84190c4612240658ce08c47064c06c8ed30161187673d83f91cc2380c682846f0c3a147c73a461d888e159c26082f11c961d7c37e87ad0ee61b642c683e307d2137426f84e10c3a188c09589089c8711f423f8ded066e3a721cdc4031c8610dc23c847f1e820f641cd4f4188f211fc1e98eb89c871c047018eef276a100c73384c124121cf43d8847908fa3d042f28e4302c2110c9fb836b1d714fde23c847d0e02380c77793b50806399c26092090e7a1ec47a085e51c86058422193f706a63ae29fbc37107423c627a0ce031cce4fdc7a084c10a214fde23c847d06720d04221815f1a8d4ed601e84031ccd3d0623e847f09c6138477dcde1066e3a32380c1b7037e10146d98da5033e1c046dd4ef58dde1f3a69ac6e50f9f131490647018136380c25f851f0e0236b41fd8d9d007a482439d87450e7e1d1c3568d348e03147c2238e4b0ec61d7c3a387010ee61edc7148d911b1e380c25f939f0f9e0acc30c825705a509662bc80f904b20932701ce031e813b962f487dd0dc5380e2008e029da71a740434e6d80be13a41914adf8ace2b7c8fc4e03a7ee39b477d83f51da63b947018ef50a424ed2a00c47908fe0f4a9fbc04327ed1e3608284088f1349a42f7400f8ad21b0c26682ed0f4603ac2ca8593039a05c419a823d0476119422781250f121e3438b87290d5e4cfc0078bd699cf11e423e846f08f611fc6738ce1025e4d14063877d0d2d4fde9fb8efaa7ff176422151eda3da0dfa1bcc51f088e0de29fdc47d08fe4fea9fec68d0e812c0e5fe8b0308c62fea9fdc06906a20cc29fcc36127614fde2669388a7eb11f423d847f071e0e3401192b589660fca76dcedb0e89103e3a2840d8dde49f21d3c5790499032e207840d07520e9c8ed40c7818e032c34041f383e6042a943c47d08f61fca93ac47d08f611fc19783310956006c1ca4f419dea39b4572c4cb27152b7e93a859495b30a241458243040a12ea096c12d15ca2b642338ade95cb118c2328ae49e3311e423f83d6982b033460a4d6f8fe610226b0c35b0b69)) (q (ReplayFast.packedGroup 6 0x49963c3872e8eb700ec9028dfc800700ec90280028347429419e90ae82b71d6c1bf415782b6068c0ab52638e2e09e292ecab518c20a5c64e52578bee110a8a3d1471eb20d04891525195a60c5c566523d83ae4b7291cc047012102e633780b8a43f061416151f585ce387c2f751f197c63b4c6084c41824e049462046899eee3e6c19d8f6a82fb05f434451cd858209328bec5b9024a476a7c2c66f03b212227b7c69f0dfd1d3637b874d243d006e009801a8ea30c5c94684190ef21d427a0c6490cae169428a85f69e33077c05c4f01862e1062769c1df1da53bd619f834122ad3b4e33b8ec7a5d247323c4c433086e0f6205cc789091102d62dc85ee800702e400180b49d8349a42444ebd8fba1f1200dc01b01213a5e0348332847b15a4075823c9d13162436f47fd81d630123edc7db0bd50bb617687fc9ac300d46b04bf589962fd2740c03b23e1395e01d8ebc8d230bc43484e4b88ea4ca2721c1d923e912f626084bc8637131c18d4e31807e4e62698c4c31a61389e0ea92ea9c3719d49634da983b64b2a6c7cda91b1d219e0e988669a4b07746924e13807a4822708c2dd27ad2fce0ed8bf29c1307749314dd38276374a030c13500c137ee0218e889bf3074495d4bcf83a62f3a6f1c2ed24a134ce1e68d32801f003c6f145e78986179a6fbc099043f148410f4df389d613b4330436789aa0d9a13cc5b904f137c6242931d075d379e0bf845a9bbb12bc25385169baf01c41984dd5837206c40cf406d80da07226e9c20305150ec6066854d0761372e6e58dd31b520cfc8b04dd39b1e3d826e5cdcb1b1e3d726e5cda9229d37268c0833b236907fe27181fe9b8b455c8ac862722a536a61a0833d22f9363e7c2833b1edd35869ad80849ab715f41264d5983ae0552433c463090921964328867097534e60e881db03ae26ea69ac54301861cd439986b70ed61f1c96680e08a9f153c25d4d3387024c2c24781af0366117432883c49a4b0304995927e9a13030c2a183ae99ff19243288632950f150c5434cfd83a6066a063c0c3018e1a8c0594ce785260a445714ce18cde4cea653c7a50e6e473256fc03f15bd30162b4823a921311e423d8caf164e119c65847f181da38423d4c76f07cd1bf607680eb1c351b6623e847b0aee0fca356c0ed27251a1e2bc85ae8b0700fc9d34193832610046b5819308021314653803f07ee39840f886ed0d8203b408881951ccd064e021819306761fc2282c7790fb5003e27f800f0196356a007cde10326003c6e8833b0086130c18287450d5a356c0ca85048b03111c9f58e4a8a0b4e846e2400f801e377409484011bda378426085671bae0d746ad9401072e37546f3851f0df9003e00783f51ba1003e2c0833903260bbc2618043060a1d043d687450d861cec387847d08f60bec91c8dc907ba141467f846f07ee37846f68569001d16060c983f51ba2130c021833b07ea374423e847b05f648e46e4850508f20fdc6f6856924ca49dc0a193fe8a0b11f423d80ed01d637743f98dc883231d34376418d80664f3a007c7a324ee49942ca823b031a0644007846719cd064e27f87a903261a1c67093c30a0a0824602419381da03ac2c08cfd0b06064a282cdd305ee1a1c6708035098a07d437387b10dd61eb4376874308f211f49e19375180a050c36c8339088617642fa8e430a0a164a36cc12908f211f418285111ba217641a684428d7f13149e180091c691a1e3118d248b0311f423d80e501da0fcc67e450588fa11ec2b3856919fa48e40c9420f807e07d20c9c47d08fe1afa094c4e109c6136c27f868702521b642828dd3041e33840c984918806104a0c9c4e109c6064c72181290db2342426f84dd09221264237803303ea1b9437686eb0ede1b043d6858107ea33f22c0c0ed07ce043c1f485930b2a049c2f085ff1211141623e847f069a0cba0c9c12908021b62094cd330082124434384e109c6141472185f50b02138427186870682064c0948ce08a0b34cc02085049a1311f423f8d09066e33fa282c4910a0934ce27084e3092213fc20984050086390c282c5810922126428293709a3f1a6c35e4cf1807e043a35fce13066e3722343c4e309c2301467892870d7e3384343803319fa03b468f4cfd88fa11fc6ee83371d0d1a1e3438ca789fe1a82343c4e309c23014325865909fe390c2fb85e500fe1a1c2098117194d1a1e27184e1180a390c2f2864b0cb213fc2fb86bf19c211e423e81050066053492e84431a3e0ce4004868701111afe27184e1180a124424c864b08f211f432c84ff19fa358401f86bf1a66390c2fb85e508860ce41b292770db134ce67e8d61007e124420086d9270e00fc24881f48d7f33c494384e10c463a1c67e8d61007e03b42718c050922050c08786bf0d821d043e98d331c86100490486d89a67124424c84bc99fb057c6534cf199fa358401f8cf09a3f053427084e3092212646fb810f0db21b0420087d3097a390a678ccfd1ac2138c2708c050922136c23e847f03ea1bb434f8d33066e188c68f814d19e134ce27184e1180a33f46b08e1301d634cc9e18ce09a67138c2708d258416374a67ec4e309c213fc08287a981961ea2678c47d08fe0cbc91e8339009a0222670c47d08fe34cc19b8d1e994f101427f84e309c2301424884990c9611e423e86591c8617dc2f284430806) (ReplayFast.packedGroup 6 0x16842a7548f85c2172c330548b80e6522a035c06b040d46361a0918ca91b434486b833f1e6d522e27d8332a6e315f4124457f899e4dc22bdc57f0af61982a44c1cd039e271a2b9c5750ae6198299dc1db0ce24cec173525b819a496aa43c50b290b2a5c31f85ee8b8f17242e384baa3ab19d43cb91d52455520e17381a90e6252063639322a8ff15143f3547d8a86156a950c1db2541492e0ed80c30cea150c925547b8b6e17ba950d2a101c14e660939398a6470754991528fa51e5102a3cc673268d51de33c8632a8eb18fc2ae547389ee19826f9cdf30a2d51c62a1854517154cde1049336a8df076ca2c546d8a8a2a5aa35c1db05d14e7693e939d27413af628585451d7a4d7aa34c1db0cea34d417447038a8a08bc3818a978cda2a5a0c9c54d182e064c11753758a8619b4285855d0f8a1f2c3be9374a8cf4a8406f5465826a059a646cc8d20e907ce01f81f2a6eb1dac9ba546389de145aa30c5450dc14f2e28585ee9d7b3af42ae4c458cda311299bc20b02cd3b1e33881df1d8d068633a8545034208b40d281a7266d068638292350e461cb415f81a12545064e3b5870a8227064c701410d89a21ab2002c113000a04326a0c05319ef4f2c0f64ced8ce63502646d0550676417a642cb1b191a11946424b4b99da33dc2328b4a94bf00cc52f49598cde25624ecc1d513b150a63369428a75f0a549d752d98a9a4b621f7c61307dd4b362ea92cc818f02540634d0588ee3412996c3cb26591a2e092868a99ab107c2214ccf99aa333aa2fc159251e0b8aa2ec0a908a6061aa2dc1950222002c058517ba34e45ec19f8f80a3bf19b48ef52898ce64a242ad5293a5265102a2cd29325453c26784833b1e21515e1a0833d231d15be0eb856ea5274a4ca1f4c93814a324aa2ac05f23c1486690c81eca8a713148e55451898a132c2689170a89f138c609544d8ad21652a25c5670b294f5e88d8f53068244da79dd3d71e752a4e1498a929f7701540298fbaa15f015402990aea75b02649d65449807e3c7a69dc0371a76179aa23c05500a642a252ac67514aa4a92a22c369043150160b78e3898470a546114c57a80a110a587c17102de315a525ca4b161d387e0eb82972881339e3388e1f05cd292e14b8a4a988b4e1c2858a5a952f142c2ae492799ce311414b8a9690b7216c493544382e2118c67e4adf899e065456f54418cea0b9a8e6c4d126c92a4614982971521216e8e6829710b550fe33a855aa87b310c1488ae09fe70cf47f952798ce649e2a1dc1df287319dc2449437a4524a7aa1ad29325452b66150914d15b131261f68442961f2c3c1488a5890072f3c4018bd6988b339c6224c1d954a0a4460e4927924e21c2574cae905223122760c66f1d82338270fce1f0bd950ce0b88e42a863017c10047518106142c2db81270ea150be23a85b723b5474e8e98bd692b319c44ac533b9c3e4cea4ecc1d7039a2762a16c5ff189d2c662308b18a857077c24453c380fe27ec14b89bea5d7041413051f5858a4f0a504c5b9052647d24e8c05f25d527064e889c1052e0a5450449d1943e27441488a0ea61f19a46f84f198ce23c6254fc6710cda2872525ca4d0526292a545ca9f05262a2a8e6c85b0526214a4acc6651919249e4ac8291124d197632f865d0cae0a340e4930f23994bee23392faa61f197c32e80fb261d31c62318c70a85319bc3388c88a3eb19c48fa4c4795320a4c5574c27988e309a90dc035243607b2a13cc6919720a5c55d542583be074c0ec8a4ca683374c9a04c879642118c643542395720a5c65a48e991d201fc14b884ea8430a5c53d541f8ce219d465c4c5f82e205bc62f54178cbe194432e8649282d50762858f932837461c19e916a858303f41608246a6eb16dc18b9375083150661ee8416a82f13d4103521f83d6253490f892ca82b4534488454b852e152a8e9d1d326c5504e08f828ca82305c40d64bfb88c22fea3fdc46302e21fea91ec2fb26aa2692489c7810e69216e42d82951225154e3b58734896712b425985528a97049c2db81d70ce21f7c91e87310efa1f742a5530987ba1df49a25263a4c61a5a8bcc727057945360f481eb050d1fae9b486010fd618aa31bd35302de4c22275c4eb0a2d153e2a8854e87df0fbc6f340b58a1602d22f8c6490cae0ab42cd85f6810f013c04340b5852602d22f6c5f10c6e17b27b6cf6d22f20d048a6540f83a62762a06c0cd0f7304bc3dc540b824e48f297dd2fb26c51ee618b85c30f71502689b91270676446aa03c0ed0b0550161fa841ea807049c0a94f41855a3d029f5c2a127d5500635b8726a7ff19bc24453f78046007406a53eb847e480a9ebd0eb0682434a09fc13f05194f3e09784168daf1b5c24253c3849e09823dcc7b9075d311e14b8291188d484e90981588257119c09550dda1ba0cec8694dc99b9245929dac127274d4ebe09282788d37021c342c69b0d094e9e18b93998b6e10629c3c67309114dd60d483aea6e71384609535b80864822994c5ad09b14c9e18784d8a61f03f40e4530b8c361b82975c4e9064d4ba601a93d9067e015490d52cd827e0a2a700ce010dc94b2e1a4872b8e561f2a963d0151fd60cec7fa52bb9f0e46cc19f917ea51b4054789833f1fe9463619e90e09f333e648b8833d231949de9d786e8863b13a418e527581fa4732934c1d10fbd)))) (q (q (ReplayFast.packedGroup 6 0x19ac315528980762b02924c2dd1151484e99993529f1b06fc33048dd91ba3ac447b4efb88662402777c5cb050d3b363788e70980300ec04d8c009d73132c28f934303e93a9e75388a89d57008400c80909d4f0304411453d899614f2746ce8303d939de2a288d29ce313a4a184e6992563ac44cb483988ce118441c4e678182398e0ee80de9cbb077499584849bff07749444de19bc237fc452494785ea0be41d089469c9f0bdc17d8125024e38b64908e219d62264270cc8271d6220d241cc81b1afa20e26ffcdff135d38364408eb1112537fe23189a49beb0be417d93a89bdf4b3c5e74de19bc21194233899a9bc3226c23088969b67046c2044d99888e3e326bec17f2621359e19f91529a8f4b949708c149a574ccc9134539874e200407e853889ef13dc2ea8de486670e5c19945858c8a16125e6c5a509b116865e68a8505222f8a2ccc5990b4212ea689c12724264e62683c0c3252a2f5698e947897a307749ff43ad8b6e049c2a180c3075a4f3420b4bc5a492001209fc5d5027d2f0e9f4939e96af015417986830d020f849ca44fb89f60824901820696ab0ecca45438f814e0edc1c743339d560ecc1898011002631541994ac18ace15fa52dc35f07b527e606181d105ae11dca208d1b0e6a504439987c70e6a1dac35b867503b651f42a180c3097e0eb406f851f015a14ec8eb9496928716dc9e5490582de06723dfc40d0f7d238656087d491b752c40f848618e1e15a407586df0d0207f460245cd8e6a1dac2a180c325da0e7a2bec47d0b990fc62be824e834b159c07693a4830306041f8845881c7309c57340dd81ba069407145ef8cda1cc439987dd0f8e51d42f7462985b60494357458b8b1614c4314485f8cd605c42328e388f73030c964471ba54a05bc99a46a98a8a19cc52d94788ae3251c4a1802c8a6b218442f802c8a4f01fc14b8a7c82af055c28ac1d725f103de07b85708a2713140f7449d8a861ee2144c5130a2a12ea124c4d1098a44820f9c4ab0946145a0a5c5cb051100366f78d671ce249f437487bb001a39dc6b68e62801b37bc73885211ace4f7c006927d0dca1bec11086e90f761bac38f870f00ce49041118225099600ec1678d0705aa0b8412b825f04ba38346cc8e2d056a0adc0758265047612742b5868100b609240c7814b03e509260d687350f4e07e461592a30a6907e63358665053500360338d0705be0b541708249001a2d5c5e18bd111c20994139827103f238b410a821327aa34ac4fc8bd503de00d40ed80c12882151499886750dca1cd439681ad0dc2149ca4d40efa73e1bec372927c801b359c01d800d05c20b540338d07049203bc7168def1ace39c415b93df24fa490437286ed044a1a7c354827303f21a044738215042639a469589050aae4d9ca4c46a99ace4f7c03382e111b635041098d2a801b0b8416a80671a0e09240778e2d001a08cc11b8b551bde359c738821d099649f437286df09c6085473440ef84ca07b45aa8bc50dca1c3c4fb8bcd03b603042a286750d5208ec0b980ef035a1b6e39a946a8d5318142b586e10e5a51aa124c2df05c2383499781011bea4c641248e5d007636642b0924f028638642bf450f89c6143a1fdc54d28190e36290853a860b0264340405d8d52043a02cc3051a8e11ec23f83fb1cce0164753805d071a128c9fc8eb880bb0fec733805926ca3a9a02cc3fb1cce016426784011ddd01666be809b060a351c1fd8e6727f63a3401d81f100ba378402c8eee80bb100c6d94059a5a600ec0f886eb0f5a1bb436086e50df6026c1778d1308de38843479393022216542bf805f00ba01640e6818b0db606b4391871b267e393c9a984c91bfd378637693fb1d1a0bbca5c8e210d1e017c6f0811287f735f401d93bc860b35f401d83fb1dde133c9698efb1d4e07c437687431d9a399ca5d83049d9b00ec0f886e508f611fc9b2838d27ea0e3c28c84a31d9a004c17983131d721b7c1af81291c054d961cb8eb89df70fec77784cf1afa026c1788efb007611e423f81f126ca1b9473386811c42032ca5e8eb887f70fec77dc47d08fe014c02a8efa87f735f46ff809926ca399c1fd8ecd05e652fc71094b8a97f00ec23c847f0d1e1bb49ec8eb91c0652f61af83d8a6cb1344a5d93649bc308446f054bb867211f423f8341067a380c9268e8ca973101c6d9536f899e4dbca254e2181da03ac71052d38ad2159c710ce21250e3b32605c4c527b2302c8ec4e019c0207c2914c46703a648da3c3d479245251023bdc7870ef54936277832e8307060c9694e5f87ca397a6f3c47508e2331a1c5c61309760e2c22e4577a6c200fc075924c8aeb15d42bb8de6a96f1fd4a5ac73705d14b4e0c0802c998b11d42398cc48c2b061496946138c26185425d4a2f810628ba709c4cd1c2552ce3e48db08eeb1dd43e954b18a424aaa176cde90d060bb2a51c47708e6528a9e0d3c123f152be2b3847308ea0f8a99cc47308e24ce2a56c3e52957362c3bb54a98ace11cc23a927d0dca1dbc1f14de988ee11d46f454a78dde5296262820ea947026c1bd54a189a248221f2c47308ea03b41f2549f80aa0c82a4ec2171df1526e37d80a1044205cc3405499a8d60ba40eb80848ae315c411d54978a3e0dfaa4ac74f29271bbc9ec52f3a70e4bcc20c4193819a064a931c0e901ce03ac93154918b32) (q (ReplayFast.packedGroup 6 0x37c7478077067e21d2013c0b5084e009a05ac947094e0bdc17d80271d6204ac08e885b05ee0bec758866f05ea50ac3ce87dd095e161c2048105090a214c43780b510b912160ef82f705f63ac43379357023e049420f84850b623c62257c5eb0bda16e424244a78846009e01386cb12f10b2e1b58442825712d42578027086a129c25c842110ca10c44b089930a163aac0648435086210844b08ddd1bea0be441a88a501063df208ec02701922644213886d05ee0bec7588921052a04946fa899b107a075408e86c51c4e108c4b4411d907a1a6c23993190d2604ac0bd82cb1271009e0648027086a047429a8900823b009c064811d0a6a208a08ec6cb0cde4d1c3ce87dd0192009c29a811d067219bc21a82f505ee0bec6ee83db1b96057c204858726be142c48346cb85ea0be41d0453585ea0bec2d581170811047617a82f9023a0e844af411d8872009e08e802b0042009c17a801905f20e8429a412b91364c6441e81710d361a4a08ec6cb023a1b1c398812b128e1e36338829705cd0476064811d024e251c2d582f505f60a5c3c68d5890930b6416e88b08ff7130490b87d0823b049c36580c91bea00ac00c9249023a21f447d8849120219bc75387fa90930bd417d84090862161c47788a90b5e241a365c0c91036213c47481270192206c4248901086223bc365932310451b2e47786c90d961f1c3f189070cda521a424c12705ea0bec33781d91d824d5c2c3878c90370bd417d85ab1b6516be3368ebc825707340ea881a819304ac064890c890b24542858924825712e425380c90b5e01fc09588a9084e23dc23a84351202212c42486652492223443e846703a621e4242488d85ea0bec08a840890f31e6437088698a8a241a095c0c9109e04ac4a3484b85f20bec30085ff11c6185447d484985ee0bec2db85b911b904ae064807f052e21244808ca702552126064807f052e199425c84a70b5e10c421088ef11ee212436587e31286241a424c2f505f610242108105109223da095d27308c204ac47d8d7d10f921260938d588757077490e40c9819210d41d54839940e37e21d5c0c9075621244a3884b107249b2425c1170556212c3348471268e1e643cf87a502721cdc3cb8df900ee498498882cd10f1212e40f8669268e1e9439b946a90930eac4dc866f019210e42138997022e0bd417d884b10924d1c3ce87dd26be161c204484b92ea142c4da43ab819210e44d583ab12d2212c44d894713524bb452a484b8a1626a21d5c9af13561994064811705ea0bec6be899b08e617fc20484390b0e25a44d483ab26324bb42858ee487570bdc17d85b70b7238b2064c0c910960eac44d811b10d226a497689af1356199498c886d05ea0bec6be84090846266c2c3899111ae17fc2db86e30fba227c2f5486993524bb44d789ab0cca4c6417a82f705f625a42858d7d0812110c4cd85871d6211cc2ff8ee50b722482425c4310756008417a801905ee37740488421127e0b3442588891036224c4348dcb11220f34446493f87560b34450492b908a030446940db8d62036a46bc47508e6263a452c4b9094e12d417a84af05ee0bec4328995106a264c4c780830a163664a0e487585ea0bdc17c8f6c90d3020c06181d5024e4e9c94d877e875703241d589af10ea07344dc8875136a21244c58947052e51042188731290225d21d5c0c9075621b44d5883d0d3621a497689a8912f0a5c93448698cca0734727931905ee0be417d886913364c4422b81690372193c2fc841f285e2642434c665039a393c98c82f705f611cc2ff8171035a45f43d389210b6e388234dc0c111910eae17a82f9086210841d0802b0042009c00c89810a6a257c4bc854b128d032606483ab08ce19a40e984850f4a1cdc99543df85ee0bec70c43ab90d20bd417d83ab1b66212a1d5c86905ea0bec1d58db311410eae1d586c70f3a3e121d5c86905ea0bdc17d83ab1d62227c6d981d905ea0bec44981270f1a05521d5c85b03b20bd417d8409020a046c0aa81251101066648a8083104d032643a898b137219bc0ec8869090211c417582f505ee0bec2048105023622947c2879d0f361b1c3be86d3112e0eac0cc893f02aa054c14a80311256235c75882dd132e110c3fd93450672031406080c907be1a6a4c5c2f705f6049c0928e68927f225c17b82f905f6269491e931108ae24fc0dc81bb0c9e17e432882d9083e0f244cb898b1c4a235a1d5c8a5112e3e143ce877d0f3219bc240847105ee0be417d84631bc248f49888457127e06e40dd864f0bf2194416c841f0792265c4c585b72732390c1d586e0912f05a40b89311134921a62c3886910ea26e47c2879d0fba225c44fc297128d225e33782f705f617ac67085b91cd121a6166858709020be417d922908ae37844a3942524e61e6c3d287c10e6e21a496789a090d31f7c967829710d121e64508879112e227c70682dd0bfe5182914c587090217e491b93111bc248a2706c2f705f616dc2dc8e0ca46f19442fc864f0cd211c417b82f905f605a40dc81bb083e0f2491b84671096228443c88931122076416e8e25824e16dc71252378bf2161c9144e258a9a3892914d229246e07644255333a39a447a997c54328b14cae6fc8946a6330b7446452f9862e4b62977c6750ab94bb62a288c8a5c34bbca3552d383a205c40cd52cf8bfe) (ReplayFast.packedGroup 6 0x37dc92f86ff0b821a3c0fe827a88bf22cc2338465032a231445c88c11a6622ec3dc881c832f22cc0e887df25861cc20a8c8b303a21f7c396872126a605bc39a86d50e621b1c39b867505ae201c0f581e904c2117c08288c524e2065c23288b9118234cc24c88bb109a11dc2a193690b620a1c4558233024a05440d68035018d132625388b303d607a41478261022e213414b829109922342281c2cd114d129e45384a7059a21da264ceef1155129e25388d50b0e22cc28188c10a0a1322281c8b31196129c45388d50b0e19d416188af0c02140c41c45058fea1cdc6fc4503858622bc30088b303a219d416b8467118a22e469985a71176234423b85430a0622ac2dc82930dc21cb43ef450391660b5c0f581e9027e22fc2db86e10e5a49a444b828f24d62132264c465259d12e61548eee896b132c1c644a78b56229a24cc1eb022e098222fc4670cd21fd40f58df90e6a1b5422f810504c2161c967862b1182180445782c3830a0b0a22fc46703a649bca218cfd115e23040b482c2881f078c0cf43e1839a4d4c23387270f422f921d7c3170eca1de41d7863f1e010f7e20d81fa878751ec2829398878332dc5948465195d0c662e484fc85f713a4a2a42f983a607440e78a1a858707ac30b82c285ef07440e7882c85eb119c31642eb9a720b8a0ccc6751a2d05d669a9440804f075c9478d588033009c219802702ea0f0421d886d1c9e25a400c883d0d36020c0ea92c5264505d60ba894682f30cfc88c417580323b4a0a5cf5106763d5a040c33d068244aa00cc0270876006203dc55d03ee01be27f82188033009c21989470032205c0ed943910d900660138437003100ae2a283c28043030c971401982ea0bdc17d884902f23ac403d8019125e20bc45b8961033207540608475024e1a4c35880e0803301ec17b82fb02f2098c01080190286024401382eb05ea0be401585f3041a01bc7978f631eba3d7c79b8f6b00be13a410085670a52133c34a406f85ee01bc7bb8f35010239c2037c0270bb20bdc17d84cd00de164c24c85671e623dc402f820101033a0c73f406f8faa1bbc73e402b828601ec01381790b9605d414784b9005601bc0a5824d0b4e0bdc17a8021003202446e5802705f21a242fb84cf0cfa0f641d281ef271a1b947af8f370e8e324a037c2f705ea008400c81430122372c01381790b960a3c0e0808100de17da040c08100f6009c0bc85a702ea0a3c01384b90056093477781f7128e075c41180c10f2e1ac409c92350e6618e411741738e3a1b9a040c07b02f205d414788b11152207c01385cb05ee008400c814301220bd446789470102372c0b9814b04ae17dc33e88c9286e4d2a0b9c02703823aa4037c0270cfa01bc1ec40818cea009c17b82f905f613fc106924b094e3bbc45e81b9038208c41e4853f0ca2157422f87c311861c84913407b80f6207c04188b680f705cc0bc80210032050c0488319010605d4420854504c60f7c415807b0102053c17582f505ee0bec25a821b128e19d40f686e50d0250d42ae943f067e0d04281840f07c2454225ac20d05ea0bdc8c6948c895f0d04870431982e607dc0a3814f05ee0bec0bc8eb102ea2124497882f12c211d44b680c10a8a08bc38581ad033305ec0b789651afa22220b9c027004200640a18091051e05cc04188b7043213fc4b686a9086625a20b9c175004e0a3c0bc8147029e098c42480210032050c04882eb05ea0bec41583df105e207c040807b0432251c27f85f3108205cc0cc821d095e0cf418c909f214e07b42b384cf268512be01385d905ee0bec8558ac1216105ce23a82eb095e086c11181731d1a4c942df84190f061cdc95141738a8a39c437b92ef0d1e1f2c0b981ac895f0bd42578e71067a1bc486d86e523ed12be01385d905ee0bec86f8ac121c5066617a82f7211a0cf48474179928e05d44248291121e066441388ad095e1e5c0eb80270d6204e43cf934b124210ac48d8475024e1a4c0bd816f123e35f44404175928e0a440ba8827115a05e44908677078206649a3813d0f2d0f0621b802682eb12d41e08509128e0b140ba41798866009a0bac8a90bd6009c17d82f90c2a0bdc75888d711ee049c47d86cb02ea05e42648c150e161e8434244c98566009c264879f0d0913262a682eb02721da436d8901263e13243cb86ff00f201f434746db804e10f44779295120d1b2e0eb82d7004e1a4c3cc8685a68e3bea1e1c1f7045d0f062848947051e0b1445488f50bd60bdc17d8eb111ee049c17c861511ae009c1e181c1094e07dc1e045eb8cea241a1e0c2fb05f2185447d81d705ae0bdc342870b0f421adc0d6817110fa17ac1e08649120e51e495c89008d0b21a411743c3920e19d436d89070cea0be417b83c30f421adc2f5d42b0f2e240404183cf11dd14d616b81711c89142625a80c1058a22a225ac2c5104512be45680c1104d129e2e5828a890b17f42fd849e825716e414985ea823b1a1404440c983ae510205acf651ee60cec7c94027928e009c05a8871108a075446980c9135610c44d8896f2546020c39a86b70f2d0326013892b05ae009c05a8871019237d44d082f705f619dc769885b11d23ac440d89952866228205ac947004e21140648435135610e44b7867728561e7c3e3813903be109c4ca86191362377473b8d07287e1574495850901c2))) (q (q (ReplayFast.packedGroup 6 0xafc117459986ee077406086730a8a491c6a3870b246a1e8435b87c310ce03849b5855d006212fc9f742778b7612dc13a8949253a02dc0a886730a8a09dc38587cb248e4dac2ae84bf0b3116ee4168275108e20cc05b8151096e1514936929f03be516439a872d0e661dac91a87c7182e305427d84bf05a2206423185999bbe1d1c8ee4275816e09d4a1d882c84eb12dc05b81510a8a077413a927912920544060859908ce21242a28bcf0f3248d411780530e42077433987a1031214c423882dd1be20bbc2f587a70b9205bc15f459982a215140608673129218b49548151018215140ee862d0e1608bc923852f0a6219cc23885990eda1ae407080df00a62024348459982a203042a2862d0e1608bc923852f0a6219cc23882dd253a342417880a500be1a7419f869125ca349435884610c3e1b8498185bd0b76166234ec1dd0ce60082348c72702a20b740188bc32742180435187a729360afa316c52f03ba1e8435b876b269a038406f8031253a026c8f644518e6a09de3d0947884eb50ec05bc151096e151416e827504ee03043168451130a203c4a789ad08ee19d4a3792c903b651aca34852f0e6a1cb435b876b246a1e5c94e8d09248e08bc34e803100a6026c40880b70d2206b2228c277096e09d43898451111d1c4e2188435059a054413b80c1096e1514475871310ae20d421989548e27054433a946b28d21cd443186b701061e5a348d49b0d4518b613a87df0c5a0b44447462d84ee12dc13a82d108a3221433a946b28d21cd4443876b253a0dcc44582f787a20e7a13bc27510320b34410427582a212dc2a2845104ea20cc41484a7108e199c0b78151019a11dc0f581e905ee20b417487350e5a384491a9369023e08bc2d88277051a2092253c2cf104109d60a880c1096e151413a8619094e295433a946f259251ac25f872d246a491c3df838c8a9b14443898088894f09d416788e484eb12dc228818905a61534496895b1292185c23b86670c02073c0a880c10a8a0b7434888570556129c31687250d9e190c13a93528d2311dc0a880c10a8a0b7434889110db604944aa86cf055a129a348c47702a2030416e81eb03d204fc150894b094e049c367454d83120b4c25b8151018215140f48a550cea51bc964946b09fe12fc05680af0e6a1cb435b92350e421e5c923822f00ee014c29084e304320ab415082ab0d221534406893312324d4c119823523c115360a880c10a8a19d4a35872d246a08bc39a86b70f2e014c923876b259202bc056946f039e11dca34929d1a120bc42a6816f02d64bf49cf454d82a20304a35872d246a08bc39a82dd035a204442a854d10a1204609281270b311a460e78151018224f44c48811242226dc494887302de11dc30286da88a312dc2288691059226b44ad8989130619d4a35946912e221361e885cc8d230b24423445188a20b1441044518c320624162845111e517264a4892d05920b14228454d8b924da225cc15105ba07ac0f4813f0972252c4aa85b7241e2f42272c46724da254225bc84d130e13944d9889d02a2153423b8903096e2674161893b0c0205bc4a8883f113a073c0a8854d08ee0b740f581e90cd6140c39a872d1c221b8408f85b10b920a3449144b7907e22740e7815101820b7425484b702e217fc4a8866b0a0614d4396811f0dc216c42e4882712451396167890288a305442a6847710f6073c48582dd05a6239415982c30cd637e447c87350e5a1cbc2ff846508a21d5c3b592350dc21f0431584c725664b6460a84e50ac61a42426c2cd1205212e2a2819880db01c403640d381a600b2424c1dd2445211626788e1097900060008009021d21069ed8322907b03b41f44839896213c427780750059192632b86490bed036e061812701060ebc06d469d81c2037c02a80310136022434e80b6906b0754041874da50a2a5a2ccc74d1ce113ce2799472803300642cc428980320a221c5c0190715184e00c8612830700640c145c78032171a417c01925b520ae00c9490904f006456c482380324d022a7c0190a9d207e00c922c826700640994131803204c209bc019026d00b600c802c8977006425d481d8a164d7a40dc6270925205e2ca849b0fdd201e6b68e17063518b60f581e90c5a24423fac2330d010a960f581e9054a3bba3efc2d111311ee60eb945e8f0f06f47c6469b83a61a6a3bcc1db05cd1da6335946a8ecb19ac9b144fb8a8a4bba039c07309f51c7633689428dff183c319434b83be1e1a199c34b06651b6e16d917c8daf00e4a2d46cb83a61b5a34dc66925f51a5601d93ac8d0b0b6c725467783ca123a31cce8327b118b693588568c2f24b40b788848c2b215c21a894e8bd717e42ff8601243d172639692350e6a0b7406081db0fce170613b81ac8b7f11d4239898c8a0719aca358df910310afe15e8503057d142601a8d408a0b14bc36f44b983d607a425c4503843a4962264c3090741129e3e3813903d2150c8e8855d00ee01ba24cc2b704e209cc8ed445f8b620a3213dc0c3254105d60ed867502e907f60ed9440832f076c997415182a20b3c4534151914e235428188770992129c46582c5115e05440cb82ab1099065e0cb82a11155065e45981d10fbe1cb43908bd726a618040b7872f0f821cd436a87310e2e19d44038233046a04940cb810908be067431687ff0132) (ReplayFast.packedGroup 6 0x17cc2b8847908fa153422181430b333764678454d86720dbc697814d0a99092e67880e50dfa095c125457189864e3472940f784ca03da2a6ccf11a3e063229acedb0e71140e766873a896f099473843c19aa6189c6a64253a56a0e52004c2090011003e17f87410f5a1d1436185690f4616540c486190781002600482151c050026004840104a6473423c800f08fa00242fa844302860fdc29a84c50d5a3982129c5350012003c23c847d0cb211fc2fa84430286059425b85031a5e094c2bc833f1ca60cc400e8061049514d627f86a10011149e2628526801f08547018129001e00a41848339001209741099451239a34bc293c05304ed140e7188e0e878311e423d83c11212118c2308b2e89cb00ec2bf44c388fa11fc1ac924c8923133ca26446f806a4dba0f4c3392399002610a8009001d032e9c58e7a8013380c26281e900123624065819507ea501c76f4009851e002424881ff80520c2401f8a5303ea4e4c37581430f5a0fd423c847d27c235da004ce03025211e423e81b7037e11bc0658195007604140cf858303ea002407580e90dca1bb437586f10d821aac3d681ff0402001436b82dd01820754342926316862d042cb41e99c06131425c8d6b0196065408284090b064a1c0f444b99c0612de262938a894f279c4f0846113c5117e2618041241111468fd80411db50b0e028811c846700fc609402980520b0c119402985860b4401442c3859e0b34161444b852230e21bbcc7116290bd62938bda858711e423d82a38546335c666846516690a8e1518b3b08c22cca151c46308ce3342014c47908f600a4601423388f211ec58141e981d6383a0d2d2871c1d05ee145828d0546093206dc1d501b505462e193ce816f16942cd84ba80df05340d2405b899a189c9fe830680532fec5fe4021960e1194607401f803e00842538846804b1b949e34021803e008401482cd058a0b3c012893d114626cc0b781db02a2030416e81eb03d2151433a92a50e6a1cb44c192350e421f9c923805b134611cc9138609035a1264370811f08be24a202dcd33287626b2014c01f02a20304010890b05a20b24472887b11be076c48185450cea4a9439a872d0e6e23c491a87e7005223e4699943b11f900a63048028804b0b3c4ad401f82a207ac00f8805104220fc333882d059a0b1440c85031052074439887350e5a1cbc300816f0e2e1b5439087c10e360af410d821d00b614c4418802524a650140cd8587020a00e41308dfd055a0aac15086a31086204c4128861267d0096010846708ca009441d405b8c02008417a93631076119441880259a6620da00fc01f00de00841d28025059a0b1402d8951113a24ec0ed817b016e26720bdc66b05d21cbc3e087350eae1804232885f25662d8c3ff920b23ae0dda02dc02100de007c01282c5059a0e940a8805b110624b495292d50e6a1cb449b8757246a34cc92384b71269016e33381510a8a0084037801f004a0b3406083a505ba07ac0f4860104660b0c0ed92a30e6a1cb439b92350fce016c44a847302f606b4370844b023e16c4146887e80b705442a281db25461cb491a87e70e661f1c22887370e6a180433380c102de016c4cc8433133e12e42df8a970852258a25cc15105ba07ac0f481ad0dc2112c08f85b1051a247202dc16f25461cbc3e0872d0e421cd43ab86010cce05442a282dd08e6119429a92b30dc21ffc02d82f1057d0b0e3338885129a073c239846505861b543ab8905256602bc1bb87630dde07b21bbcc9325e2474a161c6010cce05442a282dd0e161c9c3d387e726a616c4139891105425052119c06f003e02dc010402582a203041d2890311ca151433381db25461cd439687370eae48d492387e7004a0b1c46f8601005223e405bc381073d00a60a882dd03d607a4239817b0dc206b422585b1023e0a3446c40258c320b4c43d82b305861fa495988f8803f054406081eb0052007c01281e9002e23c4405897d059a0b142a28667111615c449881cf254a18040b7871b04361cd439687370d6e48d439087e726a602dc23a89770f2e142409f8233122d02de300815105ba07ac0f49369035a112c05b406f804201bc1e583cf0052007c012801711e225ec166888b25aa15c2037c06f106225f40a885450052007c01281e9002e0ddc44588f10ae225740e78a55254613fc285873512fe1adc156879700ee08621bbc2cd11e101be01083cd00de20ec410882d24da119c166881880df01bc0ed837680df01bc48189a7059a139444e406f82a2030433384b90f421adc070848900ee05442a281e911fa259c16680831132253c4358a55055601ba25cc7352546253c39a92a302a203042a2870b045e491c393866711ca11c40a880c105ba0b3416288850bd624b430b84b926a6126448844b78fd24aca225c5c10f550dde0ee81d50c290dd635193a084ef4f6401a86e50dda1b9c378869f0f6247f4131854c84eb030442440b78b62504c48b4021896e02dc2dd8bd5287612dc13a85bb129202dc0ee81510a8a4a74684827724f205442cc837506ee0bc4060802124fe21246928a870f3200c402a84bf09c21e1429d92110f6e180ca4d8b57089d00860a8859903ba118c224844b00424b9409c879f270d008617881dd02a2030433984710a8a0b743549387004212fc3cc803100aa48d439086e11786)) (q (ReplayFast.packedGroup 6 0x1cf23b6d1231eb20cf4896474582ba006a2fbc5e521ad13e62338b18840f13e42fb85cb040d1cf629686908e7304042044727870a0f1238dc30906e11c4e01180d48e231a4409446fd8dfa3c241a08ff28dfb3f8c7f4833f1e0d15f62be85d109751bce506829314351b664fd89bf052227da30bc61719211076612841d19151b5e7fb8fed067a3c52361cfed0bca3fa223dc47b052a308235dc6bb20b23ca419e90608d771aec1a0833b1e411aee78f833f20a51a862f29181067e3e2234ecf53226e0cfc89346918ba6173c25d46858b722a52330cfef1fca0cec801441d852a2ab2038c07108390dde1bb8c728cb32da41488a728ca74374875464b9f32191677a8f6906763dd2257d48d0c8a12bc79c464586760cf479f462d989233522e3c5c70bed188e2e585f68c2f30ac14a8ab28c2b10940fd46038c9e19142fb41418282044a0aec15d02c6044a2f5c4c5099640522e4c3890155170640f86328b7f282c5148293142516f60ca85bb8b361bb222dc18308b516960de81b5033d12e625c81008b3700e436086ab248916061318e708af71ea435d4573a70a07b2071cc27188e038a2b8cc7f052230fa2a6d13b032a3f6229ad215103514ae26584cf21151496313936e89eb00ec90284f48a07319c1498c2e89eb00ec9b644f38ace4dea261cbad19064754675415b8a3e056a1cac52b0729044607681950072008435d81108973157c3f9405d807201749b6447f825211f631982df05a5107620e92f688f70a4414b8c3c88f306cc96f445181a20f62209c3eb26a90fce268935a8783015419f83c087e300e40ca91f887830534019808880db0a844114009801201b217fc00909e5092e0049370841f00241f841ff8012356a0e4c0091be50716004857a837f00242b9406b801201aa0dbc009291d01960048064834b002427a412980121982089c00903910166074818b022100260048058819749f401d93aa80b713a436f40378dce1ec49f84029806a304a007c03500a60222004c029080a00240d2814308f200a402d847d08860ce41fc8403001e380c2628129271639ec73085e50ace00da004c0290806003c70184c500124e2c71740378a22003c70184c50f6a1ecc3a187ad05fe12f473d4029834a050c0898037250e003c32c80090c9617dc0148e0304c2131403f85e507ea032a089c1a5001e104c01481431c0604a423c847d08fe10040898295036e00fc609833908861e2472d41b7801e12e2089c4010052003c7018113034a104c0a681b708be529c3a241b79a5e131410786230dca3b347294029834a050c23c847d001e104c7018009005238bc22f873d0f6206dc0f48442836f176421b8009005238bc0078e0302524f4c694938f036d00a60d28143001e0024014864b08f211f432c8309037d069600781a50d42002432c81c5001e069408981f70516380c262820f27261bb407286c10db21bf42bc824a834b003c70184c503fe0f040828e3108124e2c0d243c1801e104c0078e03078207fc32c80090c9617dc262847908f64e2c73d85e500fe045c08d8a5915ba118c57143c183fe003c70184c5001238bc726804326b61d1437791f683ff003c20184131c061314a5286ed0d8200140ca81ff1b1106fe2009256836f2d44719405b801e00243258659080a17da020c1f7043100de00780090052192c23c847d0cb217dc9a48442801f085c00784030012016c01b81bf1a9900de0208009001e1004201821700b60fcc1e08029006e06dc22885251b4906de020856708f200a4007830908fa06dc0e284030012085c0b384430bb2201c6914451801200a40a68e37072e38ea1f9ce4d0b4a370a1e0c05b042e003c201840100120f040df86271c9a05346e141bf9b760534724405b801e100432586530c6606dc0e284030012085c0b38479037e11ec0cf812c808306dc0e2800f0806002410b816707ea100401483090986194c325847d08fe3a1c6d68e3f1a7e0534020863315a22b5c18b8abe8083003c1fa84011dbe189c76c4037801e100432586530c66100c0148309098611f423d847f088e338c6588ce9062e3a746d085670fe21dd43fb40218e8e1dbc2c0400f842e00849c68d2f001e101473d83f91cc2159c23c847d006a133c0fa86eb0f5a164c2ec844306d2396a010d38d1a5e003c2028e7b07f2398423c847b022a045c01a936f0042119c2308b04801f15c4004854d08124a1c2cd800f006e01047268e0b0fae3592020c03700824a1c108805b1c5637b413285032941016e266938a806f002494382111b2a370c6c88d8d099a0994281935a801f166c0e280090a9a10249438571036e059c01b800f1b8636442b4805b1b75043e14a8e9e801f4a1c004810f1a523934705833d099a003c1b48e3a821f4a1c23c847d08f6043c07280eb07e6349c7158561067a053426691fb178a1d040c487ad277e04b2087c4510a6a1aec39d810f23f616960a68d5288a3349c715814d08a114d638785350ad216943fe45359aa60cf40a685348b4b13348fd84510e820a549be459b8012153420492871c5e367473d8e0f01d615a42cd85a51a5e053408786c10fa61fdc73a45a581d60024717857104223744274805f04ca301438886f30401166e01f8d9c806f166c02080371a39166e6ce80331a5d15369c68d9d07ee398407680091c5e) (ReplayFast.packedGroup 6 0x522a1a8c06906a2024227bc4f7050d23f60e383c6801f4864007485191fa1bb43a1885107e6440a428cfd311fa1bb4201904110a2445a47ecfd3007607b247dc35316a9105e3c081ad267a105a47cc07306a607ea01bc4c527b20cfc01b48f7898a0cfc02a88ce91eb0cfc9f84005832a0012479d1ef000902a6054874491e3525496b48ef872644ba475c32700aa017c79748e9942a2de463b8c75089a2aa2305ca21192a4cec64e42898c6623a4306860b051123a6301863291cb00ec9dd920c91c74e84948838c91673794459482381a2208c32b84f70791215e42b824d0046232a470c79f03524a6a46fc1d70b6e0a5c70a444d8182151441a417da79a4be207ac2970cda16dc2a280c103aa0b7409384751c3e4cc439887350e5a1b1c3be81ad0dc205649a280a1089a03d415d807900fa05f246ec1d5010619c414b948325410ebe06191d1075e1ac246cc5452456033491748d78a42088246ad2131bf1234ea1a84fa9027204c63981d71589204e0ef88129127133c449400da71a0032468d38d223d009637880248ae706542b9424b825209fc12548cf806a4d72465c06301a9232616d82d7183d191e0418726805f3e2c0178f0e851b02ac14645858c8e1612146c73d051923162018370817318fc05c48c389aa0c4a460cf89236a0cfc8c0472b8a162a5c39583428fa710843e94395872a0e823c3c4e304010e5637f83950c6515f6054857d0f0d22fe04d9496917b45d47ce833d232122ee65e8c6d052630ca402c4d1247517c62f88f410a9d1efe634943b196501ae0fb806728ca4984035457d88aa0e4a229cb2928762c4a20fc57d083d094e3df8b23100a325a07fc0ff0152114c12948b9a28241340ca8fdc916f100c0b348b383f60862458d1411eaa0cfc89445ef8a1617ba423c1f5278e211a457c555261522b654c815115a517462e88a3e915719a424448a18d6e037a27cc4f9190d1a162db86848d7b1d2435e4713a1b202647f5465d849a1c4c32e48419a72293241fca93155518ee238847508ee33722b8c8a117c1154604c809b21c912c6455857086af0d5c41f432d8aa20cb2069c48101a504de2588136857f18ec15f449985b212623dcc2ef10811e8e31887a28e4f0a443dc432b87960cac393486590ca2d345a98461169122ae14b8c228cb319645c2432b86560f1a2b9c03b0ae518e631c848291530daca2248a780262cf2432c86508ce118c67948a580ee0102451d1cd1fa9226644c807e8afb191c2be48a183ba27ea44fd1b120024a248d2489d83ba503a348c691104d226e7f8900f18163c3a44ccb59052e297244bc195280d225601f803b1f510f1e06883c68b6b295c5a28b1d0ade2d3a1adc35b08860f342da4727805a03443934893a77207ba1fdc9f3141e28d41fd8a3891230cec7a3488f88424c4a03ac075005921964328cf8911b15145b0455b8cda156a13bc4c504ed222e21982b09113108c19b450981da0bcc28445d188ce2912069c9590cd219cc67d40d181a2034a196c32d0ba1221e0ea91de8a130264284488589c63802441c54516f104ce099828c9103134426784c522e521fe489939890fb05fc22c487b81fe517243cd1e91ce115f632786570cb615f243bc07f14fe0a5c5ee46898d12515c8ac833f22e5140e2818cb490eb2c341498b2c80eb04c403a487380fe2f1c1498bd890e31794260806e82f30a5460c414b865e0cc42558e92810305e4040814a90df007406a80fc8897112c63947bda76e1ef229ec5210a7921b65ec942100fd21aea118c668383292c5858a4d052a2c7a0bcd12102f23d3a055c1c1015521a603f8be1052e2a0a433c6bf1ed121962328cee8b3b16742d484ba8a6b132c29a81f082e70a7c0b981f490c713bc1e44071850e01c414245978d220a1a2c8c0fd049d12562cb84950b2121862328a3a90bb151493c485b9eaa189c7ac485781fa093242ad42919e9214e88290fb06764442428c1950b35213e8e6915e908f133c8e5432986520e0c25d473d8cae1cf2259c24d096607fa07ec0fb01f9210e14b807e9073010c41c483f8766315474b471185c21c4241dce7f03da20e601d803f1f4505ee338817a906f1a44411439b89020e6a0bdc297281504d609a817a80b300e402c412b8ce204aa40ec66d103920ce00f802c834b07dc0d24831839e4b82417c2f1180120b616d92628b1719b42c5423389c608ca414c56924bd20968e6911a9047453441748218ace211240fccbd157e0a5c636481ba2de462c19e8f9690330a5c1498a9c883b249c20e444b88962b121f6cc2f15720a44633413789da13bc2218137083e0fb441c40fd81fa044a409c1d9155120467c1814d20e515f62be8128901f0744173480d824e4b72405c67105c9175622185d518ad069603381a490130bc475c418383061162055c1b9015604ca3dcc1250f71201e0328140900b118c64c47ffa19a065481245d18ba213f23f8c5a328ed1fa620083708d0f095c34347dfa2fe458c19d91b280df00cc03742fb85de0bea3ebc4d706251f4e1978331094230b23dfcc9924da31822ebc2630bad1ed63da8abd151e0a4c55347b5a7ca0a4414b8c3088f730dc23d8a91155111ee23d8c348f670e0c29647a99e9a442c19e91008f47134c31781c88eeb05c4627410d829a04321cdc39b08ce11845a3473d8c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2142a2828f02ea059c0644175943e0ab44fd4167801a1cb491a87d307ea35ca0b0c545051e020c0b3817503fa4cc40ed92930e6a148435b8bf30fde058475a417595620ab453c4167855e0aac03f4161820a09dc00686550c9a06d40de816107b60f641cb83a5033e18cc22e92f1025a3a8a0b0c105051e06d40de82e1033e05841e681c3055a2ac40ba891e82c310cc564414982aa0cfc033805308de142c2f0814902c24f646b086e50de247f4147924f02ce0aac5f18ec70ef23044398842d0efa4b44604416785c22abc763877915c21cc43be8421115905860a485e102aa142c19f806700a611bc14782e102ce3b1c0b08a9915c235843bc87310efa4b442108ad282c3058400641678a160034557816182c235546cf8da70666059c6db41498bc20554285803500ce11bc147808303ea1b9437891fd024a052450e81778a2a35620a4c067006a07d437286f1090647f438785e100a6138c0a481ab0ad203ac11e817712a60b9c3968721043a088c112821a843b07d4372870f047a03ac37587ad09222f5c2c141778dbe1a042a4821d0c0e05dc0628d010db506ae0a48067006a07d437286f123fa049424186eb0f5a176c2f0805309c60b549d787190e2a1c5c384872d05ce254c16f81ab04f21904113882d0d2e1a040b6858283570b5436f8549045a06ac37185fd0b290b7e03382df044a09e436f821d18a109e616a85650ace1b8c68893b31a05055601a806700a6138c237828f04ee0b7c17081f50ff2513c2c686e50dce17642f0814303aa1bc43d882b123fa120c287815504f24ebc38c87150e121cb492380c918962504167821d1d1231b213cc0670de2120c2a280c123fa1c3c02982770ad203ac11e82cd04364cc46ae8941162602b4340421b801a019c10d821d0902172c17d8d0f1a160ccc6864155824a075413b82df004e055462589410d8a48d438a924704f2086c3fa447d80a620ba237c06f098a4f420e1c64d0caa11f2037c21500dd059e6d7810f1b4501be00683f5001a10040da89190386085c0b385a50e3649f437686c1099611bc037883e908310cc1ed406f84ee0b84037859b0bb206544e087b51a863b247758083249d20fe72083f11c7901be2cd81951a863b240378eea88df34646d78dab006e189c237471b842e1694265800d1a2a35ec6b1803503e21bac3d6871b1aaa101c1fe8d851ae6189ca25471b842e3454265814d272603ac0768d5f276635ca2d2c215001a10047738217001a391c6a58d811dfa240c37686c1000a100c6db4005829a0012258c4b1107e2b3a13bc00d069a245403b8841113a019c19c82151d76014c271827711c2003438d88c527923ad416785a5054522760068363122a01dc44e4915908234dc1b2800c91c3246c420c35d001907360e689d9108100b6045808d00592276020806690f703ac08544d189a2010c43cc1f1101f1bb43a18de28fe719d440747d39bfa02cc04a822c8f7b17948ec4793a0c606547fa461f832a3e522ebc149028a476a2e5c2f1014a4c12249c4c10aae17843de849280b70bbc02d417d82fa4ed2117c545045d0a9612b83a680db0a94036410f8996043a2bec34d0fa514ae33d86fe86a3011c1a8449983be2272240c2b50931115643c8e6c823306cc08c80d080330064a3b406d8b9601b2224c2db0cca16e432143b591c22c221c8c87b07410dfe336866719790c9621087f2839b07340e781d11389056e0238365012103a60748e0500b1053e28583c282831314268916080cb019433a866b19b5019663a866718f100de01b938d20b900de01b836300ca41e41cb906f210a422c7d9852b021d019683c806502820f6c83c4141a11600dc26a83130022050483284ef25010506265803709aa0c4c00a801300223ecc6df90790842122c2468433210a072428b81f309e249f408790230dca41bc378839308aa0e4473883b704c6050201bc0371f65019621a83da806f41e401b8f2d211213140238361211649f437286f10e8e053c1bf906f20ca0e5c9d884a1094612941ea83b507b636fc2108433091610d4246809104160194811857d0bae39c20a7d08b24fa1b943a39089098a0c92087c09b24fa056c28f88e508ca4ab201bd08b211212fc7d9803100ee37046de810f20a24f6437286ed0d061d1c3c9907906ba0dfc832891500aa0cfc01b92e918161f449ca814f028e15542ab80d70bbe0e941ea841707b20e5c84287a7090241bc30f844908d1043e104810e910f10343b1410f9f66408c087803524421b943a39079098a422c1bf8d3b20b90dfe199906f064b147c04d88e5255a0dfc2329084821f138c029803524421b9437882010dda1a7c341807720ca245419f8c0b006e0c94974810f110d248e87f9173047a4162490d1c7202e0654844491f987e191c567491d9fae0654824439b87362d2a430c46710c1218e27588630a2d0a1609d8284923719340da848e9233100c0064917a7e63bc2302c60517ce0b4457f4605859e0b3459042378c0a08dc98049159e5a23dc83244f989f23212489c50b01824754452870291d323a463049118cea0b5c14985b926ce07f2487c431164524361a589dc815702ac39e828a921701cc0fd490989de241e26993e28aef05342bb4903899e490a293c4e30a4d00ce019936e875b47649f892d7272a0eb474f490186a6) (q (ReplayFast.packedGroup 6 0xfd476b93c1295d0bae05482eb1dae52bc3b987411c250bae77480a908e611c470987410f2211ac0ca83f91b7106460c8835d1ce60da41758ef283230d7405484c7067211dc23a82fb06da0d540c88d2d1ca20154190874f0dde48320c8c2fb06aa02a419c803d06061d043c882ed067200f4181873f0f761cec34180a905f60db423b8475063e064424b87ef1a890bee054833908ee11d417d8e6b007a0d4c1818e910e761cfc34187bb063e125c3f78ee285f70bac17d836b1a590bee9ec83390dca1a0c6f483531ca10bae1a98339015200f417d82eb1d290bee01e83030e761d0434187911bd20bb699c8e8a82970d4c20d814a85d70cec17642e1a71a35a2054c0a91dfd0b7ea498762815302a45728e78832311dc23a8055067a0c82054cd871d8a02a477c82df1d5e0e5c6e3803724fa1b943b783e507ea3b72054c0a91d8a11dc9ec86e50d061d1c96b92f11d360ccc75740a98152361c76281911cf20e5c776810f1d5d06466c3880f24fa361a054cd51293a35446c381911cf249f476286e50dda1d1c3a194a306023abc19c833b1d360d5c053c0a7015106466c3803b09963b141b38ef905c23abc1998e9b0322082c6f5419189c211dc23a805f03e2064419342e19b0e0b7e23b888725e10b5601d8ed4857b1804a1642b983fa154c684428d83b6519a004c0090661056604181d50f3a1e7c363813902b206a40b342798f26462213bc4cb255607c20e4c331065e00741d3934e8363084c8e740498802012209dd4691791012621a82cf009104ce91088468223425c7db901b212a044484c4085944e290c4e78a370ade2872024c309009204ec219867b0c660b4430886ff270223240e689fd16022fbc5ec8a7b178e01fc5878473013a049439a81ad01822d6a024c049010a12341e6867b0c6618440d580490cf60c3c00f85c109e218cc30682150b2d021633d830f003e17042789267091e06c410a828a809319ec187801f0b8233fc9338049069a081427e40498cf618cc13182d10c220c3c00f85c109b633fc933813b039a1864188843310da04cc0248801039200740e38421040a13f418a8331079a021413b84c504f24f6437286e90de21eec992828d071a4242146d021006642ea13cd1cf182629ec6898bec84ef473c13b936f237d09de26382b9071a43aa042c03704f209dc8e58921202e021487942799f3a3d0c78a8f97032a021213bc4c5236e09dc1c690ec84ef1edc3789325217104ce00f8205026613f209dc01f04ee0c44933867b0c66184418785c119fe18341028279042a04ea09fcf2b0c3e3c4a09dc67b003e0c3c188926719fe18cc30686110b820ce4219820504f20a3c16885f90dfe0bf427e8315026608c4210813b057a04fc1468a48857b073415e807f1a26142c5ef8a0123aa2d7a09fc1cd027e0af603f8d13181104ee09d82bd140a020c54242bd80fe0a34285866d01060f0c500428d851a0bac5318ab10a8a1caa146c72d0e661c843e3814f14c251b4552414f82de0af209fcaaf15b62a8c69582ea827716d40e6813b14b2291c526850b109504ee04189e5153e053c4ef4133851a4d3c09f813302760e141984279906e0a1c01181c884ef0b5410a821705a21864219807f14ee09e430c840307ea473c13b8fe126de3f6216ac67b0c66183418782d10c32100c445801f0b8e29dc03f827904ee3e847e18fdd1fbe00fc285853c84ef09dc8a18195209d09e6524860511ba275a13bd2ad0a421ffa030c20b00c20242006c00d0b21092e0068744815300340544223801a215a10ec00d049503f600680fc84370034403420f801a1e8a0aec00d02b90026006800883ff003417f41d1801a083a0e4c00d03fd071600681c8838700340e241bf801a06fa094c00d0251044e0068112837b119c0e98bcf246624120dad38d208506ae00684b3004621ba0cec4cb11b5059e0ea86a48173311428580b882c3073c0e88a1482ab079437c414b8766052a0a4c3cb074503e690092d68093012407c405d88ca17fc0b881d10e6a1b543ab92d3033a4ac422780ed00b9021601d84cb11c501bea5286eb0f5a1794313849480cf179401b400d80ce0034200840302c209840aa843527920fd40a1808500de0b3c166814902ce06ac43285e51b6a493c76741ab82aa050c00684010806019c0b0826102ce0fd46d7924f1d91059e01b8cc10b31058600684030802195432f864d036a06f432d819f08fd055600683f508061004042806f036a06f4170819f029207040b3816108de00ec7708eeb02aa3b220b3c06f1afe35546b98d85294a159c9bc84bc82c301bc0ca846f007636d401b8dab02ab07d42f284f28293019c6b18d931c8238f42378896810b019c03793910019019e03384010019019e04280670426353a033cefd00ce148470340679b0a05240338e068293043c775406780ce11bc0378ef7006a014c442822504463b0c9ec86e50de247f4341800d05aa3ab41998e9905de23dc97492d7293604940ea8d04810b11bc03780850426352401a8ef1122e07c437487bb08de01bc8f18ee0810b084c04289191a321f2437487bb1a9634846b68d42810b11bc01a81550292021400681f50dd61eb407983f5080636aa042c03500ce014c271846f27b21b9437686eb0dd21b9c37887470d3e1aac3d687bb0f62120c079850d02c2) (ReplayFast.packedGroup 6 0x1b94341843d209a105c07c8f1c887b41248278fa1209610bc087904706664114177927d0dca1bc4265820d1186406c00a84e91ce2409413186fb0a424e7c36f82b3046a15841279030885f07a4821835d2091105e8278417072e411c087904a882f41349fc84d7006e00ec91086e90f76412c6b69024881b0d64483417995160a5c0bc43bf983a314a1ddc6590fb22d921bbc12703aa020c1d7428d86ee2c541468b35121a2cda146c377162a0eec33883bf14a227740ed82e70e621f741468b31166e1c7421f8b22877f0eec1468b310ade243a1bbcb1507760a5c528943b166a10fc5918b3713ba0eec577850b03b6234a146c3bb162a0ddc14b828d14a10dde1dd8377166a3b1c58a4377962a0eec2168a51077e0ddc59143bf877627742148b35162a10bc528829706962cda1ddcb1528762cd459c8b3713ba0eec21e8b22877711045288083162a075c577838f8f2e04e439992a286ef23744ee428d885a50ec59a428b872e0f22144c67105190a0e03183c884ff132c3e4862724ed09f6375849b0d19094e01a9448843b10048e4419f807e067a0ffc0210d4637320f5cf890c4e3e1a0d9c1b3094d06de7d89019239e067c80541b390c228f42318a40835741b40cfc7c90dda1b04372876f26de47cc23291f8829313349044129a46a1c8498d822e81f7117409482a70c620b243178257025208742bc824d0292117413f85f504fa0a3c200819f003a20041688587042a084c0d980fb0356372c758860b17b506ae0ff928081f7093407d801d03ce06ac31641b38252085412b82130c620b24317821d0af209f40cf824d01f60074168845d0fd210c40f381ab81fa0efc32e41298af2095c164824d05a204a407e81ab03ce06cc21881c6836715e412b82c9049a04a407e82d10356079c200819f029210c42d182f5041e4f5c41241ab825210040cf857904ae0b240a485391002096416892750c6218bc33b815d239e06ac26985f3082d06ae30c8439081a094c0ce8f3a825310040cf857904ae0b2412680fb01ca096422e81eb035606cc09485d30286186444a859d0a320a220d9c1b30cae4cdc14541ab8c62067c0d9848f0af2095c164824d01f60074011840108ba07ac0d5865705160354106820b077e20ac1b8862c83570b440e68631033e06cc247840104ae0b240a4853908ba18bc2c381b702520bd42d888d1199e38541bb419f8af2095c164824d029214e4168845d0c6218bc0f5846f08d603f41c78471035604a410e852d0506174c0cf821883570eec0d5447186d6071a237c149086a10e41ed446b891a079a20bc439038905262d4857904ae10041d081eb0c5e18c422e841702920e8c16483d9091a06aa22ec25705924e8a0a4c40107460f440a482570c620b4421c82c903ce06aa224c91d2269107e1c4839e882f153c1c18710881b46a489c907722c604347c3413d827a51e201ec03d0891101e01e85d687fb00f448843e5807a105a1e1c03d115d0e9e01e8480871b00f48ed438b807a4b9a1b6c03d23cd0d5e01e862886ab00f43f54331807a4da2197c03d0dc50c9e01e86ce835b00f40d64321807a1a4a18fc03d0d5d0c0e01e864285ff00f43d542ed807a1e9a170c03d0dc104a6318862f02510a2613b938d0b32416a108c679051106fe8cf919527ba41a20cfc4d3037e12ea054c14d0d5900f69c680a9033e0b841088e6b1ce600f41068dcf09de3944176840d0e9d00f601e84d306724f8a108c2e104221bac3e742118ee600f420283f71cbe366a0cfc2110846067a108c19f06060c8423b847507a20f3c65f419f860611dc23a8471033e32a464f83cd1929078e0bf840e833f08440548d9b06060b840cf8e65032a0bfc591419f81520c0c23b847103c6067c65183b3074232620cfc303042211dc239819e83c70c0c108847708e60c7c0cfc1e3033e05fc65083cd192d0c7e0548e5104223754170803d08ee11cc2388caf1946259c2ba817f064e134c18f4327871612ac1fb841e864318ec1e58de685ff11dc23882ff07a20f2c59f4303807a100472c42ff88ee11cc2388b25165234cc5934211807a0bfc1708303007a08442038e731cca11dc0878e550766097c5f5430385c20d4c108c03d0422101c72842ff880e3962108c2ff064208443a786ef24fa39ca108c2ed0606373c1088d2c86430bfc18fce731cd637a43a786ef097e483217fc40700790b8617080a9880200f601e82ff01520fd46ba40a9807a0c7c6ab94ad01510c7e20182fe860711dc23a949e85ff4e3401e8d6885f7362c3ea403d807a02a475f82ff1d6d0bae0ca81918b761f2201ec19101520bac01e84c710f1064618183f505f60bac05481911d4252bc3b8878f26723a920c8c30305d60644054847508e20e5c1998321063e0cbc6638327295e1ddc3b886ef0f1e4ce420194b2864f109c2128e8505da376c1938ed109aa13c428b432788ee11d42709395064e34f4026815a865f108429582eb01520e5c23a8ccb0c4e0cba18fc397198a0e5c210831e865f52a476543218e961dcc3c894af26723b2a18fc47308e23332181c2eb0152399417fd339081a1e5217dc0a905d611dc978875f0f224ce4732847725e21d7c3c893390ee652bc765847725e21d8c37787c907fa36c2176c47708ea2742175c2eb1ce6100c6dc80391dd206542018db90152))) (q (q (ReplayFast.packedGroup 6 0x25482f442fa13a39c48a74419818200ae354947909fe00ac3cc440f8182076c33a946b11a61cb427f802ba46a00ac10c407b8a8a1ac435b92350f9601ec117440d97c6210c54243f185d24a8c0db43e9969e0a5c52b43e785d24a8c42a43e398962a841488c1a87a719f43114393808600ec7f241b184aa0fe42c2415b9072473c20081b1087610cc1c9864907c60f4c21d84010c920e7c0ad878887a720e48e78365112a0f4c0adc28302b50f8e2198839239e0d941f183db11290f8e41c839711290e4e10b91ce8517007c1ec828b07b50de60ed837886f7078436f415982b24d1a1bcc66b296e4b3a1afcd7124f50d46271880882f701fc5428be302f630221a6c4f30f910a0e034828286370f641ed838507910a2e068828a8627119c13a42fb836a08b2176c5e526e50b7e277840c84ff17dc86d4227941a286c14889cc83ff126417c8b1a8033128c00c41e18b6617ec2c4866505c21f6a0e9c397002506ae92e8ab5193632746308c950fe6049c2db88df0e62161c3be9419081103c64fd8be316b21aa45f040859baa0782009c0130866296a00bc6790dfd004e1af83db084208541af84d50a2e13c41ea80f1058a0b3c1898013086a48940d584ed1ae207cc00a84ff002e18d431e81ff0b0e09848fa8231104e047c47481cd05d20214399929903a507fe21a80170c7a18d416281cd03fe089c1748827050e1ccc08f82310f8e02142ae81d283ff10d44744017858a0c4c00b8015244a07fc2c382570b2e23a4113c1cd044e234c0428c41158d089e0e683bb19ce2e720ffc1cd04c247d41188827023e23a404281d325461cb4390828d029e2dba0e9cbbf15f223545b9408585ae07344698085018206dca3587350d6e06b40e9816f18b9074e595816714ad06de338866b19f503c61af84d5244a0c4c00983db07aa06ac21a81cd09fe03c20d5c5170956078c20783930376218a078cbff17b6234c5ae40cf8072376408580ad19ed031e7ed8fd9033e3f82010c021227d02c68399135234a3e0c8d688712361027e17d87f6812b0cfc83a4057a30a46fc19f8f8e8043413c217914a8023100c1fa80570802025400891c3099e402c83f819523520ccc472919680230d34201805708020254010847f07ea00440db91cf08de11cc04f83a5016206ac04d844705be0dea058c05708e9027e02b848f08e10086201809507ea015c2008351036e10041a6805707ea0254201840b06a2473c213842101e2033c0d5809b088e027c01b80c701da065443e8021192e2b0c35180830161027e223809b0ace027c1f187710eba0dec1d283d320ed06ae0d591a2819f100402b84030816033a078cf2b1f3a03b42b3857b07e1033e19991b720ee027e2b380ed013d031e80c8037032a0a3204ac3f500ae0d342009011239246ec2b38403210603b404a840b013f52ac1f3409581da0bcc01d81fb08fe42fc7ca80530f921b9418290f080af0d4402b404f809e027c67b40578022100c1fa834d08020c548e7827f05e603c40e991ad1f0646c480090731d6613149ec80330ace03b43728583249e227c310861b0ede062c0c781450bb60f9c20c840b0f061df40fd831f065e42d406b809500ae031c11380ce83a7074c802819f1f51074e0e9862715be4ab4290902a83a700dc265889681e309fc20191cf00220fd42008333091e0e9417681d301e200dc076819503fe06548d08f7f27b21bb435593a121cd03c618a84c70c4e03c456f92ad0a4240a20e9c1d31ffa3c5480b82df06f1074e2f5831501e2067c24040f18c4e159c28f844706f21d7c3a387ad0ee61e443db831b07d20f8c234846d0a6616dc07881d325e50bb617991cf062a11dc2f58f0f201e3eb48098d791ff64f6401980ed0ace147c37286ef0c42186c9c986dd0ede051426e84df07ce10643c082ec88ef11dc7cb919f238e0b7c9784477a4fa159c18a86e50dda1d1c3b786c125e206fc7bd90690066493c41e91f909ca4acc3bd939884ff100c1fa840104fe401c83d91bd234a1f24199848f0dca46541d2852284ff10041a683f50806004423b827f0922129c1998f7920ce16f49ec44a7a0e20bac8d54491869a10041fa8403002211dc087827e891f0d342be83d284ff3ffc8068fab1e1a0ccc313806f27b23fe47ec86eb0a3e1eb413f8491092a142c7e5825117d112067d483331f4d0d461a68351084e11fe9d884a11bc911de804907d23720bac8e04011869a135427788c30a2e0044212938288eb0ccc2384473a396067c8434471880246dc8d783f5080646a40cf907688df3e3c7958f9d033e3e521dfc0d3091105e60bc83be88d71cf4143445d898e12542c986270ace469221fc14d000238d221ec2db05ae0b6460c43618d0a2a6c2e18ad4832303040709283182d04461fa80f902223f6c7ec819f0802105a088c3f5080210f41058217082e0d841cb80f9032203e401c80ed0ace3a0408881951172138c404912e86c310f420b80f906c24fe425181910ace03b43e48e571d021b940a181950e8e1dbc00d883d272e111447741918a9a064221ec0f9227e10f42178416887b03e401c84d727f20e5c7ef9131227e4fb48a1442f833e450a20bc0f9228a00fc8a58fe1219e06549ce41b58e1a0bfa07cc1b51f42412c824904f021e411c1cb9049209e3e84825842f021e411c199904524fa) (ReplayFast.packedGroup 6 0x1d42008025026e04c40bec3cd074504de2f982d1059a0d7a098c0750b0e13fc0988435039a04dc6738297159a2adc53485af159504de6318a1716f631f42268aaa826301d411f843500ea100401285f309a6161c27f81cd026e0dcc1cc848b038a17e409887b501c60eec4e0866d0a860b74226836106d904c62f68ce70fc205f43e38130847f241c27885f303e6007c2698287047e165a143c5f309a603ea0becc8118d22e0c0be8aae826f04dc2f68ce70fc61f843b587c7182e04c45c1413781c60eec33688d88263150c193410398860a4c6444075842e007c01283f708020e841d183d905be0edc26985f309d60c6c483840509e208540258137026201d493080fb020506ae2a19231256d0096183820f059a0c1c2f9890709e2083c12e802509a60f6c10b840104be13b407d8421086a0a1c2c384ff051a015ca44847b03560cf404182d4804b0c1c2f9820f04ba134c10b890704be03ec278890908020b341468449271a009219eca3319ce2852012c02522c50cee2a283278cda1572183d38d064e0c1c1b4836f06b20d8c19c914f1ec201542658e35080a4152193c36906c60ce423440259ec2427487d803504ca0094217430786d20d8c19c821510490b562008f051e9e13447ac42d38d8e1df43ee82c182824af402a866b05ae51ec9cc88df0b6e13049f884e10b121ebc3d886830dbe12143e8854705fd032e04180ca854b46d48d3819f2359093685c91b50c723e22123caa711aa2a820c7d1c71f2e0cfc8c54189833e3ffa0b2c4d5069e518a0afc15f11223d2a0afc33d068244220aec5df09be304a0a0c1d710fe027209dc5450e99042e06081cf1bf2029e39a840f0d6e4c32030c3a300c1006621a801880c3372c105945103de1b9437686f10e860e4c3ef8061060e10ba030c47500c231d403080a7039e07740ea828d0786015a053c06116f203042a28dcb042650245ed87df0cc251440f786e50df6082c03b874d01c211fc35882cf04da48d40328c79248e0cc49cf406185b60ce46e58061074a1984109940928a207bc37287470fbe4bc412680a707261bb4360820b003e01dc149829103b611fc02b826504d6058c0af802d10a6323407280fd021602ec0c5808d81c204e4193406180c2214c3ef814103de1bb435586610726194c9d08475039e1ba43dd86eb0e3e1bbc6e582132812082c03b82d52482481c25a82d9056e0ad406085450cce1d34070847f0d62388c132832105c2049c2b584e70b890186030814103de1ba43dd86ed0d56194c3308393046209543ef8c8d05aa49049d0818f0ca619841c98dcb00ee4e8423a84b501824d4ca0080e080c3372c09d815f191a050c41c883b0dda1b0437487bb011a214c32980610cc2050416087df02ba0b549fb82b3048d02363298661028221ec0c487df05aa0acc1698619096901866e5813b02ca194c3308141011a058c03082b305aa1f7a09dcdcb04265024105813b00fe21dc53b840d278622649ba8913259a2f7a126d19322ee0cec8ad413b9b960ce42ec81410cc20e4c32981c70fbe0b54159813b049a0a942b0857f1b9104ee6e58213041650242ec847f028207bc375871f10a63bbc13286d90b4204ec14d44818a8619cc98f447fa16e427469890a888ef144c73f936120b111d60a086530eb61982239c16f0c020e32048c09105060f6210ec21708e211cc1fa91c32032100c10e8897006d11ce9c6917488e3132ca2943e987d22c720d5c1ab051911b665c829718d111a68e69162889737e493292b2888f1f9c97f822c841f17cc10743c784ae1ce21e1c435059a2f821a5ca2b18da0d2c65d436789c2138c856422398da50ec65b41df83be077450f408f87660e82030c08b0416023c030926b0b9e088a129c0e5038e050c9c9423f84ba083e107835e83d713043de41b78cea06da00bc5a3002d03ee07d86868087010c12941d983ae1e32074cb4f13ca2d3493f87990f0a2c449608b48812f025c074415b8aae0f0a094c373073d01b696a828c80af0064554943b158900be2d982e0803300644e38aa903b62b1c2198ac90a16234c533401988622ad2009c4370806100400c801306ce230c1fa843b00ae29f45f48447005e3e047c48f251e1607ac56f4057803210ec27f843305fa204c16780572876326466b8ac50cd60ba43988753145e0d2202bc81318e631845548c79287622ac3ce87530692020c50a401980ae100c200801908764ec402384a50036071c03691f48033006402b843b084a4ec4254804700ee1004324801105fa21045fc8a7d17d22ffc0ec93870f3a1d4c1a2831711fa2fda00cc43317fa015c2128433198e10ec56293b1094212a42008603008e006466b8c9900ee1924201801105fa09840948cd30cce204c63982e90e4e1cc461c875304820d141e38317198504a602b843b0866100420180110222112c13080470c92090414540578802180c219840302b600442ec83f5087651dc2348261046211b464c8cd7158a204c639866b05d21cc4396875300ae22c4225823f0432316c0fb8cd30c0204a45cd40578022015c9468627006e3f840a68f1480af004423886271582015a238c2fd006e105c0ca814d06923e44262940688db180ca3b943b04c208c44098c7911561e6439082cd058a0a349a98c4c88d310cc5fe943b17b5111e04189fe812b)) (q (ReplayFast.packedGroup 6 0x2165ed808508662f844fd80a117c610945ef8d0717b2120405cc373099102160428a7901422f8c2a189fb018601fc1108431017108864fd8be30142021453c8be104422f64240837309922f6a110c0a1052627ea05cc83517b10286050843717c62f640ac80b9010a110415440b9886627ec5ec8a7901060d7a050c0a117b201fc5f189fb16b215142268a79010a2bfc0e78c45086a2f82050c0b917c601fc33689fb067210e453c81d5052a0b945f0842917be16dc5ac82dd01821514228936b0676141c28083f701c201e405082c10e0e1c243be8303268a4e6428e856d0f71028606082dd024e16dc0ea845523fa4e6437a877f0f061df435a8709063e0cbc11680a10a3a0aec11043f78d660fdc35844518f8a1f0c1fbc77d246a0fda172c07f017210e453c829514ee0ce41478f850f3a1e643be923505ca2f7c1fbd39908aa0b065f182c113f50b965f189fb259a07dc160d47f16b102e605c807f05ca29e41fb8be116b23e143cf81390f3248d43ce877d13f6075416080790f4a2f8c33688e70182151473387e708a20d5c092809726b1114619c84552732108c5ef43f7886202e2172c439017301fc5f189fb17b20b9405c8a7885cb142c33682e50f9a1f94a4242e58d721b340b381a9264502e603f8bd9086a2f8c05c8be0810b10d4042429381060a4a042c08508722f62042c2e507ee01dc04243f793f60d7e5f08be3075603045ac40f197b22f8c0ac807f0a1603c2154cb5915fe2f844fd8be7179e1e7c3e3813908ce030413a946d02ce01dc03f8a79055e00aa149cbe1052618744fd42938cde19a403f815917cd02fe233927f0f361f0436987990e421e9433482d926c64d4c0b789050c02200c056862b0ad21a2c18f80bf0641084635d86fd051a065405a40bf817e0a4a0acc433059e10dc0ac8bf128762f620acc2cf0b461764108828f05520abc1af91f102b2280c5f0864717950566339815882eb01f45e14159851e50ec0ac817482830a5c0a0421d843a3e72027c035009d0726a4581c8877b188424940978072025a0ddc21d117904660dd811884fb132c93e827d255902e62b880b885cb0aac21a843b051e01fc8f883f7285217bc17285708637114418d40fb85ba09b413780fa86570ef4195413d827a398a17cd1cd060d07fe17c8499093a07fa252d38d2241060e1c0818287570eaca3c44a3804a0862152c2a5041e129403342a5894e0a9426284a7094600fc91086eb0f5a0d3422e91a8894f03e401b9075104241c2252c20f098a128c2f29133033e44d2251d1ab2362501c0ca83fa80cf019c07c44a1a282452407c819f227905f6234846d02f90c7e16e80c1063d12760ed89e2869f00fc46d401f803e0d3a016c01f0059124600f85f088d7007c2354211803e084208cc01f0231123e00f88228157007c055432b803e0caa245c01f0b2d11fe00f86908307007c0c1445b803e116a068c01f01a10ca600f832888eb007c39e4471803e171a05bc01f016d11b600f854e88d3007c25d43118622012a1dacab118fe0ddc6414355832a0d52169c26500be1e1a0afc15f21fe43e419f8f4485830ed47c24017802e2e3a0eccfad1fb60534787417799361efc2108cab058232ec024843508662aec0938c691972509ca0f88df03b205dc2c38731020a4c2420442c18f7e10d41698c6905822aea169ca270f7e108465582d1086a10cc65d8cb90cca2aec0ea896b18d2509ca3587310e6e0b4a160c1d70cd60ba439a87a116560b045e78cb28583075c33582e90e621f743be86c70e6e25ac2108cab086632e423682c0885f10dc30a437b8a5e0dea09bc137149d0d860ed836080a301440738680880b0644452819287f74e340c4cfe5080240147f284031f523f941fa818920010fde03f91f1017217bc1f38be0814f076c06080a705d109ae13588bb0f6a10141fb83fb25aa21d2202c4350a050fde5bb8c6907ee0fee166887287ef21cc1fb82c518950fde46485bf183e31ac2dc866d0a8a0fdc589816f022a1804636826b859e21ca08ac0c105fe0e34386826b0fcd021608a808487ef073c0ed8b12816b02d4a0d83411acd02566c78347012a3c921f2c19511e61f221e1ce7f03da144c01d8fe887772224a4543ad884232b2039c073066d0ea64ed8a131456112c512434d899e0d321ccc4cf08e1048e09081230d1d0e4e17e806123990dbe9c6830686c350d42ac435f95063b4c53c434f8c26116a1a3c403060f0c1c869412b90161cc43ee812a867b139c1b64307a2c60c1c2658fe507263b52183c3071fc90c9e26f838c860f0acc183916524fa1bb437486ab0f760c9c12f809900764ddc25a4327a0aa026493e86ed0d5600ec8ff915e862f17742f185e506d90c1e01d84cb03ea1ba43dd8d6d22bd0b7e37b93248527026497e8df6850f17640b94247a53a4c7493f423f87ca1f2a107c2a520e907ce26283a90051071619f83ad25d105f61c183c8826f091c55f4131803e167207dc1ad0e1608ba03acae51e3d003e01a800e804b0c1c48384f1003e17cc0f984d3038a0d7c01282a101f6165a012c075080200940be80750be6108421a813109fe04dc0e6820f194a32e451487b51a3631aa107c3fb262a083c5738acf15aa127454d420fa62a020c0b386b30d8e1d4c1a384c3257a0c5c25841c58b56083a098c0750842) (ReplayFast.packedGroup 6 0x151404281db03fa066439684ff246a01043f3413184ee04c421d80fb150504c613b8bf1182201fc285807704920bf410b84a4825322340cc411581822d8207dcb6114062fc46088085010607541c740f1839e11ca06dc43300fd0276094844a8093142c2d7833b18f6286458b87cb019a073c450403b886210d416881cd007603c42d185ab05ea05ac04e87310842036c5fc403b81e2168c2d5843501f60b4430c8049079a0b24012803b04260ac410481151bf604c4325819d095d04c614781cd02ee51c4098819d25260212098c131271a3cda098d1cd21ae149c846403b81e201242d185ab086a19ec01d886d025e009430c82190c5e069445181310a324e349569122825f01dc08cd38d049100ee0788025086a0b440e680fb079a01242d185ab023201dc1d0837300764f0c43b819111310466078802501f60f3402485a30b5610d42108219066e02049e1840d10ee51a404241158842375c0e440f1822a10d407d82d102320f3c2198421039a0b3c0b580f100ad046608a87ed01f5045607d867b00920f3408a802307290456024811501f60f3402484350cf60b4416788a7072903ee07d804906dd045633d852b19fe10240e1888e81f70b3c97a81cb03ca015c0b5843308621084078c2f5013a1cc406d8cc9192a2374516409d813a510466c40db8fba2ffc5f4871d00fd004e08a8c91143e323c07d8c8b00262c7c5e7879f0f8e1e64390923508ce19cc4ab8b850a8a030413a8d25045e08b49b5816b006202b402985210a62036c0788c53057e0cc2078c115192203ec6458013163e119c50f8c8f254e157c63f8373048d004e07d801302fe323c07d8c8b0ce6287c1f780f118fe4a9c1c0928b257e0604327865107ba0fac08c83c50792320c1e5831503f64d1c3ce877d02a210546148127026a2ac2078c17f01f6322c50f8c8f01e211641f58c831a0e132463540f1991e287c07d80f11915045607d8c8b143e323c339816d02d2061462982d9037206bc5c280c1022a2ac409c82d4822b04542138c82822b287c5c280c105b2323c07d8c8b0ce6077c08a8c29025e0c843cc8488822b03ec6458a1f191e2e145ea80c1022a31fc94a843918d5045650f8b850182323c08a80fb19160e041d5807707420a9c45b4139822a183c07d8c8b143e323c1f5845706e60e0409c416d822a323c07d8c8b143e4a5c95783730273120463f4115802603ee63b8435156234cc63f80fb143e10c41bb8c6a81f71084641402b81c615144e080c105ba00ac35886b7246a1f2c117855d05c209b42ef8c28805727040ea80c101c60a3c0b380e104d601dc01583b50839037e2a280c105ba03ec08a403d8382073407185451382030416e828f02162ac4546885907ee16e401e816d071604e4384852f01be038405780da87ef038c2a289c105ba2ac454685b902290ed623d83d106120e8c23d436b8c2e20645744365858a29da169d03305a6414a13bc339239a0d941b5830680774e3401d4087845e1f9c043409f8c4e00fc04f849b04ed0eb614b805686eb4d4c937823125d503d61a58cb701ea10d455f40f581ea050c1a58cb70866207a07ac0f5145607541a58cb702ee31b433a880d075903d66368b95145601e44b981770cea07f4398877d0fba0dd465e83b5195a237c0a0812701ea4d14a3d856713f21fea1dac34b084232da1bac34b086632da1a5ca2b02ee0d2c147837500ee10645ca437582ee28ac1d580c117290d7e1d183a107020f621abc297024e237c9a286a7004d0cfe31387ef0936224a10fc0d90c6d02f606080bd043d0cbe7938f8b069a3e5a14ac29500ee22c2181c16f0ee90b961da8a1e82c710040b180fd04c10b567218c8284b30fd48c142498076085c149403b855200ec7ea824901f2065488f424985520924891803b1faa447c8658521241a4ab4372862708ca1bec3b7912524aa0acc1ff8259223a38a487b403b85523f54154803b22464e7486542a985260a5415442c188020aee10b82a587ea0a92154c3f50806100410b82a4852b0a4c201811085273d6478282d51eb6216c13e4039832a00e49d04237a5e23d7a0b5c29302d6050c11b42938032004a11bc23711d104f663c8237010a31d40b58c77027a31bc63086650b6e220c54b87c306620b1462642378862004a0b5c433002504f6210801396f231d450a8c73128a004c02b854501820b740ee938707562174354813d0f321e9403c807d246a491c3f38521013205ac110d49b01b60dd20b5c357064247f409186f681b7030406d411d828a025c190401398ea151450a80c118e607744a28143270e0eac42e86a9027a004c3cc84bf07b648d43908339248e1f9c27180530141036e0b7816b088d004e63a8b790a8a2854060814303ba25149c383ab10ba1aa409e8799097e48d439092470fce138c02980a1188a0d0463b8307055e004a050c521013200c4044811d0d321bec36f823711ad02165ed80db010a132406d8be101422f8c4fd80f186e61202042cbe113f6021457f81cf17c602842a180c317b203c45f38467261e2a1c19f884881b727ec0428aff039e2f8c05080c3052610845ef843117b24a543b382210d8e01fc2208a790106049c06d819502a50a4e5ed829306720c241e8884e852727ec0508bd908422f7c110807f08820ddc53c422181422f8c5ec937517bd)))) (q (q (ReplayFast.packedGroup 6 0x59c0bd80170282060457e8af500da4a9c20981851a0e2bca0c0c0dd02b20b240b3817b002e050496a8bb5173e4a9c20981851a0e2eba0bdc9f508ce27520b3c0dd02b20b240b3817b13e9059e70480dc82b303740b680be802f037421b89ed02b22bb496a834b1c12118c00b415981ba0b4416380be81bb0104017843315ee037421d8a6e82a718040c040dd833205646fc872d0e421cd435b86d50e621b1c21b8b91055a076c041816701ba054c2d382c5032a0dd40ba4199886627c20c8c42113dd05660ac84331775061657892d5174d02e69968ba301724a720a0c14102da2efa0a0c185176e18640a080be830b06440c28619087603ec21a8bb6832310cc5de418594e210c421081770ade2eaa0a7c435029e29a446e817f88622e2a0a7c4351a6629b446e8431171d02fe0a780fb02ea010405f88cd1bde2be205fc49902ea18040bf943b116a2bac05f8467179e298c01787990f360abc39086d30f8206061ba858724a505fe4f5817ba5aa27520bac17502f629820bac16d02ea03ec21a8b7082f727a40b68b6b02ea2dd407d8b7111ba10c45b6417588662dc4a1d8b6a82a706a406b815282db0b3c0174165859e03ee07d814fa8762e1a09ac48b070e11aa07dc0fb005e04d416689d4826b03ec96a89ea81f7010407d943b15d503ee07d92d5170503ee233927f25aa1e643cd88b5170a1c843e080fb026a2dac0a0c2c5005d04d623386690c0206f4401869b26a618ac2c5882881e710a45cb400586c60012072cf0f013e3c0a067cfa51fee027c7f8400588060854012820d042e0fd4002803701ca033c7f08f15201a132c05440cf841a0094201821507ea001401b80e5042e473c06791ab03a6466408791bc819f07b4376869f0dca033c7a180990ae63e5a067c4cb019e02a484d40cf81da0bcc0298305219e05340678a5e81cb087480c90f5238614248624005841a0854201802500fe00bc16283f5042e473c26781f50dca1bb437586f10d821eb409a802108de04e4002907f204240bc17980f300a6176418281651ae203948318581049d00160a68005249e46ea09ccfb12016067c8084135842a100c1fa8217239e04d409c8141200e07649274141899e07d437487bb0dd61eb431388168273473c7d585251f5904d610a8403004a01fc10b91cf046204d413e86271e4e00f48164135842a100c012807f07ea085c8e7823109fe0bac09a90ef219a3cf40a6924e826b133c0fa86ed0d561b9437d834f0a7a49049cf93a10c424d4c39287c7245500f626781f50dd21eec37686ab0dca1bec46d8695273e4e846b6821e8007133c00184f5233a0654836402b805600f2069c959036e034c64541318a020dea094c8d11ada448a093c89b0c4e40547fa8c0b1e2503a630c886501d2317c0cd86d10da61e143cd92b317ca33ba047c353011d045652189e5147e17442434109811e0e8a083c0c10755036e06b8321028a039c16140bf82de199c23380be81933e5c0ca8f148187100c03f408f87b6023c1ec40a59a662e9204ed1531eca0f048b54085a2d23da48b8905b10e245d203fc261005d01f69c6912280f340bc649906c80bb00bc02e82cf13a501764e2804100f2272c4dd805d1bf101e64e7807913a6199c4de8545088a01044dd881500fa273401789c5039a37e470d88d30e6a1cb4298852f0ed648d439080571a6627240668c15182e02941629303138617ec198856b029d01f603c89d3008226ec96a89c480f300ec4e6860f0fe2271416793c31da50106166802f805e0212013c1db05ce1cc43ee877d0d8e049c95e947b02824d14013805500fa140419186bd23f100be083804101b6010421a807f013a04245f580c30192150c47681150bb219d40ed82d710da29ec0fe827b03320ae494982890e621cd4396807d00f2141c280852f0efa1dac95b809b06ae4e543a48485005e127a084c09d00fe032402088dd021229fc9ba84211501045604e807f0192010401d80f5180e23749ba8a89085a303204ec07f008200ec04e80f511ba10d4544409d819219d403f946b0e661f1c04e88dd28da042452e409d808210d4020811517d234cc1e6809d17dd045653d88ed019219d403f946b0e661f1c3968721246a1cd435b811517a618045ad854506764dac3cb8da903421f9c19885070a5e01e409482be822b29ec064807f05662d6c33a946b0e661f1c39692350e6a1adc9b587971b5205d492340c980fe05dc0648109150a020c0bd84210081042621a804080ff01fc064c433008101fe0208435278626fc042807f140a03242f789fd020f10c402040bf817e041c36540bfa4fe1e6c36981dd017e042493740fb8a0215046764041810a50ec02040f184ee082c22182132599010602080f1150603ec21b886881e310ec03f843914062d84608808503b62fc428588d2814318040b782d9014209bc13481ad22f1028630082d905fe03c4394826726a501065b081151406304404281fd0e661f1c3968721246a1cd435b81db05ae010419c88ff0a8a03043cb933109f61f9c5f980310132148425f84e300a602840948321024a048c16f41298fce014c04c8031044104565018c11010a07f439987c70cea4dac5b040418082304450180850cea0454950404197e201046088a0301062a0c157807f010a142c0ed812880833044501813116c2) (q (ReplayFast.packedGroup 6 0x1940b58057025e0a5c03cccd9014e28ca024c5450e5639c4381401b88ea374a009c007086a0b1400382cd06de0f3410b803b00ee006c10581cd002e232c03c801304ae01240bb91cd06fe092401585ad02ee11ac09a83730752029c2028c628093161c024402b81c60dac0bc89c10cce1804053802a8093001c16681cd042e51441b783cd08ee1ba43dd86eb0e3e1b943a386f1007601dc994938d074209241b9808d259a13dc024808a811b270420284b08093098c245851900922fd2045c713258e416c044c57322d90126020829905360124285844d0eb6435a020c545036e234ca2c80a70112142c29d844b13c9004e1628007059a0dbc10b84770dd61c7c37686ab0dca1d1c378803b00fe4e34210835b078e004c13180f51b8a39c48468fb9214200e480e401380ee092403f81cd042e51441e6803b091a10241e383dd064a0e4413184450226047c009804107e2320450e83af18f9010639880410efa2b34672934519bd004e22280890532004c361844d0eb609fa044c1b711a60fc4053850b008228d203cc007038e0b1410b85a700db00fc03f404782ba0d5201fc6490cfa0f4c0e84007800e00fc02387d707b60aea01fc00707b60dba016c10907420c641c180b6800f023c2008217011e082c00b808902220e5c04882cd07b20e6413082cf03de0b1437286eb0e8e1eb438f8217073210ec0458143008e0e9418780ab04d604040c1802d02c6094c05d8079000e50ec14f84f900ce4202003c0d303fe01dc01f806d19f2001c074403f8de604ec081402d84d6034c33f8399028607fc1d28077005a03440e8824f0126092c29f856102d202bc01f9393014a01b40738c452876023450e40af806e01e425e923f20d5029606981ff00ee00fc9c9806d01ce02343794091808e0f6403b81c70036024424784911382107408380e2811f02bc05280890416095c10b84770dca1bc4a2883d900ee4ca42cf938d08da023c124831b005a094c82c82d3203902be05780a5042e022410583d905960cb404783a12652167c1db817c815f169c052c261014a0d7c2138d6e814b082c0448261014a071c16280f1015e47d2052c1c7059a07fc162821709b20f6400b84910c061ecc2388663017202940bb8077239a092403485d9058a085c23b86e70f621bac38f9451084a02bc3c591f509b6098c28888d3053502e610b84d9063211a4057c243078d029610b81e703fe11dc375871f07b20c541dc80a4811b0b74060808c815b50ec0538226814b176400d81c700ee0d7c212938d030e086c124834504c61d64a5a829a81130b041b7406d80ee05cc17487350f421adc3cb811480831cb491a87350ed6305492d8ddf1ce20ec2018c67301820b742338bcf006209d472e879902de02bc05680db0d9500c62a280c11bfe09d4692927f0a5e00c43cc9235045e08b402992551ede0222013d30726a5005e00b8027014a01042108b7c8083005c5c189eb00da2ddc013804114c6020c05c86c90eaa10cc5c2850b271a0d2205cc1d50106500a020c01701722e144f58105014a298c0ea8b83004e00ec5c38667086210845bb8b7d0a16020c3a891eb16f622640208d33079a0b345bf8aeb08ca46b410b8810817310cc01340a5886a009a036c431004f009c00b816d017e0b145ac4041802e05aa013cb81002f005c01780b9014a02e4017801701f6009c0b289f10282010457b8df90e661f1c39787c10e5a1c8439a86d50e621f740ed82ab0cea10e45c8850b06c22a5c31f82c502ea054c31385e8804f02e4013801700da29ba05cc027005e10d405c82cd148d02e601384350862299405c842114d502e6013843500ba050401d8a751bf21cc43ee80b900ae076c33a850b1a6a20741b08a690c4e0f341d18005235902e60138017086a29ca013c027017200ec4fa8017178223742188b948173005c0178027014b0b3c06e4027802e01b40eb814105ae009c07d89f1118e0a5c70f88dd0e621cd43968b910d8e1b543b58b9b00822bdc0528bb108ca05c4225885f25a6026c057842301b64af45d440a593e202e40a0402783ae050433a82d702f602940138df908ca05c4225885f0e621cd4396837910620dcc178809b015e1b1c3ab8159052e23740a7816701b64af4079414f85ee053c1cf83cd1715056623285ff02e20d34227402782f600bc00b802711ba0612013c02f002e0614017817f02f6050470f8297014a19d40a7802702b201042148aec82b310c45c6414f8e5a17fc0a0867505ae150c2e682e107fa0f442db8b6703022e32052c14102f619d416b80a503220a5c70f88dd0e621cb439987dd0f8e053c0cb81590b6e237c013947b02b651f20cbc0a5005e05fe166828c829f00bc1668af4814b05040bd80171bf202945d98b9911ba053a052c17b028237e40eb80170cea05fc19c88dd1a6a02940b3417f82fe10c45c4417f82f605046fc8199052e1cc43ee872d0cea0b5c69981590b6e237ca3d815b032e05fa0ccc141002e2e745c98d3307a217345d24191805e005c0c2c2cd15f5060601782a127d6480c0ba82311a561da20bdc01713e606442a5843113d9059e00b8b9d11ba2e220a7cb8f07a217340a74159828234cc2108b8d109a2e8207dc06d1771037607d8bba80db05b407d4017808203740ac82c902ce005c230846315f9005e06e81590592) (ReplayFast.packedGroup 6 0x3d42a2837f010e1c1491a87230e5a0b9c62593531625008607a806311aa114a00fc2cd039a000c004800504a2001c10c82050406090400b8255239e0b3c1628257073207bc375871f0dda1a7c36086e50d0607dc11883f500ce00842188421026e05dc4598545003e0aa407c84a1010e0514063870b00b2166c0ca8e1125ae44a200fc17706fe03d41fa81cd000a49740bb8545000e0864102820305ba473c1cc81ef0dda0c449938833003e024c03682971282284c5898c6506060af4091831f0b6e0bfa036c177000e28a42078c6a804300241fa82dd000a0e64118800700ee05dc07a806308a601b42a288d5004212844a0813118d501de1fa800506160d741868309003e0a8c058406d826e03d4031845307c221aa033c009000a001c10c8263002e08c42ec864907a610dc217806108a6088c03188d505361122031c177000e316420c8a10800700240028251000e0864140824104ae095400183f5000e0554930847902860ce40028219040a080c131839903de1bac38f84271166018c1ed820f0d3a1a8414e4063800e0c4499388330b9211fa001c00907ea000a02ec545053619d41f8872d246a08bc3f3822b034e279434a8e38800700240028251000e08641408241002e09548e782cd059e095c0318067000603e44588041818e0bac20b400380120ce4128825504ae0b3c1668241000a001c10c828100ce1754101804107d2004c758839903de1ba43dd800706224c9c419847f0126146420f838900da14dc1e68139027e000c13c808324a10106004833904a2095412b82cf059a0904002800704320a0403385d5002615147588005000e0864101826305ba0e640f786eb0e3e1eb4372874703ee0bf41889327106611fc0498519083e0e241e6806d0082017404783170e060a640a68565019a02ba020c1cd000e07bc37487bb0dd61eb437287470de20b9424a8041081e13d4093406d800e00dc0c785731e2a02a48064067867200140038219040a080c1cc81ef0dca1dbc3a380111166522c2058421074a00140038311264e060c419847f01260e1428c837d037e04b4432839b089a06ca031c339000a001c10c85d90c920f4c217806122f62b044604061800e0f6c188828a808b41640228f668097018417c403da0ae027488f4009801209540174019a196448c0778fd48013002412b802e80130024128802e801300640f480088033002400c8369060d006600382190086002400c880503e200f419c8431060e0d4c1eb8063074a446447884a4807b002401780070086006426c880503e21b9c3d886eb0f5a1b9419c804b007a0d4c0319123224a3f5488c84a504fa07cc17788f509c2162428240638dd61eb4376869f00ce4164022c18d22a900f61b8839d07760cac122832880330ce400382931ed63d9c176830706a63d72004c019239a018c00c84ff046201a40048077008a05dc510806f01b2005c469816a801301a40038043100a07d437686ab0d3e006411883a3074210240368009007a01bc04282eb00f10216999818d22a5006600c8007008620149c44019846201a400c8077807a416a00cc069008a01dc18383db00de102419281e3051a065488f814d003101be0378fec808b45d489180451fd501de0038043100a07d4376874304620fcc1d183a1000e010c40281f50dd21eec375871f0dda1aac37286fb08120024034806d007a01dc04282eb21aa236c29e869524824e7c9d080bd0cce042c06c8545025205340508298810b206c03cc03921b501de00386d700df027c7f3406da0b63fac389808880d3001c7838f1f1ed60bac7b2403d800e010c01b8fa3007a409a031c063239a018c00383c30dda1a7c440806922e63d9c89090591c6a05340c68053249e455485183df22cd01a603183c300d24ccc89280f905d63f52034c0690dd61eb403680678d7e00dc03381f280db001c78f8f6b00de3d92034c0072246219c82d4029800e45d48918feb1ed245742f28029092e4792031d38d00c645cc7f4905905d645aa031c00707861bac38f806300da01a4003840907be0862036c64522ea448c82d8f69060e1794042814d053a052c20d82630971018e003806307460e8403488fb043101a600380690101002608483b30836123407f800880d3001c34486bb00de02d2031c00722ea448c82d8feb1ed201160a683e522d900b6087906a800f001c017401b9f46416c0779026800f001c08b801a802705ac009806500f1006e13b821300ee04640038213003610cc08d932104160114046401b8036100c003401b84ee006c10b800726420f6c0348061239a0d1a00dc2770426001c00d802d00c6046c03b808d0231018e0038063264100b6219801b842e006c0e38007264200b4031811b002e084c03b82cf271a09241b580e31382107418981c080c7082c109804584aa0a12016c3d900d2018c1058213042e0114248828b05060c645e6838302fa00b40d884708037001c990806907260d1a003c213000d004e1d6816a800f09dc0038435000e004c10b81c7002e01b400d808a811f151428592cb152d006e10b80070026071c036807705520b3400d808d802e00ec1b2802a8037004c046839724720c3c00d408d842e004c20082a480db1004162806c8027004c21a80068027005c00380130866022a02ec66d052e029c02e408b8076))) (q (q (ReplayFast.packedGroup 6 0x1a0c1cc820905560a3c0068015004600740b580570022075c17190af0e621cbc36387c1004203ac007882f004e43148c891fd02564762013c0eb047a4e6c3b2918900660712007c02f04ba096c00391cf02661b9c3d886e50e1e1bc41cc928d001d008e0029087202a03ac9cd91c4803b0014017800d002a097412d8007239e04cc37686c10732082400e802301d64e6c8d790bf072e014c417919c80471bbc01b902120ee15a4271839720da0bc436e8529205d0076017825d04b640641fa8138801f00bc12e825b041240647d88fbf0ffa08f41198483001e143c38085e103aa151406083a71f8d0056006802f04ba001412d8007239e04cc372870f0de20e6410482ab055a0a3c00a816b00ae00440eb82e30e621ccc36387c7003a008401180272186339c8c7831d09f63362013c6eb0f5a1b9438785690ffa027c5049187217a163c66c852f00b5008e017828f04b6097400281330dca1c3c0b582ab00ae075c17187310d8e008407587350ed6004434183990412008c013835d07aa0b341d2828d25ae06548c54027800e2304a2390b9049a4604736882f182d008e017828f04b6097400281330dca1c3c0b582ab00ae075c17187310d8e008439a87570efa00443b78683041215a43fe823d013e0d9c40492c123e605449ca8258804300dc6ac8569024a048411d401d841200bc12d825d002a0a3c155805702d6075c17187350d6e00440028007239e04cc372868305fa3eec0c4835d019e0f541d2801725ae002c5f9921a802b00bc0068015000a09741cc825b0412007401080eb00460bac08791b5072e4682011c005217a46b40298397105e466a010c00520ea42041cb802c803b00bc006801504ba001412d8007239e04cc37686ab0732082400e803701d600841cb8023218211f48cf40238dda1aac087803921cd00868d8803921d90076017800d002a0974002825b000e473c09986e90f761bb435586e50e8e1c3c378839904120aac2b483bd003a03ac3fe823d013e0b6c011839700420bc427a920b11ca026c45f880900a2013c06c8555031618241934021a166120c00182cd00424392011d0b50906000c16690e90043073400fc225074d00760068569005e005412e800504b6001c8e781330dd21eec104801d072e007c80f835120d1007e017825b021e35b4814401da0e635b48154015801a00bc12e800504b6001c8e781330dd21eec372870f0de20e6417e8189072e007400a802f04b6097400e80eb000e473c10482ab055a0a3c00f8fc11b06404c7fe805309c647f413982f126fe482c4048cf7009e189419a8555046a07840518407058a2a9200fc569013e3ef41a88ffa803b001c8e780371f5a4f9c7d34015a02e027c807400d805e0974002825b000e473c09986ed0d5600040068fd1207e43249d0819522290036017825d000a096c00391cf02661b94378820905560a3c006816b00ae00440eb82e30e6a1adc00e828f005e0aac02b816b03ae0b8c39682d70022000412e8851000a04cc37686ab0dca1a0c12d801506ba0f541d280170006007c17792d700aa047481e401f800240d404f9106803b00047e78fb51f92120c5f992e8801b0004017825d10a2001412d8007239e04cc37487bb0dda1aac3728399001a1bc40028001002a0e5c00e903b2126444c70e910d00a6138c24182f1101213d4905809b0006025c2b2856301b2155c2aa80510719007600082eb021e40da00ac0012072027c887400d80023e7c04f8fcc801705ac02b81d711a6020c5184009800e087478a8f97021e3dfa000c001005d000e06080c50165000612a8007059a0b3c1628009000a094410c8257073207bc37686c100064f140808015028600340f2800b055203e400f8001119d003623c806b095a0032005c4390286005c12a8007239e095c004800507320944118800b00420a1c135400b83fe0944003825508f2050c0808009000a08648e7825708764f1400b8005073207dc00e83d907b60e5c1d29327079214fca0b846d009a15840058d6101821f9c38592350f421cb41df83e702e61c0c644400b873207bc3728747000e11bc0058037108a3ca2005c0072726002c076923f1ef10076003917b1182493c04a4015858a000c0808009000a09440038219278a005c12a91cf059a0b3c12b839903de1bb434f81f70462073400a82a90046007400f843100b1008e00482a9020200140038219278a005c8e7839903de1bb434f81f70462007c011835d01f2031c224859a804705dc07a806308a6009c033401f81f20014003869d00820a5200ac003002e0b3416782c50012001412880070432095c00a801f002e0b3416782c504a208c401184370055008e09b80f507c60fb41f08452802b000c00b82cd059e0b14004800504a2001c10c8257002a007e015801d807e19f400e8206802b0b140018251059a0b3c12b82550012001400b802b0c0619242ec81e70202001c10c93c5239e0e640f786eb0f5a1bb4355801f002a008c00e80fd08b60354103866300620edc030817309f207641978551010602ca030c0ad287650f2018c8c108ba4aea00fc33900120014003824f0ac2164c03088c08007005c16682cf058a00240028251000e086412a8231040a000c00f814300d605540e5843902ee03d422980211282319c0188a1280cf1514043405982ee) (ReplayFast.packedGroup 6 0xa348e68f071e3e065401e4003801e000c02583a106e60f341e88009000e08640fb8017032600440bb8a23081e318a008c007001e37ec00c80108007003c004800707861b9c3d886ed0d561a7c6fd945100160a4c00a8339239a01147b48f071eba4fc42ab8009000e002c01782cd002e07fc79b80030d2a01ec0704015802a0066004800100fe169c01740158012001c00b802f00020b3c16282cd001e01fc2c383c30dda1a7c6fd800b0526034c00891cd02ee03d4022845300c63c1c78f8545008d0046003864b002a1aea007c40100120004061400d8002242a005c011001a083401a8025100a07d4372870f0016003c00083f900324e3488090a501ee45a200cc00900f90036007802f04be002c008803528a207d437287470012001c10c800d003247348b8830706a624045aa83a5005100660008009000e086419c890a801b00440058035001200040068025041a20140fa86e50dda1bc43a1801b00320c0200dd1232202455c25b90a4803300d440281f50dda1d0c37286f10002002400580070f521db40dd81a304ca39c40a49156801b002c01a8009000e514432581f5239a1b9437686e7224639bc7f5915722e21a0c34f87b100aa4ba447a8e9f25ae4dcc9ca80d901ae05740a38543047e156a005c00b005e0b3c166800f04be004400b8019003607dc00b8035278e1ba43dd86ed0d561a7c265816b00ca0a340b0801d05d2000c396923500ce003200dc0110035006600b8011006a4f1c37487bb0dca1a0c8e6801b03ee083400e830700420d4c00f801921ad007e1d083730326007c96b84b521a1008600891cd03ee005c01a93c70dda1a7c000817701ea242c2a28067246a1f0c3b0801f874237141b9819311e1007610691cd006a4f1c37387b1001200044518fe91fda07ac1fd88f91fc5006e8e682dd006a4f1c375871f0dca1c3c37880090002001c10c84ff003a006418390db218e432c84688a90ad2014c132817701ea08e410081f90a8a180419e4019806a4f1c37686ab00060b7437487bb0dca1bc437d84cb273e4e8490388db0d2a18040b785450ec2199c06c87c306da48d4390822f26a20e9c2739324801700bc007825f0022005c00c801b022e002a00dc0170022006400d801f041a0e841b984d1006a4f1c37686ab00061ba43dd86e50de20024000802121b6423486a90c72196099429a8049067d008601a93c70dda1aac00182dd0dd21eec37286830df6132c003939f2742481c46d86950c0205bc2a2866703561d8406c836d0f8a1f2c3e18753035a48d41a18411045e13a4475401f802200d49c6801d89963fb47e28fe70c4e236a00dc0170672004401a93c70dd21eec37686ab099600240008007043207dc4858081095e1bf404c80032742481c46d869501961c0c085817280330ce401a93c70dd21eec0048001000e13fc10c890b0d1212bc6b680b48023100c007c009000e000403f84a3004a0044007801b239a0bf40038339228e0d0400c864a80370024000807f0022003c0128d3b210d00661ef810d237d003e00480010022003c880905b0aee448a008d38d001e004400d84cb006a07b437686c1087e005c2658009000e000403f84a303da1ba43dd86ed0d5607dc2c38fd521ee0064865800300720adc90388db045e4c5c929401b801e0044004800100fe009401a80f920b205746cb80012066132c004800700fe128c0f686e90f761bb435581f7002e006c7d19027056e000c903822f0aae15540da40118012000403f802f0b4e00d4004800100fe003c0088025002b0ce42658009000e00bc000807f094607b437487bb0dd61c7c37686ab0dca1bec0fb82cd059e005c48580810dfa057c25780030d2a4e7c9d08039240e0adc15a88db0e06073c02e866701bd004619c8009000e000403f80250946242c35d400f80120004200807e801b481c1144009a71a00bc12d8009000e00347b48215006a51440fa86ed1fd61b04000910120b603ac9cd916c801b00bc12d800d271a00bc12e8215001e001c0048043278e1b943878001124643fc8b987fd042a0024017825d22e6000487f820921463fa49e386ed0d56132c15582cd002e435c0e6800311b6188400f400f801241642688fae801b00bc007800d04ba001c0048043278e1bb43a1845f00d1003e006802f05420b1421e82ab059a073400b820904ba001c0048043278e1bb43a186ab0dca1c3c00085e700de004417590fd2142003c3fe401180f245ba007c0030996000417590fd21aa15a411e827304e2236c9d08225077a11ca006c02f04ba00240038043278e1bb43a186e90f76001c03a80370bce409c6b6905680130034017825d000a096c00380091e523c447cd82eb1f250026017800d04ba001412d8007239e04cc37686c1000200247898f2b1e9a03ac9cd8f94801300bc006825d04b6001c00780371f120024064839702fd003e017800d04b6001c104800f1e2e027c799400f805e096c006800504ba0e6400391cf0266003c0088569077a1bb435586e50e1e1bc4155828f09c6202400a809f01d61ff416d8273003a0bbc02f805b063a0c1428d851d00060bea00ec0071ef6001c7b983331f0500567918f25072e05ac0ab8056802300040038f1b013e3d22007c00701c90036017825d000a096c00391cf02661b9c3d886ed0d3e1b04372870f0de2)) (q (ReplayFast.packedGroup 3 0x23200ac003000a04240084013800600141d140118006001410680071bf6009440281f50dca1bc49c6800c801f0734004800700160a4c000813d00ae004c46982911dde30ea006c009000e002c14980011e5e3d1425b8f5c80070024003821900160004001800f07861b9437687470e86003419c801100e6001c1d283b306023da411b8f068023003419c800f07861bb43a18301060d00360018009000e003410c400380060024003802f001e37ec0058293002247347ae8f6705da097c7b54011801e001c3258003005e0f0c37487bb016a097c3448d6d095d000e00780030012001c01783c30dda1a7c00582cd0422) (ReplayFast.packedGroup 2 0xe000c0028dfb041a009440281f50dca1bc4000938d06b20032000c003041a13fc000800907b600ec21a802f059a003c00b4009800600141b7400180120004001820d002201c4003800b052600bc1668013002a0f34926842b085a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26920 : (runProg 6 (evenMask 217) (s26920,get4 s26920 0) p26920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6433 := (m.poolC false [24, 45] [30] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h82 h84 h86 h88 h94 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s26920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R (R (R Z7018 u40 40) u70 70) u110 110),(R u1 Z3 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4820 u26 26) u72 72),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5557 u26 26) u38 38),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6338 u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z156,Z4140,(R Z7167 u110 110),Z156⟩,⟨Z1381,(R Z4973 u26 26),Z1381,Z1381⟩,⟨Z2454,(R (R Z5740 u96 96) u120 120),Z2454,Z2454⟩,⟨Z3317,(R Z6576 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z452 65),(R Z4408 u26 26),(R Z7595 u118 118),(R u65 Z452 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5105 u26 26),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2652,(R Z5895 u85 85),Z2652,Z2652⟩,⟨Z3525,(R Z6712 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z657 79),(R Z4616 u38 38),(R Z7781 u40 40),(R u79 Z657 79)⟩,⟨Z1899,(R (R Z5460 u87 87) u96 96),Z1899,Z1899⟩,⟨(R u113 Z2956 113),(R (R Z6094 u70 70) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3722,(R Z6863 u40 40),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3994 u26 26) u72 72),(R Z7066 u118 118),(R u65 Z27 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z4859 u38 38) u72 72),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5599 u38 38) u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3188,(R Z6436 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z211 1),Z4184,(R Z7358 u110 110),(R u1 Z211 1)⟩,⟨(R u84 Z1422 84),Z4992,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2525 113),Z5763,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z6607,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z513 15),Z4456,Z7649,(R u15 Z513 15)⟩,⟨Z1787,(R Z5147 u96 96),Z1787,Z1787⟩,⟨(R u49 Z2707 49),(R Z5970 u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,Z6739,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z726 15),Z4704,Z7816,(R u15 Z726 15)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z5482 u87 87),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨Z3002,Z6136,Z3002,Z3002⟩,⟨Z3762,(R Z6889 u70 70),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4040 u72 72) u120 120),Z7106,(R u1 Z44 1)⟩,⟨Z1264,(R Z4900 u72 72),Z1264,Z1264⟩,⟨(R u108 Z2287 108),(R Z5640 u120 120),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3244 63),(R Z6478 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4350 u87 87),(R Z7394 u110 110),(R u15 Z308 15)⟩,⟨(R u94 Z1479 94),(R Z5023 u38 38),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2543 49),(R Z5791 u38 38),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,(R (R Z6648 u40 40) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z562,(R Z4515 u96 96),(R Z7682 u110 110),Z562⟩,⟨Z1834,Z5178,Z1834,Z1834⟩,⟨(R u63 Z2811 63),(R Z6013 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,(R (R Z6791 u85 85) u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z751 79),(R Z4738 u72 72),Z7841,(R u79 Z751 79)⟩,⟨Z2024,(R Z5508 u87 87),Z2024,Z2024⟩,⟨(R u63 Z3036 63),Z6167,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3823,(R Z6931 u70 70),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z113,(R Z4088 u38 38),Z7142,Z113⟩,⟨(R Z1338 u82 82),(R Z4954 u87 87),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2351,(R (R Z5708 u38 38) u96 96),Z2351,Z2351⟩,⟨(R u127 Z3263 127),Z6548,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4375 u26 26),(R Z7458 u85 85),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5051 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z5828,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z6690 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u108 Z607 108),Z4568,(R Z7751 u40 40),(R u108 Z607 108)⟩,⟨Z1857,(R (R Z5427 u26 26) u87 87),Z1857,Z1857⟩,⟨Z2912,(R Z6052 u70 70),Z2912,Z2912⟩,⟨Z3668,(R Z6841 u40 40),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z785 79),(R Z4763 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2099,(R (R Z5538 u26 26) u96 96),Z2099,Z2099⟩,⟨Z3082,(R Z6280 u110 110),Z3082,Z3082⟩,⟨Z3862,(R Z6981 u70 70),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3931 u96 96),(R Z7024 u70 70),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4827 u72 72) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5574 u26 26) u120 120),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3140 63),(R Z6348 u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z165 u20 20),Z4152,Z7171,(R Z165 u20 20)⟩,⟨Z1390,(R Z4978 u26 26),Z1390,Z1390⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5747 u96 96) u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3321,(R Z6586 u110 110),Z3321,Z3321⟩⟩,⟨⟨Z470,(R Z4415 u26 26),Z7602,Z470⟩,⟨(R u106 Z1749 106),(R Z5113 u26 26),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2659,Z5918,Z2659,Z2659⟩,⟨Z3540,(R Z6722 u70 70),Z3540,Z3540⟩⟩,⟨⟨Z671,Z4646,(R (R Z7792 u110 110) u118 118),Z671⟩,⟨Z1907,(R (R Z5464 u38 38) u87 87),Z1907,Z1907⟩,⟨Z2966,(R Z6100 u70 70),Z2966,Z2966⟩,⟨Z3737,(R Z6868 u40 40),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4002 u72 72),(R Z7074 u85 85),(R u65 Z31 65)⟩,⟨(R Z1150 u24 24),(R Z4866 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2273 108),(R Z5606 u96 96),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3198,Z6446,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4316 u26 26) u87 87),(R Z7363 u40 40),(R u65 Z238 65)⟩,⟨(R u84 Z1429 84),(R (R Z5003 u38 38) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2529 113),Z5775,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3376,Z6618,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z524 15),Z4466,(R Z7656 u110 110),(R u15 Z524 15)⟩,⟨Z1797,Z5153,Z1797,Z1797⟩,⟨(R u49 Z2719 49),Z5984,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,Z6745,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z735 15),(R Z4712 u120 120),(R (R Z7821 u40 40) u118 118),(R u15 Z735 15)⟩,⟨Z1990,(R Z5495 u87 87),Z1990,Z1990⟩,⟨(R u106 Z3008 106),(R Z6144 u40 40),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3767,(R (R Z6894 u40 40) u70 70),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4048 u72 72),(R Z7111 u40 40),(R u65 Z70 65)⟩,⟨Z1283,(R Z4907 u26 26),Z1283,Z1283⟩,⟨Z2303,Z5652,Z2303,Z2303⟩,⟨(R u127 Z3250 127),(R Z6488 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4356 u87 87),(R (R Z7421 u85 85) u118 118),(R u15 Z317 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5027 u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2547 49),(R Z5805 u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,(R Z6658 u110 110),Z3436,Z3436⟩⟩,⟨⟨Z576,(R Z4522 u96 96),Z7686,Z576⟩,⟨(R (R Z1844 u40 40) u44 44),Z5185,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2821 63),Z6018,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3644,(R Z6814 u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z757 79),(R Z4743 u72 72),(R (R Z7851 u110 110) u118 118),(R u79 Z757 79)⟩,⟨Z2029,(R Z5513 u26 26),Z2029,Z2029⟩,⟨(R u127 Z3049 127),Z6244,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3830,(R Z6962 u70 70),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R Z7148 u110 110),(R u65 Z118 65)⟩,⟨Z1345,(R Z4958 u87 87),Z1345,Z1345⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5714 u96 96) u120 120),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),Z6558,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4380 u26 26) u96 96),(R (R (R Z7470 u40 40) u85 85) u110 110),(R u1 Z411 1)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5056,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),Z5856,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R (R Z6695 u110 110) u118 118),Z3491,Z3491⟩⟩,⟨⟨Z618,Z4576,(R Z7757 u118 118),Z618⟩,⟨(R u108 Z1861 108),(R Z5441 u87 87),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2921 49),(R Z6063 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3684,(R Z6846 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4801 u72 72) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2108 u42 42),(R (R Z5542 u26 26) u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3092 u44 44),Z6290,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3868,(R Z6998 u70 70),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3971,(R (R (R Z7032 u70 70) u110 110) u118 118),(R u65 Z19 65)⟩,⟨(R u84 Z1006 84),(R Z4839 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2209,(R (R Z5581 u26 26) u120 120),Z2209,Z2209⟩,⟨(R u127 Z3154 127),Z6414,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z189 u72 72),Z4160,(R (R Z7300 u40 40) u85 85),(R Z189 u72 72)⟩,⟨Z1400,(R Z4982 u38 38),Z1400,Z1400⟩,⟨(R u49 Z2509 49),(R Z5752 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,Z6591,Z3326,Z3326⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4426 u96 96),(R Z7615 u40 40),(R (R Z484 u26 26) u42 42)⟩,⟨(R u106 Z1756 106),Z5136,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2671 u20 20),Z5931,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3555,(R Z6728 u70 70),Z3555,Z3555⟩⟩,⟨⟨Z684,Z4680,(R Z7796 u118 118),Z684⟩,⟨Z1920,(R Z5469 u87 87),Z1920,Z1920⟩,⟨(R (R Z2988 u26 26) u42 42),Z6120,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3746,Z6873,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4014 u38 38) u72 72),Z7095,(R u1 Z36 1)⟩,⟨Z1235,(R (R (R Z4873 u38 38) u72 72) u120 120),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5615,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u94 Z3216 94),Z6458,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4324 u87 87),Z7369,(R Z269 u38 38)⟩,⟨(R Z1443 u96 96),(R Z5010 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2533 113),Z5782,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R Z6630 u40 40),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z539 79),(R Z4478 u38 38),(R Z7665 u118 118),(R u79 Z539 79)⟩,⟨Z1813,(R Z5159 u38 38),Z1813,Z1813⟩,⟨Z2764,Z5994,Z2764,Z2764⟩,⟨Z3616,Z6773,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z743 79),(R Z4724 u120 120),(R (R Z7829 u40 40) u110 110),(R u79 Z743 79)⟩,⟨Z2003,(R Z5499 u87 87),Z2003,Z2003⟩,⟨Z3018,(R Z6155 u110 110),Z3018,Z3018⟩,⟨Z3794,(R (R Z6899 u70 70) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,Z7117,(R u1 Z90 1)⟩,⟨(R u94 Z1315 94),(R Z4912 u38 38),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2319,(R (R Z5660 u96 96) u120 120),Z2319,Z2319⟩,⟨(R u127 Z3254 127),Z6535,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4362 u87 87),(R Z7444 u85 85),(R u79 Z341 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5035,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5810 u38 38),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3451,Z6663,Z3451,Z3451⟩⟩,⟨⟨Z586,(R (R Z4542 u96 96) u120 120),Z7735,Z586⟩,⟨Z1848,(R Z5191 u120 120),Z1848,Z1848⟩,⟨(R u127 Z2849 127),Z6027,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3652,Z6820,Z3652,Z3652⟩⟩,⟨⟨(R u15 Z761 15),(R Z4749 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2067,(R (R Z5521 u26 26) u96 96),Z2067,Z2067⟩,⟨(R u127 Z3061 127),Z6256,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3847,(R (R Z6969 u70 70) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R Z7152 u40 40),(R u65 Z129 65)⟩,⟨Z1355,(R (R Z4963 u87 87) u120 120),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5720 u38 38) u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6562 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4386 u26 26) u38 38),(R (R (R Z7484 u85 85) u110 110) u118 118),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5094 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R Z5867 u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z6702 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z622 15),Z4586,(R Z7766 u118 118),(R u15 Z622 15)⟩,⟨Z1867,(R Z5450 u87 87),Z1867,Z1867⟩,⟨(R u49 Z2932 49),(R Z6070 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3701,Z6850,Z3701,Z3701⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4809 u72 72) u87 87),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u106 Z2116 106),(R Z5547 u26 26),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3097 u44 44),(R Z6312 u85 85),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z3876,(R (R Z7005 u70 70) u110 110),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3978 u72 72),(R (R Z7036 u70 70) u118 118),(R u65 Z23 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4853 u72 72) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2214 u44 44),(R Z5587 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,Z6426,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z200 1),Z4174,(R Z7339 u110 110),(R u1 Z200 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4988 u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),(R Z5757 u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,Z6598,Z3351,Z3351⟩⟩,⟨⟨(R u106 Z503 106),Z4438,Z7643,(R u106 Z503 106)⟩,⟨Z1773,(R Z5143 u96 96),Z1773,Z1773⟩,⟨Z2700,Z5958,Z2700,Z2700⟩,⟨Z3577,(R Z6733 u85 85),Z3577,Z3577⟩⟩,⟨⟨Z693,Z4694,Z7807,Z693⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5476 u38 38) u87 87),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2992,Z6130,Z2992,Z2992⟩,⟨Z3758,(R Z6881 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4032 u72 72),(R Z7100 u40 40),(R u1 Z40 1)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z4892 u72 72),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5621 u38 38),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3234 63),(R Z6466 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4334 u38 38) u87 87),(R Z7382 u40 40),(R (R Z273 u22 22) u38 38)⟩,⟨Z1466,Z5017,Z1466,Z1466⟩,⟨(R u113 Z2537 113),(R Z5786 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R (R Z6640 u40 40) u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R (R Z7671 u40 40) u118 118),(R u79 Z551 79)⟩,⟨Z1818,(R Z5163 u38 38),Z1818,Z1818⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6004 u40 40),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3620,(R Z6784 u85 85),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),Z4732,(R Z7837 u110 110),(R u79 Z747 79)⟩,⟨Z2010,(R Z5504 u87 87),Z2010,Z2010⟩,⟨(R u63 Z3025 63),(R Z6163 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3811,(R Z6922 u70 70),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4079 u96 96),Z7134,(R u1 Z101 1)⟩,⟨Z1324,Z4919,Z1324,Z1324⟩,⟨(R Z2343 u110 110),Z5668,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3258 127),(R Z6543 u40 40),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z364,(R Z4370 u26 26),(R (R Z7451 u85 85) u118 118),Z364⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5047,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z5814 u38 38) u120 120),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3460,(R Z6668 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R Z590 u44 44),(R Z4548 u96 96),Z7740,(R Z590 u44 44)⟩,⟨(R u108 Z1852 108),(R (R (R Z5420 u26 26) u87 87) u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6032 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3660,(R Z6827 u118 118),Z3660,Z3660⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4757 u72 72) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5532 u26 26) u96 96),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3071,Z6270,Z3071,Z3071⟩,⟨Z3857,(R Z6976 u70 70),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z146,(R Z4132 u87 87),(R Z7157 u40 40),Z146⟩,⟨Z1364,(R (R Z4968 u26 26) u96 96),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5724 u38 38) u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),Z6567,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4402 u26 26),Z7588,(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5099 u87 87) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z5871,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,Z6707,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z633 15),(R Z4600 u38 38),Z7773,(R u15 Z633 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z5455 u38 38) u87 87) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z6085 u70 70) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3716,Z6857,Z3716,Z3716⟩⟩,⟨⟨Z934,(R (R Z4814 u26 26) u72 72),Z934,Z934⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5553 u26 26) u38 38),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3124,(R (R Z6324 u40 40) u85 85),Z3124,Z3124⟩,⟨Z3881,(R Z7010 u70 70),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R (R Z7019 u40 40) u70 70),(R u1 Z4 1)⟩,⟨(R u84 Z951 84),(R (R Z4822 u26 26) u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5558 u26 26) u38 38),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3136 63),(R Z6340 u85 85),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z159,Z4142,(R (R Z7168 u110 110) u118 118),Z159⟩,⟨Z1382,(R Z4975 u26 26),Z1382,Z1382⟩,⟨Z2470,(R Z5741 u96 96),Z2470,Z2470⟩,⟨Z3318,Z6578,Z3318,Z3318⟩⟩,⟨⟨Z455,(R (R Z4410 u26 26) u120 120),Z7596,Z455⟩,⟨(R Z1735 u38 38),(R (R Z5106 u26 26) u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2653,Z5903,Z2653,Z2653⟩,⟨Z3536,(R Z6713 u70 70),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z659 79),(R Z4618 u38 38),(R Z7783 u110 110),(R u79 Z659 79)⟩,⟨Z1900,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1900,Z1900⟩,⟨(R u113 Z2958 113),(R Z6097 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3724,(R (R Z6865 u40 40) u110 110),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3996 u26 26) u72 72),Z7067,(R u65 Z28 65)⟩,⟨Z1141,(R Z4860 u72 72),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5600 u96 96),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3189,Z6438,Z3189,Z3189⟩⟩,⟨⟨(R u1 Z212 1),Z4186,Z7359,(R u1 Z212 1)⟩,⟨Z1423,(R Z4999 u120 120),Z1423,Z1423⟩,⟨(R u113 Z2526 113),Z5764,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z6614 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z517 15),(R Z4458 u120 120),(R Z7650 u118 118),(R u15 Z517 15)⟩,⟨Z1788,(R Z5148 u38 38),Z1788,Z1788⟩,⟨(R u49 Z2712 49),(R Z5972 u85 85),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3591,Z6740,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z727 15),Z4706,(R Z7817 u118 118),(R u15 Z727 15)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R Z5484 u87 87),(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,⟨(R u106 Z3003 106),Z6138,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3763,(R Z6891 u70 70),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4042 u72 72),Z7108,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1265,(R (R Z4901 u72 72) u120 120),Z1265,Z1265⟩,⟨(R u108 Z2293 108),(R Z5647 u120 120),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3247 63),(R Z6480 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4352 u87 87),Z7396,(R u15 Z309 15)⟩,⟨(R Z1499 u85 85),(R Z5024 u38 38),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2544 49),(R Z5792 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R Z6650 u40 40),Z3420,Z3420⟩⟩,⟨⟨Z565,(R (R Z4518 u38 38) u96 96),(R (R Z7683 u110 110) u118 118),Z565⟩,⟨(R (R Z1839 u40 40) u44 44),Z5179,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),(R Z6014 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R Z6792 u85 85),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z752 79),(R Z4739 u72 72),(R Z7842 u118 118),(R u79 Z752 79)⟩,⟨Z2025,(R Z5509 u26 26),Z2025,Z2025⟩,⟨(R u63 Z3037 63),Z6168,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3826,(R (R Z6934 u70 70) u85 85),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4090,(R Z7143 u118 118),(R u65 Z115 65)⟩,⟨Z1341,(R (R Z4955 u87 87) u96 96),Z1341,Z1341⟩,⟨Z2352,(R Z5709 u96 96),Z2352,Z2352⟩,⟨Z3264,(R Z6554 u110 110),Z3264,Z3264⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4376 u26 26),(R Z7460 u85 85),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5052,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),Z5831,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z6691 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u108 Z609 108),Z4570,(R (R Z7752 u40 40) u118 118),(R u108 Z609 108)⟩,⟨(R u108 Z1858 108),(R (R Z5429 u26 26) u87 87),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2914 49),(R Z6054 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3670,Z6842,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z788 79),(R Z4764 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2104 u42 42),(R (R (R Z5539 u26 26) u96 96) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3084,Z6284,Z3084,Z3084⟩,⟨Z3863,(R Z6992 u70 70),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3939 u38 38),(R (R Z7025 u70 70) u118 118),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4828 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2189,(R Z5575 u26 26),Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6404,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4154 u38 38),(R Z7172 u118 118),(R u84 Z175 84)⟩,⟨Z1392,Z4979,Z1392,Z1392⟩,⟨(R u108 Z2497 108),(R Z5748 u96 96),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3323,(R Z6587 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R Z480 u26 26),(R Z4418 u26 26),(R Z7603 u118 118),(R Z480 u26 26)⟩,⟨(R u106 Z1752 106),(R Z5116 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2664,Z5919,Z2664,Z2664⟩,⟨Z3542,(R (R Z6724 u40 40) u70 70),Z3542,Z3542⟩⟩,⟨⟨Z676,Z4648,(R Z7793 u110 110),Z676⟩,⟨Z1911,(R Z5465 u87 87),Z1911,Z1911⟩,⟨Z2976,Z6106,Z2976,Z2976⟩,⟨Z3739,(R Z6870 u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4004 u72 72),(R (R Z7075 u40 40) u85 85),(R u65 Z32 65)⟩,⟨(R Z1151 u24 24),(R Z4867 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2274 108),(R Z5607 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3200 u30 30),Z6448,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4318 u87 87),Z7364,(R (R Z244 u70 70) u85 85)⟩,⟨(R u84 Z1434 84),(R Z5004 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2530 113),(R Z5776 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z6622 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z525 15),Z4468,Z7657,(R u15 Z525 15)⟩,⟨Z1798,(R Z5154 u120 120),Z1798,Z1798⟩,⟨(R u113 Z2743 113),Z5990,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z6746 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z739 15),Z4716,(R Z7822 u40 40),(R u15 Z739 15)⟩,⟨Z1996,(R (R Z5496 u87 87) u120 120),Z1996,Z1996⟩,⟨(R u106 Z3010 106),Z6146,(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3773,(R Z6895 u70 70),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4052,(R Z7114 u110 110),(R (R Z87 u70 70) u82 82)⟩,⟨Z1285,Z4908,Z1285,Z1285⟩,⟨Z2304,(R Z5653 u96 96),Z2304,Z2304⟩,⟨(R u127 Z3251 127),Z6490,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4358 u87 87) u120 120),(R Z7424 u85 85),(R u15 Z318 15)⟩,⟨(R u94 Z1536 94),Z5030,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5806 u38 38),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3437,(R Z6659 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z577,(R Z4530 u96 96),(R Z7687 u118 118),Z577⟩,⟨Z1845,(R Z5187 u120 120),Z1845,Z1845⟩,⟨(R u63 Z2824 63),(R Z6022 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3647,Z6815,Z3647,Z3647⟩⟩,⟨⟨Z758,(R Z4746 u72 72),(R Z7852 u118 118),Z758⟩,⟨Z2057,(R Z5517 u26 26),Z2057,Z2057⟩,⟨(R u127 Z3051 127),Z6248,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3831,(R Z6965 u70 70),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4106,Z7149,(R u65 Z126 65)⟩,⟨Z1349,(R Z4960 u87 87),Z1349,Z1349⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5715 u96 96),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3268 63),Z6559,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4382 u26 26),(R (R Z7471 u40 40) u85 85),(R u1 Z414 1)⟩,⟨Z1659,(R (R Z5091 u87 87) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z5860 u120 120),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R Z6698 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z619 15),(R Z4579 u120 120),(R Z7763 u110 110),(R u15 Z619 15)⟩,⟨(R u108 Z1862 108),(R (R Z5443 u87 87) u96 96),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2927 49),(R Z6064 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3686,Z6847,Z3686,Z3686⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2110 106),(R Z5543 u26 26),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3094 u44 44),Z6291,(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z3873,(R (R Z6999 u70 70) u118 118),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3974 u72 72),(R (R Z7033 u70 70) u110 110),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4849 u72 72) u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2210 u44 44),(R Z5582 u26 26),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3162 127),Z6416,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z194,Z4168,(R Z7328 u110 110),Z194⟩,⟨Z1401,Z4983,Z1401,Z1401⟩,⟨(R u49 Z2510 49),(R Z5753 u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R Z6594 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4428 u96 96),(R Z7627 u110 110),(R (R Z485 u26 26) u42 42)⟩,⟨Z1761,(R Z5138 u96 96),Z1761,Z1761⟩,⟨(R u84 Z2682 84),(R Z5938 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3559,(R (R Z6729 u70 70) u118 118),Z3559,Z3559⟩⟩,⟨⟨Z686,(R Z4684 u120 120),(R Z7800 u40 40),Z686⟩,⟨Z1922,(R Z5471 u87 87),Z1922,Z1922⟩,⟨(R (R Z2989 u26 26) u42 42),Z6122,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3747,(R Z6878 u110 110),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4018 u72 72),Z7097,(R u1 Z37 1)⟩,⟨Z1247,(R (R Z4874 u38 38) u72 72),Z1247,Z1247⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5616,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R (R Z3224 u110 110) u118 118),Z6460,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4326 u87 87) u96 96),(R Z7373 u110 110),(R (R Z270 u22 22) u38 38)⟩,⟨Z1447,(R Z5011 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z5783 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,(R (R Z6637 u40 40) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z543 79),Z4482,(R Z7667 u40 40),(R u79 Z543 79)⟩,⟨Z1814,(R Z5160 u38 38),Z1814,Z1814⟩,⟨(R Z2774 u38 38),Z5996,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3617,(R Z6775 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z744 79),(R Z4726 u120 120),(R (R Z7830 u40 40) u118 118),(R u79 Z744 79)⟩,⟨Z2004,(R Z5501 u87 87),Z2004,Z2004⟩,⟨(R u63 Z3019 63),(R Z6156 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3797,(R Z6900 u70 70),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,Z7128,(R u1 Z91 1)⟩,⟨Z1318,Z4916,Z1318,Z1318⟩,⟨Z2339,(R Z5661 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3255 127),Z6536,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4364 u87 87),(R (R Z7446 u40 40) u85 85),(R u79 Z344 79)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5044 u120 120),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2569 113),(R (R Z5811 u38 38) u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z6664,Z3452,Z3452⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4543 u96 96) u120 120),(R Z7737 u110 110),(R Z587 u44 44)⟩,⟨(R u108 Z1849 108),Z5192,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6028,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3654,(R Z6822 u40 40),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z762 15),(R Z4750 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2078 u72 72),(R Z5522 u26 26),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u127 Z3062 127),Z6260,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3848,(R Z6970 u70 70),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R (R Z7154 u40 40) u110 110),(R u65 Z130 65)⟩,⟨Z1356,(R Z4964 u87 87),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5721 u38 38) u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6563 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4390 u26 26),(R Z7487 u85 85),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5096 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z5868,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z6703 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z630 15),Z4587,Z7767,(R u15 Z630 15)⟩,⟨Z1871,(R (R Z5451 u87 87) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R Z6078 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3703,(R Z6852 u110 110),Z3703,Z3703⟩⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z4811 u72 72) u87 87),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2135,(R Z5549 u26 26),Z2135,Z2135⟩,⟨(R u108 Z3111 108),(R Z6316 u85 85),(R u108 Z3111 108),(R u108 Z3111 108)⟩,⟨Z3878,(R Z7006 u70 70),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3980 u72 72),Z7056,(R u65 Z24 65)⟩,⟨Z1037,(R (R Z4855 u72 72) u96 96),Z1037,Z1037⟩,⟨(R u108 Z2217 108),Z5588,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3182,Z6428,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z201 1),Z4176,Z7342,(R u1 Z201 1)⟩,⟨(R (R Z1416 u20 20) u26 26),Z4989,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),(R (R Z5758 u38 38) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z6599,Z3352,Z3352⟩⟩,⟨⟨(R u106 Z504 106),Z4448,(R Z7645 u40 40),(R u106 Z504 106)⟩,⟨Z1783,(R Z5144 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2701 49),Z5959,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3578,Z6735,Z3578,Z3578⟩⟩,⟨⟨(R Z694 u30 30),Z4696,(R Z7812 u110 110),(R Z694 u30 30)⟩,⟨(R (R Z1972 u70 70) u110 110),(R (R Z5477 u38 38) u87 87),(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨Z2995,Z6131,Z2995,Z2995⟩,⟨Z3759,Z6882,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4034 u72 72),(R Z7103 u110 110),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z4894 u72 72),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5622 u38 38) u120 120),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3237 63),(R Z6468 u40 40),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z300,(R Z4338 u87 87),(R Z7386 u118 118),Z300⟩,⟨Z1467,(R Z5018 u120 120),Z1467,Z1467⟩,⟨(R u113 Z2540 113),(R Z5787 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R Z6642 u40 40),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z555 79),(R Z4502 u120 120),(R Z7674 u110 110),(R u79 Z555 79)⟩,⟨Z1821,(R Z5164 u38 38),Z1821,Z1821⟩,⟨(R (R Z2778 u22 22) u38 38),Z6006,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3632,(R (R Z6786 u40 40) u85 85),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),(R Z4733 u72 72),(R (R Z7838 u110 110) u118 118),(R u79 Z748 79)⟩,⟨Z2013,(R Z5505 u87 87),Z2013,Z2013⟩,⟨(R u63 Z3030 63),(R Z6164 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3813,(R Z6923 u70 70),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4080 u96 96),(R Z7135 u118 118),(R u1 Z102 1)⟩,⟨(R u94 Z1326 94),Z4920,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2344 u110 110),(R Z5676 u38 38),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3259 127),(R Z6544 u40 40),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4371 u26 26),(R Z7452 u85 85),(R Z375 u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5048 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R (R Z5815 u38 38) u120 120),Z2594,Z2594⟩,⟨Z3462,Z6670,Z3462,Z3462⟩⟩,⟨⟨(R Z591 u44 44),(R Z4550 u96 96),(R Z7741 u40 40),(R Z591 u44 44)⟩,⟨(R u108 Z1853 108),(R (R Z5421 u26 26) u87 87),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6040 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3661,Z6828,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z766 15),(R Z4758 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R (R Z5533 u26 26) u38 38) u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3073,Z6271,Z3073,Z3073⟩,⟨Z3858,(R (R Z6978 u70 70) u110 110),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z150,(R Z4134 u26 26),(R Z7159 u110 110),Z150⟩,⟨Z1366,(R Z4969 u26 26),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5726 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),Z6568,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4404 u26 26),(R Z7590 u40 40),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5100 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z5872 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,Z6708,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z634 15),(R Z4606 u38 38),(R Z7776 u40 40),(R u15 Z634 15)⟩,⟨(R Z1893 u38 38),(R (R Z5456 u87 87) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z6086 u70 70) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3718,(R Z6859 u110 110),Z3718,Z3718⟩⟩,⟨⟨Z936,(R (R (R Z4815 u26 26) u72 72) u96 96),Z936,Z936⟩,⟨(R u106 Z2170 106),(R (R Z5554 u26 26) u38 38),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3125 63),(R Z6328 u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3882,(R (R Z7012 u70 70) u110 110),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3895 u72 72),(R (R Z7021 u40 40) u70 70),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5564 u26 26),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3137 63),(R (R Z6342 u85 85) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4146 u96 96),(R Z7169 u110 110),(R Z162 u20 20)⟩,⟨Z1388,(R (R Z4976 u26 26) u120 120),Z1388,Z1388⟩,⟨(R Z2477 u44 44),(R Z5743 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3319,Z6579,Z3319,Z3319⟩⟩,⟨⟨Z459,(R (R Z4411 u26 26) u120 120),(R Z7598 u40 40),Z459⟩,⟨(R Z1736 u42 42),(R Z5110 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2655,Z5914,Z2655,Z2655⟩,⟨Z3538,(R Z6719 u70 70),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z660 79),Z4634,(R Z7785 u118 118),(R u79 Z660 79)⟩,⟨Z1901,(R (R Z5462 u87 87) u96 96),Z1901,Z1901⟩,⟨Z2961,(R Z6098 u70 70),Z2961,Z2961⟩,⟨Z3733,(R Z6866 u40 40),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3998 u72 72),(R Z7070 u85 85),(R u65 Z29 65)⟩,⟨Z1142,(R Z4863 u72 72),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5604 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3191,(R Z6442 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u1 Z213 1),Z4188,(R Z7360 u118 118),(R u1 Z213 1)⟩,⟨Z1424,Z5000,Z1424,Z1424⟩,⟨(R u113 Z2527 113),Z5766,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,(R Z6615 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z518 15),(R Z4460 u120 120),Z7651,(R u15 Z518 15)⟩,⟨Z1789,Z5149,Z1789,Z1789⟩,⟨(R u49 Z2717 49),Z5978,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3594,(R Z6741 u40 40),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R (R Z7819 u40 40) u110 110),(R u15 Z728 15)⟩,⟨Z1977,(R Z5486 u87 87),Z1977,Z1977⟩,⟨Z3006,Z6140,Z3006,Z3006⟩,⟨Z3764,(R Z6892 u70 70),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4044 u72 72),Z7109,(R u65 Z63 65)⟩,⟨Z1271,(R Z4903 u72 72),Z1271,Z1271⟩,⟨Z2295,Z5648,Z2295,Z2295⟩,⟨(R u127 Z3248 127),Z6482,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4354 u87 87),(R Z7397 u118 118),(R u15 Z314 15)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5025 u38 38),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5802 u38 38),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3432,(R Z6651 u40 40),Z3432,Z3432⟩⟩,⟨⟨Z567,(R (R Z4519 u38 38) u96 96),(R Z7684 u110 110),Z567⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5180 u120 120),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),(R Z6015 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,Z6808,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4740 u72 72) u96 96),(R (R Z7849 u110 110) u118 118),(R u79 Z753 79)⟩,⟨Z2027,(R (R Z5510 u26 26) u96 96),Z2027,Z2027⟩,⟨Z3042,(R Z6236 u85 85),Z3042,Z3042⟩,⟨Z3828,(R (R Z6936 u70 70) u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4098,Z7144,(R u65 Z116 65)⟩,⟨Z1343,(R Z4956 u87 87),Z1343,Z1343⟩,⟨Z2358,(R Z5711 u96 96),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z6555 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z406,(R (R Z4378 u26 26) u96 96),(R (R Z7464 u85 85) u110 110),Z406⟩,⟨(R (R Z1628 u24 24) u30 30),Z5053,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2608 49),(R Z5835 u120 120),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3488,(R Z6692 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u108 Z611 108),Z4572,(R Z7753 u40 40),(R u108 Z611 108)⟩,⟨(R u108 Z1859 108),(R (R Z5432 u87 87) u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2917 49),(R Z6056 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3680,(R Z6844 u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z791 79),(R Z4766 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2105 u42 42),(R (R Z5540 u26 26) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,(R Z6286 u118 118),Z3086,Z3086⟩,⟨Z3864,(R (R Z6994 u40 40) u70 70),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3943,(R Z7026 u70 70),(R u1 Z16 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4834 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2203,(R Z5576 u26 26),Z2203,Z2203⟩,⟨(R u127 Z3152 127),Z6410,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4156 u38 38),(R Z7297 u85 85),(R u84 Z181 84)⟩,⟨Z1393,(R Z4980 u96 96),Z1393,Z1393⟩,⟨(R u108 Z2498 108),(R Z5749 u96 96),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3324,(R Z6588 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4420 u26 26),(R Z7608 u110 110),(R (R Z482 u26 26) u42 42)⟩,⟨(R u106 Z1753 106),Z5117,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2669 u20 20),Z5923,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3543,(R Z6725 u70 70),Z3543,Z3543⟩⟩,⟨⟨Z678,Z4674,(R Z7794 u118 118),Z678⟩,⟨Z1918,(R Z5467 u87 87),Z1918,Z1918⟩,⟨(R Z2986 u42 42),Z6108,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3741,Z6871,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u72 72) u96 96),(R (R Z7078 u85 85) u110 110),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),(R (R Z4870 u38 38) u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2275 108),(R Z5608 u38 38),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3201 u30 30),Z6454,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z249,(R Z4320 u87 87),(R Z7366 u110 110),Z249⟩,⟨(R u84 Z1435 84),(R Z5008 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2531 113),Z5778,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z6626,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z530 15),(R Z4470 u96 96),(R Z7658 u118 118),(R u15 Z530 15)⟩,⟨Z1808,Z5155,Z1808,Z1808⟩,⟨(R (R Z2750 u85 85) u118 118),Z5991,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3614,Z6747,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z741 15),Z4718,(R (R Z7827 u40 40) u110 110),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),(R Z5497 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3011 106),Z6148,(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3774,(R (R Z6897 u70 70) u110 110),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z88,(R Z4062 u87 87),Z7115,Z88⟩,⟨Z1286,(R Z4910 u96 96),Z1286,Z1286⟩,⟨Z2314,(R (R Z5654 u38 38) u96 96),Z2314,Z2314⟩,⟨(R u127 Z3252 127),Z6492,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4359 u87 87) u120 120),(R (R Z7430 u85 85) u110 110),(R u15 Z320 15)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5033 u120 120),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2549 49),(R Z5807 u38 38),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3439,(R Z6660 u110 110),Z3439,Z3439⟩⟩,⟨⟨Z579,(R Z4534 u96 96),Z7733,Z579⟩,⟨(R u108 Z1846 108),Z5188,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2826 63),(R Z6024 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3649,(R Z6816 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z759 15),(R Z4747 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2058,(R (R Z5518 u26 26) u120 120),Z2058,Z2058⟩,⟨(R u127 Z3056 127),Z6254,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3832,(R (R Z6967 u70 70) u110 110),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R Z7150 u118 118),(R u65 Z127 65)⟩,⟨Z1350,(R Z4961 u87 87),Z1350,Z1350⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5716 u96 96),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3269 63),Z6560,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4383 u26 26),(R (R Z7473 u40 40) u85 85),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5092 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z5863 u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,(R Z6699 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z620 15),(R Z4580 u120 120),(R (R Z7764 u110 110) u118 118),(R u15 Z620 15)⟩,⟨Z1863,(R Z5444 u87 87),Z1863,Z1863⟩,⟨(R u49 Z2929 49),(R Z6066 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3688,Z6848,Z3688,Z3688⟩⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z4803 u72 72) u87 87),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u106 Z2113 106),(R Z5545 u26 26),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3095 u44 44),Z6292,(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z3874,(R Z7000 u70 70),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3975 u72 72),(R (R Z7034 u70 70) u118 118),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2211 u44 44),(R (R Z5584 u26 26) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3164 127),Z6418,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4170,Z7335,(R u1 Z195 1)⟩,⟨Z1404,Z4985,Z1404,Z1404⟩,⟨(R u49 Z2511 49),(R Z5755 u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,(R Z6595 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z498 106),Z4432,(R (R Z7628 u110 110) u118 118),(R u106 Z498 106)⟩,⟨Z1765,(R (R Z5139 u38 38) u96 96),Z1765,Z1765⟩,⟨(R u84 Z2688 84),(R Z5954 u70 70),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3572,(R Z6730 u70 70),Z3572,Z3572⟩⟩,⟨⟨Z689,Z4688,(R Z7804 u110 110),Z689⟩,⟨Z1923,(R Z5472 u87 87),Z1923,Z1923⟩,⟨(R (R Z2990 u26 26) u42 42),Z6124,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3749,(R (R Z6879 u110 110) u118 118),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4028 u72 72),Z7098,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1248,(R Z4881 u72 72),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5619 u38 38),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3232 63),Z6462,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4327 u87 87) u96 96),(R (R Z7379 u40 40) u110 110),(R (R Z271 u22 22) u38 38)⟩,⟨Z1464,(R Z5012 u38 38),Z1464,Z1464⟩,⟨(R u113 Z2535 113),Z5784,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R Z6638 u40 40) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z544 79),Z4494,(R (R Z7669 u40 40) u110 110),(R u79 Z544 79)⟩,⟨Z1815,(R Z5161 u38 38),Z1815,Z1815⟩,⟨(R Z2775 u22 22),Z5998,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3618,Z6778,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z745 79),(R Z4728 u120 120),(R Z7831 u40 40),(R u79 Z745 79)⟩,⟨Z2006,(R Z5502 u87 87),Z2006,Z2006⟩,⟨(R u63 Z3023 63),Z6158,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3799,(R Z6919 u70 70),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4074,(R Z7130 u40 40),(R u1 Z92 1)⟩,⟨(R u94 Z1320 94),Z4917,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2341,(R Z5663 u38 38),Z2341,Z2341⟩,⟨(R u127 Z3256 127),Z6539,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4366 u87 87),(R (R Z7449 u85 85) u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨Z1553,Z5045,Z1553,Z1553⟩,⟨(R u113 Z2570 113),(R Z5812 u38 38),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,(R Z6666 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z588 u44 44),(R Z4546 u96 96),Z7738,(R Z588 u44 44)⟩,⟨Z1850,(R (R Z5418 u26 26) u87 87),Z1850,Z1850⟩,⟨Z2860,(R Z6030 u70 70),Z2860,Z2860⟩,⟨Z3656,(R Z6825 u110 110),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4753 u72 72) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5529 u26 26) u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u127 Z3063 127),Z6264,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3849,(R Z6972 u70 70),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z139,Z4120,(R Z7155 u40 40),Z139⟩,⟨Z1357,(R Z4965 u87 87),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6564 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4392 u26 26),(R (R Z7488 u85 85) u118 118),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5097 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z5869 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,(R Z6704 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z631 15),Z4588,(R Z7768 u118 118),(R u15 Z631 15)⟩,⟨Z1885,(R Z5452 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2943 113),(R Z6079 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3704,(R Z6854 u118 118),Z3704,Z3704⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z4812 u72 72) u87 87),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5550 u26 26),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3113 108),(R Z6318 u85 85),(R u108 Z3113 108),(R u108 Z3113 108)⟩,⟨Z3879,(R (R Z7007 u70 70) u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u72 72) u87 87),Z7058,(R u65 Z25 65)⟩,⟨Z1038,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1038,Z1038⟩,⟨Z2235,Z5596,Z2235,Z2235⟩,⟨Z3183,(R Z6433 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z206 1),(R Z4178 u120 120),(R Z7355 u40 40),(R u1 Z206 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z4990,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2521 49),(R Z5759 u38 38),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3353,Z6600,Z3353,Z3353⟩⟩,⟨⟨Z506,Z4450,Z7646,Z506⟩,⟨Z1785,(R (R Z5145 u96 96) u120 120),Z1785,Z1785⟩,⟨(R u49 Z2705 49),Z5960,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3582,Z6736,Z3582,Z3582⟩⟩,⟨⟨(R Z695 u30 30),(R Z4698 u120 120),(R (R Z7813 u110 110) u118 118),(R Z695 u30 30)⟩,⟨(R (R Z1973 u70 70) u118 118),(R (R Z5479 u38 38) u87 87),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u106 Z2997 106),Z6132,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3760,(R Z6883 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4036 u72 72),Z7104,(R u1 Z42 1)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z4897 u72 72),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2285 108),(R Z5623 u38 38),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3238 63),Z6470,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4340 u87 87),(R Z7392 u110 110),(R u15 Z302 15)⟩,⟨(R Z1470 u30 30),Z5019,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,Z5788,Z2541,Z2541⟩,⟨Z3413,(R (R Z6646 u40 40) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z556 79),Z4510,Z7675,(R u79 Z556 79)⟩,⟨Z1822,Z5166,Z1822,Z1822⟩,⟨(R (R Z2779 u22 22) u38 38),Z6007,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3633,(R (R Z6789 u85 85) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4736 u72 72) u87 87),(R Z7839 u110 110),(R u79 Z749 79)⟩,⟨Z2015,(R (R Z5506 u87 87) u120 120),Z2015,Z2015⟩,⟨(R u63 Z3031 63),Z6165,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3814,(R (R Z6928 u70 70) u110 110),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4084,Z7136,(R u1 Z103 1)⟩,⟨(R u94 Z1327 94),(R (R Z4952 u26 26) u87 87),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2345 u110 110),(R (R Z5677 u38 38) u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3260 127),Z6546,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4372 u26 26),(R (R Z7454 u40 40) u85 85),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5049,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z5824,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,Z6671,Z3463,Z3463⟩⟩,⟨⟨(R u108 Z600 108),(R Z4554 u38 38),(R Z7746 u118 118),(R u108 Z600 108)⟩,⟨(R u108 Z1855 108),(R (R (R Z5422 u26 26) u38 38) u87 87),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6042 u70 70) u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3665,Z6839,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4759 u38 38) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,(R (R Z5534 u26 26) u96 96),Z2083,Z2083⟩,⟨Z3075,Z6272,Z3075,Z3075⟩,⟨Z3860,(R Z6979 u70 70),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z152,(R Z4136 u26 26),Z7160,Z152⟩,⟨Z1369,(R (R Z4970 u26 26) u38 38),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5729 u96 96) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z6570,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4406 u26 26),(R Z7593 u110 110),(R u65 Z449 65)⟩,⟨Z1712,(R Z5101 u87 87),Z1712,Z1712⟩,⟨Z2645,Z5882,Z2645,Z2645⟩,⟨Z3521,(R Z6710 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z643,(R (R Z4610 u38 38) u120 120),(R Z7779 u40 40),Z643⟩,⟨(R Z1894 u38 38),(R (R Z5458 u87 87) u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z6088 u70 70) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3719,Z6860,Z3719,Z3719⟩⟩,⟨⟨Z937,(R (R Z4816 u26 26) u72 72),Z937,Z937⟩,⟨(R u106 Z2171 106),(R (R Z5555 u26 26) u38 38),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3126 63),(R (R Z6334 u85 85) u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z3883,(R Z7015 u70 70),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3915 u87 87),(R (R Z7023 u70 70) u110 110),(R u1 Z7 1)⟩,⟨(R Z969 u87 87),(R (R Z4824 u26 26) u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u106 Z2182 106),(R Z5565 u26 26),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3139 63),(R Z6346 u85 85),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z164 u20 20),Z4150,(R Z7170 u118 118),(R Z164 u20 20)⟩,⟨Z1389,(R Z4977 u26 26),Z1389,Z1389⟩,⟨(R Z2478 u40 40),(R Z5746 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,Z6580,Z3320,Z3320⟩⟩,⟨⟨Z460,(R (R Z4412 u26 26) u120 120),(R Z7601 u110 110),Z460⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5111 u26 26),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2658,Z5915,Z2658,Z2658⟩,⟨Z3539,(R Z6721 u70 70),Z3539,Z3539⟩⟩,⟨⟨Z669,(R Z4638 u120 120),(R Z7791 u110 110),Z669⟩,⟨Z1905,(R (R Z5463 u87 87) u96 96),Z1905,Z1905⟩,⟨Z2965,(R Z6099 u70 70),Z2965,Z2965⟩,⟨Z3735,(R (R Z6867 u40 40) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4000 u72 72),(R Z7072 u85 85),(R u65 Z30 65)⟩,⟨Z1148,(R (R Z4865 u72 72) u120 120),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5605 u96 96) u120 120),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3194,(R Z6444 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4314 u26 26) u87 87),Z7361,(R u65 Z233 65)⟩,⟨(R u84 Z1428 84),(R Z5002 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2528 113),Z5774,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z6616 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z519 15),Z4464,(R Z7653 u40 40),(R u15 Z519 15)⟩,⟨Z1791,Z5152,Z1791,Z1791⟩,⟨(R u49 Z2718 49),Z5980,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3595,(R Z6744 u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z732 15),(R Z4710 u120 120),(R Z7820 u40 40),(R u15 Z732 15)⟩,⟨Z1989,(R Z5487 u87 87),Z1989,Z1989⟩,⟨(R u106 Z3007 106),(R Z6142 u40 40),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3765,(R Z6893 u70 70),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u72 72),Z7110,(R u65 Z65 65)⟩,⟨Z1282,(R Z4906 u87 87),Z1282,Z1282⟩,⟨Z2300,(R Z5650 u120 120),Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R Z6486 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4355 u87 87),(R Z7413 u85 85),(R u15 Z315 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5026 u38 38) u120 120),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2546 49),(R Z5803 u38 38),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R Z6652 u40 40),Z3434,Z3434⟩⟩,⟨⟨Z573,(R (R Z4520 u38 38) u96 96),(R Z7685 u118 118),Z573⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5184 u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2820 63),(R Z6016 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3642,Z6809,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4742 u38 38) u72 72),(R Z7850 u110 110),(R u79 Z754 79)⟩,⟨Z2028,(R Z5511 u26 26),Z2028,Z2028⟩,⟨(R u127 Z3045 127),Z6242,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3829,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,Z7146,(R u65 Z117 65)⟩,⟨Z1344,(R (R Z4957 u38 38) u87 87),Z1344,Z1344⟩,⟨Z2364,(R Z5713 u96 96),Z2364,Z2364⟩,⟨(R u63 Z3266 63),(R Z6556 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4379 u26 26) u96 96),(R Z7467 u85 85),(R u1 Z408 1)⟩,⟨(R Z1629 u30 30),(R Z5054 u120 120),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2609 49),Z5853,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,(R (R Z6694 u110 110) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z612,Z4574,Z7756,Z612⟩,⟨Z1860,(R Z5433 u87 87),Z1860,Z1860⟩,⟨(R u49 Z2920 49),(R Z6062 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3683,Z6845,Z3683,Z3683⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z4767 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z2107 u42 42),(R (R Z5541 u26 26) u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3089,(R Z6288 u118 118),Z3089,Z3089⟩,⟨Z3866,(R (R Z6997 u70 70) u110 110),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3959,(R (R Z7031 u70 70) u110 110),(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z1004 84),(R Z4836 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2204,(R Z5577 u26 26),Z2204,Z2204⟩,⟨(R u127 Z3153 127),Z6412,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u84 Z187 84),Z4158,(R Z7298 u85 85),(R u84 Z187 84)⟩,⟨Z1394,Z4981,Z1394,Z1394⟩,⟨(R Z2504 u110 110),(R (R Z5750 u96 96) u120 120),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3325,Z6590,Z3325,Z3325⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4424,(R (R Z7614 u40 40) u110 110),(R (R Z483 u26 26) u42 42)⟩,⟨(R u106 Z1755 106),Z5125,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2670 u20 20),(R Z5927 u40 40),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3553,(R (R Z6727 u70 70) u110 110),Z3553,Z3553⟩⟩,⟨⟨Z682,Z4676,Z7795,Z682⟩,⟨Z1919,(R Z5468 u87 87),Z1919,Z1919⟩,⟨(R Z2987 u26 26),(R Z6112 u85 85),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3745,(R Z6872 u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z35,(R Z4012 u72 72),(R (R Z7080 u85 85) u118 118),Z35⟩,⟨(R Z1154 u24 24),(R (R Z4872 u38 38) u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2277 108),Z5613,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u94 Z3210 94),Z6456,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z258,(R Z4322 u87 87),(R Z7368 u118 118),Z258⟩,⟨(R u84 Z1440 84),(R (R Z5009 u96 96) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2532 113),Z5779,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3382,Z6627,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z531 15),Z4476,(R Z7663 u110 110),(R u15 Z531 15)⟩,⟨Z1812,Z5156,Z1812,Z1812⟩,⟨Z2755,Z5992,Z2755,Z2755⟩,⟨Z3615,Z6769,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z742 79),Z4720,(R (R (R Z7828 u40 40) u110 110) u118 118),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),(R Z5498 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3013,(R Z6154 u110 110),Z3013,Z3013⟩,⟨Z3793,(R Z6898 u70 70),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4068 u26 26),(R Z7116 u118 118),(R u1 Z89 1)⟩,⟨Z1287,Z4911,Z1287,Z1287⟩,⟨Z2318,(R Z5658 u96 96),Z2318,Z2318⟩,⟨(R u127 Z3253 127),Z6534,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z323,(R (R Z4360 u87 87) u120 120),(R Z7433 u85 85),Z323⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5034,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5809 u38 38),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3445,Z6662,Z3445,Z3445⟩⟩,⟨⟨Z582,(R Z4538 u96 96),(R Z7734 u40 40),Z582⟩,⟨Z1847,(R Z5190 u120 120),Z1847,Z1847⟩,⟨(R u127 Z2846 127),Z6026,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,Z6819,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4748 u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2061,(R Z5519 u26 26),Z2061,Z2061⟩,⟨(R u127 Z3057 127),Z6255,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3843,(R Z6968 u70 70),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4112 u120 120),Z7151,(R u65 Z128 65)⟩,⟨Z1351,(R Z4962 u87 87),Z1351,Z1351⟩,⟨Z2401,(R (R Z5719 u38 38) u96 96),Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z6561 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4384 u26 26),(R (R Z7475 u85 85) u110 110),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5093 u38 38) u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z5864,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R Z6700 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z621 15),Z4584,(R Z7765 u110 110),(R u15 Z621 15)⟩,⟨(R u108 Z1864 108),(R (R Z5445 u38 38) u87 87),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2930 49),(R Z6068 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3697,(R Z6849 u40 40),Z3697,Z3697⟩⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z4807 u72 72) u87 87),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u106 Z2115 106),(R Z5546 u26 26),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3096 u44 44),(R Z6310 u85 85),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z3875,(R (R Z7002 u40 40) u70 70),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u72 72),(R Z7035 u70 70),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4851 u72 72) u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2212 u44 44),(R Z5586 u26 26),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6422 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4172,Z7337,(R u1 Z199 1)⟩,⟨Z1413,Z4987,Z1413,Z1413⟩,⟨(R u49 Z2514 49),(R Z5756 u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3345,(R Z6596 u118 118),Z3345,Z3345⟩⟩,⟨⟨(R u106 Z501 106),(R Z4434 u38 38),(R Z7629 u110 110),(R u106 Z501 106)⟩,⟨Z1770,(R Z5142 u96 96),Z1770,Z1770⟩,⟨(R Z2694 u120 120),Z5957,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3575,Z6732,Z3575,Z3575⟩⟩,⟨⟨(R Z692 u30 30),Z4692,(R Z7806 u118 118),(R Z692 u30 30)⟩,⟨Z1951,(R (R Z5475 u38 38) u87 87),Z1951,Z1951⟩,⟨(R (R Z2991 u26 26) u42 42),Z6129,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3756,(R Z6880 u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4030 u72 72),Z7099,(R u1 Z39 1)⟩,⟨Z1254,(R (R Z4891 u72 72) u120 120),Z1254,Z1254⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5620 u38 38),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3233 63),Z6464,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4332 u87 87),(R Z7380 u40 40),(R (R Z272 u22 22) u38 38)⟩,⟨Z1465,Z5013,Z1465,Z1465⟩,⟨(R u113 Z2536 113),Z5785,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z6639 u40 40) u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z550 79),Z4498,(R Z7670 u40 40),(R u79 Z550 79)⟩,⟨Z1817,(R (R Z5162 u38 38) u120 120),Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6002 u40 40),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3619,(R Z6783 u85 85),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z746 79),Z4730,(R (R Z7832 u40 40) u118 118),(R u79 Z746 79)⟩,⟨Z2007,(R (R Z5503 u87 87) u120 120),Z2007,Z2007⟩,⟨(R u63 Z3024 63),(R Z6162 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3810,(R Z6920 u70 70),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4078 u96 96),(R Z7133 u110 110),(R u1 Z100 1)⟩,⟨(R u94 Z1321 94),(R Z4918 u120 120),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2342 u110 110),Z5667,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3257 127),Z6540,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z354,(R Z4368 u87 87),(R Z7450 u85 85),Z354⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5046,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),(R Z5813 u38 38),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R Z6667 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z589 u44 44),(R Z4547 u96 96),(R Z7739 u118 118),(R Z589 u44 44)⟩,⟨Z1851,(R (R Z5419 u26 26) u87 87),Z1851,Z1851⟩,⟨Z2870,(R Z6031 u70 70),Z2870,Z2870⟩,⟨Z3658,Z6826,Z3658,Z3658⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4754 u26 26) u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5530 u26 26),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3068,(R Z6268 u40 40),Z3068,Z3068⟩,⟨Z3854,(R (R Z6975 u40 40) u70 70),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4130 u87 87),(R (R Z7156 u40 40) u118 118),Z141⟩,⟨Z1361,(R Z4966 u26 26),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5723 u38 38) u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),Z6566,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4400 u26 26),Z7568,(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5098 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z5870 u120 120),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,Z6706,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z632 15),(R Z4598 u38 38),(R Z7769 u40 40),(R u15 Z632 15)⟩,⟨Z1886,(R (R Z5454 u87 87) u96 96),Z1886,Z1886⟩,⟨(R u113 Z2946 113),(R Z6080 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3706,Z6855,Z3706,Z3706⟩⟩,⟨⟨Z917,(R (R Z4813 u26 26) u72 72),Z917,Z917⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5551 u26 26) u38 38),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3119,(R (R Z6322 u40 40) u85 85),Z3119,Z3119⟩,⟨Z3880,(R Z7008 u70 70),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3992 u72 72) u87 87),(R Z7064 u110 110),(R u65 Z26 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4857 u72 72) u96 96),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2241,(R Z5598 u96 96),Z2241,Z2241⟩,⟨Z3185,(R Z6434 u110 110),Z3185,Z3185⟩⟩,⟨⟨(R u1 Z207 1),(R Z4180 u120 120),Z7356,(R u1 Z207 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4991 u96 96),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5762,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3357,Z6606,Z3357,Z3357⟩⟩,⟨⟨Z512,Z4452,(R Z7648 u110 110),Z512⟩,⟨Z1786,(R Z5146 u96 96),Z1786,Z1786⟩,⟨(R u49 Z2706 49),Z5968,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,Z6738,Z3585,Z3585⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4702,(R Z7814 u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R Z5480 u38 38) u87 87),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨(R u106 Z3001 106),Z6134,(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3761,(R Z6888 u70 70),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4038 u72 72) u120 120),(R Z7105 u118 118),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1262,(R Z4899 u72 72),Z1262,Z1262⟩,⟨(R u108 Z2286 108),Z5630,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3241 63),Z6472,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4346 u87 87),(R (R Z7393 u110 110) u118 118),(R u15 Z305 15)⟩,⟨(R Z1471 u30 30),Z5020,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2542 49),(R Z5790 u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R (R Z6647 u40 40) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R Z7676 u118 118),(R u79 Z557 79)⟩,⟨Z1828,Z5168,Z1828,Z1828⟩,⟨Z2806,Z6008,Z2806,Z2806⟩,⟨Z3635,(R Z6790 u85 85),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4737 u26 26) u72 72),(R Z7840 u118 118),(R u79 Z750 79)⟩,⟨Z2022,(R (R Z5507 u87 87) u120 120),Z2022,Z2022⟩,⟨(R u63 Z3035 63),Z6166,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3817,(R (R Z6930 u70 70) u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4086 u38 38),(R Z7138 u40 40),(R u1 Z104 1)⟩,⟨(R u94 Z1333 94),(R Z4953 u87 87),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2347,Z5700,Z2347,Z2347⟩,⟨(R u127 Z3261 127),Z6547,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4374 u26 26),(R Z7455 u85 85),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5050,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R Z5825 u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,Z6672,Z3464,Z3464⟩⟩,⟨⟨(R u108 Z606 108),(R Z4556 u38 38),(R (R Z7750 u40 40) u110 110),(R u108 Z606 108)⟩,⟨Z1856,(R (R Z5425 u26 26) u87 87),Z1856,Z1856⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6050 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3666,Z6840,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z768 15),(R Z4762 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2096,(R (R Z5536 u26 26) u96 96),Z2096,Z2096⟩,⟨Z3080,(R Z6278 u110 110),Z3080,Z3080⟩,⟨Z3861,(R (R Z6980 u70 70) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z154,Z4138,(R Z7161 u118 118),Z154⟩,⟨Z1371,(R Z4971 u26 26),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5730 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6574 u40 40),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4407 u26 26),Z7594,(R u65 Z450 65)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5104 u26 26) u96 96),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2647,Z5890,Z2647,Z2647⟩,⟨Z3524,(R Z6711 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z648 79),(R Z4614 u38 38),(R (R Z7780 u40 40) u118 118),(R u79 Z648 79)⟩,⟨(R Z1896 u38 38),(R (R Z5459 u87 87) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6090 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3721,Z6862,Z3721,Z3721⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R (R Z4817 u26 26) u38 38) u72 72),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u106 Z2172 106),(R (R (R Z5556 u26 26) u38 38) u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3127 63),(R (R Z6336 u85 85) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z3884,(R (R Z7016 u40 40) u70 70),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26920 ok26920)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s30807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 134153572876326) (lf 57349)) (node (lf 10773132750418740527108) (lf 7084360451406527102992) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 51132727140365) (lf 1008919578711539770) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528306159701) (lf 1098997064119607384) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7453250302387237781643) (lf 810737553593761820) (lf 115461874925624) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 6862999529118679597084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 131948912214092) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846266589) (lf 129755526299656) (lf 16846266589) (lf 16846266589))) (node (node (lf 1220629) (lf 1116988376039227438) (lf 945866977925791818) (lf 1220629)) (node (lf 1405189058732695604) (lf 963870381587218476) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 123709890961569) (lf 1062926485121916940) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 9002920912068589207564) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 1080973874818842696) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 1117015864568119342) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 107764958855228) (lf 1925227) (lf 1925227)) (node (lf 3473723) (lf 5369020452) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3252619) (lf 846770193803214890) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 1008911879311458320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 963875879145537600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547829) (lf 801722100888010760) (lf 16443547829) (lf 16443547829))) (node (node (lf 85771571798154) (lf 123156242333724) (lf 1062968266563715128) (lf 85771571798154)) (node (lf 31339638579221) (lf 7379562406379015110684) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549287205854937160) (lf 1117015866715603022) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153058959399813308) (lf 76969572335628) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 5838659603) (lf 900827140072210486) (lf 5838659603) (lf 5838659603)) (node (lf 7010609527555859234970) (lf 1116998268757737516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 945837291984273428) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 81369229459476) (lf 3522833) (lf 3522833))) (node (node (lf 8117414155484147122316) (lf 963883583041880142) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 9150449850652492824628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 13154902096) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293511) (lf 1062947375842476068) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 972875381952938034) (lf 13221601413)) (node (lf 59927477723173) (lf 7896134284241535614992) (lf 59927477723173) (lf 59927477723173)) (node (lf 63227757764691) (lf 927851479636213832) (lf 63227757764691) (lf 63227757764691)) (node (lf 2039929) (lf 13153648648) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 107215269134380) (lf 9002983988851651575868) (lf 13892706443)) (node (lf 64325524299797) (lf 1080949679992700956) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 1117024664016584816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 7969759128750899150860) (lf 2105535) (lf 2105535))) (node (node (lf 14496743572) (lf 963877535123947578) (lf 14496743572) (lf 14496743572)) (node (lf 11658617006051033448476) (lf 123159127375916) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1941733) (lf 122609640030244) (lf 1941733) (lf 1941733)) (node (lf 3195173) (lf 8707664924895688933396) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 123159665205334) (lf 1826977) (lf 1826977)) (node (lf 44535120453641) (lf 1008923976355463220) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943791) (lf 134155385471092) (lf 16040943791) (lf 16040943791)) (node (lf 3342673) (lf 1098981670956531748) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188989885118226438) (lf 107212048072720) (lf 990889780731052082) (lf 1188989885118226438)) (node (lf 1071961176664260750) (lf 819740897712635932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369429) (lf 8043744296414825070664) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018073) (lf 115454224302088) (lf 17249018073) (lf 17249018073))) (node (node (lf 1204243) (lf 136352529055788) (lf 129755526299728) (lf 1204243)) (node (lf 31339772698647) (lf 819754091852234796) (lf 31339772698647) (lf 31339772698647)) (node (lf 1567303803656110156) (lf 134148203995144) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 2105569) (lf 846753701128798220) (lf 2105569) (lf 2105569))) (node (node (lf 14698111115) (lf 981891934036115520) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 837765193840148526) (lf 516143) (lf 516143)) (node (lf 16175128777) (lf 846774592856358962) (lf 16175128777) (lf 16175128777)) (node (lf 3457327) (lf 891820488291565588) (lf 3457327) (lf 3457327))) (node (node (lf 10805813393) (lf 7379400270195359711248) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 123157516746806) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 118753631862864) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 1098997064119549988) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548869) (lf 3375473) (lf 801734195918815274) (lf 548869)) (node (lf 88255274414894044026257412) (lf 8855247882485865283600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535523139655) (lf 1008926175781404730) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724918087124272316500) (lf 1099000919389798492) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 42333143965709) (lf 864780749122306076) (lf 134153572876344) (lf 42333143965709)) (node (lf 133603213615283) (lf 810733700471226396) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116066455) (lf 1117010363385823308) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985309) (lf 129749620490248) (lf 17248985309) (lf 17248985309))) (node (node (lf 10182836931262867980292) (lf 900827139937992756) (lf 1098989367538090058) (lf 10182836931262867980292)) (node (lf 32439015923739) (lf 900822184887795756) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 122605479067668) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 1062926485121794060) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 113260637044812) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 819754093328646196) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 1004413780195098684) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 107763548373028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3473785) (lf 107763548684330) (lf 1597579)) (node (lf 837765199679471754) (lf 900799095949033488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434569) (lf 1116998268757835840) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 990873288056143880) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 1116982328255512604) (lf 909834889485434940) (lf 1140973579)) (node (lf 64325524299827) (lf 9150449837458353291292) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101272279) (lf 1080983764853276756) (lf 15101272279) (lf 15101272279)) (node (lf 1056887) (lf 972854491231846412) (lf 1056887) (lf 1056887))) (node (node (lf 1499287) (lf 123157517459510) (lf 1499287) (lf 1499287)) (node (lf 9224227823600260169882) (lf 981894675969933356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1004423673115541524) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 846758097832951828) (lf 3375389) (lf 3375389))) (node (node (lf 270351) (lf 123159127375939) (lf 270351) (lf 270351)) (node (lf 127008023060679) (lf 8855337974269622157364) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177963) (lf 115461875032146) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 5369167908) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 89619861700624) (lf 9002857882564526833714) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 123154966675472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438002440724053245970) (lf 123158724706376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515480) (lf 107763548373000) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 7600842263877932630150) (lf 13086851116) (lf 945864786552963142) (lf 7600842263877932630150)) (node (lf 134702859460787) (lf 1080949679992766492) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003407855819) (lf 105015977697340) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 801717703244398604) (lf 2056383) (lf 2056383))) (node (node (lf 1946378251) (lf 123158390063162) (lf 1946378251) (lf 1946378251)) (node (lf 103916399665309) (lf 123159664312364) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906676933) (lf 93464864047142) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 909808493555810324) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 123159933640794) (lf 1826971) (lf 1826971)) (node (lf 119310502125765) (lf 1117015864970772532) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855513644349823500462) (lf 1004423676470984774) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 118760409858084) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033271307) (lf 123154966274064) (lf 9002983983354093436978) (lf 5033271307)) (node (lf 16174817455) (lf 85767007600668) (lf 16174817455) (lf 16174817455)) (node (lf 64327672078421) (lf 8855419050058031251528) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056435) (lf 134148203675656) (lf 2056435) (lf 2056435))) (node (node (lf 5570207763) (lf 864786796906020910) (lf 1062964973934575698) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 98961147199532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 105012756152332) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 9002857861673805905932) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537050976269) (lf 1080971125838446656) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 1008911881324724270) (lf 1564847) (lf 1564847)) (node (lf 1892553) (lf 97862910869554) (lf 1892553) (lf 1892553)) (node (lf 3359031) (lf 972885281584381972) (lf 3359031) (lf 3359031))) (node (node (lf 1581217) (lf 810727101253910544) (lf 1581217) (lf 1581217)) (node (lf 1053962173398212802) (lf 1116992771199762486) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 129749620613200) (lf 7718199347) (lf 7718199347)) (node (lf 3195229) (lf 93462246801446) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 846770192461004842) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 819734302656217104) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532717255) (lf 7600959383852160712768) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724904574675183108148) (lf 76969572139016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 42334217805837) (lf 89620667269148) (lf 972888576092618808) (lf 42334217805837)) (node (lf 6863008549520194945170) (lf 7379517370382741323804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 136354475212876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248788669) (lf 666609714423037964) (lf 17248788669) (lf 17248788669))) (node (node (lf 12147925139) (lf 981891933230809140) (lf 1062968266563715152) (lf 12147925139)) (node (lf 94905178124558541550600218) (lf 123157785034796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 107762072412180) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 8707854071681992327180) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 117660831105100) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026930679425286276) (lf 837768491838160948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 1004423675799896124) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 1062942977795899428) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1062942977796210730) (lf 1089541)) (node (lf 8633913991695749628042) (lf 8855337954478412857360) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388905489) (lf 123158187900992) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130775) (lf 3758391304) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154239499) (lf 98966985670700) (lf 990899682778251324) (lf 3154239499)) (node (lf 33538930286629) (lf 1008916278163341340) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930377) (lf 1008926177660452950) (lf 136904298930377) (lf 136904298930377)) (node (lf 974959) (lf 765688905285812236) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 113254932774956) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 122607492284452) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 765693304271880212) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 1117005970372755534) (lf 188431) (lf 188431)) (node (lf 127007486173319) (lf 1080962874132234292) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211047) (lf 120959433957468) (lf 7584211047) (lf 7584211047)) (node (lf 3359055) (lf 107764756480036) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 864780748316999696) (lf 1098986073164251186) (lf 13355901063)) (node (lf 61026049810471) (lf 1008923973939544080) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 7896134315027861192776) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259286072) (lf 107764085309448) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 44531361882121) (lf 13086916652) (lf 111063828398154) (lf 44531361882121)) (node (lf 134153036538034) (lf 1080987066341130268) (lf 134153036538034) (lf 134153036538034)) (node (lf 9224371956933029675162) (lf 103360468844552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 9002812825677532119052) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 900827140743299136) (lf 6107389979) (lf 6107389979)) (node (lf 12953559221) (lf 131956428636204) (lf 12953559221) (lf 12953559221)) (node (lf 7986798631) (lf 801734198536060970) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 1098959680723943444) (lf 3326247) (lf 3326247))) (node (node (lf 1564815) (lf 131956429054064) (lf 1564815) (lf 1564815)) (node (lf 118760746303684) (lf 864791189650931766) (lf 118760746303684) (lf 118760746303684)) (node (lf 13577380161132323242064) (lf 1004418179181199434) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3408215) (lf 108857020432420) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10403029131) (lf 1080953530431176720) (lf 909830483788398648) (lf 10403029131)) (node (lf 1974417) (lf 981870486713892892) (lf 1974417) (lf 1974417)) (node (lf 102762974726248130400632852) (lf 9150666034429723279432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315739) (lf 990895278289027080) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 927837191689322542) (lf 1098997069488488536) (lf 10403094675)) (node (lf 1107989974220161174) (lf 123157382332460) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778331) (lf 122608700981260) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 945863683283238924) (lf 3187075) (lf 3187075))) (node (node (lf 85835946946058649289785356) (lf 927851485340483656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601592) (lf 95663149383726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16711983305) (lf 122608163455032) (lf 16711983305) (lf 16711983305)) (node (lf 3522871) (lf 9002902902068126203924) (lf 3522871) (lf 3522871))) (node (node (lf 15101075617) (lf 927820693310373904) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 1117015865104990262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 990907373118521426) (lf 16443662515) (lf 16443662515)) (node (lf 3342685) (lf 103358120001574) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 990885382684344362) (lf 1335429)) (node (lf 32438747504683) (lf 1008908580776525840) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 1008916280579260480) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662517) (lf 76971182751752) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321394720901) (lf 107212853379100) (lf 120952453726264) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 7084387479601361141788) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 1008923978100293710) (lf 66526426882133) (lf 66526426882133)) (node (lf 15906611389) (lf 8707529812508821061644) (lf 15906611389) (lf 15906611389))) (node (node (lf 12147925125) (lf 837769597188259894) (lf 12147925125) (lf 12147925125)) (node (lf 103916399583387) (lf 927847081589604396) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 909808494965243924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 81367618846740) (lf 3408145) (lf 3408145))) (node (node (lf 6936696433977169445004) (lf 131952334995532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 864790089602433076) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 111063829307466) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 107764085309476) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 9003074050948594499626) (lf 1409392645)) (node (lf 33538124898317) (lf 123154966609936) (lf 33538124898317) (lf 33538124898317)) (node (lf 12396576851988690042896) (lf 9150548936441364922432) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781975) (lf 5369004040) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 102265520603180) (lf 1098981670956695612) (lf 9731956871)) (node (lf 64325255864357) (lf 85767544733724) (lf 64325255864357) (lf 64325255864357)) (node (lf 1117015867454570696) (lf 1117015867252473942) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105595) (lf 6936741460621285212172) (lf 2105595) (lf 2105595))) (node (node (lf 14563942549) (lf 107214866579514) (lf 14563942549) (lf 14563942549)) (node (lf 35738221977645) (lf 15033008172) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876069) (lf 13154115620) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 6936777493816350752788) (lf 3473695) (lf 3473695))) (node (node (lf 1319067) (lf 15033983060) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 981883680853753908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 129755526299743) (lf 16175194347) (lf 16175194347)) (node (lf 3178833) (lf 945859281344233508) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188959098322862084) (lf 89619861962768) (lf 7969903264829696196658) (lf 1188959098322862084)) (node (lf 11745452175) (lf 1117015862554853392) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 981894675970031688) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130777) (lf 13153796104) (lf 16712130777) (lf 16712130777))) (node (node (lf 10035389081661512712200) (lf 15033720876) (lf 1098989372907094090) (lf 10035389081661512712200)) (node (lf 134153036538004) (lf 837765192095219756) (lf 134153036538004) (lf 134153036538004)) (node (lf 51133398294605) (lf 108858027065352) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034753) (lf 972854491232010252) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 107215269232704) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 1008905284254859310) (lf 1564735) (lf 1564735)) (node (lf 1892551) (lf 93464864358442) (lf 1892551) (lf 1892551)) (node (lf 3457325) (lf 846758099175309332) (lf 3457325) (lf 3457325))) (node (node (lf 2214830097) (lf 136354475827320) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 1008916279908171830) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 1062972121162809418) (lf 1974511) (lf 1974511)) (node (lf 3178841) (lf 120952453726244) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13624270987) (lf 89620667007004) (lf 1098981670956531768) (lf 13624270987)) (node (lf 32439284441139) (lf 783712102170083356) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 1080977167783411788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 111063828348936) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 123156980588590) (lf 7748542346939895201862) (lf 14161207443)) (node (lf 66524816023607) (lf 864791188308672556) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 972854491702034444) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 1098986070614114316) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 981894683016511560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559201) (lf 123156979941422) (lf 12953559201) (lf 12953559201)) (node (lf 2040049) (lf 6375997496) (lf 2040049) (lf 2040049)) (node (lf 3309881) (lf 9002956945263654748180) (lf 3309881) (lf 3309881))) (node (node (lf 352291) (lf 1116971880478507024) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 8855337977568157040698) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315699) (lf 1099000918718709842) (lf 16846315699) (lf 16846315699)) (node (lf 3309923) (lf 120952453529638) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 108857020432422) (lf 90117)) (node (lf 10773348927599370608674) (lf 7379508356586416799760) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 59928820162573) (lf 123157785247802) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528306045013) (lf 1062970465587028060) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1155085) (lf 819744752848519196) (lf 118760409858104) (lf 1155085)) (node (lf 102816619602099) (lf 7084360458003596869660) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441649815) (lf 136347495596108) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846266557) (lf 134153572876296) (lf 16846266557) (lf 16846266557))) (node (node (lf 46731190509587) (lf 819754099167117364) (lf 972888576092667978) (lf 46731190509587)) (node (lf 1531963) (lf 123157516566572) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942040) (lf 1098955282677751820) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211529) (lf 945832893065330700) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 1117002666804314147) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 6863008549512073887796) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 107764756766780) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 801734195516096548) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3375481) (lf 7969840210036866383914) (lf 1597575)) (node (lf 102816082649227) (lf 9150449830861283524624) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523156041) (lf 981890277923455040) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117027414004498612) (lf 81367618715656) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 85771370446980) (lf 123158389817372) (lf 1098997064119550008) (lf 85771370446980)) (node (lf 64325255864371) (lf 864776895462899740) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248486510676) (lf 981902372551442516) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1126034063100707004) (lf 846753699786424332) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 5838921751) (lf 100066497495094) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 109956263641132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 1004418175557320724) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 1062930883167944724) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615890572) (lf 981897981551394894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 900818886621462580) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429734148749317144620) (lf 13154115664) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342663) (lf 1098976173398310948) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 89619861889040) (lf 1062947375842525234) (lf 13221666949)) (node (lf 59926403915789) (lf 1008919575892967440) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834460741651) (lf 109956800544840) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528440393785) (lf 5369020424) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745222791) (lf 109962102112300) (lf 9003074060844199149628) (lf 11745222791)) (node (lf 64324987297813) (lf 1116978477548535836) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 105013293342740) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 8117333081340843999244) (lf 2056439) (lf 2056439))) (node (node (lf 14496825494) (lf 981886984287633466) (lf 14496825494) (lf 14496825494)) (node (lf 106115557187765) (lf 15033073708) (lf 106115557187765) (lf 106115557187765)) (node (lf 2007269) (lf 122610311200804) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 9002812830075578630164) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 1080981571400237142) (lf 1269911) (lf 1269911)) (node (lf 48933166964745) (lf 1008926175378751540) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 108858027147334) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 108864805060644) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188989885118226436) (lf 963859940119330832) (lf 1062947375842721842) (lf 1188989885118226436)) (node (lf 1581231) (lf 837755296490553372) (lf 1581231) (lf 1581231)) (node (lf 64327672045651) (lf 1008923977697640520) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284696) (lf 118753161838600) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1543675923) (lf 810743601377476654) (lf 134153572876368) (lf 1543675923)) (node (lf 30239992635415) (lf 837768490630152236) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567303803656044572) (lf 666609717040283660) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2105537) (lf 7969840193544191967244) (lf 2105537) (lf 2105537))) (node (node (lf 14698373275) (lf 123158188548160) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 1008908582789791790) (lf 1581247) (lf 1581247)) (node (lf 1974503) (lf 1004406082942500914) (lf 1974503) (lf 1974503)) (node (lf 3506479) (lf 909834886801080340) (lf 3506479) (lf 3506479))) (node (node (lf 12953329821) (lf 702640711807500304) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 1008919578443104310) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 122610042732624) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 1062970465587003428) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 90119) (lf 3408241) (lf 6936777505910978658346) (lf 90119)) (node (lf 30239724199943) (lf 9150395787665754980368) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028331806791) (lf 1080987068354396218) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724918087124272316468) (lf 1099008059235991647) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 42334217707533) (lf 878307490923020316) (lf 108857020432440) (lf 42334217707533)) (node (lf 133603213631667) (lf 1008905283046899740) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 123159932780620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985277) (lf 134148203872264) (lf 17248985277) (lf 17248985277))) (node (node (lf 10182981059645083369476) (lf 98966985867316) (lf 8117513259410799607882) (lf 10182981059645083369476)) (node (lf 67623924949035) (lf 102259682132012) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564909216) (lf 846758100181942292) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326217) (lf 1098955282677628940) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 113262784528460) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 819754093865517108) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 103360469008444) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 93463857414180) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3506553) (lf 972885283060777002) (lf 1335443)) (node (lf 1053944579064422562) (lf 7896107262643771342864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523123217) (lf 927847081992372288) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 1098959680723648520) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 1116999920441557020) (lf 107764756643900) (lf 1140973575)) (node (lf 29140480991253) (lf 900805692481929244) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043081) (lf 131956428636244) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056879) (lf 990868890009763852) (lf 1056879) (lf 1056879))) (node (node (lf 1761431) (lf 123158390030390) (lf 1761431) (lf 1761431)) (node (lf 1548349) (lf 123158724673580) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1062930883168428052) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 107762071945236) (lf 3391773) (lf 3391773))) (node (node (lf 778273) (lf 123159128334414) (lf 778273) (lf 778273)) (node (lf 118210990497927) (lf 9150485879449511854132) (lf 118210990497927) (lf 118210990497927)) (node (lf 131957302051044) (lf 122609640964178) (lf 131957302051044) (lf 131957302051044)) (node (lf 3244363) (lf 118753161838628) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 810737552788455440) (lf 107764085555250) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 1080943082922999824) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 102158438020455122562727954) (lf 1080973869248512072) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515448) (lf 93463857414152) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 113260637044780) (lf 972886384317235270) (lf 1187857)) (node (lf 134702322573461) (lf 1116978477548601372) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410684874907) (lf 13154902111) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 882803392895139852) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 1080966176089964602) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 1080981565829988396) (lf 12685107381) (lf 12685107381)) (node (lf 16443547845) (lf 13154902054) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 81369229623316) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 1080983770423492698) (lf 1237135) (lf 1237135)) (node (lf 13490512069) (lf 9150666023434607001652) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 1098987168514957382) (lf 1974385) (lf 1974385)) (node (lf 3342675) (lf 120959433146404) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2885902347) (lf 123156242235408) (lf 9003074055346641010738) (lf 2885902347)) (node (lf 16174669969) (lf 927827290380140572) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076821) (lf 9150566955237920948296) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056427) (lf 107764756480008) (lf 2056427) (lf 2056427))) (node (node (lf 3422740499) (lf 900827139535339566) (lf 1098993770953605202) (lf 3422740499)) (node (lf 135801968418967) (lf 98961684070444) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101304989) (lf 846753702135431180) (lf 15101304989) (lf 15101304989)) (node (lf 17248952545) (lf 891820487754694668) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129237020685) (lf 1116998271643877440) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 900815588623450158) (lf 1581121) (lf 1581121)) (node (lf 16712081637) (lf 1004423675128807474) (lf 16712081637) (lf 16712081637)) (node (lf 3408183) (lf 990899680093896724) (lf 3408183) (lf 3408183))) (node (node (lf 1843361) (lf 864770297587662864) (lf 1843361) (lf 1843361)) (node (lf 981897982089117834) (lf 1008923976489680950) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 129757338239056) (lf 16577896691) (lf 16577896691)) (node (lf 3244381) (lf 846770192460890150) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 107763548487722) (lf 1106053)) (node (lf 10847144907794593103878) (lf 1008906381753237520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813078204559) (lf 900825484228100160) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087123332661300) (lf 846753699786227720) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 81000834017446539126980612) (lf 107212853313564) (lf 990902974870536248) (lf 81000834017446539126980612)) (node (lf 8929061901273753084066) (lf 819740899189112860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 1117024657037197388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443613405) (lf 6936642381429482881036) (lf 16443613405) (lf 16443613405))) (node (node (lf 99516339626131) (lf 123157383241780) (lf 1098997064119550032) (lf 99516339626131)) (node (lf 103916399648939) (lf 1116994970222805036) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 122608701046804) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 9003074034455920082956) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 119859854393420) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 1008908583192444980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 108864806051910) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 1098971775351734308) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 3416479) (lf 1098971775352045610) (lf 872488965)) (node (lf 33538124898341) (lf 9150485859658302554128) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418129) (lf 1080969471202066496) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130743) (lf 103358119837704) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239495) (lf 98960543219756) (lf 1062957276816310332) (lf 3154239495)) (node (lf 33538930286613) (lf 8855337961075482624028) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272265) (lf 8855419057754612645974) (lf 15101272265) (lf 15101272265)) (node (lf 974943) (lf 107761535074316) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 900822190994817082) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 5637767212) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990851) (lf 14965735460) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 8707628896098669903892) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 117660831105108) (lf 778263) (lf 778263)) (node (lf 8486466157489772093634) (lf 1116991671688069172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 120959433171036) (lf 7584211023) (lf 7584211023)) (node (lf 3408207) (lf 891816085010481188) (lf 3408207) (lf 3408207)))) (node (node (node (lf 108861718642823) (lf 878307490117713936) (lf 891810588123512882) (lf 108861718642823)) (node (lf 11142328850567594852390) (lf 1008926172962832400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 1008919579651063880) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710125068344) (lf 97861903990792) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10035172900632860393480) (lf 117658683621420) (lf 945866985576218698) (lf 10035172900632860393480)) (node (lf 1098981675319574676) (lf 1117015863360159772) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956933029609626) (lf 13154902024) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 846753699786588172) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 105558217064483) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 136354475212844) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 93464864161834) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 882808890990231572) (lf 3162411) (lf 3162411))) (node (node (lf 1826959) (lf 131956428636227) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 1008911881861595190) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723024) (lf 972888576562495562) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3424599) (lf 972886377069330468) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11476770955) (lf 1080971122617221136) (lf 103359462211640) (lf 11476770955)) (node (lf 16174817425) (lf 123155771654172) (lf 16174817425) (lf 16174817425)) (node (lf 1761367) (lf 113255335444556) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 1062952873400696840) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 927848737299611694) (lf 1062970471492714588) (lf 12013707411)) (node (lf 135252682399894) (lf 1080962874132037676) (lf 135252682399894) (lf 135252682399894)) (node (lf 778327) (lf 1004413776973873164) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 972885281047511052) (lf 3195139) (lf 3195139))) (node (node (lf 85837127537679366701088780) (lf 109964249694280) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 123156979875886) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2040037) (lf 13154902072) (lf 2040037) (lf 2040037)) (node (lf 3178809) (lf 909808493958610964) (lf 3178809) (lf 3178809))) (node (node (lf 1335331) (lf 79170474704912) (lf 1335331) (lf 1335331)) (node (lf 51132727140427) (lf 7379562422871689527354) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577880275) (lf 1004423677276291154) (lf 16577880275) (lf 16577880275)) (node (lf 3318163) (lf 13153796134) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1062942977796014122) (lf 1597573)) (node (lf 58827831894059) (lf 7379562399781945344016) (lf 58827831894059) (lf 58827831894059)) (node (lf 999912930287337614) (lf 8855337980866691924032) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114405) (lf 990868890009567240) (lf 16712114405) (lf 16712114405))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 129749620490296) (lf 702640716170477700)) (node (lf 1482805) (lf 7379535384781250838556) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 8855401038958056620110) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058959936815324) (lf 9002677717688710758412) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 99516339626117) (lf 864791194952532022) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001394393259) (lf 105558753935404) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1004413777510744084) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 846758097832935444) (lf 3440913) (lf 3440913))) (node (node (lf 8117288054694580748428) (lf 131954482479180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768226848834) (lf 864790090139303988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224444023324234301610) (lf 111063828521034) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 891810587452260388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 846774590507515954) (lf 2483134469)) (node (lf 59927477723179) (lf 1080943082922934288) (lf 59927477723179) (lf 59927477723179)) (node (lf 12396716465226540187664) (lf 1008926176184057920) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781943) (lf 118753161674760) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 102259078152236) (lf 7969939299124273365052) (lf 11745239183)) (node (lf 64325255864341) (lf 963856087936237596) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 882798994848563212) (lf 2105591) (lf 2105591))) (node (node (lf 10738647188) (lf 927843788759089210) (lf 10738647188) (lf 10738647188)) (node (lf 35738221977629) (lf 131948912148524) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852630117) (lf 14966882340) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 882803393432010772) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 131954482479188) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 123157382594612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 129757338959980) (lf 16175194343) (lf 16175194343)) (node (lf 3211601) (lf 972880879511109668) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 107212048007184) (lf 9002920932959310135346) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 9150666003643397701648) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 123158724771912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 108856349229064) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956877) (lf 15033983020) (lf 115461874925648) (lf 9731956877)) (node (lf 1499191) (lf 864786790262095916) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 6375997448) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 1062926485121597452) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 927847087293972544) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 9150395804158429397038) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 972870984376451114) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 7969840197942238478356) (lf 3359023) (lf 3359023))) (node (node (lf 4362346525) (lf 1117024659922944112) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 8855337975369133785142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952557) (lf 1098989367538212938) (lf 17248952557) (lf 17248952557)) (node (lf 3211609) (lf 129749620490276) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11476885643) (lf 107212853051420) (lf 108864805060664) (lf 11476885643)) (node (lf 32439284424723) (lf 783712102706954268) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215052822) (lf 117653516222540) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846332141) (lf 13153992712) (lf 16846332141) (lf 16846332141))) (node (node (lf 12013756563) (lf 123158389964846) (lf 972886377069412422) (lf 12013756563)) (node (lf 66524816023605) (lf 900819985864507436) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 1004421473555382284) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 891789697402585100) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 123158725419080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248559293) (lf 1080959575597416494) (lf 17248559293) (lf 17248559293)) (node (lf 1974473) (lf 122610311200824) (lf 1974473) (lf 1974473)) (node (lf 3359035) (lf 9002983966861419020308) (lf 3359035) (lf 3359035))) (node (node (lf 417827) (lf 783705505637187600) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 9150485882748046737466) (lf 51132458688525) (lf 51132458688525)) (node (lf 16309182643) (lf 990910671653404760) (lf 16309182643) (lf 16309182643)) (node (lf 3342691) (lf 13153992742) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 118753162035238) (lf 155653)) (node (lf 10773348923200854310916) (lf 810727102864588816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59929625468941) (lf 1080966172667183162) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528306044981) (lf 1062972122370768988) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 24740957888523) (lf 878301993364799516) (lf 120959433146424) (lf 24740957888523)) (node (lf 100617462112403) (lf 7379508363183486566428) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 981902372551442508) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846135485) (lf 108857020432392) (lf 16846135485) (lf 16846135485))) (node (node (lf 46731190509573) (lf 837768497676632116) (lf 990902974870585418) (lf 46731190509573)) (node (lf 33539064487979) (lf 1116992771199516716) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976714764448) (lf 122605478903828) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 972854491232206860) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 1117002666804314179) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 7084369478396991160372) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 122608701374524) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 93462246801444) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3424633) (lf 8117414162626811232298) (lf 1204363)) (node (lf 129205167055019) (lf 900799095412162576) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434573) (lf 123158187835456) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 846758097832804360) (lf 2023543) (lf 2023543))) (node (node (lf 85771571798148) (lf 1080953531236483100) (lf 1099008059235991608) (lf 85771571798148)) (node (lf 33538661834789) (lf 864776895999770652) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709622509769) (lf 123159664312404) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153055660864929980) (lf 107761535057932) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1237139) (lf 107214598144054) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029082) (lf 927851479636181036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 972858889748545556) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 1098959680723779604) (lf 3277077) (lf 3277077))) (node (node (lf 270363) (lf 123159127375907) (lf 270363) (lf 270363)) (node (lf 127007486189767) (lf 7600959377255090946100) (lf 127007486189767) (lf 127007486189767)) (node (lf 110016382146554406048989228) (lf 14966882384) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3490121) (lf 103358120001572) (lf 3490121) (lf 3490121)))) (node (node (node (lf 107762072780933) (lf 734172510832263184) (lf 1098976173398360114) (lf 107762072780933)) (node (lf 59927477723149) (lf 8855364976076177129488) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 963880277192048712) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122617) (lf 93462246801416) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892706439) (lf 109964249595948) (lf 909835989533933638) (lf 13892706439)) (node (lf 93091568025198314593337364) (lf 1008919576698273820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139083) (lf 105015306608690) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 8707628891700623392780) (lf 2056431) (lf 2056431))) (node (node (lf 14496825492) (lf 981891933633462330) (lf 14496825492) (lf 14496825492)) (node (lf 106115557187741) (lf 131948912214060) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876165) (lf 134148203995172) (lf 1876165) (lf 1876165)) (node (lf 3260709) (lf 846758097833099284) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 1117010368419266646) (lf 1269903) (lf 1269903)) (node (lf 48933703852041) (lf 9150566944242804670516) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 1004418178912763974) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 13153992740) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1138699) (lf 981874338628845584) (lf 1098976173398556722) (lf 1138699)) (node (lf 1433745) (lf 864776894657429532) (lf 1433745) (lf 1433745)) (node (lf 51132995624981) (lf 9150548940839411433544) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 120952453529608) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 819750800632234030) (lf 972892981387001938) (lf 1812111379)) (node (lf 65424633258023) (lf 864790088797028396) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305051) (lf 765688908842614796) (lf 15101305051) (lf 15101305051)) (node (lf 17249018097) (lf 8117414146134136815628) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 123158390112320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 7379562416274619760686) (lf 1564859) (lf 1564859)) (node (lf 16711999689) (lf 107764958773298) (lf 16711999689) (lf 16711999689)) (node (lf 3162419) (lf 107762072289300) (lf 3162419) (lf 3162419))) (node (node (lf 15100813469) (lf 702640712344371216) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 123157516812342) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679219) (lf 120952655151184) (lf 7852679219) (lf 7852679219)) (node (lf 3539291) (lf 1099008059235991588) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155655) (lf 3441009) (lf 8707664936990316838954) (lf 155655)) (node (lf 56628540203047) (lf 7084369458605781860368) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 1117015865373425722) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272185396) (lf 666609712007053320) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 24740957888517) (lf 900809546141335580) (lf 972886377069330488) (lf 24740957888517)) (node (lf 133602945163411) (lf 9150395794262824747036) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191327264458147414166) (lf 1117012562409111628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248919773) (lf 666609713080860684) (lf 17248919773) (lf 17248919773))) (node (node (lf 83418980840616371454885892) (lf 927840490224205876) (lf 8707854105766852788298) (lf 83418980840616371454885892)) (node (lf 94902964506261946789871642) (lf 102260219002924) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 1004406080929234964) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 8707809035685718540300) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 10939433036) (lf 103914654638221) (lf 103914654638221)) (node (lf 125357748953282) (lf 1008906384169156660) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906726091) (lf 1004418178241675324) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 972870983906312228) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1062957275608350762) (lf 1597587)) (node (lf 1053937981793255562) (lf 8043681215233716191248) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434513) (lf 1008919579114192960) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130803) (lf 93461307228168) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 95668450738220) (lf 945863686504464444) (lf 3154255887)) (node (lf 64324987412517) (lf 900805693018800156) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384969) (lf 136354475212884) (lf 14564384969) (lf 14564384969)) (node (lf 1056863) (lf 1062926485121433612) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 1080973869248479276) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 1098959680724262932) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 1098959680723795988) (lf 3440925) (lf 3440925))) (node (node (lf 221207) (lf 1080977171206242382) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 98961684267060) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 118760409915480) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 129749620293668) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4765048839) (lf 819744752043212816) (lf 972885283597647922) (lf 4765048839)) (node (lf 1433647) (lf 1116971880478834704) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 1117002666804346952) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445950812216) (lf 1062942977795899400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44531361898505) (lf 113262784528428) (lf 1062958376864809030) (lf 44531361898505)) (node (lf 134702859460757) (lf 1008923974744850460) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956933029675210) (lf 118760074371160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 801717704855011340) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 1080971125435793466) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 123159932780588) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 122610311200806) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 972858889278521364) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 1117012567442522202) (lf 1564823) (lf 1564823)) (node (lf 14564270279) (lf 7379535399074901999670) (lf 14564270279) (lf 14564270279)) (node (lf 1657395039200723052) (lf 111057050402890) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3375445) (lf 129755526299684) (lf 3375445) (lf 3375445)))) (node (node (node (lf 5033517067) (lf 123154966536208) (lf 107764756480056) (lf 5033517067)) (node (lf 1581201) (lf 85767544471580) (lf 1581201) (lf 1581201)) (node (lf 64327403610133) (lf 1080987069293920328) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056411) (lf 909830483788398600) (lf 2056411) (lf 2056411))) (node (node (lf 5570453523) (lf 95668450983982) (lf 990910678431400024) (lf 5570453523)) (node (lf 104465887019158) (lf 963869282075574316) (lf 104465887019158) (lf 104465887019158)) (node (lf 123160135155868) (lf 107764958461964) (lf 123160135155868) (lf 123160135155868)) (node (lf 17248821441) (lf 909834886264209420) (lf 17248821441) (lf 17248821441))) (node (node (lf 51131384569877) (lf 109962102145096) (lf 51131384569877) (lf 51131384569877)) (node (lf 70922862534689) (lf 8855337970971087274030) (lf 70922862534689) (lf 70922862534689)) (node (lf 16175112393) (lf 1098983324385181746) (lf 16175112393) (lf 16175112393)) (node (lf 3424567) (lf 1062957274131955732) (lf 3424567) (lf 3424567))) (node (node (lf 12953329809) (lf 900799095143497744) (lf 12953329809) (lf 12953329809)) (node (lf 1053955576127045770) (lf 1008926175512969270) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 134148203995216) (lf 16846332147) (lf 16846332147)) (node (lf 3277149) (lf 97860293378086) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 93463857528874) (lf 1138821)) (node (lf 10847144912192639614982) (lf 9150404794865009737744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717199) (lf 7896107289032050409536) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114419) (lf 107761534861320) (lf 16712114419) (lf 16712114419))) (node (node (lf 81000834017453136196747268) (lf 927831143905607708) (lf 115454224498744) (lf 81000834017453136196747268)) (node (lf 8929043885775664726162) (lf 819740899725983772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 123159127425102) (lf 1777753) (lf 1777753)) (node (lf 16443613373) (lf 882786900220477452) (lf 16443613373) (lf 16443613373))) (node (node (lf 10537312389) (lf 123158390014004) (lf 1062970465587003472) (lf 10537312389)) (node (lf 103916399648923) (lf 900825483422728236) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 891794096455729172) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 765693303332306964) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730837) (lf 15033720908) (lf 121508719730837) (lf 121508719730837)) (node (lf 125357547602052) (lf 9150422829054728552500) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 108864805265478) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 97860293378084) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 8707836073776157229098) (lf 1409359877)) (node (lf 24741897609229) (lf 927820693310636048) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 1116998268757901376) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880279) (lf 13153632264) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 100066497314860) (lf 1098986073835339836) (lf 5301985295)) (node (lf 64325524332597) (lf 9150485866255372320796) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711950553) (lf 9150566962934502342742) (lf 16711950553) (lf 16711950553)) (node (lf 909407) (lf 6567806579146423091212) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 900827140340645946) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 117653516156972) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 122608163455012) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 9002776801278559600660) (lf 3359007) (lf 3359007))) (node (node (lf 778255) (lf 119859854393428) (lf 778255) (lf 778255)) (node (lf 7896134315035445444742) (lf 1008919578308886580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 122610312052828) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 909830483788398628) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40133315338247) (lf 900809545336029200) (lf 9002902918560800620594) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 9150566924451595370512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 8855365006862502707272) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130805) (lf 1098976173398310920) (lf 16712130805) (lf 16712130805))) (node (node (lf 10035389073414974177288) (lf 119857706909740) (lf 990902981850005578) (lf 10035389073414974177288)) (node (lf 134152566751380) (lf 810743593928343596) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956382669815962) (lf 13154115592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 107761535221772) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361547) (lf 105564055633984) (lf 10537361547) (lf 10537361547)) (node (lf 12685058205) (lf 810743595539005486) (lf 12685058205) (lf 12685058205)) (node (lf 1958119) (lf 107764958707754) (lf 1958119) (lf 1958119)) (node (lf 3375405) (lf 7305757411287486660628) (lf 3375405) (lf 3375405))) (node (node (lf 8191210140627507527822) (lf 131956429316208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 900819986133090358) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200706640) (lf 1004421477716131914) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3490135) (lf 1098987168514752548) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13624254603) (lf 1116982327450206224) (lf 972880879511109688) (lf 13624254603)) (node (lf 131954281660560) (lf 1080949679992438812) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106587207) (lf 963883575726948428) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 1098981670956531720) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 95668451049518) (lf 1098999268511744092) (lf 14161191059)) (node (lf 35737953558581) (lf 1116991671687872556) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 76972189941772) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 990899679557025804) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 963880284506996808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 927837186387722286) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876169) (lf 14966882360) (lf 1876169) (lf 1876169)) (node (lf 3211577) (lf 9002920916466635718676) (lf 3211577) (lf 3211577))) (node (node (lf 303139) (lf 123154966347792) (lf 303139) (lf 303139)) (node (lf 59928820162635) (lf 864793388137316410) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880243) (lf 1098993770618060882) (lf 16577880243) (lf 16577880243)) (node (lf 3514795) (lf 5369167910) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1098971775351849002) (lf 1138823)) (node (lf 90068884532267570048622626) (lf 864770298393133072) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1071978770998050958) (lf 9150485886046581620800) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114357) (lf 1062926485121237000) (lf 16712114357) (lf 16712114357))) (node (node (lf 702640716170477700) (lf 981874339434151964) (lf 134148203872312) (lf 702640716170477700)) (node (lf 33538930286643) (lf 837755297698627612) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426865737) (lf 1008926177123582030) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058959936815292) (lf 765688905285795852) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 810733704834072708) (lf 900819985864507427) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 981890277923356716) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 81370236452884) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 107762071928852) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939732) (lf 136352529055820) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98530627489893313900199942) (lf 1008911881727377460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 122609104093258) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 97861903990820) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 107764085358642) (lf 2483200005)) (node (lf 59926403964941) (lf 1116971880478769168) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 1080987068757049408) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 129749620129800) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 107214866432044) (lf 9002956967253887303740) (lf 13892722831)) (node (lf 33538661720085) (lf 981870486714155036) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 1080987070501879898) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 7453250294686092181516) (lf 2105583) (lf 2105583))) (node (node (lf 118757994446996) (lf 927848738104918074) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738221912093) (lf 136347495530540) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693605) (lf 122609103093796) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 7305712375291212873748) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 136352529055828) (lf 1319055) (lf 1319055)) (node (lf 1646665) (lf 1080962874132299828) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 134153573490804) (lf 16175194319) (lf 16175194319)) (node (lf 3260753) (lf 990895278289027108) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205138888510980100) (lf 927831143100301328) (lf 945853783786258482) (lf 9740205138888510980100)) (node (lf 16040452239) (lf 783712100156801052) (lf 16040452239) (lf 16040452239)) (node (lf 51133264076883) (lf 1080973869248577608) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283609) (lf 111055640920072) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10805715085) (lf 131952334995500) (lf 118760409858128) (lf 10805715085)) (node (lf 31339772796967) (lf 95663149137964) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 118753631862792) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105593) (lf 1098955282677432332) (lf 2105593) (lf 2105593))) (node (node (lf 14698111123) (lf 927848738507571264) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 819750795330633774) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 1004423674591936554) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 8707709960891962720276) (lf 3408175) (lf 3408175))) (node (node (lf 4362346513) (lf 1117024662070427760) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 9150485880549023481910) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974509) (lf 1099000918181838922) (lf 1974509) (lf 1974509)) (node (lf 3293529) (lf 134148203872292) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13624369291) (lf 783715955829489692) (lf 111063828348984) (lf 13624369291)) (node (lf 92487031319406406334308386) (lf 1008901984511967260) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311441748167) (lf 119852807913548) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846332125) (lf 115461874925576) (lf 16846332125) (lf 16846332125))) (node (node (lf 14161240211) (lf 1080959579020197934) (lf 990900775847329862) (lf 14161240211)) (node (lf 1405158271937331252) (lf 100060658843692) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827023) (lf 990868890211549196) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 9002902897670079692812) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 123158725681224) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151776) (lf 1116988373153251374) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2040009) (lf 134148203995192) (lf 2040009) (lf 2040009)) (node (lf 3391803) (lf 9003074038853966594068) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 1008901983706660880) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 102260219150394) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 1062968266563772504) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178861) (lf 115461874925606) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 134148203872294) (lf 286725)) (node (lf 10773348927598900822020) (lf 1008905282241593360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 1008923976758116410) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 1098999263142862940) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 24740957921293) (lf 837759151358033948) (lf 129755526299704) (lf 24740957921293)) (node (lf 133602945179827) (lf 810733699934355484) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 123159664312396) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985325) (lf 118753162035208) (lf 17248985325) (lf 17248985325))) (node (node (lf 46732801187861) (lf 864790095440904244) (lf 1062960569982255178) (lf 46732801187861)) (node (lf 67624059232299) (lf 864793387331960876) (lf 67624059232299) (lf 67624059232299)) (node (lf 9445746397716005191840) (lf 1004400583371014164) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260681) (lf 990868890010124300) (lf 3260681) (lf 3260681))) (node (node (lf 121508719730843) (lf 1117002671837872200) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 7379517383576880857140) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 1004411581171810364) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 846770192460890148) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1335435) (lf 3449251) (lf 8707709972986590625834) (lf 1335435)) (node (lf 129204361715851) (lf 7600959357463881646096) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523155985) (lf 1080969471202000960) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147479) (lf 107762071797768) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 891820490975920188) (lf 1171471)) (node (lf 33538661834773) (lf 1008911880116764700) (lf 33538661834773) (lf 33538661834773)) (node (lf 136904298930391) (lf 123159932780628) (lf 136904298930391) (lf 136904298930391)) (node (lf 1056891) (lf 76971182948364) (lf 1056891) (lf 1056891))) (node (node (lf 1237127) (lf 107214598209590) (lf 1237127) (lf 1237127)) (node (lf 9224227824150619963546) (lf 109956800512044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 990873288258060308) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 81367618863124) (lf 3293461) (lf 3293461))) (node (node (lf 270359) (lf 123159128072270) (lf 270359) (lf 270359)) (node (lf 113812943986823) (lf 1008916279773954100) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429720636300764741676) (lf 115461875818578) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3162443) (lf 13153796132) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543577607) (lf 878287698908119056) (lf 846774591849726002) (lf 1543577607)) (node (lf 11068532865973856059428) (lf 981863889644453904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 102157552558725185994768402) (lf 981894675969966152) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305946681) (lf 846770192460890120) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892968591) (lf 10939367468) (lf 108864805142598) (lf 13892968591)) (node (lf 103915996995733) (lf 123155771981852) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510733373595) (lf 12818571320) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 9002776796880513089548) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 123157785894970) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 136347495596076) (lf 12953559227) (lf 12953559227)) (node (lf 16443613413) (lf 134155384815652) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 107762072092692) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 123159933378650) (lf 1564827) (lf 1564827)) (node (lf 1477229061658452038) (lf 1080987067951743028) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16040714415) (lf 972886377539240006) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 115461874925604) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2885787659) (lf 981891930814890000) (lf 8117540267814424346674) (lf 2885787659)) (node (lf 1974447) (lf 900805692213264412) (lf 1974447) (lf 1974447)) (node (lf 64327135158293) (lf 1008926176720928840) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 129749620293640) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 837765199141748782) (lf 990907379896516690) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 900818886352863276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 860285394758287372) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018081) (lf 8707709956493916209164) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 1080969474624847936) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 864786791604420654) (lf 1564855) (lf 1564855)) (node (lf 2040039) (lf 107764085678130) (lf 2040039) (lf 2040039)) (node (lf 3424565) (lf 945863683820109844) (lf 3424565) (lf 3424565))) (node (node (lf 1319057) (lf 1008892088101863440) (lf 1319057) (lf 1319057)) (node (lf 129207314768011) (lf 1080963973643927606) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896947) (lf 122610311200848) (lf 7986896947) (lf 7986896947)) (node (lf 3178845) (lf 801734195516096550) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 9002812842170206535722) (lf 155659)) (node (lf 56628540137479) (lf 7379517363785671557136) (lf 56628540137479) (lf 56628540137479)) (node (lf 100949364644900102929432590) (lf 900825483691229248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 76968229961736) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 42333143932933) (lf 900827138327379996) (lf 990900775847247928) (lf 42333143932933)) (node (lf 133603213598867) (lf 7084369465202851627036) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 131956428636236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248919741) (lf 6272559594774731063308) (lf 17248919741) (lf 17248919741))) (node (node (lf 10537312403) (lf 98966985932852) (lf 990907372917112912) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 963872580610506796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 107764958527508) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 8707836057283482812428) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 13086916684) (lf 121506840682637) (lf 121506840682637)) (node (lf 109964384813188) (lf 7084387492795500675124) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906726059) (lf 990895278490615868) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 990885382684229668) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 990885382684540970) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1008916277358034960) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843418185) (lf 963875879145603136) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 97859890610184) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 107214061027372) (lf 972885284268736572) (lf 5301739535)) (node (lf 64324987412501) (lf 8043681221830785957916) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885015) (lf 1117024657037197396) (lf 16711885015) (lf 16711885015)) (node (lf 1007727) (lf 1098955282677268492) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 1116992774085738550) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 1117002666804314156) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925315) (lf 1099000914557960212) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 6567806583544469602324) (lf 3473693) (lf 3473693))) (node (node (lf 221199) (lf 1080977173353726030) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 123157382529076) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211051) (lf 122610043617368) (lf 7584211051) (lf 7584211051)) (node (lf 3342667) (lf 134148203675684) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 1062957276145221682) (lf 13355835527)) (node (lf 25841409253391) (lf 8043744265628499492880) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 927851480038883400) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872496543863466033208) (lf 97860293378056) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143082815497) (lf 10939433004) (lf 1098987173883838534) (lf 18143082815497)) (node (lf 103366241173652) (lf 1008926173768138780) (lf 103366241173652) (lf 103366241173652)) (node (lf 8191345281055680184474) (lf 81370235961352) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 8707664920497642422284) (lf 2023615) (lf 2023615))) (node (node (lf 3959644179) (lf 1116994973108994106) (lf 3959644179) (lf 3959644179)) (node (lf 106115557138589) (lf 1080983764853276716) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449927719) (lf 134148203995174) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 1062930883168108564) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 131956428636195) (lf 1826967) (lf 1826967)) (node (lf 14564270277) (lf 7379562420672666271798) (lf 14564270277) (lf 14564270277)) (node (lf 1657386792662171728) (lf 122609103142986) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3539285) (lf 134153572876324) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9597722763) (lf 123158389719056) (lf 891816085010481208) (lf 9597722763)) (node (lf 1974465) (lf 963856087935975452) (lf 1974465) (lf 1974465)) (node (lf 64327672045589) (lf 1117015866312949832) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056379) (lf 103359462211592) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 107214061273134) (lf 1062968272469459032) (lf 10134659219)) (node (lf 135252682399922) (lf 981883680853491756) (lf 135252682399922) (lf 135252682399922)) (node (lf 1826911) (lf 107761535541260) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 107761535418380) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569869) (lf 109964249628744) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 9150485876150976970798) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1974501) (lf 1099000916571226162) (lf 1974501) (lf 1974501)) (node (lf 3506487) (lf 1098986071150985236) (lf 3506487) (lf 3506487))) (node (node (lf 15100813457) (lf 79169937834000) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173196812426) (lf 1080987068085960758) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 972892974609006674) (lf 16443662547) (lf 16443662547)) (node (lf 3293533) (lf 1098976173398310950) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 972870983906426922) (lf 1204357)) (node (lf 1400875) (lf 7379535378184181071888) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 8043681241621995257920) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320629) (lf 891789696731021320) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321394720907) (lf 927848736091652124) (lf 118753162035256) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 9150404801462079504412) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106603593) (lf 8043744299713359953998) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443482301) (lf 666609716033650700) (lf 16443482301) (lf 16443482301))) (node (node (lf 12147990677) (lf 1080962877555081268) (lf 1099008059235991632) (lf 12147990677)) (node (lf 138001394393267) (lf 105558217064492) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 1004411578487455764) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 801722100888141844) (lf 3375377) (lf 3375377))) (node (node (lf 121508719730829) (lf 15033983052) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 7379562419573154644020) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 122608835657798) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 846774590507466788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 8707854088174666743850) (lf 2483101701)) (node (lf 59926403964965) (lf 79170474967056) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396716465226540220488) (lf 1008923977160769600) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577880247) (lf 108856349065224) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 100060054863916) (lf 1062952873400860732) (lf 9731956875)) (node (lf 31339638464533) (lf 927827290380402716) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 1080987070233444438) (lf 16711885001) (lf 16711885001)) (node (lf 115457138689183988937637950) (lf 765688906225369100) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14563860629) (lf 102265520750650) (lf 14563860629) (lf 14563860629)) (node (lf 33539064438813) (lf 119852807847980) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 13154902052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 801722101290909716) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614215221262) (lf 15033720916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 9150512901047276126260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 129755526979692) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 103359462211620) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40133315338245) (lf 900827137522073616) (lf 909824986633027634) (lf 40133315338245)) (node (lf 11142328850567594819598) (lf 1080987065535823888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 9150512912042392404040) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554777) (lf 103358120001544) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035389081661512728588) (lf 119859854393388) (lf 1062960575888064586) (lf 10035389081661512728588)) (node (lf 1098981675319574676) (lf 819750793317302316) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810525) (lf 14966882312) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 76971183112204) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 105558217089088) (lf 12550643867) (lf 12550643867)) (node (lf 864795044787683484) (lf 810743596075876398) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 2023655) (lf 107763548807210) (lf 2023655) (lf 2023655)) (node (lf 3391789) (lf 7453331363877431509012) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 136354475565176) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918146) (lf 900819986669961270) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194349) (lf 1004423676739420234) (lf 16175194349) (lf 16175194349)) (node (lf 3539287) (lf 118753162035236) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11476787339) (lf 1116999919636250640) (lf 1062952873400696888) (lf 11476787339)) (node (lf 1466419) (lf 1116978477548273692) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 123159127375948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250171) (lf 108864805060616) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 107214061338670) (lf 1099008064604766316) (lf 12013723795)) (node (lf 66524279136309) (lf 837769590141796396) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 122604942393356) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 1062957273595084812) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 981894680869027912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 963865983540953134) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712081609) (lf 12818448440) (lf 16712081609) (lf 16712081609)) (node (lf 3277113) (lf 1098959680724140052) (lf 3277113) (lf 3277113))) (node (node (lf 319523) (lf 1080943082922672144) (lf 319523) (lf 319523)) (node (lf 44535388921869) (lf 1008911882130030650) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846315731) (lf 1098993765584724050) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 118753161838630) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 882808892466626602) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 864770298930003984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998018190) (lf 105558754033728) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641205941) (lf 81366276538376) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 79174300680324) (lf 981891931620196380) (lf 1098993765584617528) (lf 79174300680324)) (node (lf 31339638579237) (lf 1008908581581832220) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900403601495457864) (lf 1080987069696573518) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1153058959936684220) (lf 801717702841630732) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1237015) (lf 900819985864613942) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 123158187737132) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 122605479264276) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 891794094777729044) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615939724) (lf 113262784577614) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217785703672605851654) (lf 8855301945472603127860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722662957) (lf 13153992767) (lf 62129722662957) (lf 62129722662957)) (node (lf 3260743) (lf 972875381952888868) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 97861904039986) (lf 10000375941)) (node (lf 33538124849165) (lf 927820693713305616) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033618231379) (lf 1117015865776078912) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 134148203511816) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 105564055535660) (lf 8707836083671761879100) (lf 11745222795)) (node (lf 64325524299813) (lf 123155771916316) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 1117015867520909402) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 765688907835981836) (lf 2105567) (lf 2105567))) (node (node (lf 118757994446996) (lf 107214866645050) (lf 118757994446996) (lf 118757994446996)) (node (lf 33538661785629) (lf 113255335444524) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564517) (lf 6375997476) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 801722102901522452) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 123159664943190) (lf 1564833) (lf 1564833)) (node (lf 48933703852103) (lf 1116991671688134708) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943823) (lf 134153572876383) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 1062952873400696868) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188989884648439812) (lf 89619862028304) (lf 972875381953134642) (lf 1188989884648439812)) (node (lf 131403384971407) (lf 810733698323677212) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610195) (lf 1117002666804412488) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712114393) (lf 5369167880) (lf 16712114393) (lf 16712114393))) (node (node (lf 87970662170764) (lf 136350381572140) (lf 120959433146448) (lf 87970662170764)) (node (lf 31339772796951) (lf 123156979630124) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995575837) (lf 122610311200776) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105585) (lf 882808890453360652) (lf 2105585) (lf 2105585))) (node (node (lf 12550627467) (lf 981890282822516800) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 1008906383766503470) (lf 516151) (lf 516151)) (node (lf 16712081639) (lf 122607492333618) (lf 16712081639) (lf 16712081639)) (node (lf 3440943) (lf 9002857866071852417044) (lf 3440943) (lf 3440943))) (node (node (lf 1319069) (lf 702640709660016656) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 100061195894838) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105585) (lf 115455096930384) (lf 2105585) (lf 2105585)) (node (lf 3359067) (lf 1062968266563715108) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624500363) (lf 878297595318222876) (lf 13153992760) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 6715425576528734748700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415315) (lf 15033073740) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846332093) (lf 118760409858056) (lf 16846332093) (lf 16846332093))) (node (node (lf 14161436819) (lf 1080971124630487086) (lf 1098987168514834502) (lf 14161436819)) (node (lf 1405189058262908980) (lf 100061195714604) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 141302345474265) (lf 1004423672578670604) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 909804095912099852) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 1080973872671359048) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 1080987067549089838) (lf 581699) (lf 581699)) (node (lf 1117024664420122824) (lf 134155384815672) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3440955) (lf 13153648676) (lf 3440955) (lf 3440955))) (node (node (lf 1466531) (lf 6715425569931664982032) (lf 1466531) (lf 1466531)) (node (lf 59929625501773) (lf 123157785182266) (lf 59929625501773) (lf 59929625501773)) (node (lf 2007157) (lf 1062972122102333528) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 129755526299686) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p30807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca61b2832886470d94191432186ca0c82117c1fd045d0a460ff8290852b07fc14a445b8716116a22ac38b08a90ee61c383b8892713ec249449189f61242247c4fb091d0bb61b382ec85e30d9c178429983fe0a62149c1ff05250a5e0ff8296846307f411843bb870e0eea1dbc387076d0ece1c383b2876b0e1c1da43ed87120fb21f7c38907dd11661c58458891713ec245448d89f612321bec36306f9141e27b850689ab13e426a44d189f21342267c4f9099d134e27c84d28a0b13dc282450389ee140a284c4f70a11484e1c59212a40707f4901516589f645928c9c1ff232545ae1b3916aa477010c8a45239835e05c2800c14d17891f563fa87d48edb209c3b64f2b9e56400291bc25900ee08b21cac549072948d606180bf005d48ce1b3863302520bc27fecffd08be11b47b34ffda1ca119c7b444578716115a795cffd08ce3caa918c1db0662052c0ba522f88ce439a399c7970e6548b60ba824502e548ae0a88667087e12fa914c1e702753f2e33783229c53021c8d681729c373f1c78e84651f9516ee24c8c368b7316ec2dc85369c1b0d9c09482ec904b209c412416fa452386c0b6816f1c19386e71481691c3548a67128e1302d639c2913cf6f21e2118487552258d761b0c34d44578bf603fc22b52238712166429b5221807e457290fc4f7096607ac3708506864b0d94192521d8372070c09d521b8382073c09d5219a422485e0ef81c30339485607a8458a42713e427d845284ff07ec13f521183be04ea907c38b01ea115a906c66f0649465e36f9196a4171b8c1be52098716115a384c7f30e11455e0f381429e030e1c1e68559076d3bf677e8f0108123c2a3adc36303d20d441be45e7a2ae1d6a2a8c0ad04ad0b962a885e705ca146410a86ff0ff50c9e1b28326a40f0d943378326a40b055c0cf52038b3201fc11752018b8a170429b51ff83f2019c110450b8dd6142a8feca251556021c59151fb94b2021c56951f99dea3bdc1fc8eeca3ef10041fb90d4a3eb04ac24751f386ca17b42f88328a3e30fec87951ef8372070c09e51ed83f201b411051eb8372070c0a151e981d200f4161846722ce1e9e3d3810a8e4f1fcc39351e78bbe176436a51e5820e05d220ec4f7017a10728f1c3630dda07c41be51e18dda14228efc6e30d414776408880f0ba5476e2da8361015a09528c5c53b006e462a8ecc06722f1475e29d85a6a3ab14f42c281f900ce45d410f91d38ea61cfa8e8c0a50dba1b528e7c38709fa13ec1dd51cb8dda472a8e6c06d043d1d964178764a39713dc0f8850aa393079c8e3c0bd01bd47168e2853f0a7a43da8e2cfcd0a763f3a0a2d0e10a76438a0a0c141037605128e1c0ff08b50b9e1af82e6851b00bc89d828d05e1470603a83eaa37f05640aa83eaa37b1e2c8ddc8370eb546e60df81d101bd1cae419872aa36f07a48dac12b0285029633586690a6d02860508015014946ce03a83eca36343848d390d0a35f16541f683e9004e19c429b51ad835e035a8d5c66d09d21a828d4c14d0981469e1fe8eee8d4b13f406386a4a34b01d41f751a3a1c2101477751a18a8216342d5519f807e0334017519d825207a40a1519b8cce0544187519986ca19dc8cbc5b90da9465627c83650cf21b521c8c0430721464e2fd80ff0529068e2f585370c5e188a0d0c1a10372068a1d0c553009a0e828c8c205231f01748c6c7410e0720c4381518b83ea462615f82410411461e0799185807e064408e51838a8a420a8c0c04b00bd45fe36f869aa2fb1ffc3a1517b880a169a8bcc03308060344049517788de18428bac1f50076090c104517383be04fa8b8c09b02fa06240ea47ff90421ffa8b7c2bf0c2145b63a382048df31be440d8610a2d718f409a82f08bb7176c2eb86d4a2d317e433c8296a2cf14fc1618208a2cb18f409a848e8f4f1d14392c8070e491c363d3882f0e19458e32a865b0da945860208390a2bf19b4268515d80e6026a8a7c4f70a15452e32c87a18cc21b52078c38901e10e4e2c183f90b4d03c62cc807f07d903be1c283cf0725001e00380050f41033607880ef03a9002605680cd00ae02bc00446a58b8e10721c7c385071d00268a780371f0215141c280310012452a351c6a30d721a928adc051005d44c60ff82cb22611e862f2827e8ea304a409d474f89fa107237fc6ff0ea1002600480070002154c109839f0e9e1fcc3d051598d6e174c41a9157906e20228aac82f0f4d1e661c283948de31bc43cc5149870a45223a9c82f0ea5454e012811c8deb1bd43d447c9825607523cdc6f90f911bd637a879aa2a30e141c9514f806e3f128a6c5a70f4e20bc3fe474d90621d328a5cfd107960e4a8a4c54b0729451e01b80331d4d4516079811ca2871b5c326474b905e1d2a8a0c74b105e1dca89fc0f502391c76408871ca27b04bc099802ea27704c4096802ea273049c092802ea26f19b40ac84d086eb0d6c1ba5135810e034a899d08308ba4202898c0f30be20a52897c1bb0386067a896c1df224f04a40a15125837a07140cf420583ea0812891d1252246449c7e0829f2091449689282b5053a0ac47d1512b932644a621f8990a24f0a8c15c8f96a247448c892d12505520afc7ca51259f5e0a9482251239f4a40ec1569078a24310a463b511f8862108c521511d885e1094629511b80820e5288cc03f0239) (ReplayFast.packedGroup 6 0x4732961c51d0a5a188a960c26d16b749cc5ad52bf846e408295ec217064d2d6e57a8a0b177e2a340438b5b17424aee19e80a11dc14ae62a1862296b74adc57a8a0b151a021c0ec8b5b17420cf436d828f035e4ad45e484d7172b1b849424b5b84c61b8c57a8a0b151a021c0ec8bbf16b602b493d80d7172a1c5c8dd91db042e481c0dc837ca56f09bc5e552b586ea05dc959c7310f254ac60958492a55f17d431f52ad82a6055401752ab867a2bd2954c32f250d4a9e2f7920e8e731c7439c47b38fc21eca952c157240d4a8e35d86c30d411ec6370866f0d4110363d8840ca54318d436a529f87aa4a762db840ca53719cc19292998bea1b5294bc5b704a948160f19204a52b19dc19352938cda1394350529182960cc40bb528f815a035a946c6cb04c14a2e3758508a513163c11547c989f61f22943c1dd01160a3a92dc11524b54a0e10c8310a5031f4c23d5273a34e2f22932c4a92369495640785cea49f1b842844bbf97922efc8d3c6e1249d40063c8880f234d2efe92a8bcb04e2282c5df8bb308624a0a5dfd255179609c4505826716b602b4546826f1742076c57a808717920cac06b87190e562ecc0509001177e3c1a800c4e5200249ca92acbc90dc22a3419592551416099413691cd15ea2d6c5d08bab176616842da86db085e499292ad25508662eca92aca8d03b20cac9408ba124561e4c38f8731176602245df9254a50b07ac28452838af62eaa940ca8d04c60d1c57a8b5b172a49fe043927aa4fb01041c7527b815a086406b91db24f346ec38b5277839604ea93ac66707aa1302939c4d702ee02245d95271a39612cc5d5526f8cf21352936c62b024611ea935c0ad051d49a601f809c851f0dd48f880d682b719cc0ad828f0651499e2da9265a45620542e852638fbe1ca2930c2431d7d497e0a8866706213b067608243206949760a884c0a4b7043c017525982520bca92bc3a50a6d49568d68176a4a715241c65251a3e20dd2927c1e509d61422926c15909a5492e2d9840ca493071406f52478a7a090c8ba9245a2fa169a921c1ef0a1117561d1841f0d9612422e7c5d50d56173a915c1db244f1b6c1ba51f18e3e1e4a8f4c01d045d478603a80a2a3b316cc1cc840ea3ab1a9c1ba48158f2a20528e6c1eb0966453a5dfc4df177d092e04885a1049546be0cb8508a35310fc25f51a78b66174a8d1c1cb0285465e03b807f0e9d1c8606b85d10e4220528c8c5bd083d45ee1d18490a2ef1dec187517181fe17ec14b42478eae091a8b7c013003e0472714c1d91c51459e01f9170851b0d9c14642e583ee0b9289ac03723213ff67fe9226908314ec8bb483f8a7e45ba41ec53b22f520ee8d190de906f076489a483389e248aa418c3fd23e120be33591968aa30d842a8482789ee4782410c1f523d1206e12191d49023161c8e647f5847a47623f9c4f123511f8e01e91668f2f0fd48d34377871246ba100c1f504010d6e1ad837684ab0d8412a421d83f20872110c1f90441087e0fc821e87bf0e041ef439b86fe0e6a174c35f05d108560fb8214842707dc109421183ee084212bc36104ad0f6e1c083da84a70d84129420783ea081a101c1f5040508260fa8208850307ec140427d83f609f21b9c35b06e50dc61ad837086df0d6c1b74449870611221cec37f07390e7e1bf839e888b0e0c222444d87061132223c383088d130627884c0881b13d420647378f2e1cda3cac7970f291e163cb87848ee31e5c3b847218f2e1c820dbc7f5036d1cc63fa87308f6f1fd43db47a58fea1f8a38fc7f50e3d1e263fa87a480231e2400847498f121d2238ac7890e291c2e3c4870a8df71fcc37d47ef8fe61fba3eec7f30fb91efe3f987be8e271fcc389480f9022203a3b0c8110ec11d6640887588ecf209c3b347d3904e1f4a3f0c8330fc11df6419877c8eaf20cc3ab47f7906e1fda37ec8370df91f7e41b87de8f6320dc3d8477b906e1dea3b4c8370ed1201e403881a8fdb201c3f64787900e1e1a3bbc8070eed1fae41087ea8f5720843d5471190421c423edc8310fb51eee41887ba8eeb20c43ba4519905e1462377c82f0ddd1f0e41787c28d6f20f435b483990821ada41ac8390d6d1fee41f86b68ff320ec35b47f7906a1ada28cc7f70a311cf63fd85188e771fe428c41b78e7606da39cc739036d1cde39e81b68e6b1cdc0db46fd8e6a06da008c6fd00211bee37d80108def1bdc00846f38de60042377c6ef002146260fa853b231149060218798861b0d74186430f86ba0c3a188c35d062112fe27884be88ef13cc23b447989e611e223dc4f308f5103e27a840ea24310bc89043d987020f621eec38107b90f5e1c083d688970e0c225523783fa48da1cac38507293f2e1b28fcaa2bf13e48af450b89ee142a905c3632415446e1c2911aa3eb13ec8fa522383fa488a906c365241948561c59214a3db161c8f651bf871246fa8e0c3892381470e2fd91c2a34b0e248d251758a7a45d28b4c1ff22d1466e1ae919aa3670e248d943a186fe0e821c8c385072145861c29160a47f1514077513789d244da130c36904c1108627e8420845307f4114422d83fa08b2115c1fd045548f61c4911a899b13e4266438d870a0e321f8c38907e10fae1c483ea87d30e241f4441b89fa106a20cc4fd0831107e27e841e85df0d9c17742f386ce0bca229c38b08a5)) (q (ReplayFast.packedGroup 6 0x4536034858307fa45341ed4e15807600dc70a53bb85964b4a6d0c03f1b4204729d0d3a1040d1d363a68740a7731b641b98b850c9929fe69b810b14fe3594687803d0556039c9a793b71b7a4ee439f82070a7a1a546db53b99a961d2c3b2827f0a2a08540248cd2a76f14fc2f2820704fe4e863b2873ea69f042c95acd651a9636c616e8d7299d3076c95a4ce78bba468253fcd811a6e042c0df81c71b62339c0cc82a5059e352c53f82dd19d137d607381089b6334dc08582cf1b6208cc6fa4db1821635941528365267e36c46aa531585ba0bfa6fad33f1aa936c61828ae2970b1e544164a7f86ca0d9c1b18b83170a0cc453f42318a2a09fa085cd37269e09dc118853f0a7a33b46d393831b7a36dc14d82c905964e846c08d0f1aaa00f46fa8233262a1d1c393810b08ca1a4c6d853b5802e009404f53b3803a027a9d8c017004a02726fac0e11be94ebe00b8da1804a028a118c23104ee33b468793af1b42032c13b93af007a352c10387470e12334c0248058a75f0a6c9d6c2c3270536869d68db7007a352c1b48363267e09d46aa8cd30b9608dc2c28049040e36842d28747270e1c242188058a75b0da41b193ab8bba09d29d4c467274b178c308423186ca0d9c9c6928b0a5a0a6c1638ced1b0208c46aa823304061d1c3a187090ffe334c01b93a91b0208cc1b4836304ea172c2ee93a51b6d4ea66a58049274f032c02c420d841a086c28c53a58b0a168a118c36506d208c29d1c04900bd4e861b283690b1e08c29cfc243040920f62c2883ca73b33b411a8d54a73700dc10253998dea0f6a077c54301dd4e5e32f857e9beb03a41b28367269e0a642f88df4a72b019c0348d5526fe36629c9c2b9040d4e4616c938d05a14e3e28d85250b554e361b28367271703cc14c53898986114a9c3c03d260d4e160259306a7070d941b38dbd26763592118c07304614dbe9b78204a703019c049537f86ca0da49bec59900fe08c29bdc70b00bd4de600b8798a6ef1cfc1034abd897a2af29bac0130f314dce3cd879ea6e314fc1568206a6df463402f536da31a08129b5c6fb0e8d4da688f8c53084e28ba9b3c58d23490e4e29e820922fa0e4a402c749040d16962d288050e92080a9b2c73f0e8e1d0c8aa87130ffe0f6c049842d0b494d8e2a29240a6c3130c8d2535f80da161c1ee535d80d202529adc54b22354d663a288070c154d5e1e7838ca6ab00f40855353879e4d462a2838ca69f0d941b3934d81fe17ec14c534b8a8a0f3c8b053498a8a446a91fc043247d4d1e14d8202a68b1ffc2d353438ffe168a9a0c1cd037e04ea99fc36506d24cca944c36506d24a2299ec19106ad4cee2f88292a6730c142c291fea66f17bc95c533583264462999c0730451352e6a59321839a06fc99083cf02854c9e01e9326a64315140e681bf26414cc61b4836304e94cbe23e920ea65b15641dc532b8bd203b42245329839a06fc0a153278f4e081a992c72702154c8e2f2860ea6434544021813aa63f17bc90a531d8b6a174298dc6db051f0774147531998da314c2168a2ea21710fc1ea84d922154a662fc9298a62f3d2c84e82c31f514c5601e8200a6271bac92153118c4e126c324530f83de142a986c1c309a94a7605a929ca4af1d3c20f83e124ad4c2e095813ca61300dc29f82b9260f017c982d18d040d456e0ea80f922b54c0e0b1867909a14c0605b80b9005d47c68f8835a904f07c441352ff83ca141a97ec1ef229d4bee3be8834a5f344ec017828505e1467e03981fd233d4bde09a8492a1ab189c32640fda3f220c486a40f981fa03e40ea52f586ca055c0ea52f382ae0c9a978c5430a6d4bbe1178260a59308b42df92c8a5db330452c842d19414bae2e380c7083d2f260918bc8a5d30cbc92fc21924bd4b9e35280c70b8e480c13052e586220dd4971c77d0f194b860398758a5bf09d496ec1e306a6482a3acc58f04591d562da832f043209243aa875923761e4412a81a9244d46f68de8254a54b0d3495252db855a407296cc219065e09243aa875923761e4412a86ab06e94b5696a8a58a5af055c90652d5998210cc6484a1585ea2852969c5f10c454b460ee91db0db646ec3c5835aa59f053426d91e4a4e3199c93847398e72035a955d2ab02ba0a42966c04904294aae8c992ab05254b2e2cb822ea2d30a5c8b485fb09a14aae2fc84d0a53709e48cd477182461dc2945c0f305214a0609a8490907304ac248477189e60d74315827905ce1dc441c527387160e2426752718432476c5d98310979708648ed4bc98c560b9a3dad2810f692f1635c86bd09a62ede0e2874e97671df43ae4bab829a12fa5d0c1e52515282e9398a0a951b0d9494d4a0b94162a345e48af583de493a546d27117422a349558a8d24e22e8450592cb17962f24966808309ca2f140a68bb30dbe135c0ed8af5239a4ad40bb8bab0d4e1ca421187df176e1fcc2de83d308394b365d981ef0dbe2bd48e68bab0846471c5db52cb95ea2ecc2178bc9258a2eaa964c5990e9d4b062ae83b894172bd45058bb325822f22963c6eb25094b06219843117962eac95bc6eb239949c61368a0b256e2bd421a927117912efe25991ca95eb49cc57a4b5b84ca08b257aca8d177e2bd45ad8bc90dc24b045d0833d239a49f48554b5b95ea2ecc546809116b62efc770833d174207b490552c58dc2) (ReplayFast.packedGroup 6 0x20d258ccb19162e0f5458e54e1a9c2297c1988ae2a9c30cec1968a62a9bf055ca704f9b82be08b239acf9b0e690bc6a6f82f0a9c714bc2e454e18d8a0d2497994dd033147960a5833523c9537e0e18328a9bb164ca1654db8d8a1af41aa869c906b1f8441a54d98aaa15faa6bc5890b55476605a91d8a8a7170ca2954d5803600a40514e9b8c0e041c0448e9aa9a70e2c1c3848aa9a307fc1c585fb0a6d238646f88e10a6d236e46c88db0a6d523617c948c8ca718ac09186c50d961f4c3b68652850f0a1c17754cf8cce054425f46a996a6126c5a4440f885602bc207465388f22f2421e82770bf9193e32986a90c9d53360489290a99705640cd54c9869a1a72a63c4051de5531603b822ca987482426a529fa4ea1ecc94f54c189aa070c249440f82460e64315840ea97f13a492654bd862608aaa00c4f1280152ee0448a66a973009400f80c8a96f06549e3549b824611e2a00c35f28014f1e9e38fdd1e420abc7ce4e219c42526a3dac34706a20a5a207c7b5081d52d619e90aea967137c77a54b185064fc2a57c05d0de71c0c3794f3d89a613340ae92089e3f3cf478f54ad89ca134a174c76d05d152ae0d8840ea60b4c1402c54a997b6306c17c8c70a94f03ec0ea54a5817a01c403a87eb0ece106aa51ceb327d63baa09ac13505e51e263c488129c9701cc7255343a6861d0a9f5c55327d5528621a842913e10c5607d8314a77b03e422c516d807645b49c04e219c4238ac1558e5482f70c4c16a417982f206940bd4fd58d8a1af49de4f9b8eda51d2506ca0d05ee28025f3ccaf18660be45f34f1f9faa3c7c1578f9aa91352247e6549f9f923f141e28e34a93b058c194549b9c4238fa1b9c373170a19423b3c05109060ee218ac315052d1cb63b3872ca9271c0402e540f8026503a590cfdd05463e72582d493160a0bd459054998626511aa4bc4a91071525618c822ea9270bdc17d8af8a92303cc14a548f832e0282a46c6290ca1522e412880ca913100c752548780e6027a9f7c1931b41043619392f302be028a04ac10d001e02529b6c03726d9400621a90008b4b14f42d247a780761e9a9dbd21327dd4d961fa9364851b14cc14653a985824ea29c3c2ad276d499e15b9386a35f1b6c93341e583ca46ba935c1dd24d551962aa9464a73f00ec9cf5437807a50da9f4c1f527d14ce611d9338a53f02d494f527582a249d2a42c1dd251d476621491d8a90704c4179541f867a48aa932c4df283d20460f5926483f307e440847e383ea1f8aa40c0bd23211d6e371875aa26f13e489b547f82ae0ca2a3ec04123c151ee26183eea8f3033408e52818c7a4a02a3bc5550aae1b5298ac29f262951d631482e6a633519c98c547382b21342a38c2b7057638faa37c5290a4215faa36c051076951ae73f83c1219551a60e181bb0335519ea33842b086a327aa33ca430852295aa32c5890a8214daa31c55b076d518602781d4a23f447c51c842b18ed517ea2f8a57085e28e2a2fc4350862323aa2ece4b1c323a2440d8e38a78f4f1c15582c320c94f1e9e38f769e7b3cf415682ab1ee13cf679e82c320a94db69b68058a8b74a6414b47eb89fa02f40ea47c78fd61f1aa2cc4f31971515e5c080ad14b10b1613c82c4a8ab166403f84e907dd514e2df8536a8a314240dc81bd09a6513e362874ea89b02bc21685b3081d512e0f886ed0a0d512603e84c707dd511e039822ea88b1af4362869a83c7078c1be529183b64a429bcc4550a3e4de2a21c5e504fd510616182af1a6150fe9fb8e050806379aa1ec191244150ee385805ca87312dc3115437856e081aa1ac03523014fe60c89268a7db00f49fc460f877a4542140c4670c1d07ee3b281fb0a320a042c093ec8e471c0c3915433832613b2a18c101243550be3a58700a85b01cc1164d63a85a0a7c1588d62a85b35c41528d5ea60f00dc0249306a85715248b0542989f213f48e05427809244d2a0bc409282d50962c7822ea84703cc14b54218d2a3642a0fc4f709f2507626d8c8aa83700ec10254198be203cc1658296a82f01342a9839ea82b01041ca5413832e1a72286c7010e0a1bc43ff839f0a1a169a9c2c53d006e0a7c9c254118a92490241ec23d10790fc627c84fd00fe16641f8540f803a026aa06c4f909fa0fac1f480150a3a1e62a05c4fb09f2470aa04c31306ad4a5e05a9296a80f1b1c35f9241032a48ec2a4869ca37b02d42db91bca80b1b6c2d981dd085a500e8ee835aa803199c97d929aa7ff1b6c1b851dda3ba1e429fec4fb09f24fea909c5ef24254fee07a8454a3870e2c8e153f98586081a9fbc4f909fa16341f453f58dc24bfe27592fea7e719e40b18326a7e30d2c90653ef81f24822924c1b924914fb6181822ea7d7013410953e984861f8a710ce21055a0abc70f4e219c420b0c717536580d2160c9b253e78ab20eda9f2c52d045d45b6389916ca7c70c4c9014407880e0eda9f0c2bf047e08229efc313045d4f7633684cca7b717749ecc58f0b554f5e31c8536a7ab16341f653d38b320fba9e8c66d0da9101e20393c2a79f01a41fe8092a79b1b9436a53cb801a017a9e4c313052d4f1e1568f3ea78701a42c193c2a3ff161411e91fea78b19bc34e53c387fa0f6a402c8050f95474e2c2820523a647fa3d3c7a722e94f06095848ca77f1b0c35d93bd8c421a7297bc63d25ed))) (q (q (ReplayFast.packedGroup 6 0x44e4914518da31a080273ed08908ce4202713ce271d06119c73e54e38bca1842a6fcfc71e3a119c7e754dd8932318a9b6c04926d9536e95884b88b9b0cc42e6541d932a10bc4e853c7866254b2971c5bf234a5462760c2371d81463e01b918f040d4ace7e6902d046642ca948d1390285491611990bea3bb43bc87b845f21d14416aa384929813090c9224bf38bc6182a511c5fb14452f6e29e820697670b3c34b82d495372a6c5534b199c8a08dc7184755a02608dc7d346d180960124801425384a62a8458a833717e5194e36286bd0d3a3f5430c9452821b043413283552a82536c0f094df022e54bc0e581290da10436138826504da550436286bd0d96043430e85730cc61a7434d85550afa0cac1a584d703ce12d492c838d0eaa471ca71951f0ca51d560f391072a8a049409b82d504ee0a6458e875516322dfe61e8c25085e306258cc249163d1d5604186d30b5a1d5460481db2522052c5ff4b098db647749154249a052438411b8fc4821b09c4132824929c6547c086865295372fdc19b8b1e8f0312b48da410d95360994138824903ce2c7413695410d8a1af404194dd021a55140e1812502562c24350832b241213448e087812a0a2c64a898aa6963344147ec902f222a08dc58c47818f021d545bf8bb325c648aa3c0cb7f0eaa076c91592b30f012c26aa2812b024a070c58e86c5241213b426a859123652a6e132827104921af48e695008ca7079c06f9547278d16ee63882f917b5094e129833d06622c22129ca67065e2a6a086c34b0d8a53740868c0302324872124c27104ca550436286bd04921a6c31086192392546caac945284930994aa0941d0ca6079c05e827104da1b1435e84d72a424724a8d80832ab213b412980a3004a53f40388075025604a420d84d5072e10f490486190d3a0cacaa18249187e16ec6184249984a2c7c61e85a10491550eaa18495028204043aa81790e561e349159548aa87550c3aac755157d550eaa486db245633a43c7814b0fa6301caa18c0caa93330460586d90b9b052c674425389ae194c2d68119027605040958129092a1b4419586970aea0b54a2982772a92309455385ad17ee30fc5b48b1f187a2f4c61b814b0dae168410c82530b9955266048abf19222f848bbc1db2a5930263aa81db22ee052c6058c0916211d5653e8ad1153e1d545395521a83a079c05e91c929da54840518119294954862e194fd00ea04aca9054a58276050409584b88ca716fc1a594a51faa53d40148652a94b1b1435e834b27e613b4350541d8b8616fc05e86bd03de142427291c9102247348d294ed2a414a4604180dd294a45dc0518277007e0b528bbcce902ee1a9c36d872922ee302a604c5a12a9d300e1a583268da31b1435e869d059e18643684bb3aa92300c26f941c8f034a440bb814d18111d863c08761252d2dfe65e8c0b16a22dfcaab8bb325d1537ea6f82cb25ad3b9e7739027046a3efaab0cf09216e08e4818555f86620cf4585464f8db2193c1ad4bf5866e2fd2aaec0f908a9556e31383728eab16843aa55598032009c051555796fe302c64f8b5104324a5aaaac6db06b5554e36d85d084932c7c5b48bd317ee30dc10c81230c560922329c34b1f36554c0ff945284a716b440688090ca646ec3bd825305ba0c32aa9c34b05123e6a124c47b0fa21d5c124554baa962a7c1978a72aaa31b6c2e6554f8db61734aa6c815244d552e19e83311621300e5a18c03194e4ba45bc5549953e2b3c53992e914f945b611a916c9f373f2c7cd920caa8f06ec0e580deaa8b04eca7e81190145550e3138476aa8309c4a9fc5892a7b15042d5553b870e0e141e846d18da20a628fcc1eb0d7a20c6254914e8103070c0e58081227103f68fc80fd1062101486b464f970a193aa9cc3d51dfd54de0268214a49b139c926553589b220d2a99c427193d43565c290d4827f12a409f55319e8a40ec1558fa4944703fc22c4a1589ca1a6a506cfc50572438a4ffc9ff141a288a4ffca1505f60be44ff4a15942a282aa97c117242154b631482f906e554ae0dc85089fa7076c19d83729c7738ec1e08fd2aa530064013809caa4f0e9c029552583760bcaa60c5850b49529e36286cb29811b4636986d101ee529aa91c279208954861dc841aaa3f14ac29885c8aa370e1ca8d551d8be20a52a8dc38929c6546605e841aaa2f1b6461e43738db20dcaa8ac0b900a5520e01b918f04014be6a4192f8a8d751ac86e55139862136c61d55118a865362a87c54529b154362ad83b2a277008400e80132276014a146d4830519542e4d8898708462672a84c95112ba108c4ac5507979209e45fb4bdd85f62f72a78c6d90db631c261ccc3929e2126c24c8c12aa0b30f461684251849540e2a094d8aa031b4c36286d10d7a51dca6c851d0b9153fe4cb89ab084625f2a71c52929c553f636986d129f701c403781d4a9f3010404d54f7809e0edaa55c627073252ac23d54f58b2608b2a79c07b03a953c660e8497186930e661c8c15093a30baa72d13929ca00ba90cc117243153be0be80a2a9db004c00e80a282b700b4015815b0b7153ae00e83b6a20f164c115472d884a0f5488342c58296181c08382c50e5a05c2a74c33b259d539e3db8792a78f04ec088811926013c7e9e38e2107823c7aa72c11102752c76293852d0b9120d627a92750cce) (ReplayFast.packedGroup 6 0x14748aa87c32bbe366c03a936123660fbc6d484c7100910de6778db9000200c428f84f50f5210e43e087150e9234e4121803b22ea4fa49c0918905360ab46888d571b06359c07993c88737000401884f51b6615046dc83ff09c633bc1cd88030f7e1ea421c439b9a7215046dc824300620ffc3e38da90a7213d427985a70a261ea421c87b90f7a1bc43f6839b088e365423484371b591ea60688cd489c7000401885411b7236cc1ff84f509e21fa46cd95df0f5a1ea43f687bb09c610e40b380cb01411fa666a80011b6614748d985411b720ffc3e38da91a7200c42798dcb086e36b423484470fd21f6c2504ddb807e344221bc3cd086d372e28e853909ea13cc6ca92eb009650b41ce8d570f3a161411b93449b7f118c2378da9265e34426bec075007e027a6a7c075013d0f6627a84f107b113860c9926884fb1794156827c888f13c4270444589e213cc2f18444806314742a08db9088e100c1ff83f519de36cc6cd807526c246cc8d28da9098e20143e18817006235160c981971a224ea46c1403180ea14748d993611b52469426388050f961d242a08db91a724784018803f1a220b0c5ed47eb83ce1faa402c5e31996148c29084f109e6113422280e101d2117c6888dad007e064c017809d024e04e43f54447888e36541e08cd48f8f13c427985e308c620143e38444900b13c423184e0888f34e429c8d451b52353c68884670586111c01e88049a9f35146d485411b7234e428e853919aa00dc6a78cef1afa1cfc8c58205040e360c11b82ad1aae52646b34d7d807e178c27884f322aa1f0caef84451b36118cae98db29a9f00dc2f184f109e60344121939f0e7e1d1c3e18713089a003c0494d45877a10dc696cdad1a070f1466a44378a3e146c23e83b9003e4822000d5dd1b7e576c69685452692340c0008df726ae10dc7004ce181a21cd221bc4f308c2128422387c30fb10006000840307ee10047058ddb1c0e1634a3d80150f3100066708d7d1b7e5774aed8d2d09ea13c401a8001086e10e42e580d11a06351415b942b0f5e353c3818741286e2f6c2878e0b07ae46846ed4d4f806a017c0248d4e80031f0438595db1a5a36fcaee94350002372c06883cb24fa340aa15c7490e1600d415b8bdb286a382c6e583cb2855578603780750e9d577e27a84f10b060f5a1ecc06907b157766df83bd26a1111e27884f301d2111a307c0430c1d576e9b18dbeabb315143cc55d78952325aaeac04b0739574e0c991e0aba317a413f43dd8b060f7239ac03300b9018e257806281cb14ec2d140e381ca038c0738734ab9f4da4624537da20e4df43a755cd8c2a186ca2955cb86ce18cc36a53d380fe4f4a282c1eb0a0915ae1aa86a28abf15ac2af8536ab8f0064013809e9e77571c16182ad1e7552ee04594baab9318e424852cb86364b2aae3cf1d055e3e62ae2c5f70be61b52ae1c5ed0bd61b5286ac1dd0db243541ad55c18cde0ca2adfc1dd065e0dd28b2c1eb0dc245ac25491650a0e139451155bd8a8215faaddc46908da05e23c6c72b0f1a0dba317c62f0c5a14daadcc39725d556de2c79446869f1ba41a7548ba916567aadac631279f0e8c8bd81cb083d1c369e7870d278556ce31992588ae34b9c13a45658aca15c28d6d1ad02e115c62b880a4ab630e8c97546b18d62174aad7c02707dd1dc604186c914fe064c0c886a080c718c4248406185ea1dc2000c06300020182ad6c34925e556ae2ae86d4ab5351dc2bf55a7a3de066aad2c54922a152ae24d94aa876b04540878369246a07540aa925a809f013c1da55a38b6a567aad0c1dd06e956462da95912621567e36b85d2a95716cc36b85d3101a204c3e994aaa3e347c406b559d83ba193aacdc52b0a4615faa55c7b7295549460ee925101a55636ac68418ab3317bc22955978a4e15faacad25101b1231646188c5005d564e216931aab23522c2e9558f876656361dc804f0e9d562e021838eab1316541f4434f869e078a2b6c5610ada0292ac3d1a714a54b962b5855f0149069619782190db616d40d28255035206bc97241a58eba46ec3be878b06220694913529da52e4a743db8762ab0b158c2b780a4ab0707ac25a95818dce453aabfc1f500924dae9b58200aafb15549cb5579870e55e29d4c53b2751300e3378c02aa2f1b5ca8b54ad8cda52b2a81c5d72a054e7e29e939e850f18dc14354bf8cda52fa09ac63d02694b5e1a692d6a2b70e1c8ad532581d24c92a6ed4dd18dd55ee167869505a955e62ad8536a36346c486bd0d708060fd47765577a10e55d683f84031da955ce1218f84aae30fd483e4ee7aa823b9aab7c0b501224b62a6ed4dd18b5552e930954b1e1208d47ed556daada090c11e8f88aadb3aec11b8ea4aad3270c4e5843f13755506ab49540aad716441f4555f962e557c53450d79dee0fdc86b5569848a08ec1208e9caa83550475182371d7155061219540aacf01ec18e80fb02c955962178caaa24344842118c9eaac713746535557846a4082aa7c4671de1546e60f833d15713b06760951aaa974984818554983de471aaa2cac506623002a80d5012aa94986aa2823724c15516753823d1f15550e7d68edb046a406aaa0c23d048a3e1a760cec11f1a08f47545521847a090c7c5551ba06a3c3c11a8fde9537552c54d5513a44e540640a955283db07b41a8920aa9fb)) (q (ReplayFast.packedGroup 6 0x33be2798c630cda135464381c5085e1d3c2de8cb6976f25ec435843513a1133e26684cf0d8a2eda66ad36522e932ee0b1926e996b13d420e84f3193231dc2568c5326d209c48904cb399961b5264dc13517c5325e2788ca698c310742788ca7083a13d464a8031073610746308c9708320e1c4db87c6992f16f4018839b083a318464b8c5b195610bc63f4c9789ea13c464a89b7194e26e41d187c7294e31d6227945298c31074628c4f319491076259841c949f0d441be47eb8dc21faa520c3f31b651076254839b1482139427884f318c2321427984f109ea325c2178431196610745274a41895213c42798a4118c23214217843119664c4c5274a41873629045e29450948312a4401c4f509e631445208c748fd71394a9594ac8f8f10643a7847d075a071421c84d48f53120436a4671a94e1062241ca37086a320221cc6710cea14da1cdcc9b095200c49ab8cbb1936120c1c48031000236cc3d48cef0f8e36a421c839b1b711f1e27a8c7709e2322c4ca847d08a2113c63f8803196a376a3d4c0010712120c64d8cbb09ea31dc2788c8b07c236cc3f587c71b52511423e841f017a1ea451c47eb999613d463b84f11916265401887ea9977326c018800109de33541ff84011a024d2c6658db90b1a4d9c65d843980ea4f549b3858d19960e242778da908c610e26bec53f08c60afc9d24d0199de34046a2c3cf24a533560189357090636ca21cc9b7087132ee23f84c90bb616aa64dc483000213cc64d8d45190e329465d8cd5079a4bac1e78db309e632941ff840109be118c6888db919de2b346d492e103224a9422b8d571b06301c1828d66997735142798ca5193613c465883e1137e120c1c48031000213bc25c8ce1071a18bc2088db31996198465d8dbe9a8b120c5ca4cbb8ce21b52632c1eb2b06142463286eb085e32ea66ac3cf1969326e24184f509e631d464c8a4109663142520c4f309ea3264217843119364c4c5204cb588de36ca51fc6df0da91e7e05e841e8f37560c65a44838062120c26193571b52000451f83cd00624d5c1de84f109e6178c6ca8d450f461e7c385879b088a11342338005001a3354688805d019603446be8cee9a8b13d4279839d00963352241ca3f090613c427984b3196128fe24184f509e213cc51f8ce109ca321464b8c61085e10c46599481149d338627a84f3190e3264631842f086232dca408a50947f120c27884f3147e321c6a28c84947f120c1c484f509e628fc2628ce11a8a326463184111bee38042178cb69c0313cc4df803109de12e431793cc9bef00c49ab8cca9a8b131c241803109de14041c68cfd082615643b38ccb03a933f62ac83b299c314941f083b2947f120c27884f30f4331842178431196609c45274483871200c400084f109de28fc3d08ce1234a0fa41f78015004e01e467e9151199633bc21b8d45083e120c2808c67191610bc2018cbd1b721a042ed4d4589e213bc35e86c50b7a56a42538c67191610bc65e4cfd89e2129425583a32322329c2768c8b197e107c65e86070866561c0868bc299c31e8451f807d07dd313e365841109252d362568c668907120c20981d48fd713bc21c47a18952130c5a687a1189e35123d0cb4d000200c426187eb26ae36a42338d111996131451f838909de0f8c6708dcb0f4200fc67e8c492392517a6e5d41d12f51e861c48437227a124c2ac84110f4215fa67ecccb006213bc00c803f19de100c21c8db899c30e8c1de8031000213d427884f31b5236542f1846719aa3444025839d0f461e7c385879b089a03b46b381ff086e124c89e803f19c233ba627ca3f071200c427a91b3134e327c88e843314860f3421b9104969b12b43f584c7098a130c51f803100020e346d484671a22313c5a68d44989f332c1c484af02721f2466a841329b6365421b83c112f52d36665838909ea13bc8d989a719de10dc62747eb898e2d343f54c4f8806176c6dc47eb806212b463f84f5192a0e3462d812b199610c43f58a48969b131451f8389006213bc25284ff094e139c1c68ccb2b5251dc2ee8b4d1a8a26342de92a10a6d2d366dc8403087633ba51fc03109ea14942c68b4d09860f9c1f084c71a8a33f46e584a5094e313c218857f04e228fa6e5c4f5192933f667e80011a8a100c0188dcb006212b49b4838d03ce332c67780db0f91372e29284a5094e0e346778da90afe119c688827109c1351627a84e518ed2d362c68b4d19fb00c49ab8db8969b149467e85cb00622d3425284a70afd2d362788c8b0b422d3267ec58d0b2a00c427884a9197a322c201935719de13b436f9412999f11f4261947b0a5a114a402c3ff08061e640208cfc9007514c20c841f00ea031401747e999ba11b466747c19a4e11b46fd47bf88d211bc69247bd8b1a14da3ddc4011a011ee627a84f100da161c1ef453989ea13c42798cb107463272271c6e125f910762de841c887709c405044398b5616f436f866d0daa10de31a93d680631514018439b87fe1f1a018c51d000213d4018839b086e15046dc840307ea33bc6cd807526c246cc8d28da9098e20143e587c50f861d243dd88171a8a34e429c843b0b421f8c688803f23c110de2a0839b000200c427a8db9086e138c3dc84391a72032c27188170ffa14e46cd8583291e360c3d6c24123ad14e6065851d26c236a46a280a089c7) (ReplayFast.packedGroup 6 0x734247444f871217bc26185370a062652226c74f083e0e8c1c683ad071213bc6658dad2b860e9c91181ff1aae34e46b382370a7a11346d4848509921b52226c4ef1996570c27884f308ba17a40768db3089a13143e586d50e9218c49a3862287cf150c00040318002150c00083e70bde1b2ca6985bf0b8600c429b441d8002151c2a583a51b710f9e3658ccd194d00c600c8799006216f46e583a307a10f66430885f07360e9c3659453089e123a1d3c4390daa1d3c31a83e10a6d0e961fa8d9a873b1af435d93ce8737149c29583ad220900066308000806313942814001883a0e6c018800109e632cc1ce83d907ce338437a838b0f3a0e8c1d2874f0b7a32dc2be8cb90c0e2f040868cef090d0e96279839d19661e741d189bf074a1bd41c583e70062000427781d1082e1eac90785f3074e2f0430391d128b10e9e3d5839d018213cc659879d074626fc37a838b074e03d408c802e8f5732cc1ce86f507ce1e741d18457000213cc2be8cb905aa181c5e0479d87360f641e88cb28deb00041cd841d07b20f9c670839d1c0200041cd841d07b20f9c670839d1a0232cc01884f3070e0e8c1d383a5137e10e429c84d50e9e05840ae85bd005e32dc01f92491b7d0f9e1ce8cb309e60f9c3ce839d073613cc37a479d873a10741cd803109e60e2c3d5839d196613cc1f343d9873a32cc20e839b006213cc1ec879d07ce0e1427987ab994a113c4db91048f3b13cc1cd839d19660f641e586f5994e32921f3c3a319490f661ec800100620e6c20e839d07ce0e1465983cb0832546420d86cb090e072c8bd839d0b7a13cc6778cb6890f13cc4358a510746113c88243d9800200c41cd924107b10f9e3cc80430f7e1f0426183d987b211b42338dee87b3349422f8d2087af158465b439d996615a42438cb3079613d4018839b083a13cc64c89a713560f9c1de84f10872382c22785370b020f646e38cdd1ba6012c1ce879d0f560f5c3dc83f51ab6163c6fe43d989ea00c4000839b090e32541ec92410fd10f6627a8c95000211b427a803109e632cc24383e707960ef488d924119c6345468c83f707b2012c37a839c9c1713540e183cb09190f9e27a83e7192911460ae802e87cf00c424384f51356269c2798c99196610741cd800108a215a49ba83e688a332cc24383cb09ea13cc64c839b27810f9e228844f098614dc1f3802f00861efc3e0448789ea10741cd8001192a121c670cdad08d2117c6d984c31b51121e27a89ab19660e6c1e88559134e00c42798c99083a33842278537090a121c681cc7709ea13bc0a19157037e290c4178433193d338627a800100620e6c20e8cb307a215642798c99075632544d389ab0872340426a81c302c20574247802f0c6232843038119176932ce1cd84f51966314c6708cd99a060efc1e28cd89a07371c1e08cdc99c3156427a8cb318a60edc009839b0062382a659c41d073600c4659838b19c2113c681897b28a6441424283ad0a6e0f843a781d1017a28bc88e8c6d0866312288ec4ef105d4416a298419083e0f840e595c90a6d340e018838d1a060e6c6d64ce189e63382659c4f3196633866318ce10ab20e6c01883b90026382e8a88d2c9c0f070c0e5944f09a932ce20e839b194e32cc3658ccd8d8a1044986848e996704ac1cd8ca7075a0e1c20e8031091e1b0c31a85390e9e0f8429b897b0736329c1d68031091e10741f08631070e15fc21b8995086209c44354539838a104c26a441d98c213c41cd841d09e632c427a8c9d194e14e46338c8b085e10c465e827114a5329e246848b03961b2c20f4c8d83d6142a63ad5af0a6d2956646843114a931861cd8838969b0e942e1841e947f0224674441d8736107441cc6e10bef07ac8a7441d947e13c42798cb11072121420e8c67073600c40008c8b085e32f42fb8ca7242a0e346d6846d1a2117de2788c6709de17dc5a6838d197e1b946594b4d89e2329c277849d199a1b7cae24a3f89e213cc6588839090a107427a8c9d073600c435e85bd0cc6536241cc4f1083a319c27a8c9d09e632c41cd8a3f083e1b2c41c4a3f89e213d464e80bd14a610c4645441d89e2329c27884f5193a14e41cd84f319620004645841d197a10cc52980bd083e1b2c97195470921107629c84f509e232742798cb10b7a464420c95b5039601e41f78cbf22f616542c686070d762f0c912869d06aa13b21cdc4f509e213cc1cd841d18ea32c464e8a3f08fa1064a8c85bd14a632f421a8b4c947f0e6c20e84f509e231d464e89c709e632c44e4803109de376c2408539075a319c630874f03a202f45298435197a029451f4d019a0236a2630c4f1083a31d41cd84f3196213d464e8ddb0a72319c2de8cbd086a294c6308001021a2f0c30384af197d376e20c841b0d9632d60e5849298eb0e6c65a8c751bb60f34700c41908361b146fbc1c509a9376e65a839b1bee10641cd8cb51bee54641c5841d006216f46ed844f28a6274443584331329376e2798ddb196d37de1e68c749bb713cca8c8dbf94a233be2198c8698eb32d41cd841d19de36fc2de838b0062376c6708dcb18e9376e1cd8cb5083a33bc6df85bd09e611f46318cb7085e321a6dfc4f30e9e106405e847d14a2318c2188c8699df32d41cd8cef0e9e07146cac66d09a933be65a839b083a33bc01885bd095e5362680c4671a21)))) (q (q (q (ReplayFast.packedGroup 6 0x17bc1eb83a70062105c0958c4e882f17c427795c306ce352c66285f317c90f661eb83a700620f6420e8417136e0f9ca2987c707c214dc31c84870f39105e000854307ae0f6420e83a7006213bc4db8416883b0e2c1c483870ce1105ea29839b220a10e429b83e10e9e074424886d487b30e9c0188c9687af0e9c0188c50874f13cc01883a709e2057465143a78952453c0dd81bd0baa0e9c942803109e2139462c43a7a29e06f43ce81bf07ae00c400084ef086210d41ec898f131a32042de8543074d0f661eb8431006213c463e43d78062000427884ef0952453c97e81bb037a06fc523854307b1057627292848063057401884f109e60f5c2728c85239a1e821ebd28502b90e962f685ef28e5057627884f3006232c41d28641000213bc33687a9082e13a43498c8707ae10740ae874f0832074405e85392b86482400b93b109571e648d8415d89e613c46588c87083a13a456680010d261ea433689bf1382514c32985ef17821354083815d09964cd491d91b087af00042a184f109e600c46588001074a19043d48417098e321c2748acd0d2619b41eb84cb24764eec1928c0709562f0419a8d82895713c42798cb107c219b44df89c1000218643d5853687af13c4279803119620f8400083a50c821ea420b8c8709d22b3433689bf1382041c5e086190a6e1eac1c6923d09560f5a3d5c4ef199651da265c0011a56100c671935b1a21105e27884f3196219b44df89c109de1a8420b854707c2321c3d58acd09be363c2659303180e0cd419887bb1781132e6c784f109e632c433685ef08ae132c3118325180e0cc43ddc75b186d1eae33686a10a8e056489b85ef254e14dca29819d037a06fcad5841e8f5313c42798cb10cda000434b8695082e321c2f4854b247a1e6e40284cf8f76380a20bcf3d0bde133a1d2c031000213c427784f3074a32c44e089bf28b2105c56687a91782041c3cd866d2b9a185430d86970f7a3cf495383e119861eaa3dec66d2b9a185430d869722be3cf40e383e10f57068c36a479b874a13cc0188417159a1ea45e0810728b213c4658800109de1e6c6648d0b254e1ef491987ab01e6079c88c8a5119a2034467547bd89e213cc6588beb2262358413c8c070f73058c33c83248f5718cc91981290be2508c0b18cbb232a10540ea479b86761e6a3d4c3a50062516430e80008f3730dc3b8c1e906f9105e1d2803109e651644df89c109e232c400084ef03be105a37ac79506e912ae27984332392294220bc1590cda573430d861d297e44dc27483e1254e068c0ce819b0daa1a5491e8770874b473401884f3074a560c64484e518c90e9601884f109e61e6a018c4f1006206f40e580bd074a105c255914f094a129c52a8c6a895713c45298cbf0956319c21a8579197912ae31884ab22f5105e278800100620e9420b86f518ce0e8c0de84ad194e4c7c98546f5874a00c420b8001093a150c0e884ef000213c405e8a53086a32f42de95c30c8217fc35981ab0d5a188c324882d0f2a1d6c61d835b05f2113e09a8bec882f00c40de8830874b00c40de883100620e94243841708fe124420c84c307c218e4318863d03a213bc00095c30dea150c22746f5800217fc35981ab0d5a1bd429189d71252188c3ad896305f2192e1ad8b850c951bd61c480010f724412327c0011bf610046d68cf90a9648f220bc3a50062121c248841907c20e2431c81d109de0004ae180bd194e12b4000841725e113266248a2f086631b2248c6c3090a14e2243c0bd03a2072c27786d5090e0e1c1d683a30002105c2a18438890f124c2648418882f26544bd843110d50e9636580310396105c24980010bde0e2c2488415017a12a42df85c300020e942de841d28a62744219886a874b26549784031806212b41d2864f090e00c400086f508fa12043d4865f092a32448ca8bff09de06ac33691370daa2afc1b18367184a4f1c5f047a9800216f4a8884af00611bd6000841f0cbe1bd21d2c4870f3a00c400084ad071a04ac3d483a50836107c62785ef098611342f443a580020e34243803108fa12043d58411074a133c3498db88f5719b400084ef0e9e1eac36a8693038e13423d4c001071a121c336864f006213bc6e585bd083e332c3d447b9889a152c2f4c5e91b651eae27785e919961b542628db28c9f12a401845e987fe36e2243c031090e17a43a7841b095216fc00084f1138e150cabc45e98712121c01880010c9e116423e802b0bd2107a327c0310952193a3cec5c3075a107a37ac0010b7a5442327c031095e125400085ff09e206ac65f86f506c60d9c61d8bed05f2193a37ac001090e13c44e3812b189e107c1d6803109020e2427786d50b2a4bc2243c031090e00042f785f109e213bc254812b189e570c1b38d4b198a2fb42f9c2dd198d121e018874f083616f41d180010a3e55f2018c0010062121c36585f30bde47d22f9c6cb29a600042f985e98a86514a243c031000213bc3a7841f090e0e8c1d6854300020e342f484f124461bd428192fd25fe1a5c6968b290142550237ac4f11a5a319a2f9c4f10bee271a1c6c54b071917a61c480011b72151c2c68c74889b0e242a387bc8063000427780310e9e107c1c483e107460eb41f3838d089a36e424385370bd217746e545e98d26140a243d5c30bde121a226c03107ce113400044878bd6) (ReplayFast.packedGroup 6 0x386070836706ca2bdc1f88d811a6e105c1668dbd270e00dc669441786ce0d9469b8b8304fb0a7c6b940e186ce0d9457b83f11b0203846b2827d1ae50386070836506ce4d3414882c71b4e03a4687427d9a6e00141b2836701ce0a7c6878b83059a36f429f93a104f90fc669b8241046636dc9448d5487cf0d94901933f1b320ff4676438195fa2c5c17c8b3c83f716142d341d39a8636d40fd81d31b9107ee27d84fd079633f20e9c1d32852375c6f3840903f613dc27e8b4083a7337c67f81d31c1214fc1c08dd703f600ec10287470e260fc46ae93f71c0a1fd46f3438183a6382429f8cff00d20e0420b803b03f607d4102873f0e8e36d4377870907ce34a42a2841d0c1e01720e9c41719fe074ca1f8dd707ee379a0e9ccff0d8e07240e98dd707e235740338db5242637cc1c1844d01c20f9c07684cb1a51074e67f81fb070201a46da844d07ce074a265cd6b00865064165811d069a0c9a226c03b03f607d437b8711012610760688de683a7152c67f81d3038213f4694804322a20f2c6f380df1b92034420489f0882f01246a641fb9b6a07ec2a58417077a10748b08cfe883b07ec121823f0839105e0fd84171c0a090c67f844d1b9201042a5849187964542226c1fb082e38141208d91048633fc66f80410a7a11346948191059a04740798d6b270a35ea226ccdf0096499c6bd441783f6505467f823f284107ee70481fb1aba08dc11982351c0a364467f841705360b0c1568d29230e35aa20bcd4d1aba13e49b38dd70b0e0e0470484170a7e07d46da8cdf006e081c39f85190a9a132a0fdce0907e2375c24881fb19fe01a4161803d07ce14fc0fa937707e2375c1c086ef1a9a012466f41fb9c12124416183e7089a0fc46eb8381082e14fc0398db5099e35ac27781fb0a9a132c6a644ef858600f429f9376899f01cc161803d07e2375c1c084170a7e07d4189822f0b0214946a684cb0a324dda265c4fb09fa154c6e483cb0765124624884c98b1e12fe2a085dd0b5512462268d291c0a090c67f848580e6114601f81910145113636386bf0d3d1076a108e0487cf03a407383e6882f17942f183e79ad6502c6f943d98d261a5477243d789b62eaa1d4c4db259e498c41943a7815a1ce21cdc4bf05cf1f843e8403186d2171436a400189e613c427a803100020b9caeb839b00020b9c25984a90062200a1cdc4e500010b9e41c8000836713948af40018062000427a84f109e6327464c89a713560b9c0d983ab079a04ac1d3848f0bd618c495c839b06e604648f7439b89ea00c400083e7073606cc2798c9905ce0ea41e683cb158a04ac1d3848f0bd618c495c875b185a269c4d584f1193a10e426a84d12446300c34b8c010662360a1d3c4f309ea00c464c800107ce06cc17383a9079a04ac4d589a70bde12146818536874b12b48fa437382c211420d9c2e709e613d40188c9918a60dcc6968481092a0e6c1f384f1193a00042ff86b3035606cc356865f0ab232842bf864924b209bc4118be3185a1da417c952d28ea0cacaa282770f710dce01882e707ce454400993e685cf13d401883a518a6336427a803100020e6c1d383e709e6326425786230eb630b4650849509e232742ff86b3035606cc356864910461da41eb8373065655140b1920d296209dc1738be287af00c427a84f319320be464d43a789ea13cc64c85ef0bd64ac21d2c03107ce0e9c1d283ad8f32010c0a043a589e613d41d243a7806213d42798c99095a0f421d2c4ad19310e6e01884f509e23274274839a873b04ac8b9439b87360f9c88d8001073648ec27a803118ee0f9c1d3879a8737000401884f509e232741d2815907ce26ac4d384f3193213bc1ce8c770bd20e6c31c8695033e06fc0f08a430866327c2dc86df27a10e9e34a81a0873b000401884f509e232741d2815907ce13d401889ab134e13c464e800118ee17a4520839b0a4a46cc6cd439b88721134269403187ce0e9c01886bb075a534c1ce841d082e0f6435e839b07ae372c29b83e10e9e02f4227d45f09910f5e36f8030875b0eb4279841d137e270420b83d900621af464386df196e10cc2178a5118c602f492b43ad883a13cc01880010a8e152c64386890bd10e9e018841d0d7a13cc2278c87074e11f420f80bd0dbe517c2568c48874f1074227800100621aec35c86bd07b2105c2798c87132a265c1eb83a707c20eb4978444f800200c43448031000214e40188417178a00042a5923d100a1a1c267441780621b8427884f31962113c2788031082e124417c86e31875124620e8417006213c43718c3b000217fc35981ab0d5a192a20bc0310dc200c436086bd0d72000427884ef22c632fa1ecc0310dc20f6400085ef00621aec27884f3196247d41ec84f100621aec35e80010bde13cc6588491074d0f6600085ef00621af435c86bb09e60f5c1ec84d128e6070c20e84cb082e123c3278ca5159a137c6f884611a4e48ec6d94417899600c435c86bd000217bc1ec84d1038a107c20b85398d0e17a2265c41d00621ae435e80010bde0f6426881c3038a107c35d84f3190e123c248c3a30cba1b7c243c51f2b2d10763708030882f0f241c643d980621a2400043d7883214e43a743a7996a107a018c00100620e9c1eb83d90a3e17b42f785eb082e376c1d18c971c0e14e4247874f0b7a55f220bc00107b2)) (q (ReplayFast.packedGroup 6 0x32c586d19d04e92c06016801b25ae047257cc2f505f62484ad9898695af16d42d988ef131a262a4b2c6c30d72198a2a9c5532a6d2586361869c92bb09bc4294959805214bc11692a490a7214c4b24951870e0e24a8c485390a61b844ac895109664bf24acc8c112c2214c4ac838707120ef4a8c895d07aa2b5a429c64f10a609d257bc38907163652429c96515b2214c4ae4a478256291a56dd4d523612b661c3838910612b5e1c283892a124342460c4e51115193e13288c08c97193c3254acd86a6169a52ac5ab2361291e1c3838b095212324bcc389071624d465d8978925724ac97b89c0924b4bdc4924a41a5ba026a4b4c9d90dae2752460c2631181221644292f71135222e1c4838b27b91fce21389aa8f67492c3d987f290a7214c4ac84271115230613388c091172564429802900360e248d387eb111602744b080892a712306429898d12ba25a421688c0917712cc9fa44e789ce22ea460c95912d214842978385118216ac2d090e093e30484221847893af0e1c1c5812b095a12324dfc4b32a7526362e383870712031c21049558716127424b89d90f3a2702493c65f257122ee0ac92728f8f1484297838507121f1c4c748b7a34e26e2418c5bd083120b60ef81170339208e49392f713652016133822c900749f4ac5819a82f705ec16c47f983be4bd23f4c1df29951f8684e8fdd056242e23ebc7d7057e192a3ebc7d71e4a0aa478b47d7854e0b047d147d18d1a1a0436a47c78b5603f210dcf3b043507be0f795808b1316242c586d48f8317bc22c47bf80ee01e42cd43e581820f923dec6150c3614da3ddc6e327891ee6840845f21111eae7b784691ed51ea62018eb28f4f01a404940bd817a02dc1f647a188c24c921f2c3e50e9d1e760958631095e123a3cdc4332639086e10d8fce8ee3130c511476983d21d42358c4030d62412a39bd4bb13d913162ca84c507dd1bde03f859904591ace26295888d631ac420193631e7d1ac635880172bb11ac635984030d623e7482e80e90f4e0adc81f46b18dee1ac420183fd0e6d1bde201840520c11ace35883fd080a1bdc3b484030d66152c832846720b91da69a990590ca6419a37bc6b108060ff420284610dee418439bc65320ad1bde201905c8d63147c35884030d674d5c82f46b1820219c624a81408ca7130c22c464f855a0afc1618f388c97192c15582bd2091192e7af82a51e85192625b81408c1f119423c45f383d6449a2f6c4990ca117a60ee833d010e56522eac627093619422e2c33124550ebe2de83af083d169e37487708a9b08a4060937c841f4ce415287530e7e45d20fbc76503ee179407385190dde083ca21453989f64a82277d2990531133e26f91e4899710b4a89430d812233a20d4c14b0619036629f93e081ab03540d480d8889b1b5c3c78791104a203c3588650883b070c1924417815e564a1f8c0c72b8a4ef21f3c22900ee53ca1b6c1d924fd083629e820c86b339f47a3427f84fe3be2172c95912aa00ba142c40107fe3bda076c0ed2ba109fe87b840321c509f62b385730a6d09ee75682331d8909461228ea0849f288c98f82d084373cec82882ab1edd085686e84031de5083601d824319a9082e292851d0afd053e0fe826082170a1417640e1aada40b47e682351ded003669b80e1029e0034085939500760854687820b1aca4e0c16184ce8417352c1b382ab041a082c57042159a6e042c01d9395029e00340708d4b06ca0d9c9458d65041a082c13e8ae0841707dc13d8279041622cc9b5420d86ce0da456a827915ad042e0a7800d01c20d941b18ced021629fc99f8d651aaa0c1499e8d80829f038469b86c1037e0d9c1b483f1082e3604676933f083a355411b82191b6e1a642848b5e801b0a6c0708d371996352c1ac836706d20d8c1068d6509962b5c57c800d19da29fc99f81011aaa0c14184824f1b020b340c88dbd14c214fc2f281db040605c439f87290eca1bf4075827e801b0a6c69b803b04020da41068d650536038469b83650e7e1d2c226800d029e03ac07380ed1a1e08546aa9289045636dc2c083e7248d08566d3836306ce132c57c88b706d22b5c1068d6501c234dc6658d4b06b20c141858251049e086c6c082cd1ae636f429f821505ca154c6c99329092a11f458084790fae1f4c39b836d0ff1113669b803b272a0d9c26588b7053611346a544cba56a083614d80e11a6e352c0fb836506ce0da41b1934d0216369c01d83830996343c163938d059635cc6c085e10a5a36f4115853f0402355439f8745100e13bc29c820d15b514e617c860a89df0d9c1b18af90662045c53044cb86ce0d949a68da7070634dc085803b272a0a6c2658d4a899f0d9c1b2934d1b4e0e0c69b8d4b021600ec9ca84cb81d21136abf8cd281c334dc6a581f706ca0d9c1b480e1089a343c53f803d272a105c56c88bb0416132c14d82010e7e1bbc07380e91aca4d346d344cb889a29fc20b8d0f1a6e0d9457182ab275911360708d3706ca0d9c20e844d25162b8c13e8d64889b34dc226803b272a352c070836906ca107456c820b06c62c1c45d81f70d820d9c367829b04021cfc3778d7305ba0be46b28b13269a0b2c3318da7161a12bc2218b0e889b4d3c070441d9a96105c0858db11ac903861b2836715ee105c0858a7f01c2359220bcd370106090c9ce92891b6d) (ReplayFast.packedGroup 6 0x14cc290852f0a52236a3b0c34d29a91bd6445827306ba251426c87950ec209cc1ae888b128a136421f89410dea168445e46f587121bd48864761870a0e2c87346f5870e0e241c583d51bb624f2379c6c30d3d09ce45b84e704e626ec36b838b07120d7449f8cbb11321bd437984ed29aa1f1a37ac38b071232ec4da834710a60c3446846f38dc209cc1ae893f0cde148429786f30b561a82379c6e104e60d7449f866f0a4214bc37985ab0d391bce1c283890d262b6a139c8d109ce09cc36c838b07120d7449f8cbb136a00a4297830d11322014952430d829a137419e830c84e70d7449f838b071232ec4da885304e6218448486f31132022456c899f07aa109c77f46f38c9e256235bc2f906b116de0f5875087af012ca57435d8b6e0f5c1ae888b09ae2bdc0a388c10a661484297852904e209b44b48853066233a44cb809111b516de1ae838b226e230445143d786ba0e2c89b88c107ae228a252c3bd28dd102e379805e87af0d7446083d7132d0f663f9886e87af0d7446084e707ae1b644ae896887af0f5c429833106ba222c26b8af7028e230443785330a4214bc2948b0111b50f5e1eb802906ba006c1c59137013a23042738533005a14843ad8623023a21bc3ad8e9b12290f5e1ae88c113710d7635b86e1250a1adc8d383d902a2199c27384d707ae0d744cd889315b2262c20588ef11920cdc10c87610621102e8d388930c9e09ac36c833110b62c04464435d87ae135c35b83d90cce13c41ae84e7070e0e241c584a5131a193c36c85b7135e291c1ea9275138655a43d2862721f2440420587fa8b6f139c252864f0db226343cb84d70d6e469c1ec8029070a006c1c4826b013a46c434c86930b6e225c423887b084e02bc95445b789ce193c36c81db0662219c3c98374894b0f5c26b86b7234e0f6425288ff10fe2b6447992750fca1ccc4118853299a22ba252c3d709ae1adc8d383d906ba139c1c28389094a229c4428ad9112e16dc41a86d90fee214a252c79707ae135c35b83d90dc2139c411885303b60cc42528ad9148e1bd44d0929f08464adc4ba46f58db220cc37a87e4894b214c19886d902a20d741c3838911364bf4a8c89af0b6e4a7c41a84230c4e260425289c29137214c51f88729047469c1c283890fef53548d8869923c51e5e1eb84d70d6e469c1ec866709e20d7427389bb131e22643fb8ad9133e49d43f287a50e661e5c47b85b7253e1fec21386d9180221823cbc64f299a23421ebc4d70d6e469c1ec84e7070e0e2436b83d70fee1e5c2d685b30832267a3fbc4e7070e0e2c4114797931e199c278835d00520e1400d838707121fec3fb88350f4a20244cf925d131a546447b8861013a1e5c3cd43d789ce1b5c26b86b7234e0f6433384f106ba0e1c1c4838b07ae224c44288ab0ff620d43d288971066376c44d48ab870e0e242d685b30832225a1ebc5cb0d6e469c1ec84e70a4214bc1c2838929aa295433384f106ba0f5c36b838707162b5c3fd86270c5224944c848678662199c1c2886687af1e9449083d690cf1cc43d2923107ae119c85a43d98d6e00a41c2801b0712469c4c983d9014646c21ecc3d90f2b148429785aa87b326d435b84e711ae2b644d18385070e0e248d3889f02960cdc4c994d509be02448d883d91dfa181c488879506a21a6442993130db22c044334795870a3b7a35bc9c90d6e265c49584e70db226e426c85330a4214bc2948ad9135649d445587e50b6e1e5447d88db2b7e2eaa495c99713721364327885311f62b644d5929f17da2faa43bc43f2935208e313862910451ade43b899713aa25a41ae84e7139213c4333892b136621bc35b8433101e567a43bc99712a226ac4b48877139222ae1ae84e7125654d44dc48778b662752273c9d9133a139c46089cc89cf2774273930f15b226c44de838507120e2c1ea90d121a6542c21f89c489cf277456c89b110ee109c014838500360e2486883d5139a139c455809d18c127760148385003627744ce91a71156314c43b809d086631860448eee98a723044e6899d13ba0e141c383892a3226c421283d521a1271625289c498a30e241c5910a989f0d1c9054c078dae5642600c27310a52fb656c87f292570e1c1c586270c5224aa442c3870716189c314888492ab0c8419181b90d720df242bc95510ad2fae139886e8f6b1ed49054bc588c2439a5c1c45d1ecd2c3e65d894892e71b6c2e9495592e612541c2838712aa0f444be495592aa26e24d9c5b30b6a26ac4c688fa92e71254a9d8972930f0d1c2d34973936625cc24b849b170525ce4b984992b06261a4d9c495161e26ca5d5c26b10dd26ce4e089b3092a54ec4ba849d2b0627125c1d58313792ca67d7901d046a3b7239cc0890e712c3e1c3838b27812c060438ce895f3090c7dd493584863b62490c8c1148e44aa484c01b0052027a475d041055a428a42bc385070e51ac42b441d85060bbc17686c30839215e1c2885721060e14a9d802d004600a4297801b1212193c42988eb118a08b48158219126a0d0c8f1897c92130e147e4953b005a008c014801b118a0e1473f83872196012ca9d9309028243c408b82cd296a223a42bd53b070a24247e4892110ae0e1457c908292430e144848533005a248414a904d055609e47b48b011269215ea9d864f10a609bc1368b0f10ad2c4e0c8809a961f))) (q (q (ReplayFast.packedGroup 6 0x21ac25581e50fee10b44d348859f3a3ea41508f2090ff2144427833110892056aa8881527fd21f60ff81fd28fd21ee4e388a109b626da43bc14d19d10e260ee86db071121ce4398879066222e2439c32f067a221a191c1dd2aa9053e0ff81fd06420c8c0e286c5029d216e2158435135912ae0f2885b04ce09943fb84aa90df148c00c84e50f3203f2255c5310a4616acae3802707da00642554867884a10cc42e485b83ca09940f2885b2b8e099c42c87f7131225b421588618a4614c40fe85ab2a96231a42dc1e5117654a442d82671331216e291853103fa00642e587990b56038446347f7818e171c0a742e785ce20ca3d9c3d50f651ce6278814d03b21ce20f2c1e50fed1fee90494728fef1fec42d827511f223f44768861084a552447841e591f21b843fb81e52ab12186456885b0a62148c2d5886090b7216c13895c690b7216c47c87f70d324b1a42dc8ad0a4607f400c885b22a20382430c1fd2a95216e95b88f88fef1fec3fb93ab0fee148c298885784e216aa429d5571dc11fde3fb885703fa22b4ae38ee68fef1fdc13888fc8fef215c45681fd1dce214c041887d0ff623a436d81ff0a623e6c47387f70b99215e45687fb11d20cbc19c88e70fe6238a429d1a711f1211e336869e900b07fc40248358a6a148ca1c4805822e0b3a3fdc1ff0ff6383447247fb908e20d42d387fb11ce09e440281ff004e07f400c88ad04da214c7d18f830d2a3e8411e8a411d3d214e456880503fe009c0fe801910a60adc42d88570d2a4b74807809b046a3b4242dc8ad03fe009c0fe823704863cbc75a92dd24d1215e0ff802703fa3d04806823527f23b3a429c1ff03fa41148048695046e410a41ac835100a1fec47381ff03fa24043ad88e304f20bdc822903b20123e5434a9043046e22b241ac835108f1d6c47148358ff6239c19a8834900b201441ad2dd10f9208e0ff8f37055a3c62402c8051202059c3fd88e703fe009c0fe80190eb6238c70688e5115a0bdc13c8f95201208d4764826d013520162ff81ff100a238c41182c3055e0aec7ca48238bfe201447181670ff6239c0ff802b00320474ad988e504f23c5c15c8f36900b07fc1a882d08ff707fc0fe834712a90f660b183d88fef23d426f88ec8fe707fc0fe834b1f951f1e2e082608f2f006ca7e479586a6477a3b0c325064219762cb942c8caf195c32e86d48c9f01d493445338a6651aa2afc01b0ce619dc2af45338a6639dc1df8e7a8a670f0c1e290c68a5f117c873452988d21174875452183b6076451043d983fe07f433c832887171b6ca014389a00255521c3cfab214208dc80b4385843209e480440299632399a011c62b10ed006e327801b10de09c41c289d48037193c4cb80cb004615e400d8029013e1d821c2c3870c9e032c2e58521005214bc1c2801b0712265c04f8a54870f1e5c327838b070e21ba1c5c64f0a661484297852911b60f643cb8023071621bc4d9879d1382099447d87950b3a554c4a8881313561edc8ec479584ca00a4297822d070a09221ecc85304da1e541ec864f10dd1e564ae864f13a90f664ae88530c9e09b43cb843507b1193eac1802287b3214c32783d90f291e5e011879710ae12d44be47978afa008a1c3c387071210a4a8c89aa8f2b14cc290852f0a52252443788fb11b627541b692dd11451dd63ba87408e5b1b1434f46f58c660bca273c72902e112961a281e287b3008c42986e90c9e00a4297866f068e0df40dc822d064d0e6614182ec86bb181c17d90d484d707a46274023804609aa139c34704e9008e5238023070a0e1c1c5899104e60d744c589bf12de0e64864435d80462b6425289bf12dd09ce011898f2252008c1ae8389071624e465d899284d7008c4cb409d8d7a4732016c3c11d05008e37a872d15b20d741c4838b013a008c4a48cbb09da4a941ec80290a5e09ac11640238e5a469c014838500360e2401180a321ad008e1c38389070a1e54862838b21a61cb48d3809d0dea09cc1ae84e7005a008c014801b0d2643642338f63023a4adc3ad88531cf21b641e088c512f20c3444747958e5a230404e86f515b209cc1c2838707160fdc3fb8eeb1de210244d1843f148e268204ec7950e5a1bd4014838500360e248fb8797234e4c4c04e8ef48f2f1bd43968ad929fe222c13989c9135631444eb89c08f2b09cc26b84d90f2e222c4e4472d8e5a0e141c490d08e5b1e5446087950f8e13ac3fb87f307aa227c39688d68fef13aca6a47f38dea2b642758897119a1cb6048872c8f8f4b1c37a47978dea135c963479586ba0e241c58b0f0dea2b643ca464d8c520be4326479593920f544d546f58dea27548d386f507160e241ae894d1976272c3ca89af07aa27541c28a472ad2434a3cac6f507160e241ae894d197625444538029070a006c1c5809d10e602243ca95691de11e561c383890716376a37ac6f50ec31484297838507122952396c3851ddd1bd6014801b013e1bd43b0869306ba00a4297838707125464a6a94bf0f2a0e244a2893d117a168439647618052006c051835d04e61bd4484838707125464014852f297e064c3b0879596b64a923b0c945127a0e241c583d5084a44247b9846722011bd6290852f0b561bd4337888b070a0e2407e87610d421b844e486f50cde0e141c480fd0ec21a84370827309b21e542d090f28f2b) (ReplayFast.packedGroup 6 0x1d74a5f877d24be257a1eac9d1016b02d443891a7114a07644d6808f029e093446e8087251e1c5c8dd9297043209cc4a540b5a34e07f40138019013602d4aa5853107da1ce205ac0270032026c375808f029e07fc01580210a6207f42ce86830d320fb428488270fd6075c0dc832909560f544c4885911220b9449b80b5010e4b621eac14f07aa211442e884f2ade21421eac08f0656053c0fe808b1d7e086449d893107aa250a255c14f06c2212443c88c711aa02b42554739804e006404d814f06c2212443c88c7015a21bc46a84ab89561ce24b7c08f03fe52dc5d0496986a6023a4aec05128c12516043828e881b25140cd43d5815e0774045928707aa035c355840d0e2d25660ef921d033125567e082af1f2d2546062802e8c6b025c04c8908882316342a48559079645440098015076e0ee41f78411086e10e42ed86d50dba15fa248c54500821242245c48b250218d414a494d8cda1a72038c07129dd25261588202905f14dc417857e8f7b4dec3d1455b8ab656aa173c2e70045006e00d87bc84fb006c13e4439803610e221bc01b086d0dce00d8372928b006c9564941803656122b2c01b0ac924fe00d92e48c5f006c31743b580360ed22b6c01b0ad924f600d92908103006c0404939803644ea499c01b25f124ae00d94e49253006ca29492580365192491c01b2601248600d925a9233006c8cf4915803648022dcc01b0b71244600d91d08347006c0d140a580360292484c01b2271240600d913c805f006c0174537803614da47fc1ff1c1a246a47ec4cb116923ee1a3891891f304740a0452f88d214ba47bc5b512e51f5e19587d68bab1b5c2ea48f5a23e573a479c0c300a523c62a1957c851b14d414643af818a0eba477c4b30be5036601d80d891db049c8ab48e98dd2293a085c12d0215239e03992ca87cb16fc1f248e580023472471c0011b45237e0008cda91af00046f248d3800235a2468c0011af123360008d589193000469f48c5800233d2460c0011bd122be0008dcc913f00046ef4897800237b243fc0011b8521ce0008de090af006c126814f24690b1617b82c4900b4b8c3cf47a585f63f4a146c63705191c362f793b689d7137cab14395818a549a1bec1db29d10cc636c948c865b053c48282191161023e0a7837d066208641ca832d011e07f48d3827110d62654ae3808b1d710e56198808f234e0cb427581fd029e0df410c90251f0e07fc8058feb09960e5406585230a6216ac813853d1c8e4084024941d07fe227c8c744eb86fa0cb40a7852303fa00643cc84eb0432407a275c08f09d62362285c15124e10df60ff81fd1f96023c8d38946865b023c0ff81fd1f96469c198832d065e251a196c32d011e469c4b1432d84da0cb2198c08f234e2362196c37d0a160cbc19683311161142e285837d117e0ccc198890686fb07fc0fe8fcb0a1624c4198837c8a1709bc1ca44c18866022c2d08720872b023c96e88ac86fb241419c88b886632014047c33103fe07f47e5808f110e053c43c8219115d0cc60ff81fd1f96023c4608873111107b601580190239023e19881ff03fa3f2c0a7802700320df4047884910fe213c04d821911563ae2047c37d066207b40ff81fd1f960e5445f887303b607fc0fe8fcb1172052c463814f0a4614c413885ab11ba233436d922711aa1e4c33384dd0f4a13046749275011e0fdc38691ae872b55641be81ff03fa3f2c2918531072a24c443988571dcd0e560fe9541029e148c2988219066e215c813437d86d609b419881ff03fa3f2c0a7802700322124427809b06f90cc60f691e30662032c0ff81fd1f96009c00c809b0a1622e40438ee7072a3b7a285c8c911a2231419881ed11ae0534278814f03b202b40ff81fd1f960d8425586fd036e225c3c587630f0622d4ad0836f23361aac16e8550895707fc08f84ab0246234c0f584a90a15235e06580270032026c46b48d1918a032c0f680270032026c37088d111ae057446a48d783b2053c05681fd010e550496c48d18dc207fc0fe8fcb02ba250a44bc14f015a0d840ff86fd036e1e2c3b195a10d561b6412a9233112e253a258c6e10a6a00ac28185090962129c0dc89772412457a466c6e1252523260a780cb0fed231606581ff03fa3f2c498814f004e006404d88bf06fb08641be4331918223141988337117d23160ff81fd1f96230443989309183478c0f648bd9262052c44441ed91b207b40ff81fd1f96053c45bc219128d07b60f688d8915b053c3fbc24d04e907b60ff81fd1f96251c0fe81ed066e07fc8058feb20220b74706892883db22b40ff81fd1f9622bc19787f703da2222457c1fd03fe402c7f5901105ba383444148ad804e006404d88ad11420df60ff81fd066e402c75c808710a20df442682790eb6212a456c019004e026c0ff81fd1f9621cc75c88a1010e22ae0488858914f15ec49948a39232226c4a7489f84f2248a44dc1ff246522660008d8a912f086446f437d83fe0bbc17686bb03760df2449c887010e213a445c1e924151fde3fb888b11720cfc443488b86660cd443c47f79162241419b8880899707fc70640638256018a255c2ed1169079624a8142829f12ac0f287f7134e099c4e8826304ca258c435888b11b2132c195832f029e251a265c1dd0b6607f420b9521099520b61aa882c911f57041ab488b8956)) (q (ReplayFast.packedGroup 6 0x15ec446402b805607fc05a826f0af2032447f82fb1c1a24ba064c2db05ee12aa05ac02b04de00ac064808f0656053c05a8849117e02b40ee836f0f1e1e4c412871f01ae034c29a85230a6214ac2bc857b11c2230c1e2833111f902d605a808f069a053c05a91a7116e06940a840c983e202d401581a5048e09e404781ff174225bc0ca80c884f3020c0fe88d92a96034401442478bba00aa0f8c0b5234e21aa064c0d11c4102d614d808f005609bc1ab8531004e02d41ec81fd03fe57040e285bd019107b67508edd055a3b22015c08f115a0d4c047824700560694013801901360d1c13c81ed1172224c0f88ea084f307fc0fe9045165222d413c88b883db054414d814f03fe086445a827903da41147ca827385863cda123c2db005609cc0d2814f0a6a07fc29185310a5607f444d88e102a20bbc17682190d86070c19488a2805709cc29a81ff0a4614c429581fd048e0b6c91982ef05da276c36181c30652228c47095c70055091e13981a5029e07fc0fe82e507a6091c46e831112590f4e0a7853503fe148c298852b03fa24bc470831184f208641e982b91f05091e0a7824d04ea0b9414d808f004e00641a9809b0056023c1a98247096a07b40a042478a6a148c298852b11b500ae01581a5011e0cac0a782190622476c1e9859d0eba0ae412344ab925e0bd44b542e58956053c047824d05ca09d2258c6310cc512ae0a7824d011e09d41a98523004e14c400c809b0b560c460ff81fd06220ae41518e9f08ff3e0c11e8fa0862306941e98311046a0f5611e8fe4862306940ff83d51da109ce01581ff04e60bec17b88ff11fa11fc15c82a305763c5c18884cb12d23a7c043888288ff09cc17b82fb11fe23f404781a5029e0f4c10c84cb11f50f560d282a1053e3c941888eae87a707fc0fe900f053e3e4a188c08f004e006458942738622181c13988ce86230694139814f049a07fc822827503fe383404788b504f20b961a388b884e7069404781ff004e07f400c8273208a3ebc59482ab013606447a84273829e0694047824d04ea054410c8027003207c44b4809b1d420d1c44941f1834a054404781ff004e006411a82ad05863b24589882282a307fc0fe900925b63e12015c08f0656053c1b081ff03fa21c42da802b10ea1b5c0f8886509e209cc42682ef05da189436181c30652213c333815110924bec941427383e22194438802b10ea1b5c0a785b5011e0cac1268629280209cc42741f1805621d41ec884f034a053c0ff81fd1c1a213417b8279208a40247f68f950c0a08649b68e4e8057069414d802b00320b940f88965028204740a0808f0a6a00ac0ef8195236a1fea172c86505ca07c444d884d034a023c195896510fa15f4427885525361dfc3e981df236a217c431849700450b9614d802b003223e40f8c4b510d5069614d85350a46188c2bc829b0a4614d4311857d034a148c00c9151011e1a5434b95c7107621820d2c08f03e2053c12681a50d2e09d414d808f005600641a98827023a19245db41f18af2069614d85350a46188a064c3ef0e9d02d605a81f1034a0324172831104de258a188d2b70622109c215896c86232624218897085cb216c4bf8967177e27420d2c1f1019202d40d289ad084e26620d2c1a503e202d48d38310834b06940f880b503fa07fc1b5829b011e0d5cae081b90dbe0b94188c995084e269a172c29b011e07fc291801903da14243cc8697043506960f880b5034a2434213890a834b0c440a781f1015a02d4047802700321fcc1aa809b034a22544ad893b11960764043821925b2009c29881fd07da26241fa8ebc834b009c00c81f1016a00ac0108427118e24dc17281f1016a10ac0ee808f0656053c0d282190d4e1b6494b875d0efa4a0c974814b113a228445484e509610c460f880c9016a0c4413789ac862310ac188826f13a10c4613786ed239a25fa0f8c85d019221c405a8859084621ac95b8854834b023c195814f043246f41ba40c9816a219c42c842d131102d60a781a5016a032412685cb2a3e023c1958535005607c41b18353068e1b8c450889510f2221c27b850b0432227494e866d09ca0f4c36a944b099a11fc90441f1829e07c405a41a5819202d4047814f108a21744358353069a12ac42788490432069494e86650cce0f4c926886483e3172c3fb40c9829e093405a85cb2a3e009c01080c907aa1ce442e886b109e21240a584f7029e16d4047832b04324a7494b86e107a61d748dd877d0f16202418885c50d4e199433388510ba221941b181f10b3a139426686d528961a6c23f870c8e7302d41ea8739004e059c00c809b03b2053c05687eb01ae1c5c38c91bb0e561d5c8ed886f117e0864498486f8b96023c291853106a20cb443785ab10f622e426788ce90f7023c19581ff03fa16841258ecf053e550a437c14f118e086449b47eb810e1baa39cc14f015a023c19586db26362514375c089118d0f5605a85cb011e053c1268272816b1ce437583d5016a053c047832b11b2251c450808707b2076494789c70e320534395887b02ed1bae3758739816a21aa375c3d5016a053c4d388d9114208640ec8087252e49e494743d58dd609bc1ea46eb816a023c0a784ab134e0d344a388d904324a7494b83d30eba52fc3be92e9138d12ae047832b029e256c1a68931117e086494e929707a6) (q (ReplayFast.packedGroup 6 0x25741db4093801e001404940bd80c2480c37b859900fe07f402091a528fa521c07880bd2606058c0f0915b25d503be28983da80c305b40308cd7247e486a030c06102da486c0e4923f03e6365a030c06103a613dc27c84ed01de501c90d40ef82da03bc0e08037053a370429f82070e8e1c240e491811b2d03be0e081e5243603bc6d784f909ee01840e9921b07e213b41e981c103ca03bc34b81cf09fa197ca9792b90a5a0fa48d883d887e3018434981d287b3484c01b84f70d9a072432f94db077a36146dd8d9d1b2e36942c182410812012c286918081df5044021940d26b603bc14e8dff1baa33ec1068de28383073c0e081432862341491f8d3a87a701840e984f709f250ca1d0c499178107960e781c103c90dbe2b48536865b149c31142a5806e4e8a14ec16d053a0a946bf8d330586342491f8d7485cb009411742a5a4360a741528d5f039e1b341799130854b0a7417282a51a650c461e182de85cb0b9414e8d33055a01840e98697053a35fa172cd71053b01840e9829d05ca1a5c1888d4705763412188c2b7057234ba14ec6cd039e0bcc14e816d247e34ec15c8dc0853b01840e991310d2e358c698829d1a690c3e16e855283f708dc0fd42e585ca0c3c68482b11a190c3e15b82bd1ae10b966998d05056634d2076c2dd01d90b8e2ac83ba85bf11d413c9373265507ce0f98da484f311d41d041f38782335a0e4c4fb09fa0f3467e41b78a7e0ab4a7141a5857e090410187450e86201c3ff86110a2e475a0b6c1cf0382050a030c06109ae06942bd84f709fa05b40e481c1100636920b6c27111e901860d292dd02da06dc27b8c8f184a1b6c27b8b3909fa31dc2d984f9191613ec64386cd022e4ff463f8baf087e0ce46c6834d17fe199c030925917c105b626b81c9038205b40cd81a482db06dc26b86c70d7e13dc27d84f909fa47040b681f31a361a6c64584bd2b32348a0f9c16d09ae07cc36386bf09f613e4acc869a83e705b40f9827909ae1b1c35f869a84f313e40db82df26b636aa0f9c4f909fa47040db84f71ba2119463f416d89f213f48e081b709ae1b1c35f84fb02da1a7c0d2835504f207cc8e194151a260b8c16f8ddd058634f2171cdf90586350216fc4bd08ca31f20f9c1f31a5e34141568d0684f313dc5d741f3a88235bc1558d4683e314b428f85aa82db13e426b84fb038207242a386950b560674292852d275e53b422d91cf09ae07040e4819d09f213f48e081b703e207cc68b8d871b8a05b455e41f384f210240f94279836e13dc27e8c7683e7347c26b81c1039206740db84f709f2322c55f84bd02da36320f8c1c909ae07040ce81b709ee346c6c4816d157d06de0db81f107e636940f981b703e20fec1f9941519ed06de9fb81b683e336740f88dcf08025054679425580264eca0f9c1b703e307c41ff83f91b9d07c66ec83f31bd506de27c84fd238250346dd840519e1069627b84f9034a2b1c55f84d9159d069627b84f924ca13ac63f414786ca13dc370866f0ab504be2e384fd06d20fc2075c4e5248503267898235207102d630f86170a6d02ce0c6915c8137122c097848c805700ac047832b029e02d442583510fe60d54428884f108a21240ed814b01361e0c3c991d52505026e0a780c9016202cc05a802b1096023c1aa88450fe6213c0a5884904320d4442881db004e006404d8843065607fc0f981fd0e6203ac05a808f0056212c424835511562112075ce9d1d6a05c4080803d01ce55ec3778ec501a71cfc5ed40c9816a00ac425808f06aa21143f9884f02960d4442481a5029e086442881db06c207fc0fe80c9109a03ac7f38d5101a503ae0a7836103fa03ac0f881b681d707f46a482dd1aa5032605a802b1096023c1aa88450fe6213c0a583511092069442881db029e0d840ff916b05da218c08f84f3036d02d6015814f06c2023c0ff802703fa006405680b511620324483834706a60cb448288810136052c0ec8087034a3ad467281b71d6e047c16f82ed1205032606486db0db2245c2bc8a0a81930dac458808f065607fc0fe80c911020d5cae0814703722c0448984d7249d03268d38912816b00ac0a780ad011e0cac013801906a21fcc1aa809b019203ac43c888704320954ad0878b2376476c4528891250e10c405a4255811e0d5436c88a92b062282123c219015a1d8c3c9824681d700ac04783510fe60d5401380190136032412a814f015a0cac29a85230a6214ac07588b9029609e43b187830f2656841b786a70d561b64187825711c20b7444d88b484f31fcc45c814b011e0d441aa8255029e093413a85350a4614c429588db0dbe1bac398808f065605dc26b928481d700ac04783510fe60d540138019013603240a7824d010e03ac13c87930e3e521449b82750862229a13cc08f0656568436c89472b06253a075c0870056023c1a887f306aa009c00c809b019209540a780ad06560d840ff81fd0432052c96c8e9d1d6a3ac467281a50b3a14f4398871f036e05dc0b8883701d60b8c01a9327270e11ac7638ec101de55b2064c255029e02b41b081ff03fa032445e88891262021c10c81a519ca3ad475881b705c6047c176891a84ab07740ec8888848f095435595be83e30b7c1718fe8834b053c10c808f06561d8c3c1815184aa1abc94140d3836e0b8480440c9811e22c41a888be816b) (ReplayFast.packedGroup 6 0x17366128abf17fe173464849cba41e13524e4c2ed05e607fc452489391260bd45ee49c799222ebc17d8c24880342142008ed4938b13ec24749c381f607524cbc99720fd248e047892293832e745c68a0b22ee2a2a4dfc52d0b2e26f649681e08b3716e42cd49bba1ea48bc3554901920211f402949b9962a2cbc17d8ae6936f2cbc58a82f915f526d609584af028526ce1e0907a8a7314e40f046a18dbe1a82051c03f022e028a4d8c2d506960a624d7c07d07d526b604b8099005d26ae27c92b8934f2d0c595849d16a517b6337891a82371b1435041138226046c01743718c4e1b641b88b850bd923ee36188fa93472d0c5a984991691268608c8111005d267e2018ede933b12548da86a893370f047e14999a68608224cbc3bf20f519e698184570cf126562ad88ce932746c45914991a1be47dc77a498fa0ea3eac11f8ed8931b0cdc541498b865e0cf454e407180e2220a4c4c32f067a2a021f9c40107e63bb24c0cc8b18fe136c55f497fa05e08d47ec45cd8db21732038c071249125f61b281d492d725ac71e44ab807e12aa1ddc037260904f64bc83f1027a0eea4bcc05102560eea4b5c96b1c9925de8088fa5046e41da4bac9751c5a08ec7194975846e0904723427b9dce09ec11c823f1f2125ce7848fdb047e42da3fdcea90ff63b8a4b8cea704823b824b7c91103a9256e4ad8fd11fae0f0c71c496d85360d5a4b5c2331ce525a672483c52055259e922903492c740c411990b68b0f3e2c11d8fb680db161c03684092732505a4afd01b046641da4aece81078243324adce3b078a0efc71b49558b2e08aa4a7c94f048a08ec75f494f9dc208f4810431188be0c424a5c59703c11fe685f87f91fbd251e7eb911104863c124a1ce111c62090c733493b847e3b6a49bc24104863b4a49acfa91dae090c84d49339dbe0ff48544931aa8624c411e957292633a8411b8eb69257428449a8faa863304ac31f416d863624ac1b2855b12560c640b6492faa5e2362496c5570c7d24ae11582290a4a53aa48dc6df0d390b5e27c845b05ad21e62fc82d0909f21e442782b91eed246645282ee922f010cad249139c4e0f048678f6108ce4322488c07b2929243618982930a5a511a2cdc59b0a6d22c603d822e8ce7150c33f850a86530ca433988b092170464495490785f60bd454b490595522a0c17b8a8e9207163c34a862f0d1e198a341c5410d1e1a0c2854071807e01c247fc6cb0d7a198a31ec63d126519de339867704f923f62ac95c88c730d940f081e50c7123ee2cd843691f343bc74083c521c1238672c83c520fd237636188dc913b22741f3431b8b2e0c6a46ec59b1149236e07b88368cf319e4a4e48d989fa028a18dc31b0455235627d9208919f01841dc48cb89f2188c28d863e8ccb199407e48c383a20f9a455c685115522fe45281e0917b04341ab48b99f5e3e541578f18873b12b41ce413d895a04f204dd193013518e633985368a7314e431c853690b3216461f48b794260be451048b5943e293417c8a10916319dc29b48ad83d212aa07cc0f9241122ae34881e0915311b423590f4914f156c1db48a58c7618dc29b48a3845e14b414c48a18b2a078244ec31903a9226e341868f03c122568558e6b0782429a449cbcf05ee30723aec1bd03961d7409d448980a21222448c1df0331223633485369113024404589e0910f021c5504883826e04e40ea48818c7e174243ec0f123611d860398761045121ee6ca84ec833b187436e869c831f07140de819c830b063c0c281d490f3213c79048758d8a23c434f487183be1f22437d07905863d12435c62f07a5219e34384f890cb0aec7e0486381e600ba430c0dd01b6075242fc0a50d3521762d98b0890b7283c51982f91435216617b8bd290ab2c145708ae505f2282a426c84d13e9214601c8746812b04341e9403980721c9c3898094909f0adc15d8fdc909b2cac2158b40909714fc9f648498a7a14fc7be484598320be45ec48438b1e52f23d3c03b0f4d20de22d8294905f2e9c5da8429178d208e21c84d290070d942af81e08fef1fdc5d347fb84821fe611f8f0e8fef126c5e047f38fe60adc14f8f3e8fe73d2c155903e8fd73e3c755823d1fc51aa63548b2a8fa3198c316829489131224960478d9246037a3c1c1bd24ed1dfe1b3812903a91d8e9f98a228ebb044408c88568c97192c4aa8f1a8ceb0f8433a8df708411ce618991708ddf1b842728506827f07ac095813e8ddb215c13040ed854603b2375c13508ad1b562128b408d9b12ac363c17d03a91afe31884af0cc51aae7b58f6708c63dba333c07b03a919961f683eb0b2a134232bc53f05564c8c40f8749286d187e5ce83471725185e29e820280c301844ae455b80c2156a308c061105d104603084108c0b018432b458980c216222edc0610ff1174603087d08b8b01848a543e780c20f9a277c06109dd00c603080308a270184aae450d80c2516a285c0612b510ed603083b489fb0184a7d44fb80c2571227cc0612b8513de03095ca89570184a3c448d80c251da245c06123cd116e030929887e3018448c40f980c203e21edc06115190f66030916687a70184488429d80c2458a0f9c0610bb507960309198819b018406641e180c21b520eac06103a9074e0ed833b0f1a0df20e7c1df2b4d0726317866283831a94964416d80c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14cc4db462586520d5a18dc11729490b5e1d7890a842b1d7413041bf8af609bc2ef85dd0bb209c401581df0ade158c16b81bf06ae18e431288e1042a125409c87a501422ce41428697063610c44fa431b939a2bc210ac8e105ae077c2bd826f0bba09c40a080a10636085484148e183be09bc16b8267037a15ec2ee827101420384354c271014217742ec86f70e9e2eac308c8f50b9b271c49a41bf85ae06fc2ef85dd0bb209c401589ab1282246a21dcb8705f22e5a1edc3db176d085610a8ae9167a0bec58b431b8d5204d442a8c7711c22c8a16bc56f037e06f42bd85df0bba1764138802b0b960a6c18d843b05ae250424584b90a7212042c0841f11ea552c8708c9d1f890f86aa58b3885af10ec18d82d70ade077c0df81bb0af6177c2ee85d904e200ac0a082cd128245fc24584ed0c223b04aa585cd11ea23f41f088fa8c23269c10a8b388b9b0384354431b85ae099c2b1856f03be06f40dc857b04de17742ec82710dee0c6c3a78595175623d459c834b0c2245fc26b8fc521c2090c2e6461184e200ac34b882313023f147838243222916561a5933285af099c2b1856f03be06fc0de81b903ae15ec13785df0bba1764138802b0b2a04e416b85370876332413d9295198a12542b1856f04e200ac66184b90c22120454d8894999309c42ee85d90dee2eac57c8b388877077c21d495d933609044ae499b933638d22d2c84d20fd165614d82670ac615bc0ef81bf037a15ec13785df0bba1764138802b0876332437b827b134e420c10a85a505a2116c29b8595123516960a082710056172c27c93bb0a6e38342c085a5136d33262ee85d904e21d3c5d588f515f2269c78291111fae440c2c1924692df26fc12c896e998f26fca62889c998b04d425c48cf826e222627e92688e6f1cdc8fe41658772233c00e81648e6f222439b4cc395f6094c597952d162932fe13895771973469c0504cb5a10e3e9c1218ed492eb2aac5918c0f189a311419e955a8f4b2c545338b2f0f4a2b9a18bc92d062e122a443c887143525ae4ba896a90f321e463e4cb3857e42224a5d33f1296511a658c07907dd329e3378356994b099c37b4ba1a40e4fcc4d74977994a421a3aac755210d24ee49d8ba112ed26c64d882d8994b42141fc907c938b40448388ff120e601b483747b98f72420a47ec8fd0a6e10dc4e24ca39cd20b0c7114c9d8a7a4d0c30b4c9b925a122a64bca4914a2126452c4c8f9f32322e1518fce9913322415c82a31c5d322672a829f1c7d321681e8fa7055a422263ec2d127160b6263bcc772aee064c1ff4c779616193cabb45a591f21694a4f4c7589da23546ca43a194160e845dd4b0ba10e55c483f4775ab1605021d4c9ef166a29a459b8b3315d22c2c0ec83a886030c043ba820693cb31d4048808b13c931d655c8087146d2c6658c903e98d719fc465c8cb03c1319e244842098cb43f423a910e98c7300420f4c538322023c31a43d983fa00fc039933f12120f62628c37b06360782627c537125a16421d5c3ab00a530062ac88ce844f089c1304bed937e08aa5f5c48d0a6d2f760c880a0979f04d41d9946d0aba0bca5e2d3d929ae0982589c5c717890bbe177848905d9259e5898967048208dc8114b1396263f7a5e2c0c704c12ede94a8536975717748d84af7844a2bda1eaceaf07aa3e4a5d0c23b04823e12580c5930b2e0a724afc6eb2699240e0fe89029277257c7d6425184a22c0449d8fac926f03dc14c4613863a0592128cb01126e0942306c17b288d144630985110c192e1615f9072970701cc5adc25b29e92ca680a909b046e3ea258cd09d055a3ea2589cf8d04763eea588c65507a521be4378fa4961f03dc14b4b019da63e94121907695f325c413d88f50dee1d3a200c40120fd25ce2198a06907724a420c47fbaa2e3302235c7fb08d62e0a3fdcbc51ed51fe63fc89730ff50a16142883a932310cca994285850a43cc2018ef487f70fcc1fd899095ef215c3e34adb84b6116a275c4eb158d2b66539814b16212b5e2128bb492e7091457c497192e625c412182451f6d09eeaa0827a957b3a4c1fb8f56952f2a5c7e74aa988be3bc254bcfc908be3f1a3ebc45f2159192e3eb864a951f52247e249c3a7a61a924ddd42504c106660e1819891bb06340c181d48d571b2c46e40f781ee270a232c9bb0d5611bc2324653a8f614b4329497daa3a17c407dc0fb01ee25f41494a8d8b220fba450cb1d09f116462c888a088ab130c22a43fb9dde0fec8684a8187a6226c0474a47948e1bda52ac6dd0d3d22fe1b388be949f4bac43e4a4da1b6118c87144c5898a0782523d2eb01e1290651c8c77085a323a2fec6cb0d8a17f44944a3f9252107a50fc5470d0e16242d5419983760662401c6e5100502f69bf80bc94230f0c8c04945867a25121aec49906b9283e0de91a2876b077c1da4989a9c20ce44c448db839a236a4eec4352b4507ee29e81fa8c9b1b6432649db8dae4c424ecc429295519d62df867493af04a4a9740eb8dc203aa479c12711e50d7e261851d07de009428f845881c70d7c07142c5866a0b124eac33d16010ea619a83a893a3425c76c83f7212122a615e82bf1ea1085610a90ee8f57274445487aa93a343b4878846f1ed10ffe1ff90848b3709c4015859a939b213c98b43f387e62642232c46521d50ffe83f83ff210d) (ReplayFast.packedGroup 6 0x1f845c28fa8872b04c41ca4975856e0ac415c8f5e92832a5456582f915490dce08c802b12160dcc4a08079001a07524b9c0f7052125be0ec843301121c824a8c499190d170e3a7841b0b860ee2230c951174d0aa648489290e9d073e230846d217905669fd81590551014e0e7912500a5257629f9306884710bc2118431148925465e38435140d251e1b2829092830dcc401491b8aba4aba461d3590405142e068916c89bf19ec343850a85af0b5c01742a7854e3d6485c82af208d073e04788c3039d136626c8aab1886136c62344d989b2316426e8aac89b3136426f8aae8faf1f5c85a48f5837a5602262c4ff0989208e34388a10c4513ae47a84ea8553483c9fd852710450a9e1538f3f05824192153c2a705523dda367c91b1481123e8fa86cf091d24d603c93d492372644521842514ad242606089508e5b1af439644ef81ee13ba379c6bb0de5062e0c5818103a923f65d48a0308662e8a47dc5570ba1236e2198a2890ef14fc9ac820887070e0c86d45f98bf24bca297c4d905cd13ee27d920e8a5314bc29488770a5243c229cc8db175d13ae2758980891f04ac24786bb0a7114be876852f21e923d64c084d909be2b3a470ca4d21bd14e636186cb0a71236e26c8bc29187067c0aa8920874f0d841d3489395a2279c2168ac481f703ec14a487788c643923b1c763269921665d78973178d21364909210908b2b1c0438a4885cb165c18f82e509dd200e21c84d4810315e404046b78bb2200a2b1c6b70ac60bec17a8be88f4b211463746a98d523a5235bc56317a20bdc61a46a9aa9e3be231cc10f022a060442b88828c2318445d3462593162fd4551461198de0bec60c45f795220be455a45cd93ea022453945a59472021c55f459b98622f9417c8cac8b030ebc5058b9d05f22e322b7ca0714420bec52c456394162e6c17c8b8a89fb2c7c5a982f916050f8e052869c875f216417a82fb17e10dde2188c6086372f5460782f918990b5e4848052837f229492c40818bbe06fc94284d7102217742ec827105ae02049f791a709ca0ddc13783af197e2a3c070831b06ce49644d586c304fe246c15c832b141627a45728a5f15de19140448876875f03841ae4377837e4adc40882d70102177c2fb91a722de4cb494284e527de04dc0f585dd0bb209c413793d3236209a41ae837728120d5c706836512de331a1aecae9167a27bc59a8b1706ba2cca1bbc97112ba2252134cc0f188628946268c4506ba2e8a040c5df037e4a140f592b710221764138802b268204ec1d78269234e13940508045010256241f4852d06ed09a62ec93410bbe06fc2fb881103d604ec09288d50ea20b5c46d89ab256e487460083af092a177413891a7014221f413483e31e3e282c5cc8b890d6e2eb2134c26923c60d1c5f642d7837e177c94281eb256e20442ee85d904e200ac14d8cb905ae045c088875b09ca16042b78563128213f42cd891b06960b1c70685a52362003462781650a5a0fa41f780c1083d169607083808b3709c401586190596166c706800d189d16060df85df250a20440f585f705ae04dc13885dd0056099c4a0858112360d2c00683e687c7303c62683e305f22f522c0c5d9037e20442ef928504e200ac0f582d70ac615bc30c82cb0a6e383400689be89fb24c42e643e3981e28940ee897485af177c2ec93410ea204ec09282d70cfa13e41bb43afa43a1e0c6314377a6821d4464d431b84de215218bcaff168e0be458d42d78bbe176416c82d508b60c5c14c41e5822e25620dfc1bf0af609bc2ee827103ca267431c82d706ee529216bc31b0bba09bc2bd81bf03ca267431c85d904e20b5c2d28377998a215463b8b3885af1774137857b037e079427e899d0c72177c2ec827100560a6c47d84b9026a0ebc2b785630b9a0e048d88a8f050a385410084ed0e861ffc1bb83e305ad0dde8d88271109a0ddc00682710056172c29c858121c214f42d145cd84e2172c63b87a4875f09c401585cd075e465c48545cd90fa2ce20f2c4fd0bba0794070443b912610ea0f2c2710bb217742bd81bf09fa07942e6826f11c2529425c8ca517561844138802b075e1d3c03b89208b9b4ca48f58a0f236a3004299841f29ba23d44a341e58c4a15ec25c82710bb21774137857b037e13f447088fd0c4a04dc2ef80e1194a2eac2e688f50e9e1a9420c923709020794461462591c213f40df857b04de177c2ee85d904e200ac0a191eb141e15bc2b182670252236c57c86a90c4923f609d921d0f064d040958c01083e23d4aa5893510fa271a470c4fd037e15ec47e81170af606fc27e88fd0bba238409b84b901c20034138802b170e0ebc485866780ee199a5c3c27111ea25c4133834b07cd23f62ef85dd0bb209c4015813b243a1d443c193410256300420f88f52a9626fc2b7856304ce14dc5f684f902f523862ec8271265247ac50791b5180214cc20f873729ba23d478244fd837e15ec13785d904e2028447e899d170e2384a528115026e12e404f81352bc213f442a884d1aed0c6e2bd81bf06352e1e0a0912d022e215484148fd84e202842bd85dd0bb223ec08a9487013e578447a824891f706fc2bd94a4887710ec50548e184e206fc050857b0635169609d921d0ea21e0c9a0812b10aa300420f85a48f4b404c7d394c1210d18e6994814323d646d484181291802)) (q (ReplayFast.packedGroup 6 0x2560f380b72696529432f86590cc2079c9a0813b0256487460094a50ae6159c0a2809505b20acc5d3409583ce52949a0809503ce04ec095921d0ea209c45d3888f139a115c5bf8bd918b60bd41ac4145828a023c1f14145a682051404ac2d503fe02520a2c7bb03ce04ec095921d04e2032c447845706e2244c7138f2b028a43844dd902886e32d0c63f9565139a43842d08bc68473192c11c43278b360ffa11ccfcb0569037e81982371fb902ee2a58390816f079c13880df017608e425984b5016e082ca6240b783ce08e42599547102212d406f80b72452471c8dc8271247e082c19395032b7a23ec57a432784e20fb48d880e1131908e60f380df017602e405b95472452471c8dc924904e248fc11c81fd298a027c37b875910fa242c292851d0a5a165c2e2820b04da12b421c84eb09da437c4cf8c910daa541417d8339190e0dc463f423984e246e40f391c701be02ec19385c9071612b405c80b72a8e48a41368569047204344858535011e132c496889a847312b42a081e7238e037c05c8f012a8e48a491f80bb23724924138882304721a64047893503e210e42764239895a0ef411c893503e254144cf8a4d07e613ac3128c90847308e433c87e189d6437a11cc35704721f8457845c98a82196433085890ace1724540432784da221425684b703ce471c06f80b92a8e48a491f80bb016e46e41388327121614d404784cb2a3e24b445588c781c20a14463432783ce15d425b91c701be551c914923f017646e49248271064e249c9dd88a1111e1a2413d828516710c9e0f395472452471c8dc924904e227a4079832701c21b5242ec52d28450c9e4f4954b20fe215492c86bb0d861b2c286832706562172312c2fb0c492216136838b0cc2196432f81e7238e037c05c9547245248fc05d80b7237249241388a99110a242c047951f11560a144d7488593d203cc442829493d3223c13d912315e10e2e0f380df017602e405b95472452471c92482710972121cacd826d12162a6495c89e922d6223c891838a955f310c6398c8118f627646414aad8bea22aa552c2451c6521765398b1f16a221745a04a99826a56cc25c432d8a360cb254ac751243a25f44474a898ea2487407d888e949b19b479e48a3a40e0a62417c07b01ee0c74451482384e2151c8e48822892701ec18e93e5161d0e2e4178239071510de21b8492948b09ec4c64a419482299c19d8b1494874cb42994253a41a094a520c339067e2a824d9c9b31cb10e2e42a838a93d3121ca484885963a18ea3f9c7f31109272e11585250ecd26be0708b38898f131c4d74335960e0cd453249c7973a2bc419e8a8a93870984589950c926724cc85949bf83e224021edc3db0569184e1b3877f01ee184a4ddc23726d9267e5d78ad7178d184e03d861287172bcc52f8ae515aa16d40ed838a933b192c19282b4933707c49ec898a8dab2ce436a8b50931b2cd459e8b23167627645984981846e3b1a4bac237203d253e4a79560928f267c859409ba502026a480d38f0c7e287a470d38f03e2535c31f889a91772e349368bc0906f3a9c78582c31d2d18ee4a38836806318ec01848ada1120ab481e42e385c60f42454d0c12176119c7ad487580f228fa438c709279521be1588cb290c70acca1191228f77266c7e2459381e22e82113c345240902fe05f8226876f0d1c3dd409f8b26027a157c1ff10c504f609e83b683ef0abc0fb44398872272a432c013120119ce345867290a71af443a46cd807e1b320d2c53b0349211e1b188ac8c730a6c31c45198b5e16c428c46f3857241b20acc1590a3e483a31cc2b32922448a312d093211e40640368ff88bf32d444fa842d1681176e0438a8a87b70cfc4c4833315310dce17981cb04c10b9e5ad81e0855303cca4885f9052101be03782a90eb6283c17342a980de12cc25682d9022e02840f8920f2822044408c875b00564e448d08541124a0f349ec82a907b61b3c2ed81f1241e04e409b94110222045c9c7868d09da174463a83730c7e071449c45db87f6238459943db84720f6c36745398c4a557a1edc6a504e90e9604489f2873b4ed405092a505310da617281e08583270c589419f833e2ce2037d2c5058201bc2a093d910b2028411c8af08583222c1b481f12246508c07994910a824f6416092070d76070c179436991161e0c173c2750a822f12160d3d929ae4e3c0f8802b052e0f6c0e28864847308e41608852856b26245c7898d15c9097e37084e5108d05565448aeb177a2eb45cd8bb90db60c3204fc25f298901be0f8815506d2064c01f86f31a9e521ca5f92a5117648541d2817d031200fc04f806f0efe0ad4173436982aa4ed40f888bb03be0e741598751052a4b5c904913705cf0b9c29c8bba85cf0e845dd8b9317862f041738b8c833f27d42198b5082ab2564087811503be07c496e827510ae176c96b83690e5a067c0aa89ba86d3256408a810f10ae0da4a0888bb03be07c40c0863910e21dfc15a85811301176ea1194910252176a297cae315da2ba45758aef0a5e2b82432cbc504e90b0611f82331d7d08e67538f8b04723eda15ac1df0056448c159942301e6524408a81570efe242436787e085670b044ba82b310ca3c6a159c2b505663c92160c86f11523ebc1608f1893030e8484147e193021f8415a82b91f6d262e60182989303) (ReplayFast.packedGroup 6 0x29ca04ec09d14e50e2e5358a730b7a29d435e85ad0d9647348fc8a6714de126cacf880d104a175492c8a6106620bdc532875b14bd0dfe92c8a60866b01c44ef432794ea09c44ef431f9ff61ea47ff42e7a5960b9a15ace8f1d3208dc7464253aa9a23da0f7c53f1185034e3a580d2833b067487641e7a1c243441fc90de839b44cc842411b8d7a046a0ced4c721dd062e1639144830700dc9b741459466021c55a410d8dd61d8a07ccc4b144a10b462040eb95523be205bd59f0f120f1a04cc98907b60cd415a409786fe0f5a038c071016e043c08b8097039a09c4075808f01f202644d6951526520f3405c40f981d601c405b810f022e025c36486c101324cd434f40eb812e02dc0388191237102e632f813c816f025c0e69228813346e404bc07103ce062c04c8097022e043204bc0710316025c04c8141016e023c3cb40b780e2062c0cb8183016e4d4404b809903ce09c43c187970f9207fc29a959b01f2197c23282d5028902de0c580710172023c0c880b7028102e6038818b012e02640f380b8816f01c40c580970132079c05b808f017318d44268797125e02e436640b783164d2c0f38071012e02640c881970f2e0d5429a81ff0f0612cc3c08835016e03aa0c5c07103ce09c4132819d022a043caa391c70f1a050c0c5923f04a6566c2e481ee84a7079caa3814300e2067408781150f1a14d491f8271238e0994a8f84cb011e062c2be84ad125a226c0f7c1fd118d06760f3954702750436087810c83170654491818a82ab1af4362869c821b314c3669185124503ee0f8938f110101c60389329021a0c7cac5810d063e01c40f3827111da050c50791eb024a04a4aa383f1223203ec163913102aa15cc4b2899b03390556243898a81f701c40f38143024a551c88c88ed236a290c50783f101f60b3430e8271041654f4271825281f701c40f38143024a551c88c88ed236a290c168815503de23fc36e897b00e2079c8da84fb11da050caa381252232290c8f5890b00ea31d407d415580e2079c0a1826d024a551c88c88ed236a290c0948a0f04e2566c2438683121603e403a85c302aa1ee48ee89b72952168418d431f80e20502086c07103ce050c2ba831f03ce01c40a195470ad2050401f8a0f095623b41e88979064e0434157432780e215a40f3814307a225e45079547028212ac2ba826d11da0c9c166808f1216043608695e0864f079c03881432a8e283c0a084ab11da0fc48f582d12ab2028c19488bd2bc10c7e88d954684a753744b38b2a847314f4604939e84371b8434e41c18ab60ee20a2c21b121d04f624392b881f714a462d40eb84362eea05bd34101f2119204ac7bb012a26cc15c829f20a102565068b1880e302dc03880eb095e12b404a40eb83ce02dc06d8071267e03ac255813704ca4b8432e889d033a01c405b8265285a149499f80db01d6079c09b807325920fc407d84b30766545207dc4b901d602dc038933f01b6079c09b83f1079a5452075c1c104da03ac05b807100e62d6c99f82650cba1712075c0b700e201cc0758a4703ce2d6c3cf933f01b604f407d82d90e1a01cc0fe8797059e079c09d812505b217c43a88299063e32ec0208b5b267e09c413292e1285a149431f81e107161a2427590b1210a437ca8286d5067a250470d824121e503ee09e80b700e2079c90e875101b60994a1687610a5a03ea09ec0b700e204f41328594827b079c03880b700e64b2c3a88b5b267e502409e80b700e201cc0fe8797008203ac52381e70276049490e933f01b60994970942d238a14b410d94c302890706095922881d702dc038807316b6036c0f3813b079a03aa09ec68b11950256138820b012903ae0958127024a4cfc039946d0ece122407581c10582149c90192092606465426286dd097103ae99f8073285a4b24292813c812b0994a164071816e036c04a84a9096612d49a5826d00e209c410584870106079c53f8751243a24b4600953d0472079c09d8125243a1d440418a7f01d60e2c8d28a8901f610ec1298326847309c40f3808314fe4874600813b024a121c3a8892d071608e21d7cbdf19060be460f438b95ea1b844d8810d0cfa078211cc751151203ec95c8239112901c6006807086e3304c5eb82f918bd0c9e58589c482ab2abc6098bd718be0be4585414583ce09c4065851302aa389ca6f8f2b00920eea04ac0b7012a00fc09b8144812b02542a081e704e204ec3a8921d024a0c9c4cd957a864f079c09d812b016e025490e875104da4d2c0418a7f0a82036c1389559234207c49c794d7014a2a2407d874f0b8a26fc4ce82b3133e42aa04ac095026e02dc01f8145a696079c00688d8812b09b40f3813b024a48743a880b72696025425b83cd028a15a41938371059e17c445143718a86079c09d812b268248743a882c92ab20ca445e80a50c321a2c4de4327812a12dc24a80b726960f340a281e70276036c092921d0ea24ae454a951d23e62a6c4e083af2a61051690e8271028a0b6415986a309da481c4a682b50d7a42ac3cf899e828b079c09d812b024a4d043a880db028a0b54193810d155a26c2193c45708ca0c9c63f41458656079c09d812b268248743a882711512223c29685f508ae051445585ad06e216041ac43718ac632ac63f83710b422d0a1b8c815186105168af8465100a0fa42b1897718fd))) (q (q (ReplayFast.packedGroup 6 0x11f422a8025199d016e06880330e161c5402d800b22f108ee11d824112e908ee7c4823b1f61194e4b18fda85d30ba43af4363a20e0d8a1f6ce0f154a38f21edc6f707ce255488383db03c1095e2da825681df012c077435f86be1e6400a80170ca501e603c890907d9001600282088dcb00f4425932710e21d1a35cc071014119e6038948e83a31d1c01e82c30f41008600e8020804f009c386407783a201da0e3c1c5038d10e621c86788997132c0df433189b60cc2172c6b905c90f6603883d887e310e41f844a58dc212921edc6cb07b517060389486817f170405f46c7831210e4363405383be014a31fc54316210d8e1b18c5080430084432458b8ab2563a172c6c505c9157e2358f68884f10cc2138c5489ab2f3c94044a58cda28521f7c043227d0dbe1f7887507d10d762ba836e8187177425285dd0a82535c9ec80c30dca030c31f85dd00e22c32061c63f0bba15f4a9e858b0a6215048d081f1079a030c32e81e90eb61d4413594231c19030e0f8883b026a535c9ec938f04c60994130870d06e607140de81cb0d760bb422b84d501861424037c6990d2601ba061c0c3039606f436787510eba248444484ed06ba13ac2af463f8bba15f4a9e858b0a82535c3a0863f04ca12b40f888e1120201ba31fd38f03e2197437181e1095a18fa3a0c57d0bba1d0434786870f5301c403747418bba4e3c2be953d0b161504a6b81f103c218fc3a091b70cb91d062ee854129ae4f64372ca0f04c110360ef840c8abf25fc78340df81be445a13cca03010e2a120c1cf6f1c564d441e58f7100960f3c7bd83bd1ea23c9401b8a110e021c0c37887410abe3df44248bdb03060a6c159829f046e006479a87391e5a09e47bc455f8abe4d42077c0690066034407794928d6f0a7c00c455f9c560ef42ee8f771e4a3cb415287010de23dbc1de91a107963dd4a0b8f7089bf1504a8188fb0afd0e7e0d0809c81df4554378804b081203bc1cf404f9626013c4e1413182620bb21e9c1930d45046e951811b07a510e621c84a580e24cc221cc57b07150d960c980a0864b44dc8d38c3a8553151c1b384de8137026c22b4227844e0d940a0407780ee10e2113d2a503be0d9408a8321055201cc111822700e215e413a432180e200ac49e42a9822e043c1b2815700e200ac0ca85a72b660c94154865d022a077c038802b044624f2154c15705520c82192c6e50abe0c9489887d0813f106404f841a86cb01c41b284a5005619dc2e2825b2549129633084a500e200ac13a86590d6d1e5e87490f708ce3db23c6c07113e5071e0e181c711391e2673482ad1c9d1d8e01d823527010bc6369822305061b2c36282f08eb34efc452470d8a6e245405f46eb928e42aa140c5e305011b7e2c5888c8da7009400a82230dd91b362a193968d8314fc01b939280330064360905480333fbc72a80491f4600dc00c9065078241442a286cd00ba1c0438186f10e82505c82d9411247a41ac9cf8ed08d9b41442a28e5520ca0f047d180371fde034476893a30e021bc4a0b923d20b51b06828801908231514026c3cb072100667a190651fde3e8c026801920b6395402490510a8a0f2c8b08ed101a20fdc3648243046a41ac9ed900e803301348328fef1f4635b472a804920a215141e5916122a23b4400c80d1082241ac29e8243226a0f1436046c9807a1e9c387870300b1013682a8fa31e861b242ee906b0a7a3fbc02690651f46411472a83c124cd1b2682a8fa31e8641947f790451caa0adc1e082a5260e1c0429e86f120d6505c8d0905a8d834d4c8344679827219e234fc071021e4ec233cc071119d19a638991788cbb01c413a46358a8617220d1c1e10c0a4b0c0d143e3811e1b742b3857307c5189635d89608b931a2433e84f917d5165602481828ac7149428e92c310bd14d6244869a898b245413a44898cd619a413e44658d961b4c3968a1f023510e6965809f03c1103e566827487e714fc15c9359040d0f6e0e58c66874b0e9459940eb81d63bca1ebc21917210f1e904852886cf1b7c2a1867b0b52175c4338bea866b464c98192aa866305348d443278b8e09d204eca6d14e61b841988a75064e07ac04e833506ce56cc477875114ee299c8b28a6f09f60f1c53884e503664f7498181c52406098452e8c070bfe181c12f8a5f07a30b1c70643c794da0c9c1988a75066a0d9c04e8a730dc207ac3a8916509f629bc477843f2b16436a19aca6114da29cc37081eb013a20445378335268204ec0a0921d024a12d446a8a7703660f1c5388a65087e1d6c8f18a5f18d6181c17b909e866b29cc4088a6f066a29845368a730dc2027432083c714ca0d8c3ad91e314be26ac1a3860705ee298c9459522878f01c44ef849905f20dfe2268322866329cc19a8a6d06fe0cc45308a7303d61d4495b838bab160202198ca6f00e2277c53992b714ce09bc53286d9092e077417c835b0f1e2094198437f902229ca19ad58314ed0c9e539807113be0c9c53a92b714ce10c4534432780e2277c2198a68813b0f1c53b809d14ce0c9c24d8a73102229ba193c32714ea16f4535827113be027453385ad0d9629cc4088a6f081e0dfa193c327078e29dc04e8a670b5a1b2cacf88130f6e01c44ef838b13b251345378397292e29ca193c09d14ce0c9c53585bd14ea10d419a4327885610a419343c7ab06) (ReplayFast.packedGroup 6 0x17c435e83a7029e078c13a41f38cf61a1c20781e103e6151ca6b44f380e24b7a207c40f0d261a5490c440f8bd6151c311811b8c36046c33d8695011e103c2d4862f03e5103e36e861d023619ec27986150c36053c20743a784e200ac2dc411b8236186c30a85cd029e0e9a207c071081d173630e811b0cfe1b7427945978026007419044a98f3e12a21d3c3530c2a186c038802b074d053e126814f122915ee12d9106874f16e413a411b811e185430d86dd0caa01c408d867d03c224542dc840e8237023c2b3811a800300041d3453580024562071c00101c5143e00086fc89f31a2c33f81e08333066434b946889eb4ed43e044f3853a2012278c57b26a1131e1aa82d88337077c90e819a89431b7429a449f93ea2cac21a8b50888f19bca6444458bba082ca9e43d383220f4a202d38f0a8256f436f85c485eb2c5c17a8afc87fb01c44fa43df928a06bc4ea43c98a8613e429b41b786a2477a0dac5cd167103668d3916e8003000426388e28003238c91d88e300024d244624069832210e2000c001112e23040da88d711921014121806911ca11bc0b593e905862142034c06910e6238c1ef889f07fa21fc1e4875e80d30f7c44f846900d21fc43f687ef0e92200440e917501b220f40db829b1132233439c88d287fb238c27a84f3247e21cc23480690fce562c37883bd2baa237a0dac8970002230447183df113e0d7c45788c909ea4f0c3d787490e2a0ff41ef889f0076090c9f4917526ba06d447243df91c64d4c439845f088a1f143ed84f326a20ef425041b58536059c1f74069880a111a000c8e3036a0f3c4398001118a06d444b8ce7115e01a42cb83df0c8e23421efc3bd09ea13c4279849f0fb21f6c8aa881907be143c28b86088b2f11b4a0888e4894f12c490741b5a4a6238a0d5c4a70dce12c2000c0710bba339c041859d0142000435a84f1035606d435691a7297e32f43908a528aa3469c35c436390223092174c2e90aa10c662cb85c4845708ac1b183e70a4a14b40948318836f11a40db47579cce397c2018e10839f1ef40e788a888270ee420987c88b874d8c26344d5a6f2114a263d353028112a69758274890701c412a413f896612a425a8071027e120c621449b8646539ca2643b183ba47c209fcc7b1886307c6418c81146e126c1bf407d80fa560c5bc407d827e15ec03e413f8cba01f45df8b7880fb2de403e8b7d027e2d9c03889fb16d62dd405786d9234e29ec215894515b904fe09f84a916ee01f45ba8b6b16fa27641378b7a827f01f409f8b7c849701849f3413f96ea2dac03891cb191a2d9c2638b7b13b20be45bb84d516b901f603e849510722de203ecb7900fa2dec9a8808080fb2dac03e8b670762478c1a9824b16ee0d1c56e807113f629ec04381d923c60cac21a8b6102962dc42d085cf10261cc409f817084972df48f1834714f601c44fd8add010e0cac0ec8b57086a1b5c5b0814b16e216842e7880d1026202c41287310eae4c440b882c304950ec61a891e280fb01c44fd8b6b086a2df40a7837f05f60be40f58b5716ba04a4408952f0ea2046408889090efe01f4098893907620a0c16582c704be059203ec119029e044448489a100fa170a154c695011e0aa2453c6a3194e1a6a452c2b5047a090c78a427984f22292139c8b904e6060c155801884e70ab413948a594062e5c5d484171749131e5b38b7b16ea0e244fd41db813a076c0ec89ea827f040409f43db838a131ca24852d147d003600683da9147003449b411b801a046a154c00d0551137e00684de8ccf003433348a1801a31aa0d1c00d0345172600685c88c6b003431a4367801a0d9a173c00d05cd070600681c081f7003407d482f801a20ba249c00d092512ae00684aa913b00344b94369801a0da227dc00d09f513be00684ee82cb00340b24185801a0612172c00d05c918fe006863e913700345874895801a3002446c00d160122260068a8c81ef003407b4885801a23722c8c00d0b21220e00688a09103003444d4875801a2652339c00d0ce521c600688828d070034341486b801a229a433c00d10d52186006886080c30034030455b801a156a0f9c00d03e5181600686048b1300342c445d1801a17422e2c00d0b890f9e00683e68a270034289450d801a143227cc00d09f11f2600687c8891b0034246448b801a122a22dc00d08b50a76006829c819b003406641e1801a07820eac00d03a917e613d85f890cb0ae40c1485f802a454a424c1d903b6210e0388a1c906b18643108536885310d42148a349047273499d87f2902b003456d88428fa3003432d86550ace162400d409fa5d61bdc04f47bd9ea61f4402080711a9e3ca47a98e2500923c6c01b8f591eae20541de83cb1eaa1ef4a0b47d19d26389478d87d11eba4e7c3e88f5d1e36090c29e87470e263d640689179001620541de9134902b4d447a94805801a26aa3e8cf53282a3a4c9298f5907963d543e88e250bba020c8d08f57157a03ba3e8cd451c4a3d6c1e28f588e6f01c439b47b794822b9c5cb833d15091ece3d987b71f82090c86147b7847e09147f247b39d5e3c4c1208ee8874b27941d2809c89bb13743d947a18e661f3a3ccd42f0aa50a063a2880705011d7e1c8851f265d1b9629f82c30dc91d0629e9306801b4c84006470d80e227fa11dc23b256511f6484841a88ab)) (q (ReplayFast.packedGroup 6 0x15f4036c6930d321a34340848d0a82103c92981ab20fe1774036807105660b6423041ab8d1a1a042468541081e06ac2e285d729ad06ae929868d0d0212342a0840f03561a4c47f84b109f601b43dc8c5a83571a3434083bd0356150425e41ab8356175ca9f41ab877a494c3468681091a150434c808f0ba217144338631008216342c5899680db494c34c91a70d26097c0d5868100da177405081f12a7e114c2e287b9074a3b52036c6810d32023c13881f1124a1714271405d8dc60d1c00640419cc607f4020927d210501060fe8fab0082428429e83bd1fee0174848908309220f840658a47070e509a02ed0831fee01240fe8fab0082428429e83bd006e0f2c84b908d07ea505c03687a3202e1bfc385874900e64fac02e939b049a032c1209333081a53e41a2907480830ef40fe8fab006e177420f8ff7009246848489083079601042e09097211a54fc80b941700da10643d18991287507f67fb819903fa3eac76c909701a2151c8d090a10a7a100c28590170dee09944f745479db23eac84b908301a201240fe909113a21e9c364870f0e260cd438187470e6a4e6c1de853f0176428a0fecfab1db2460c4958235131e177480b89030d2a07f42c786830d1e428c7fb909706ba0ef440a853f00920344475918e8a3701c41f04507879a1d9a27bc7891c6113c6654814d13a91316292851d081d12f6246840e856b229415a8f23046a3cca25cc4351925122e03886ce857b00f412082bd07250bd612182f489030b1ca48446b85721ada20fc5dd0a821b8497e93d92a7a107ca258507037a112e3e38274883f1b8497e85dd0afa01ba207c1990afd10360cc827487c301046a743c18cee17121d3d3b122ba1bb2118c74b0eca08c4966435ba362094a19acf4b1e8e0cd4748934b02810cd671180d1066a3d3c78c853d04864db47934335866a17740688f4723423d241fb85dd1e32151479380490e6a1c14388876327b23cc219acf47078a35147a643158ab206120dfc0710056146c29281be830b0664366412d862609ca059c313288e01cc486852d030a0a5c18a889b002e04b443080b286330c640ab8ca2863338c4a388e1e85eb034429e941b226a1d1c005866885db00ac25042878dba046c2584151829608640a84253866a2a8c17a83191576094c24c8ab884a70c6455d825305ea1b6403889e303ba0d6c3c788250c4e1942129c253066a2a8a129c2f505f20bec5498a87157e0e9c555825315822afc1c585b684a72afc0f5807113c60a1c094831915760bd44ec8ab704a629e41798b13018e1b0c17686130506480c2728f3c84a710d40ee836b04a60cac20e8538866b0bd43208334877f24fc2e24335957e09bc5618bbf06690e9e17c88ef15250cd65608aab00e2098c4f18a7913ba20248dd91db066a2a7410c809c866b2afc1a391e285eb0bd4561432783d226d218cc811157d0bd6ac18abe85d731fc4a88c908593115c09a9192800b0afc29f85e31afa12f440b881f0f861d24002844a84170c6413e41e383c638641df8e1683c70f141e18efa83c3387470782411c25074e6128be105f232420d1c7450a2e1be2016d0e3005a433a0cec1df2949056e94284b881df0f040774157856e219207bc65f11e2082c31a40318af61434012818501ed009e175815b2b66056c30d86970d2a17c41648295002e454499d868b0062464c1a38313066a44c408d80710a06009c0ab846b01c22d0a0abc19d1d82055a0adc543013501164388044806300c416485f12b664ae2018c69500e200c20abc09d162e2cdc5748b3305ea074a018c2c90d1619fc0ff81570be20b2414a933b062600c42a1815a806317c41648315004e1a5c14a8025232600c40d1866526760d1c18983350d16054c0ff8275122a186c0f0954b250a1b3a0f0c855013a2c5c59b8ae903a62cca0d1c1e105924cec1a386970d1619fc0ff8509034606f4193868b0cfe13e430288a10902107a0f0c5f105920a54012933b068e0c4c34b83350062009c345867f03fe0a141f081a3089e09d435292eb2b62171c44486051235068e2de81578a86068a04dc5f10592188a018c2c90be200c414b8017229100c62f882c90062005c04d854b0c4615dc8a8409b859200c4079854b0d1619fc0ff809b0346050204dc5f1068e152c0ff84c4806317c416482950a961a2c33f81ff006216e427b8804806317c41a3854b03fe131434b85f105920a542a5868b0cfe07fc27b8563117d009e164868b0cfe054c2f88157068e4ec414a81e104ea00c404d854b004e53e204dc2c902a6055c9d89119068e078418982751626503c34b868b0cfe0bac43580b90a0614cc04d81e285d70b242f8857d257107860a98157276219fc0f041e398b62e9c55881070abd07862f882c9052a0c4c0ff854309161aaca3e808082af17c4164815327620a5a0a9c153069a17c41aa8297276a055a0c2c2590451055e0a9834d283217c41aa8697052e005c00f81ff0819054e2f881850c42055c14b815328324ed4448415782ae4a940c286210a3a077c91b877f12f906160c2819989e202020c2c1990d1206120ccd21902364b4a0c2c1f32356078c33e81e125ba09d40cc85f10236188c0f181ff03e64ed40c2839d053208942e4418583fe1d6417580bf030a096406383eb0d55066608d85f10c464eec0cc952e83c7) (q (ReplayFast.packedGroup 6 0x1d441d7445fab0631fa21ec41918fe469ca8d4419883209b451b441998fe0664640843504c601f48d382531666478c1b6834717f9104e030841283e701c420c81f30141106620c84050ad21a4c21e8071005620d42c680c2887b10642a183ad879e0eb2202c40508330aa434a808f0fa110162be92c3097d0fee8a082fe87f31504a6b840480df01bc26f43f79d9a1ac48314371826a496435d863302b50c5e18b819917cd0c5e2cd837100e222d418b91a712820ebc1eed41f0f22203c2d084330b9d0dc618b8071116a30d436b859b234e0dc44a0807d03b202b42da84c1075d0dc603888b5258a0dc421a831707ba16841d743dd80e222d418b91a71282021c0ec8bd10b9e203440987d30e3e035c0578811185630bc61c95b924d9043608690da876b52840e140ef87ee03ba1cec7d7215d0dde1ea824313010cee63e829286670a6c43140c387f6030a192c55904bd0c862839438854303cc029811c83872d440e1807113ee1b848e68b3b08622cb20e1c1c3013a469c5a841c396a21b848e6832102ce01c44fb82a101422cec0e18b4516962d3c21f8b2d1e0613541bb41c383d6059c03880a113ee0a8459d8b450dde139425981c329650c864088b50854f1b7430e86be85430d140438b3a84ff2c6422f8b2084e70de413a4183830609ca134c2690831060e0c182b9054109a601581f112490926131807c844f181c626412b887e04aa0e1c38d24a612920cdc0ad0b7a4a3a0b9c1850aae155427c412d924a1712095c5c902e5048e8d38b1f234e070c0ef80530ea2066c1138581173a30fc5e986290282484424a8125025630dc09192d72a3a04b2091cb9d17ee0ccc091422780a601c4a978355242e0b640a98bb282472fdc5ce81230aee1dbc3b587d50efa11e494d843d0649066e8d381c303be014ca5281a7044e469c61291a7163e066c5ce81c3187e30c4303849503be014c3a8858117a618a40cc8c3d0b42450c92a8828844f469c6128071144210cc0e6c1991879066e0cd8053234e0504038934b184a2c7c90e81c31442066461e81cd086609220e6c07100de20b20e1c1c300a601c48d38a21039a30640cc8c3d086a089c0cd8b1f2b6609a4adb81f1073a046c16982a7173909a60298071005615fc0a0807316b6138a0e6c0530c91070e02986490332469c60c8071144230f421a8355173a089c02995b31045066e02991a703860cac0e68b9d04d21f943c2819b044e2fdc13f8c3b09d21fa213fd19b253609dc9198bd28337014c0cd91a7187e070c34b91a7186207345ce860704fe070a134d1a7039a2e7461881c304d230fc30382350d2e09fe34c8c250b8609fa134d1a703860d345fb8c3100a6066c8d384d709d230ec41994cf186e10f43ce423580a6066a0e6c3550387014c4ac41a780a605020c0c7d50e3e11e40d881a701ad05662be958a822f0fe41ee411588d607b41ea82a308fd043e3f58235046e090c761407f8a8e0bca029c117234e0664029857d0aea043c89692dd038604540ef832100e2103405f8781141e045c8d3802b192e54f42c089a300fe24ec039825080ff16044d181950322060412d807f0e9e05641349241039909a66558c95280a30c20e1c581008106062c08930821f4b74087417f8afe2bc2087c053026e0f34087814383321972087c071005623cc1da40b9941a41fa029c1df0172043c08a819909e6215c3e48871071e045c2cb80710642014c2988191032a02fc96e953d05da0a14134405389e602fc9968115071e045c8d3807100a613a49f7853125d6113c1f4953d12e2264a029c4f300a611942c340b98332045c0ef80710056070c0c0817f028602e442984050d4508c616e823086730cec19c809c8c0b11ac47545078a3e141a1cfc083073d0eae09983aa8bfb049c09d44278862109a2c3c0150b0d071e0dc81c68ba307142e84493838a124a2ecc8830a6d014e89780528baf11ac456437f886a0dfa2e8c1b9105d124e0dc8492825b04b415942a185460aec78b41838306006415082728a0f14b42f8891883db07b423585071d5d0f5e5aa83d715d1137621985b3015e1374353896e8b9b10cc1b645c98f4211c22e0c46f08c605c40d684788b7b054438b45b98a4a164440145a9a47605021f6c549248235140a041e183c20fb4121823f1ce5161e01280730dd915fe329858704824afa176c11b05d915dea838b9c897b0ac425e456385760ae4791455f9276191c4b3454b9ff6154c86345479c1a18dca114531877a290a291c375244e1fea285cc27086a287211acf11046a40da283c2a31d3d0a763738573053a072223ac5d90791117e2358b1888933f1401d8eee8857178c22f8475089100ce70a8e3500663a92214c5670c7d05468dd877b02a100a60a080291cce09042428e5681f303e42148c79085628ea27dc4bb26bd138e33083c10cb2252a1cfc10109ae05ac1cf447d883211f407985fc88bb01c498c42af948e09ea0bec08f244201cc0be8189055e00bc3b0825901990b7e22e82de85030a0442544bd8f7a54c415b82a11f2d12461c78a42800f191c16e82ff0ee61de43b28709000e4e8a229c5590a0d0f862ac840e870f14c429185aa82df06840b78252868b0224045809c84e30094369829684bf1504207406d8bba01b20fec6990d261ea20d5c521154d01b6038806d00de) (ReplayFast.packedGroup 6 0x4a9c13e91b700c72234225401b805e01c401580210a86050405d80810a66026c00d84c529b207cc31a82851891006e01081410caa196c01780bb013614cc05291eb0a8607cc2b38063254e014c05d80710056006c2c885b9236221ec26c8c4518ca43b2052c0710042050405d8081089e026e0108838805f030491d802e813300dc8c682a4805f02640608021005e15f48db92a723d615a413181f300a601c4015854324421bdc40191b100a6026ca2582eb09d643b204dc697111502660608021005e467489891eb00e200ac2a18569065246dc9538a0f03e607a4029875b24161b8c05286970a06134404c85eb108e12ac00a84eb1112043c07e83a8813315f4017875b257100be06080990c32014c038802b004206641ae8a0f005e4884225402f81320304165802123d64fc4038802b0a8615a4507861906ba07cc0cc8053005e1034225814f24461d3c43e8538805f008404c861901820464088809b0afa42bc0108a0f00e200ac1ae856903e606642a1840d089602fc911893d005e24cc0f583ab05d5026604d857d0182014c038802b0042150c99b80c503e64eec961920d1232123c0788099215e4b142c08251134503c60298da0818b00848f5409b804247ac03880c100a60b34345867f091a026c015840d06ae096c11283c8813715f42a1809b01820b34029888e818300840a040458a7a2662010c071008a05cc0108045030a1554295865f098a18d402981a1018246cc02281850aae0c5432f91a7297e13d4a6d40c1830a1554295865f098a149c31a83150a8628fc06080c5031e044c4934021808a061432f832d0552155429584c50a4e18d418a854303ca0664265802101e20dbc8d9827b036e074c0e18381071100860ad866d09a6133452681c502c2487401089a082b70e340ad844f0fc1056e3d886e10a12056c0dd843712be4c7c16741e5808a06142aa831503ca01141ee41e5911612a20e9c65f008a0aa40c285550a56131431a838d050901162a183cf079a074c038802b0966095434981e525d60bb41ed83670d2e13b433e8689098619d424683c90a6e20d420a85f10142103454782af2aee011442384bd15e10d9e1e6807103ca4bac96e840c85db0f340f292eb04aa12cc038802b0a8620ec418841b0bde0714279887a83cb01c412a86930966074c1e683cf03ca066436782ed02a6109c58542ed84aa0794038869303a60f3c05091b083cb01c412a865f03ca028417643458da2017a190c7010e96152a176c65f079e01c412a86930966066436781e50d2e164c344856901e200ac0e985430dd60bb441a85d904c60262176c2550d2e1a4c4a781d3079e39ec1e683bd0cbe4b0c14d831f0da22a3ca4183450e823c220f2c69709d20fa48e081e52585012e025840a84ab01c412a802b06ce15b41e781d3050a1a842b080a106aa0e7c176425580e2074c1e782550056150c0f98569050a02943ca80a084ab01c42068071079e074c0f9828509660f3497586cf03ce46cc03a80f1050a00ac22580a104aa072c42641d380e206641e3865f092a17fc0e9832109664b54612959d14710c8625983c703a607cc1e692dd03321b3c0cf809f014224c20e9c02b03320f1c32f854303a60e5496a875b10b20c8417b8be0872b209c34b91e283a700ac2b48199078e0f3432f854309661b3c0e983210a0e0e5441a8a3f07ca26843c1442781a643821e3c427078e0f341e783bd0cbe150c8638e7b1f8a012c29e92671eca4eec069442783e60f3c87040d39cf63f147fd904b006e0b7414f80d30a950f1e1e7907e873f197c96140f781ee16a472c40f78cbe06641cf83c72b3603da1cfc39f078f0f3c72c439f9cca197c0cc81f31cb248fc9a583351c22250c339839e81eb0f1c29480f50f550f761c68080854f45f41044287869617b20d4c1a90afa046a0d4c125186205dc5248ac7027e0f745a14165842e06a2092d583159a2b1c2d381e92b061d6c4c3856702ce09240b284b71776316c25b802b050e56cc1dc8125251605cc0ac8094824b12dcad981730276060c0928290849345bc2fe41658afa059c05083a50eea113c777401f803e05920bbccab2b0605da0cdc48914a905de65581c3195e05dc61986d9172a092456480711496135c27284f082ef0924564813f02ee066a143c2a70afa0a1a124d1a7195505de0e18cab09ae1d6c5de833f00e2292c04484e5195205340bb8431177e31720bbc071149607640bb872f0e3a4a3c124419b83861d6c5de833f00e2292c04481d9084e222c131834700fa066c602442780e2292c2188cab243e31720dbc66d036d1066029921087df1a9c35785d28747014c1f74269874609a21c4c9ef16462c5c1c48b3087c3109c07c43af8966107a176c5df08e909d62a283cb07c1061e0ab8fcf05763c7208dc11b033207c408d802b091204b40d3411b80a6069c56682ed09d2066424a811b0dba111c1d791a70832213c26384af03be09d4ad9852f07c6061c3428197175e21d4aa59353149d10660cc83af234e046c26389cd21362f1c5d785a115e10ebe8d38199089d0a1e36e84af00c61e7414386bf0bde186c214892928c645bc0a0413f827e310c9628c7e827f06646408c7f0832307c36d8071146e10d40ee845f03d6469c1298b33074a10f4a0f894507be1e4c0d784d70e6205c42828101027e))))) (q (q (q (ReplayFast.packedGroup 6 0x109c0e3806107e1002e02c904b000240a47e290e1008a090c7778b830016090485588e70b8a41fc320801b21c63d94087865680b30004814801b001643840228fc504863bbc12090ab2b6641fc87182b90c8214fc18980b3269a0b1c86d82811ec9011600090290036438c02280590bca178c82590db00e6257c164831301460b6202cc01b21c63f1483f82b9001619040f74045a1c2006c8718fc520fe0ae477791750e8a201c224800b0c8214fc43b8bf30a2e17842f290db248e412c07f806508b1002e005801b21c60114292855900b241fa032d1b109860a12022c199008a1474033824d1cf63fec0248fc50036438c29f907f00ca0ae436090dd0e7e1d14323874b100e084c28a860a80cf002c870800120523f1437b942d21a246c477785830471019673d8fc50036438c83f86c10e7e45543a58495000240a4022851d246e147c00590e11ff601242ba8059072e114c032824d04ca098c10982110a9e0b6c16e904b0ba207540338eef03be4ec4a23922102f60a52033c243038626dc05b81eb16a5019600090290dee08b4a1690d1003a101c77740599ff639ec7e286c10e861ffc39f874b21c2000481490c701a6027c9f5824d0dee52f4a1690d112e221f42c191d6808b3f1473d801b21c6103c1de8ffb00924c2483f400b8002132481440019f8a0004870907f001642ac00d90e30a7e0ae402c804504be0ef47fd93071cf5011600090e1001642ac02280598aae155444040458002438483f8fc50036438c73d86c10e8a1ddc3a38709006e190415c853f0a82177410b804521ba23fc2be8a1106020bfc8638ffb06d60b74024904b077607fc0658867081a112c58994f6808b0004870907f1f8a006c87186c10e8a201c01b8641057214fc2a086610cb216241f98bf30bca436ca68904a80173f1400d90e320fe0ac4119832b042e002c0228a0b05a207bc2f1810c808b006c195800121c241fc7e282b1011e002c0cd85dd21c641fc7e280710d1a1a040378e7b006e1b041f987450bc2178c403812d21b61444253810e801f01c4037400b9f8a08cc00d90e30a7e0004870907f0bba252439f87531b3e070c00591a121a1002e8f681f9060e16d40ca40019cf6000402285851f8a08dc29e8037001e3bbc102873f0e8e1d4c38482210016019402c90ab274e4fe202ccfc5046e011401b853d040a1cfc3a991ed21a21614110800b0002003c777907f1f8a0ac401b853d040a1d143c3834102ce193c06583ba801f3f1401b8045046e14f48e94001808a16147e282370a7a3d9401e8e7b20fe0adc104873f0e8e1d143a187530e4e1c243bb87ff23fe088410e800b001e02c4035926700b204240ec800101ae1c5c38f91bb1026168c4ee825705c20bfa022cfc5046e14f418180450036019c03a90db269a0b6c7e290e31eca1f8c3a2877720fe0ae417f82db1f8a438c7b287e30e7e1d2c83f86471cf606647fd81c3259a154c2a780b70b2901d67e290e310423d92033c01b21c63f1483f82b9008a0c0c2c282370a7a07d46cf80f300ce4a2c9a68299058e0e0c2f090ab060e185c0f7873f0e861ffc04180e480cf01140338eef007e006c8718fc520fe0ae41818585046e167430b873f0ea6044ca11828d00ca087c126914500ea064c0f383d68227438c7e2907f0572185c3a187ff0e8a1ddc40382db007e07fc2ce82c72156475c0c7819321be079c6be807521b618f4089418fa0fe438c0c7843921b9063e7e282b902eb191c17f404580363f1482581751eca00f411b853d055608243a2880700ce3bbc18290ab06160c0c2c28d9f21c6179442090df032e41fc16a804506ad05d67e28175006e39ea0bac0671dde0c14855819106063f1411b817506ae0a6c166907f21c6179443b84390c8e43720bac30521563f1411b830b0b0a367c83f829f0036438c2f280458a7a082439f81f506a2011443b88b3010714640ca406780ce006c871406782ea412c0338f651f8a00ec04183030b0a08dc29e859d1b3e41fc15c820910361cfc3a2874322aa201c3ff883d21be063c855830701ca16d40ca8bf3036e436a0cac6430c8a14d20c7c0f3058e0a5c94585f524b105d67e2803b046e14f415682090e7e1d9483f817521b603b47fd41759f8a0ab410790ab00ce3d9401d82370a7a08243a187ff107a437c0ca818f0e8e1c4c18482770106167483f81a102ea075c0ec87632362130c2768691229e115421341a1807608dc156881b0bca1614397880f0a7a08243a28807008a568c305418f9f8a08dc04e40679f8a14f411b85850076019c0c787e30e861ffc41e90df0e7e4554041859d0342412c0dbc771144643448d884fa83433f143f1873f058604042ff827703420b5445941a183ee3fea0c7cfc51042436a0c2cb1f2aaa11345a9417393960f9a036d57700da100203dc07b10e105860f5858082b7216c04485f71541044e953845705a1043e86e90e308da3d9207ecffd024903c612d8368818b16643e340c1879a4baa05dcf9f05463f8205ac4c5045902962bf942d12e102067448e39048608dc7258e1880c70f0c1e2908a803700840a0801b005f014c35c401b805e00840a080bb0102150c017801b0ab20084207814100a6283c8f58071005602943ce932d112a45bc0f48063016902960108543003600bc2ac840f0282283c038802b0bde) (ReplayFast.packedGroup 6 0x1482104c02b04f907fe03884e083f701c49da41f9805615920fbc02b0c5d07d6038857083e701c4a2b41ef80e2519a0f3c07125d90796038886c83c701c443441d780e228020e9c071140d074603889f8839f01c450c41c780e2285a0dfc02b0a6d06ee03889fc836f01c452c41b380e228a20d4c0711435068603889ec833b01c4516419b80e228920cac071144d064e0388a2e831f01c4528418b80e228aa0bec07114ad05ae0388a3882c301c451e415b80e228220a3c071142505160388a32825f01c4524412580e22812091c07113cd047603889e0822f01c452d411380e22882015c0710055043e11b82a703f504367d382c32111042e0bb813f085e236a066c199010100e67198e6b1cde033473793490a8a49047098243003639d43de87e3058600e43a340cd819639ca01cc59d0f7a384c201820d1cda00e4738835f027e4d4c00d81ce80730784709816b007211bc00d8e7481930f541bb80c881030204ac18c6c81030334559810b18360204625410b819a2acc0bb8c6d23c60cac5968071146207643ad8ba904c62db4056826b17f2312c0a88729099d040e96b834d02a61a8a07fc241047e3bda07dd3631cb103be42780270fe503ae1c383f880b7016c0758fbe80b7016c077958b0f7903be08093530ce23eea02dc3bd079603ec7de93491f6e3ecc2ce93531f7638cc75180ef06be0abc9b18fb90f7a03a400d8fc100b61f2c21540ef9f6603bc7da40fb81f6135c2ce85ff0d45032e2ee80ca81d7177407540fb80363f02075cfb7019701c406540e7807e05f2072c4bb022d03760f4822a81b70c4c01840a19d4e028478280db1d2e006c785846d1dde037432082751c32078c37240dd81b63a5c00d8f0b1d4e212c3a38727106e0284782846d26aa039c76687dd03a23c0c22b84730945036e9b18eee81434d4c777408198da020419e81c281030284a78807114620224935828f16da02bc0408c5481a701c4ac1844e814f00240534081a5d61a940f58b130582480c0b18147082501160a18009898a0024022812924b21d741cc86cb25dd01160048265026a066416d8015003a0bc4069932d01b62cac09481bf24b2106412f80450d960e9c224808106420d12069c009014e042c094925903d61b2c06980150cce1bb2069d2590d9604a41cc80e50429029e30891a70f6e26e4004813503d6469c12480dd1c1a115c92c86cb00e2066407580fb0206098405381c501a60bec07f8c5681a7286c60d8aa1110e304460980d3085a035c38c81b30e564b3c60b41038012383424982590efd03fe17d8a3318e2051420b40fb818e2c4c249877e81d7469c038819925d609e2072c4c5045d03761dc855d24b1036e03885712631028605091a70dc201c49428a3313c2139451286d9145a0c344f640a1a34e1b840cc94f1250a135c27280a10866311c129814d13aa2c8a050d4f11566312c634830d03850026038885b0142002418d843301b900260508009019a17da004c0a102ce01c418d815b00124aec4db400981ca0284038885b0d2e26dc043800901b503760cc85ba8143033406e8b6504ce306c05080e5972a1e92050c7a501ba2d94038885b0dc2139418b831b02b62c5460b81eb1542172c03885a10142137460885c7025e204407d8c15087e3c3206ec0dd0332306a06ec123162a01c442d80ad01a616d460e86d709820c6a004c2f9001226dc21d8071067a0cbc5488bcd00a619bcad692d702a605ea004c2f9123a247c36c807110b607741ba828f0f2606bc05480ab0e621c7c06a800908161e948d38a91062e040c0b840db887601c442d8c1d01b6177413389b716de0374a42871f048e0a1c5fd40dd80e203740a240db80e2036c06e8145136d036e06d80dda34e1e9206dcc1d29e231c4038885b03ba260c4c28ab5136e507c19e89450bd21e4c0d780a90156002439881710816040c18b40d383b2077455040cda34e014c0ce40b7816e396a065c0cb089e15241d640cba4a60f3c20f40b788123972059c0b3122e02cc91f829b080a09fc1d180430bba1524038841f079600ac8d0847d0d9d02ce00d818281630fb47cc40a380e206a204fc57d26a1023e03885c500561222041d4df02ae0d6203ac339138d01ce11182e680df47740758243152d01ae9b1800080cf01cc032c07124d1018e136812480c3562c000405980a610e2026c9112a9501162a2840e800f001c000403b80e2457200cc69f2309001e2a2923f008a0a6c16682c72692001c80280411d0e444c82f8fd70d820b7439f874b0aa6013487d4007a47e006420880071cbe390c7298e851c72386416e803b0aa61d349b8400780b2451c0308fa91f023e744ad800680c314fc10387470e120184508900280c314fc10387450eee1d1c384806114224c5482940618a7e018c98340598c8e3fd472f806312ba3ea200cc545213a3a2c80380191fba451c16e80590c8209d487f87991421016698a87790e120e441de93a2808b48fc022850500a60e8c0218159071e062c13a8a0f077a383442385811fea010484a9099207e0b7c845404580a60e8c91f804302b2062c08e82750d2e283c70680cd108e05847fa8041212a397c84e903f0622422a005c48104fd000600090290332002c2a093d880170004814907f1f8a4384022824304823bbc8558059001650f413280db01ba)) (q (ReplayFast.packedGroup 6 0x398400191550746039412740b7816e0cd40548e59019648ec35140b78152040472c80810a3605ba054c0f701f602a2055d14d079602da054ce69066a02a40408e590196399c9a58679008200e4718846d034902a670883351cd2020472c80cb1cce38c418c820d1cba0d7c7308467027d020672c80cb1cce0fd43ab851b1cb901c6011813a80af4d4c0004023871620e45ca802301b2562c24a9583102204048d384d700c201c4272804d00ae01e404082230866181c0a24079821610bc2188607022d015e02a813d005901560408223086604740c5819d087e11c43e687cf0fbe1ccc419837d038e09ac0d4404d80aa04f4026405580aa015c30384b902c1015e0928435176101561138222809b00b439b812a805b4cb401640239072008c27f8059026e12d408881192b1620440f584c5001e00840cc80792362015402b804d06a21972026c75d0d4a075407c804d1319015e8f18487125a050c16886a501e2291202ac023107212d40888119098a01e40cc83d123c6018407380f8804720e40758839004212d409b811102320dc4262881103d60664243882702861d740ea802305a231f42e8815f009e0a72011c911288a0852008c199184a469c1298843162e021c1b18c21027e4b146078849037e30a44a98957184e0aa402a89db0bfe004406b87170e3e1f7c40985cf07de167419884a51845004661383631842309409f92c5181e06fc614884312ae254c8d3825310922c5c04382a900aa276c24c8627035e06c4008871b0e321c7c3e9872b102611e42e7846708c648b2008c843015202ac0d781bf1852309409f8c2706c630849628c0f12ae254c8d3825310922c5c04382a900aa276c30186010bfe17540eb84990c4e035402b820f1026567c2e783ef0b5e16c428c859d0e7a1dcc252801105fa308c22184db0736008a107c0870e62060423384631c51015624c8627105620a438f8181101e035406b84430882567c2e7805500ae02a437d85af0b62167c39d41d7810e181c083833f13b620ac398871f235906feac18c24818f021c0504089833202245cf81d708662e62044c20f0111031606386a5169a07d40628575037e0a2c11b420fa58a2e72044c20f01122a0a107d1a7173902265cc81d70112083a069c3bd046612d40d5811b0056087c00d86dd013e0b0434280d3095e061c1de916f038200b415c87ba81a70ef40cc809f01a641fa160c11b00361b74453426d811209b2132c01b04c909b635c80a08467006c36e809f09620ef408d814122de14c20d5c4b70236023c0d5823315161b74136802b0036046c45384d704de0ade0cc8bc684df074c5ce86db07bd08ce0d5808f096e046c10f826f068e08cc1318b591516074c5c9836d178d09b60cc823283572bc4047c4b7011e06ac04f826d04ae00020d5c21f0b5a046c04e8351065615e40e1825716122c7a047c21f06960d4425b802b0332023c0d5857b0cba171c22e954a8357087c1a8927d0cba171c0d540a38332028a0fcc01b0dba07e434d421f8036087c1f141b9a416476c0dc92bc80c709bc03142b1808a26e2157c4ad236d0aae1d7802a801f177400742a7850e0f4a152c2870ad5040e1438102805f0a6c0174287a34e00aa13ad5bb0b8109a60cc8274849300ac43e4151866e054211fcc8909ed00162318004834714f48ba81a3248d087eac1802a841f02840fed27d000107c60ec83fc835711740004191841e06420cac6d9198106460ca81aa82b7115ca6f40b38166177401583af01f303e4153815b010102ee34c868f250a00aa059c3ed000102c605d802a805f00bc00d80b3190a11ac64580b081eb162c29940bb8036177420f91cb0cba11144b288ff050e163c47a87c680d7010430280ba805f00bc03582950bba07c2061cb13028501ae0798140805f17cc015c06b0bba03d40f8938f005e15041e791a1047e00ac061402f8bba1ae496e865d005e15043c18bc481d7177407540f58bba03ac035c54100d5039e352865c80d717740f8806b003616ac2c680e70456122c2be81fd04d203d415240e78bba16ac2c694d7271e039c035801b0142064436e84b10afa56341d9811b0a661cda0c8c0e70bba16ac2c6806b088a030e0fe80c281cf177435c92dd0cba120c0fd801b028206440738249007e1cb4376406b819601ac0a040918122087a152c5dd02ee04fc219812e80b7016c7d8419b910a53b20a6d1b127120a1203cd44900f221c2095c253174631140cd8c47020e07640a6812a832b0774091415b854a03e42128194821710c4217815a80e301c4085410380e2040a073c07101cd03f603880fc855301c428542a780e2108a152c07107c109a60388268823701c408d412d80e215ba015c02b025909ce0388272853f01c445b429d80560b5a14bc07107690a3e03885f8851b01c45ee428780560a720d5c07103550a0603894b8839300ac0e4427d80560f0213cc071074d09d6038844a84db00ac1df415380e2054a105c02b0415076e03881da84cf01c442241b580e206d2132c02b0941097e03883a484af01c424f4079805601e212ac02b06b903e603880f8849301c41b242478056268211fc02b0dbd08de0158918833f01c40cf423380e21182115c071089d088e03888fc844301c442c421f80e2169210ec07123f5085e0388892842700ac433420f80e2) (ReplayFast.packedGroup 6 0x32d2069c135009e4cb400e93df0261033e050800f0439028e45180c480b702cc02d8edf048642ca02ec26300b9017e0cc80aa80bb003c0db8005001e4b745c080ab0332087456981d906da4a3c6068717068e017a002c00f18de046c0024031818a1e0c44e400598de02cc00d85730146098c37485a70346001447483b7006a00c4067809b275e060cad98290806300d405983b70346017401880f704fd033e01a80b312620ddc15d82b5072255b2002c1a3016623a41db8035000a026c42f95b3045202fe94580a9822a24c2051cc6f043e050c63785730036033c05980a901a60e4436e808f0cc612c40e4862d017e483c0ff806f0145034e04781408153050c63785730036033c05980350152034c0c19409162603dc0778b2881a700d41c880d301c6090c0f693af2669038e7e78035190a00d41518f9881a7050c059940901e62c4c07b93352a9502a601a801b016600141c88fcd016600d400280a9214a11aca0480f3230a0322054c03501660ae41569043281203cc8c28930800b02a47d680052149033e63780b304c900f601e8ede818b0b540c180348137014c34f875b2231020e04180628113006c03ac2b305b200d2038c00f0dc60d1c337802b0d3a1ae40a992d680af179c5e54035801e00d4038805700a601d42c080798afa046a03ac1df0ea1015e57880710112074c0ee82b70db601d419583750f261cc401a805700562a2c0d4826f128a135c0d78171020205040d5801f0b0101d601a807115e20adc02b802b043e160470692590c4a4a8c0a984d704de2a2a038c07103a64b7454581d915e206a41b582b700ae4a3c93d87171726187c02fd1bb0cde06e201ac2b700ae074c03c8b590b6a02b401a80890db607749689501076208f4578403580ea05040d5800300ea07a409d811f00f20adc5ac85b503a61da45c68783243a1f245e0862b05d201240568141092a0cd401a80571416031402f870701361c946fa810928ea03a4071876f019e0602062d48b0ba901e613181d3056e022419187930e3e1e3c3e980750282125419a800300ae2bc403c8a0b06fe2e9c2568bc11776189c86a8467041e11e423b8121037d01d615b805703a6034c04483230f22203c03a88f716b101d60e982b701a60224191878f0fa601e4505805300ea040c5da92eb2b6203141cb83a11175040e0e982b70dae2a2c02b80af128a2bc2069c0531516026e13182b700ae074c5ac8af106da09ac5c9407580f2282c03a809b0082014c02b8af100b206a476b409b892a46dc3fb407583a6014c54581d902020adc02b80890db60c8c3c9873115e201d40d49239128901e62be809b00f2022204dcba7064e2f040d58041092e028a03ccba706d6034a038c26316b1015e007813c80ab0dac0a1404d92260002016c8790d39007e7069259004e4892007c8390136560c026800f003e1b848d38811250a473401184e500aa00b40668145156a10cc13640558dc24a1427284d7239a008c408809b2b06013424a800f003e469c0168057019a10cc0af811d0c0e041c02a402da6a20084000807100f253b4016409b809a469c0bb8551020610bc04d410382ee01343708103086647340d941038aa2469c04dc25f014101c614291b10a0201c40a685130a5a32c2038c6a90002100c3cb404d83d6125400f86e1234e142409f84d709ca01c4ac18811239a049c9a8804d000101c637091cd00e1003e3709583001e4a1200fc0b3172a1b840f591cd0046026c00f86c50d0a19bc16985b70f0613ba00fc09b0dc247343ad8839102207ac08191a704360d2c0ae81d70ab6007c0e0415d81f2015a081c6e102b902ee96e801b0206030c14380bb09d21accab583e907d61efc13440bb8206030c8df92a5046a0a940fd91c122d202ea081d4550206480a05dd2d724060a9c8d382870a3602ec33c864b027a05fa05dc2a7234e0a1c3519445244a0d4c0fc818302860dcc5d7858107fd02ce15581c3005602ec8f180b303af4bac0a141c38056560c19241bf806a042439191808353176c0e9400b8c72002c4e641a5849a050a0ccc435036d00a60cc802880f3066403c405583320152026c199009906560cc8194818b066406240fd833203f20bbc19902ed068e0cc8272834306640e1419f83320a3a0cec1990a45066e0cc84f28317066412b40f9833203e20bec199090d05be0cc819e82c30664115415f8332088a09ec199044104ce0cc848a8257066410b412583321b5208bc19903e9042e0cc950e81f706640f740f783321172078c19903cd03ae0cc8c9e81cf066465b40e583322b4206cc19917dd03560cc817c8197066460540bd8332274a05bc199139d02ae0cc8cc08153055c2b18fe4810304cc0cd403d81fe3a9201cc1a7032100a60e18297164a10b40d0400585860cd2001ce5f1c62396406580a901ee39a400280031cca020473380291c2200e491f804108d2068c11f8313240603dc0148e110072396406589431cd2399c29d85451cba02ac1c840399cb2032c0548e691cca02047338335063211bc0d140299cb2032c05480f71cce00140018e65090a02f419a83191cba00f41c9934b0051001672c800526923842002ce311cb2032c7338e450b0a020411c400381ee39a472c80cb1cce02dc72e85830152399401c80811c620af412082bf0f5a0cd400283930ffa))) (q (q (ReplayFast.packedGroup 6 0xd2c026801f006a04ac02384390141017e0598075087204dc13d822501dd014605980c9056a0aec498404b8166031404d80a8807f12cc2be804b00a2052c19b826325ba1d6c01a805f170207cc01f821d195a054408384e680bf098c3ad888b003609ac06e804b00a24b7401a86b90122017c038860702ee01f42e6812e80e302cc064405f96e604fc10c86071d8d0146135804b04c6032c0e78c0d16c6076436b85b5015a13045ff404ba5ba012c1358a9e80974b74072826314fa012c2d08252809703940918bcb237620242be8ad30dae1e6c129403f83b212dc0db4011802201440cd4011802200fc0cd4011a5ba02ec02580b30022017c1e791b080bf4d2c000404b86d6050c02880530095014600e80bb0d4a003c099404b81120d5401a80478036273200fc191009a050c00e849500e201dc00f8113096e12b436d8375036e063c3c787930f16189c3e987310ef6011c13a80512771011e08983750f261cc40db8ce902f205240828046803f01dc0c88143003a007c25b8c3f0dae012c02f8c2d0b661304008404b815e017c616401f80ee01340c880710286007424a84170db60dd43c787930fa61cc402f84b7095a328464c8627003e06bc0d889d50c1e05c200fc627134a26a40c883750f261cc43c788250fa602cc928804b09ae09d4326801f17c501de026819100e2050c00e8495016602f406a81cd016e12dc256819d032a02ac073878f0f26189c3e988250e62017c07580af24a2012c26b82750c9a036400fd259003e4a8a025c9f1028600741de89d502f206b40a48105009611ea038c17700be04bc61884171929017e0a180c1003901360a1801d0966099c0a1801d009a021c25984b7043a12b424a818f0322021c0468085008f189c0a1801d077a035408981e503c6489c3c7878b0fa61dec4f880470006014614f92590d9604b4706827702520e6410a8165039d011e2058097008e11ea026c143003a01340458252809b12cc091401d80be00fc00280b300360074012c0c91262191c760401d80be007402680050c821314ac58263007e0144059949f0a6623e407180d304860c5c24e8ef2803b01340028641098a006c0be803f00a20314189822f002a00740128299026a124202fc04d000a1904262801b00be1214a2383130189017e93e8b13007e014402f8261038a06f4125853280bf2c4c026803f00a2097429993e70102013a026c03f000a02cc00d804d0ff2094432387b2809b0014028803f009a006c03a805f269214ca026c01b0166259c4b5855f078a037a01fc03f00e2013400d805905b10136038803f000a1904034801b098a18341318071007e01dc00d8069018a001432094ed269601445898f0100f20854365925900f6204422b804d062d01ee07b800080f302cc3aa4077807e0634038834900d20014320817d0036275c3c180a280e300fc02c801b000a1904262817d006a0144062807500f62c4c0078070807f02cc00d803f006a01dc49880c900f20aec15a4077807e00d400d80050c8213140be825900ee01ec0c1923f010501ee12d831304e208ba03bc0350666448c03d8074807f01dc007803e80f70c744384077800a190403b81030216085203cd23f020501de0028641098a09644888871000a1904262825b04b2006c0be80c502f64f8c1178015004a0a640698421071e01ce07c800080a3098c028405d86a200d2028c051001e058406680050c82029c03983230f22203c02e85ce80e7003c0c9405d801e03342d08c4880a3003c60c403f816605844b84005800a560c02e403380e608940fb400580a2050c01f805d000a00cc01a807900360d5c04f85670ae601dc07d80b880ef2c4c2e38225042500ce14d805100ba050c126803f0166006c03b825b01b603140ac807b238a00ca06dd5b3058e0b942e2814080ef014400280c300ee03ec0fe4033806602cc65a80db01ea081c3a28777262a3acc1218ffe81eb38d47bf804905ba0fec10840db8166413c76582431f31020e64285d7191d01ee228806911fe161a03bc051028600140598b1301f6552a028c0770106014404d810280ef006c028803f00ba1ba406d865905ce01dc03d40db80ba1ba425888ff0106001413186f701e9020e04f805c80a3017404f801b00ba56cc01f80c500ba01441a7834306f21ba40598083039613bc2bd86b901c1020e01f83790275014602e803f06f21ba401a818301b60014ac18071162601442fd808280e303ec4e64051807e0de402e86e9006a060c06d80b300a2226c03880e080a308240e586f523260a5414980fd050216fc13e403f821203fc02e80050036169c03a80e911fe050c01f80f304f2215c37680512b1614ca084c10901ff017400280b304f625c40f083c501fe1fe2067c0b3019d042600d805900e903fe00d85a70cc2050c074825b08b6082a067c0ff007a09147e6405f84b20144033405d800a02cc02e8143001e017c067810904b2006c03a83d912e10426059857e819f0014007805f00ba050c05980610f06006c0be80cf04c21b2ca2289cd2a96496401a8197275e26c2067c00500ba003c02f8061003603140be84c50286096c1899447045e09c41aa80ce820702cc0704101869600d2077c0b300ea10e409c827b04b2199c0ea822f02c6559c074c2d1224600d2028c1890d8e01441f840e38166) (ReplayFast.packedGroup 6 0x1ddc018d087209e3ffc87790f705ba05d200cc0090031009e2e180270012003401091c5006e004c14d82070e7e1d1c77b871301d20f3422980310022007407081a306860f9a021d04f21ee3ffc07690e88063421c00080d1209e3ffc0498230804f170c006803700260a6c0048021238a081c39f874b0033421c82790cd061e3ffa006c01b002a0024074828d0b86003400c803700260a6c5ed87450eee0194018400d8032170c00a804300360ef4026800901d20ef401b801305362f6c3a387130286068c04d837b0686009c006816c8087170c29980198b8600540098009004203a403480190092010c1e680cd2aea16840078351011e0ac2021c049002a00842e1805b0085012600c80150012008407480690b8600dc009829b17b61cfc3a583bd00da0c7c0248059049a007410881a105ba10bc1fb405986a2050a00cc0150042170c02c801904c6004402d83cd001e2caa02dc24d001203a4034803700260a6c5ed873f0e960194a51401980260a6c004802101d201a401b8bdb0e7e1d2c0a181a30686019400c805b079a05ca02dceb31dd63b541878eca80b3170c1de8043009b007400083bd0099010e004802101d2050c1a880128033004c14d80188063002477c8eb31daa3b2c779802f8c8e4c52013c02700021fd44b4402781420f1477940198a7a043c75d40158012006c0624013806a170c00d80090105004600880468013170c004801b00260052004c0130036002400c801d002200c405981a7004d0026009801b05b203cc00c82630232087c02d8009005e0a2457b8254805f0a6c00d80130032098c02182d900b2087c02d8009055647141018745100e4d340178317073a003c03840098536002400180991fe5016e009805e80b30064131801300360b643ae80430536093402c88711c2a174410080c30e8e1c2402d807305560f34259819f068a517202dc3bd00e500be009833b269a178483687b9005d010e00c801300360b6407982830eba4964ad9811902521b2c376804301621892021c119027221c433388b1053a0f34262403d934e01e2018c0cf00b500be41f90888033004c00d8019002b005401a4029a4161894a9240198eb6050a00ac86f0de642d2009c029007a004c1318015090200c40be401580520b1c021401380520b1c150801500ce006470a82c9003600f400b8035005e004c0a180c3049a01ac0378317126101ae01a802f238a2c1410281a10f721cfc035874b27d63fca033c2c706262174117401380ce04d401482c70542004c00b80c305c5019e01e8029058e005c0be94230626050c507928d24b100f601482c7002e03cc00d88ff2b661b7431d4029828200840a08067006a00041a8803d005212cc0088124807b00f40a1406782ae043419a406585ea000201ec11702f62c4a013c07500ce08ea00fc065007a01ec0a1801b010e007c58986a527c6480c0f68100803f00ac00d8065004e004404385c31dee15f40b380250492007a012c02b004a03c4930406582ce1ae201ec01b00ea059c0158087003601ec0aa8143007a161c032403d8b8600f203dc02700a3098c018404b84c60152013c087008e012c028888b008e0d4401380350142026c3f94051810e012c023802b003a0284371805106a200d404d89cc80a31a7433580a48097011c44581670056011c07b807b003a153400d8351006a012c03e93af01e6014203ec6e30a1a0a44365925880f7006c1db407983160612038c3fd0eb62c7c0d0821f00e213f419187930e3e1e3c3b68b03028607745a9802b04ee51d45e481b1023e2d2420c809d15360a2403c8fd5029d01e636982150eba0c7403c8871048e01041d589a680f30cd40a08169095a062c06b40718eb600ac09482f31c1a10743128153153501ae3c68b1b09362cfa018cbbf005607a4157857d11161d6c135805301ba01c44d1806b003600c2035c035002e4a2c00d806a80e300d402980110282026c00d80be80ab003c02a8b69111601545b4834700e2003c56f40718eb607a40388077825201fc09d4071801e01dc03881bb17024b7453e808703b21d6c01a8b5f058a01f2038c64100e101de0078b6280e315f400240538ed2010e00b919c8053011c0144017802e010c029916f10be01c402c803500ee01e403d84af265901ee0d0817d03a2006c9968435026a002a03cc05900e2014c42f916f008601dc01a864102fa006c9968811026a062c0054077806a02cc00e80050c82006c9968135098a05f411694910151010e03b804300a6217c0388059006a005c03d80790036025203dc0b3003a00140708641016901e6038807902fa0224a48407980ee010c0388035096a56cc0c591310171005e03b8043002e014c42f8071027200d4040808500f22c9c01a807b15f602260078a98810b0014023864102fa1ed2040c081003a00140238641003602d402540819c1a010c5938afb00f201ee597801b0c0e0bdc8444079896a2caa03bd23f054200d400d808280c305840304071802212cc02c816f00a606d4050405f80be0ef4030405f877a222c023804d801e062a023c01d028500fe24e812e803f04cc063825280230044023803f028602cc00d801f0c4a01d40749259026e0cec29680ee803f00fc1e78143008e4b9c259832b003e04ac0004047896600fc0a1801b079a4bac008805f0656)) (q (ReplayFast.packedGroup 5 0x3c1fe800100a200044458007134e002400380410002000c5a982f700a62c0a004c00106f2001c0258003002e000405681a10b6a0d840c58b532b3e4b741a38809013a2b640f8850f023e04ea003c0010b4e001c0c5801b00020decad980030cc618b400540078002027c19380630006005c00d80148007003c015801b000201743718029076e00b2000c00f0002069400185c3034e050450780070aea15f4017800902522724035803d04d10026582805f003e241c0304007808e068400380030072170c0d2805b006a0032003c003141e069c00d81a5000215cc47f8043043e1b74019896c8007000400b80210b860152000c00f0056170c00081a5003605040138031001200442ba8569005e001c074862524b20c5c00194d100ca4d32003c02b000205042e1802f0012009c0d380370202383427e8007003e004c01d9203236205aa009c001034e0504004802b0b86006c01780371c1a13f401180c30d720092003c5c3000200ac0a08101004e069c003803b24060d6a003c001034e0504061812b000d00460048001007206942e18047098a0684006804900890026000857d0b86016c0094001801e06942e1801100120f340268125000100260d285c30022125403781db035613140278009009313f4024805880df170c20c845300b2004a027c0111655012609a82ef265a013c02491e880ab061c017401d803a0152036c29b00ed005e14d801680a70a6c0294035814e0152019c03300a900b6016803480d70a6c03f4045808a00d2034c24d01b9013e02780548007000c54b406785362272032caf700a9018614d890480bf0a6c386405b8006527a02cc0030f750136975805480930a0c01a404384c2015201ec22500a900de16380348063044401a402f80063e9a013c1190069008e0018fcc8033000c7c240158006056c0624013808e2caa006c0470079002602380790341000e009800d000600242e18019002a39fc00d857d01d203147418001090a191c04d800f018603c200ac01b0026002407480690189004e05985c31c2a003400180130536002400d91c5040e1cfc3a2874b0eee00647208e511d0600541e6802f1cfd0066004801b018a008c004806101890056006800300123904728830f1ced0036059801b002a170c006803700260a6c8e282070e8a1ddc0048030802b00542e18027001a00dc009829b0012006c07491c500d2081c036873f0eca00648d8828508aa010a00cc03700260a6c2e1800d00364714103873f0e960062013c00d002a00dc009829b0012009c2e1801b01d247140348048804f003401b8013053600242e1802700364714024c2070e8a) (q (ReplayFast.packedGroup 2 0x2400380050006003401f80408007003c00080070006005c0028641003a002400681e9111609ac034806d0f06019c0a381cf000e0e14001400d8002001c002800900060bdc0f4826b00da051a004c009001701440004009801e000400392dd003e09ac0728001003e4b74002801d15622a7c02b89dc800f) (ReplayFast.packedGroup 1 0x580010006472c0008007000a190400e8009001a222c1358069001e071c10c8018801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30807 : (runProg 6 (evenMask 217) (s30807,get4 s30807 0) p30807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h34 h48 h76 h84 h86 h88 h102 h104 h106 h116 h126
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,(R (R Z7361 u34 34) u83 83),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),Z4815,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1939,(R Z5683 u48 48),Z1939,Z1939⟩,⟨Z2968,Z6687,Z2968,Z2968⟩⟩,⟨⟨Z244,Z4134,(R (R Z7646 u34 34) u92 92),Z244⟩,⟨Z1260,Z5103,Z1260,Z1260⟩,⟨Z2223,(R (R Z5799 u102 102) u106 106),Z2223,Z2223⟩,⟨(R u126 Z3211 126),(R (R Z6846 u34 34) u68 68),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z459,Z4362,(R Z7797 u104 104),Z459⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5346 u86 86),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2493,Z6095,Z2493,Z2493⟩,⟨Z3351,Z7015,Z3351,Z3351⟩⟩,⟨⟨Z704,Z4580,Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5504 u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6494 u34 34),Z2700,Z2700⟩,⟨Z3594,(R (R (R Z7181 u82 82) u83 83) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R Z7437 u104 104),(R u65 Z26 65)⟩,⟨Z1048,(R Z4855 u48 48),Z1048,Z1048⟩,⟨Z2029,(R Z5719 u102 102),Z2029,Z2029⟩,⟨(R u126 Z3009 126),(R Z6735 u68 68),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4174 u48 48),(R Z7680 u92 92),(R (R Z297 u86 86) u102 102)⟩,⟨Z1291,Z5138,Z1291,Z1291⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5833 u48 48),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u126 Z3227 126),(R (R Z6905 u82 82) u92 92),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u15 Z525 15),Z4432,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1494,(R Z5371 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6147,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R (R Z7046 u82 82) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z722,Z4628,Z722,Z722⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨Z2769,(R (R Z6542 u34 34) u104 104),Z2769,Z2769⟩,⟨Z3649,(R Z7225 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R Z7573 u92 92),(R u65 Z68 65)⟩,⟨Z1094,Z4877,Z1094,Z1094⟩,⟨Z2086,(R Z5753 u102 102),Z2086,Z2086⟩,⟨Z3071,(R (R (R Z6769 u34 34) u68 68) u83 83),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R Z4272 u86 86),Z7726,(R u79 Z341 79)⟩,⟨Z1307,(R Z5162 u102 102),Z1307,Z1307⟩,⟨Z2319,(R Z5869 u48 48),Z2319,Z2319⟩,⟨(R u127 Z3252 127),Z6941,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4492,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R Z1525 u62 62),(R (R Z5393 u48 48) u86 86),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6212 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3489,Z7105,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),(R Z4680 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1825,(R Z5573 u48 48),Z1825,Z1825⟩,⟨(R u127 Z2847 127),(R Z6568 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3696,(R Z7247 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4024 u106 106),(R Z7614 u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1181 u83 83),(R Z5075 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2140,Z5774,Z2140,Z2140⟩,⟨(R u116 Z3114 116),(R (R Z6823 u68 68) u92 92),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z406,(R Z4308 u86 86),(R (R Z7752 u34 34) u104 104),Z406⟩,⟨Z1349,(R Z5327 u86 86),Z1349,Z1349⟩,⟨(R (R Z2369 u48 48) u62 62),(R Z6027 u68 68),(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6985 u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4536,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5447 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 Z2679 116),Z6407,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3540,(R Z7128 u34 34),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z786 79),Z4758,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,(R (R Z5621 u48 48) u102 102),Z1911,Z1911⟩,⟨Z2912,(R Z6635 u104 104),Z2912,Z2912⟩,⟨Z3735,(R Z7286 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R Z7411 u92 92),(R u1 Z7 1)⟩,⟨Z889,Z4823,Z889,Z889⟩,⟨Z1978,(R Z5698 u48 48),Z1978,Z1978⟩,⟨(R Z2986 u62 62),Z6700,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z262,Z4146,(R (R Z7651 u34 34) u92 92),Z262⟩,⟨Z1268,(R Z5108 u106 106),Z1268,Z1268⟩,⟨Z2235,(R Z5805 u102 102),Z2235,Z2235⟩,⟨(R u126 Z3215 126),(R (R Z6867 u68 68) u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R Z480 u12 12),Z4384,(R Z7802 u104 104),(R Z480 u12 12)⟩,⟨Z1464,(R Z5353 u86 86),Z1464,Z1464⟩,⟨(R Z2504 u104 104),(R Z6124 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3357,(R Z7020 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z708,(R Z4590 u102 102),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5512 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),Z6504,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,(R (R Z7192 u34 34) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R (R Z7446 u34 34) u104 104),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R Z4861 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2036,(R Z5723 u102 102),Z2036,Z2036⟩,⟨(R u63 Z3025 63),(R Z6744 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4182,(R Z7689 u34 34),(R u15 Z302 15)⟩,⟨Z1295,Z5146,Z1295,Z1295⟩,⟨(R u76 Z2275 76),(R Z5844 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3233 63),(R Z6912 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4454 u48 48),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1499,(R Z5377 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6156,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,(R Z7057 u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z728 15),(R Z4635 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1799,Z5548,Z1799,Z1799⟩,⟨(R u126 Z2781 126),(R Z6547 u34 34),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3663,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u86 86),Z7587,(R u1 Z91 1)⟩,⟨(R Z1100 u24 24),(R (R Z4885 u48 48) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2107,(R (R Z5757 u48 48) u102 102),Z2107,Z2107⟩,⟨(R Z3092 u52 52),(R (R Z6783 u34 34) u68 68),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z349,(R (R Z4280 u86 86) u102 102),(R Z7735 u34 34),Z349⟩,⟨Z1321,(R Z5175 u106 106),Z1321,Z1321⟩,⟨Z2338,Z5911,Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R Z6959 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4500 u48 48),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1532,(R (R Z5404 u48 48) u86 86),Z1532,Z1532⟩,⟨(R u113 Z2573 113),(R Z6235 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3496,(R Z7110 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),(R Z4696 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1846,(R Z5582 u48 48),Z1846,Z1846⟩,⟨Z2855,Z6588,Z2855,Z2855⟩,⟨Z3703,(R (R Z7252 u34 34) u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4033 u48 48),Z7626,(R u1 Z201 1)⟩,⟨(R u88 Z1217 88),(R (R Z5079 u86 86) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2148,Z5780,Z2148,Z2148⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z6828 u68 68) u92 92),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4326,(R Z7757 u34 34),(R u1 Z415 1)⟩,⟨Z1366,(R (R Z5331 u86 86) u102 102),Z1366,Z1366⟩,⟨(R u126 Z2384 126),(R Z6054 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3297 127),Z6991,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z688,Z4544,Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5460 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6423 u104 104),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3572,(R Z7132 u34 34),Z3572,Z3572⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4785 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1918 u102 102),(R Z5636 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6647 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3743,(R (R Z7295 u83 83) u92 92),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7423 u92 92),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R Z4831 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2015,Z5709,Z2015,Z2015⟩,⟨(R Z2990 u62 62),(R (R Z6719 u68 68) u92 92),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z267,(R Z4154 u102 102),(R Z7662 u92 92),Z267⟩,⟨Z1282,Z5117,Z1282,Z1282⟩,⟨Z2240,(R (R Z5812 u48 48) u102 102),Z2240,Z2240⟩,⟨(R u126 Z3219 126),(R Z6889 u92 92),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u76 Z488 76),Z4404,(R Z7825 u104 104),(R u76 Z488 76)⟩,⟨Z1471,(R (R Z5359 u48 48) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R Z6131 u34 34),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,Z7032,Z3375,Z3375⟩⟩,⟨⟨Z714,(R Z4600 u102 102),Z714,Z714⟩,⟨(R Z1761 u102 102),(R Z5523 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2738 113),Z6520,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R Z7200 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R Z7472 u104 104),Z35⟩,⟨Z1075,Z4865,Z1075,Z1075⟩,⟨Z2043,(R (R Z5734 u48 48) u106 106),Z2043,Z2043⟩,⟨(R u127 Z3050 127),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4258 u86 86),(R Z7693 u34 34),(R u15 Z314 15)⟩,⟨Z1299,(R Z5153 u48 48),Z1299,Z1299⟩,⟨Z2285,(R Z5853 u48 48),Z2285,Z2285⟩,⟨(R u63 Z3241 63),(R Z6917 u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4470,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R (R Z5382 u86 86) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2536 113),(R Z6184 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,(R Z7070 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),Z4644,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1810,(R Z5556 u102 102),Z1810,Z1810⟩,⟨(R u63 Z2811 63),(R Z6554 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3680,(R (R Z7238 u34 34) u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R Z7596 u34 34),(R u65 Z129 65)⟩,⟨Z1142,(R Z4890 u48 48),Z1142,Z1142⟩,⟨Z2122,Z5762,Z2122,Z2122⟩,⟨(R Z3096 u52 52),(R (R Z6808 u34 34) u68 68),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z366,(R (R Z4288 u86 86) u106 106),(R (R Z7741 u34 34) u104 104),Z366⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5187 u48 48),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2344,(R Z5987 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3260 127),Z6970,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4516,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u126 Z1539 126),(R (R Z5412 u48 48) u86 86),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u49 Z2609 49),Z6299,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3506,(R Z7117 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z754 79),(R Z4710 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5601 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2883 u24 24),Z6608,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3718,(R (R Z7258 u82 82) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4038,(R Z7635 u92 92),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5083 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2159,Z5786,Z2159,Z2159⟩,⟨(R u127 Z3162 127),(R Z6835 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4338,(R Z7762 u34 34),(R u65 Z437 65)⟩,⟨(R Z1390 u92 92),(R (R Z5336 u48 48) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6064 u34 34),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R Z6995 u34 34),Z3318,Z3318⟩⟩,⟨⟨Z692,Z4558,Z692,Z692⟩,⟨(R Z1628 u24 24),(R (R Z5474 u102 102) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 Z2687 116),(R Z6452 u92 92),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3579,Z7144,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z794 79),(R Z4791 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,(R Z5648 u48 48),Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z6659,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3749,(R (R Z7332 u83 83) u92 92),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R Z7430 u92 92),(R u65 Z22 65)⟩,⟨Z1025,(R Z4845 u48 48),Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R Z5713 u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z2998 126),(R (R Z6724 u68 68) u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z284,(R Z4164 u106 106),(R (R Z7669 u92 92) u104 104),Z284⟩,⟨Z1287,Z5127,Z1287,Z1287⟩,⟨Z2245,(R Z5824 u48 48),Z2245,Z2245⟩,⟨(R u126 Z3223 126),Z6899,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u76 Z499 76),Z4422,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1481,(R Z5365 u86 86),Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z6139,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R (R Z7041 u82 82) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z718,(R Z4610 u102 102),Z718,Z718⟩,⟨Z1770,(R Z5533 u102 102),Z1770,Z1770⟩,⟨(R u113 Z2745 113),(R Z6538 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R (R Z7217 u34 34) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7488,(R u1 Z40 1)⟩,⟨Z1084,(R (R Z4872 u48 48) u102 102),Z1084,Z1084⟩,⟨(R Z2052 u48 48),Z5741,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z3061 127),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4266 u86 86),(R Z7717 u104 104),(R u79 Z331 79)⟩,⟨Z1303,(R (R Z5158 u102 102) u106 106),Z1303,Z1303⟩,⟨(R Z2289 u106 106),(R Z5858 u48 48),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3248 127),Z6935,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4480 u102 102),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1511,(R (R (R Z5386 u48 48) u86 86) u102 102),Z1511,Z1511⟩,⟨Z2541,(R (R Z6195 u34 34) u82 82),Z2541,Z2541⟩,⟨Z3464,Z7096,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4660 u48 48) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,(R Z5567 u106 106),Z1815,Z1815⟩,⟨(R u127 Z2834 127),(R Z6563 u34 34),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3689,(R Z7242 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4014 u102 102),Z7607,(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1158 88),(R Z4899 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),(R Z5769 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u116 Z3105 116),(R (R (R Z6819 u34 34) u68 68) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4298 u48 48) u86 86),(R Z7747 u34 34),(R Z379 u24 24)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5315 u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2353,(R Z5995 u68 68),Z2353,Z2353⟩,⟨(R u63 Z3271 63),(R Z6977 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4520 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1553,(R Z5427 u48 48),Z1553,Z1553⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6323 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3531,(R Z7121 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z760 15),(R Z4716 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,(R Z5613 u48 48),Z1893,Z1893⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6624,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3725,(R (R Z7274 u82 82) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4126 u86 86),(R Z7642 u92 92),(R u65 Z233 65)⟩,⟨Z1236,(R Z5093 u102 102),Z1236,Z1236⟩,⟨Z2212,(R Z5793 u102 102),Z2212,Z2212⟩,⟨(R u127 Z3166 127),(R (R Z6840 u34 34) u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4354 u48 48),Z7770,(R u65 Z447 65)⟩,⟨Z1401,(R Z5341 u86 86),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6083,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R Z7000 u34 34),Z3324,Z3324⟩⟩,⟨⟨Z696,Z4572,Z696,Z696⟩,⟨(R u88 Z1646 88),(R (R Z5490 u48 48) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R (R Z6467 u92 92) u104 104),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3586,Z7162,Z3586,Z3586⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4797 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,Z5669,Z1932,Z1932⟩,⟨(R u113 Z2956 113),Z6672,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3773,(R (R Z7339 u83 83) u92 92),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R (R Z7363 u83 83) u104 104),(R u1 Z4 1)⟩,⟨(R Z886 u20 20),Z4816,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1940,(R (R Z5689 u48 48) u106 106),Z1940,Z1940⟩,⟨Z2979,Z6695,Z2979,Z2979⟩⟩,⟨⟨Z247,Z4138,(R (R Z7647 u34 34) u92 92),Z247⟩,⟨Z1262,Z5104,Z1262,Z1262⟩,⟨Z2224,(R (R Z5800 u102 102) u106 106),Z2224,Z2224⟩,⟨(R u126 Z3212 126),(R (R Z6847 u34 34) u68 68),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z466,Z4370,(R Z7798 u104 104),Z466⟩,⟨Z1447,(R (R Z5348 u48 48) u86 86),Z1447,Z1447⟩,⟨(R Z2501 u104 104),Z6099,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3352,(R Z7016 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z705,Z4581,Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5509,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6495 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z7189 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z7439,(R u65 Z27 65)⟩,⟨Z1063,Z4857,Z1063,Z1063⟩,⟨Z2031,(R Z5720 u102 102),Z2031,Z2031⟩,⟨(R Z3015 u106 106),(R (R Z6736 u68 68) u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4176 u48 48),(R Z7681 u92 92),(R (R Z298 u86 86) u102 102)⟩,⟨Z1292,(R Z5139 u102 102),Z1292,Z1292⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z5838 u106 106),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u126 Z3228 126),(R Z6906 u82 82),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4434 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R (R Z5373 u86 86) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6148,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3413,(R Z7051 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z723,Z4632,Z723,Z723⟩,⟨Z1796,(R Z5542 u102 102),Z1796,Z1796⟩,⟨(R Z2775 u62 62),(R (R Z6543 u34 34) u104 104),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3651,(R Z7226 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,(R Z7576 u92 92),(R u65 Z70 65)⟩,⟨Z1095,(R Z4879 u48 48),Z1095,Z1095⟩,⟨Z2087,(R (R Z5754 u102 102) u106 106),Z2087,Z2087⟩,⟨Z3075,(R (R (R Z6772 u68 68) u83 83) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z343 79),(R Z4274 u86 86),Z7732,(R u79 Z343 79)⟩,⟨Z1308,(R Z5163 u102 102),Z1308,Z1308⟩,⟨Z2326,Z5883,Z2326,Z2326⟩,⟨(R u127 Z3253 127),Z6942,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4494,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1527,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1527,Z1527⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6220 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3491,Z7106,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),Z4684,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1827,(R Z5577 u48 48),Z1827,Z1827⟩,⟨(R u127 Z2849 127),(R Z6575 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R (R Z7248 u34 34) u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4026,(R Z7616 u104 104),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2142,(R Z5775 u48 48),Z2142,Z2142⟩,⟨(R Z3120 u92 92),(R (R Z6824 u68 68) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),Z4314,(R (R Z7753 u34 34) u104 104),(R u1 Z408 1)⟩,⟨Z1355,(R Z5328 u86 86),Z1355,Z1355⟩,⟨(R (R Z2372 u48 48) u62 62),Z6031,(R (R Z2372 u48 48) u62 62),(R (R Z2372 u48 48) u62 62)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6987,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4538 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5450 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6408,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3542,(R Z7129 u34 34),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z787 79),(R Z4759 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,(R Z5628 u48 48),Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z6636 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,(R Z7288 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3827,Z7412,(R u1 Z8 1)⟩,⟨Z934,Z4824,Z934,Z934⟩,⟨Z1983,(R Z5702 u48 48),Z1983,Z1983⟩,⟨(R Z2987 u62 62),Z6711,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z263,Z4148,(R (R Z7653 u92 92) u104 104),Z263⟩,⟨Z1274,(R Z5111 u48 48),Z1274,Z1274⟩,⟨Z2236,(R (R Z5807 u48 48) u102 102),Z2236,Z2236⟩,⟨(R u126 Z3216 126),(R (R Z6868 u68 68) u104 104),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4386 u102 102),Z7804,(R Z483 u12 12)⟩,⟨Z1465,(R (R Z5354 u86 86) u102 102),Z1465,Z1465⟩,⟨(R Z2505 u104 104),Z6127,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3359,(R Z7021 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z710,(R Z4592 u102 102),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5514 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6507 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,(R (R Z7195 u82 82) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R Z7448 u34 34),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),Z4862,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2037,(R Z5725 u106 106),Z2037,Z2037⟩,⟨(R u63 Z3037 63),(R Z6747 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4184,(R (R Z7690 u34 34) u104 104),(R u15 Z305 15)⟩,⟨Z1296,(R Z5148 u102 102),Z1296,Z1296⟩,⟨Z2276,(R (R Z5847 u48 48) u106 106),Z2276,Z2276⟩,⟨(R u63 Z3234 63),(R Z6913 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4456 u48 48),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1500,(R (R Z5378 u48 48) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6163,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R (R Z7058 u34 34) u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z730 15),(R Z4636 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1800,Z5549,Z1800,Z1800⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6548 u34 34),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3665,(R (R Z7233 u82 82) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3994,(R (R Z7590 u34 34) u104 104),(R u1 Z92 1)⟩,⟨(R Z1102 u24 24),(R Z4886 u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2108,(R Z5758 u102 102),Z2108,Z2108⟩,⟨(R Z3093 u52 52),(R (R Z6786 u68 68) u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z353,(R Z4282 u86 86),(R Z7736 u34 34),Z353⟩,⟨Z1324,(R Z5176 u106 106),Z1324,Z1324⟩,⟨Z2339,(R Z5915 u34 34),Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R Z6961 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4502,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u126 Z1533 126),(R Z5405 u86 86),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u113 Z2575 113),(R (R Z6254 u34 34) u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R (R Z7111 u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),Z4700,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 Z1847 116),Z5584,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2859,Z6599,Z2859,Z2859⟩,⟨Z3706,(R (R Z7253 u34 34) u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4034 u48 48),Z7632,(R u1 Z211 1)⟩,⟨(R u88 Z1218 88),(R Z5080 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2149,Z5781,Z2149,Z2149⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z6829 u34 34) u68 68),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4332,(R Z7758 u34 34),(R u1 Z420 1)⟩,⟨Z1383,(R (R Z5333 u86 86) u106 106),Z1383,Z1383⟩,⟨(R u126 Z2390 126),Z6059,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3298 127),(R Z6992 u34 34),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z689,Z4546,Z689,Z689⟩,⟨Z1606,(R Z5466 u106 106),Z1606,Z1606⟩,⟨(R u116 Z2684 116),Z6436,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3574,(R Z7133 u34 34),Z3574,Z3574⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4788 u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1919 u102 102),(R Z5639 u48 48),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),(R Z6648 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3745,(R Z7296 u83 83),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R (R Z7424 u34 34) u92 92),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z4834 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2016,(R Z5710 u106 106),Z2016,Z2016⟩,⟨(R Z2991 u62 62),(R Z6720 u68 68),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z270,(R Z4156 u102 102),(R Z7663 u92 92),Z270⟩,⟨Z1283,(R Z5118 u102 102),Z1283,Z1283⟩,⟨Z2241,(R Z5814 u102 102),Z2241,Z2241⟩,⟨(R u126 Z3220 126),Z6890,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z491,(R Z4406 u48 48),(R Z7826 u104 104),Z491⟩,⟨Z1478,(R Z5361 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R Z6132 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,Z7036,Z3378,Z3378⟩⟩,⟨⟨Z715,(R Z4604 u102 102),Z715,Z715⟩,⟨(R Z1762 u106 106),(R Z5528 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2739 113),(R Z6534 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,(R Z7201 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7473 u104 104),(R u1 Z36 1)⟩,⟨Z1081,Z4866,Z1081,Z1081⟩,⟨Z2046,(R Z5735 u106 106),Z2046,Z2046⟩,⟨(R u127 Z3051 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4259 u86 86),(R Z7695 u34 34),(R u15 Z317 15)⟩,⟨Z1300,Z5154,Z1300,Z1300⟩,⟨(R u76 Z2286 76),Z5854,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3242 63),(R (R Z6922 u34 34) u83 83),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4474,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1505,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2537 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z7080,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),(R Z4652 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1812,(R Z5557 u102 102),Z1812,Z1812⟩,⟨(R u63 Z2814 63),(R Z6555 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3682,(R Z7239 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4008,(R Z7598 u104 104),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1151 u24 24),(R Z4894 u48 48),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5764 u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u52 52),(R (R Z6811 u68 68) u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4290 u86 86),(R Z7742 u34 34),(R Z374 u24 24)⟩,⟨(R Z1337 u92 92),(R Z5188 u48 48),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2345,(R (R Z5990 u34 34) u68 68),Z2345,Z2345⟩,⟨(R u127 Z3261 127),(R Z6971 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4517 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1542 126),(R (R Z5413 u48 48) u86 86),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u49 Z2610 49),(R Z6303 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R Z7118 u34 34),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z755 79),(R Z4711 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R Z5604 u48 48),Z1871,Z1871⟩,⟨(R (R Z2884 u24 24) u52 52),Z6611,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3719,(R Z7260 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R (R Z7636 u92 92) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1228 88),(R (R Z5084 u48 48) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2189,(R (R Z5789 u102 102) u106 106),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z6837 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4340,(R Z7764 u34 34),(R u65 Z440 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5337 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6072,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,(R Z6996 u34 34),Z3319,Z3319⟩⟩,⟨⟨Z693,(R Z4564 u106 106),Z693,Z693⟩,⟨Z1629,(R (R Z5477 u48 48) u102 102),Z1629,Z1629⟩,⟨(R u116 (R u84 Z2688 84) 116),(R (R Z6454 u34 34) u92 92),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3581,(R Z7145 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z811,(R (R Z4792 u86 86) u106 106),Z811,Z811⟩,⟨Z1926,Z5653,Z1926,Z1926⟩,⟨(R u113 Z2952 113),Z6660,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3756,(R (R (R Z7333 u34 34) u83 83) u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R Z7432 u92 92),(R u65 Z23 65)⟩,⟨Z1038,Z4849,Z1038,Z1038⟩,⟨(R Z2025 u104 104),Z5714,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u126 Z3002 126),(R Z6727 u68 68),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z294 u86 86),Z4168,(R (R Z7671 u92 92) u104 104),(R Z294 u86 86)⟩,⟨Z1288,Z5128,Z1288,Z1288⟩,⟨Z2250,Z5825,Z2250,Z2250⟩,⟨(R u126 Z3224 126),Z6900,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z502,Z4426,Z502,Z502⟩,⟨Z1482,(R (R Z5366 u86 86) u106 106),Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6140,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z7042 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z719,(R Z4612 u102 102),Z719,Z719⟩,⟨Z1786,(R Z5535 u106 106),Z1786,Z1786⟩,⟨Z2750,(R Z6539 u34 34),Z2750,Z2750⟩,⟨Z3644,(R Z7218 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R Z7567 u92 92),(R u1 Z41 1)⟩,⟨Z1085,(R Z4873 u102 102),Z1085,Z1085⟩,⟨(R Z2055 u48 48),(R Z5743 u48 48),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u127 Z3062 127),(R (R Z6759 u68 68) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4267 u86 86),Z7718,(R u79 Z334 79)⟩,⟨Z1304,(R Z5159 u102 102),Z1304,Z1304⟩,⟨Z2295,Z5860,Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z6936 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4482,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1512,(R (R Z5387 u86 86) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2546 49),(R (R Z6196 u34 34) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R Z7097 u34 34),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R Z4664 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R (R Z5568 u48 48) u106 106),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z6564 u34 34),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3690,(R Z7243 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4016 u102 102),Z7611,(R Z163 u12 12)⟩,⟨(R u88 Z1159 88),Z4901,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R (R Z5770 u48 48) u106 106),Z2135,Z2135⟩,⟨(R u116 Z3108 116),(R (R Z6820 u68 68) u92 92),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4300 u48 48) u86 86),(R (R Z7748 u34 34) u104 104),(R u88 Z382 88)⟩,⟨Z1341,(R Z5316 u86 86),Z1341,Z1341⟩,⟨Z2355,(R (R Z6003 u68 68) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R Z6980 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4522,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5429,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6331,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z7123,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z761 15),Z4722,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,Z5614,Z1894,Z1894⟩,⟨(R u116 Z2896 116),Z6627,(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3726,(R (R Z7276 u82 82) u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4128 u86 86),(R (R Z7643 u34 34) u92 92),(R u65 Z237 65)⟩,⟨Z1247,(R Z5095 u106 106),Z1247,Z1247⟩,⟨Z2214,(R (R Z5796 u102 102) u106 106),Z2214,Z2214⟩,⟨(R u126 Z3208 126),(R (R (R Z6841 u34 34) u68 68) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4356 u48 48),(R Z7777 u104 104),(R u65 Z449 65)⟩,⟨Z1407,(R Z5342 u86 86),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6084,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z7002 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z697,(R Z4574 u48 48),Z697,Z697⟩,⟨(R u88 Z1647 88),(R Z5491 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z6480 u92 92),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3589,Z7166,Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,Z5670,Z1933,Z1933⟩,⟨(R u113 Z2958 113),Z6675,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3774,(R (R (R Z7355 u34 34) u83 83) u104 104),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R (R Z7378 u83 83) u104 104),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z4817 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1944,(R Z5690 u106 106),Z1944,Z1944⟩,⟨Z2980,Z6696,Z2980,Z2980⟩⟩,⟨⟨Z255,Z4140,(R (R Z7648 u34 34) u92 92),Z255⟩,⟨Z1264,Z5105,Z1264,Z1264⟩,⟨Z2229,(R Z5802 u102 102),Z2229,Z2229⟩,⟨(R u126 Z3213 126),(R (R Z6849 u68 68) u104 104),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z477,Z4374,(R Z7799 u104 104),Z477⟩,⟨Z1452,(R Z5350 u86 86),Z1452,Z1452⟩,⟨(R Z2502 u104 104),(R Z6104 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3353,(R Z7017 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z706,Z4583,Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6496 u34 34),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R (R Z7190 u82 82) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,Z7440,(R u65 Z28 65)⟩,⟨Z1064,(R Z4859 u102 102),Z1064,Z1064⟩,⟨Z2033,(R (R Z5721 u48 48) u102 102),Z2033,Z2033⟩,⟨Z3018,(R Z6737 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4178,(R Z7687 u92 92),(R (R Z299 u86 86) u102 102)⟩,⟨Z1293,(R Z5141 u106 106),Z1293,Z1293⟩,⟨Z2273,(R (R Z5839 u48 48) u106 106),Z2273,Z2273⟩,⟨(R u126 Z3229 126),(R (R Z6907 u34 34) u82 82),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4436 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1496,(R Z5374 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6151,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z7052 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z726 15),(R Z4633 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1797,Z5543,Z1797,Z1797⟩,⟨Z2776,(R (R Z6544 u34 34) u104 104),Z2776,Z2776⟩,⟨Z3658,(R (R Z7227 u82 82) u92 92),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3978,(R Z7577 u92 92),(R (R Z87 u68 68) u82 82)⟩,⟨Z1096,Z4880,Z1096,Z1096⟩,⟨Z2104,(R Z5755 u102 102),Z2104,Z2104⟩,⟨Z3084,(R (R Z6781 u68 68) u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z344 79),(R Z4276 u86 86),(R Z7733 u34 34),(R u79 Z344 79)⟩,⟨Z1311,(R Z5168 u48 48),Z1311,Z1311⟩,⟨Z2329,Z5903,Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z6944,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4496,(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1529,(R (R Z5400 u86 86) u106 106),Z1529,Z1529⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6231 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3493,(R Z7107 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),Z4688,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1836,Z5579,Z1836,Z1836⟩,⟨(R u127 Z2850 127),Z6580,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R (R (R Z7250 u34 34) u82 82) u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z194,Z4030,(R Z7617 u104 104),Z194⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2143,Z5777,Z2143,Z2143⟩,⟨Z3124,(R (R Z6825 u68 68) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z411 1),Z4318,(R Z7754 u34 34),(R u1 Z411 1)⟩,⟨Z1356,(R Z5329 u86 86),Z1356,Z1356⟩,⟨(R u126 Z2377 126),Z6043,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3295 127),Z6988,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z669,(R Z4540 u48 48),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5454,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 Z2681 116),(R Z6410 u34 34),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3553,(R (R Z7130 u34 34) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z788 79),(R Z4761 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,(R (R Z5634 u48 48) u106 106),Z1913,Z1913⟩,⟨(R u49 Z2921 49),(R Z6639 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3741,(R Z7292 u82 82),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,Z7421,(R u1 Z9 1)⟩,⟨Z935,Z4827,Z935,Z935⟩,⟨Z2001,(R Z5703 u48 48),Z2001,Z2001⟩,⟨(R Z2988 u62 62),(R Z6713 u68 68),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z264,Z4150,(R Z7655 u92 92),Z264⟩,⟨Z1277,Z5113,Z1277,Z1277⟩,⟨Z2237,(R Z5809 u102 102),Z2237,Z2237⟩,⟨(R u126 Z3217 126),(R Z6884 u82 82),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z484,Z4390,Z7813,Z484⟩,⟨Z1468,(R (R Z5356 u86 86) u106 106),Z1468,Z1468⟩,⟨(R u49 Z2509 49),Z6128,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,Z7025,Z3372,Z3372⟩⟩,⟨⟨Z711,(R (R Z4594 u102 102) u106 106),Z711,Z711⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5517 u48 48),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2732 113),Z6512,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,(R Z7197 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R Z7451 u34 34),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),Z4863,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2040,(R Z5728 u48 48),Z2040,Z2040⟩,⟨(R u127 Z3045 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4254 u86 86),(R Z7691 u34 34),(R u15 Z308 15)⟩,⟨Z1297,(R Z5150 u106 106),Z1297,Z1297⟩,⟨(R u76 Z2277 76),(R (R Z5848 u48 48) u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3235 63),(R Z6915 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4458,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,(R Z5379 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2534 113),Z6167,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3454,(R Z7067 u83 83),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z731 15),Z4638,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,(R (R Z5552 u102 102) u106 106),Z1808,Z1808⟩,⟨Z2806,(R Z6551 u34 34),Z2806,Z2806⟩,⟨Z3666,(R (R Z7236 u82 82) u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3998,(R Z7592 u34 34),(R u1 Z104 1)⟩,⟨Z1129,(R Z4887 u106 106),Z1129,Z1129⟩,⟨Z2109,(R Z5759 u102 102),Z2109,Z2109⟩,⟨Z3094,(R Z6791 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z360,(R Z4284 u86 86),(R Z7739 u34 34),Z360⟩,⟨Z1333,(R Z5179 u48 48),Z1333,Z1333⟩,⟨Z2342,Z5935,Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R Z6964 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4504,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u126 Z1536 126),(R (R Z5408 u48 48) u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2594,(R Z6280 u83 83),Z2594,Z2594⟩,⟨Z3500,(R Z7113 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),Z4704,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 Z1852 116),Z5588,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6603 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3707,(R (R Z7255 u34 34) u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4035 u48 48),(R (R Z7633 u34 34) u92 92),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5081 u86 86) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2152,(R Z5783 u48 48),Z2152,Z2152⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6831 u68 68),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4334 u102 102),(R Z7759 u34 34),(R u1 Z426 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5334 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6062 u34 34),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3300 127),(R Z6993 u34 34),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z690,(R Z4554 u102 102),Z690,Z690⟩,⟨Z1625,Z5470,Z1625,Z1625⟩,⟨(R u116 Z2685 116),Z6446,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3575,(R Z7135 u34 34),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z792 79),(R Z4789 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1920 u102 102),(R Z5643 u48 48),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6651 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3746,(R (R Z7320 u83 83) u92 92),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R (R Z7427 u92 92) u104 104),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z4836,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2019,Z5711,Z2019,Z2019⟩,⟨(R u126 Z2992 126),(R (R Z6721 u34 34) u68 68),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z272,Z4158,(R (R Z7667 u92 92) u104 104),Z272⟩,⟨Z1285,(R Z5120 u106 106),Z1285,Z1285⟩,⟨Z2242,(R (R Z5819 u48 48) u106 106),Z2242,Z2242⟩,⟨(R u126 Z3221 126),(R Z6891 u34 34),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4408 u48 48),(R Z7828 u104 104),(R u76 Z496 76)⟩,⟨Z1479,(R Z5363 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z6135,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,(R Z7038 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z716,(R (R Z4606 u48 48) u102 102),Z716,Z716⟩,⟨(R (R Z1763 u102 102) u106 106),Z5530,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2743 113),(R Z6535 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,(R (R Z7215 u82 82) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7481,(R u1 Z37 1)⟩,⟨Z1082,(R Z4868 u102 102),Z1082,Z1082⟩,⟨Z2049,(R Z5736 u106 106),Z2049,Z2049⟩,⟨(R u127 Z3056 127),(R (R (R Z6754 u34 34) u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4262 u86 86),(R Z7696 u34 34),(R u15 Z320 15)⟩,⟨Z1301,Z5155,Z1301,Z1301⟩,⟨(R u76 Z2287 76),Z5855,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3244 63),Z6933,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4476,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,(R (R Z5384 u86 86) u102 102),Z1506,Z1506⟩,⟨(R u113 Z2538 113),(R Z6192 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,Z7081,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z739 15),(R Z4656 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1813,(R Z5562 u48 48),Z1813,Z1813⟩,⟨(R u63 Z2815 63),(R Z6556 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,(R Z7240 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z148,Z4010,Z7604,Z148⟩,⟨(R Z1153 u24 24),Z4896,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z5765,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 Z3099 116),(R Z6817 u68 68),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4294 u86 86),(R Z7744 u34 34),(R Z376 u24 24)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5313 u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2347,(R (R Z5991 u34 34) u68 68),Z2347,Z2347⟩,⟨(R u127 Z3263 127),(R (R Z6972 u34 34) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4518 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u126 Z1545 126),(R Z5422 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6310 u34 34),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3527,Z7119,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z757 79),(R Z4712 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,(R Z5608 u102 102),Z1873,Z1873⟩,⟨(R (R Z2885 u24 24) u52 52),Z6612,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3722,(R Z7264 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R Z7638 u92 92),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5085 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2191,(R Z5790 u102 102),Z2191,Z2191⟩,⟨(R u127 Z3164 127),(R Z6838 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4342 u106 106),(R Z7765 u34 34),(R u65 Z441 65)⟩,⟨Z1395,(R Z5338 u86 86),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6075 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z6997 u34 34),Z3320,Z3320⟩⟩,⟨⟨Z694,Z4568,Z694,Z694⟩,⟨(R Z1630 u24 24),(R Z5481 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R (R Z6456 u34 34) u92 92),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3582,Z7151,Z3582,Z3582⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4795 u48 48) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1927,(R Z5654 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2953 113),Z6670,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3763,(R (R (R Z7336 u83 83) u92 92) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R Z7433 u92 92),(R u65 Z24 65)⟩,⟨Z1045,(R Z4850 u102 102),Z1045,Z1045⟩,⟨(R Z2027 u104 104),Z5715,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u126 Z3004 126),(R Z6729 u68 68),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4170,(R (R Z7672 u92 92) u104 104),(R Z295 u102 102)⟩,⟨Z1289,(R Z5129 u102 102),Z1289,Z1289⟩,⟨Z2256,(R Z5828 u48 48),Z2256,Z2256⟩,⟨(R u126 Z3225 126),(R Z6902 u82 82),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4429,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1490,(R Z5368 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z6143 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R (R Z7043 u34 34) u82 82),Z3395,Z3395⟩⟩,⟨⟨Z720,(R Z4616 u102 102),Z720,Z720⟩,⟨Z1787,(R Z5538 u48 48),Z1787,Z1787⟩,⟨Z2753,(R Z6540 u34 34),Z2753,Z2753⟩,⟨Z3645,(R (R Z7220 u82 82) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R (R Z7568 u34 34) u92 92),(R u1 Z43 1)⟩,⟨Z1086,(R Z4874 u102 102),Z1086,Z1086⟩,⟨Z2083,(R Z5747 u48 48),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4268 u86 86),Z7722,(R u79 Z335 79)⟩,⟨Z1305,(R Z5160 u102 102),Z1305,Z1305⟩,⟨Z2300,(R Z5863 u48 48),Z2300,Z2300⟩,⟨(R u127 Z3250 127),Z6938,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4484,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1514,(R (R Z5388 u86 86) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2548 49),(R Z6204 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z7098,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R Z4668 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1818,(R Z5569 u106 106),Z1818,Z1818⟩,⟨(R u127 Z2840 127),(R Z6566 u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3692,(R Z7244 u82 82),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4018,(R Z7612 u104 104),(R Z164 u20 20)⟩,⟨(R u88 Z1165 88),(R Z5073 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2137,(R Z5771 u106 106),Z2137,Z2137⟩,⟨Z3109,(R (R Z6821 u68 68) u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u88 Z393 88),(R Z4302 u86 86),(R (R Z7749 u34 34) u104 104),(R u88 Z393 88)⟩,⟨Z1343,(R (R Z5320 u86 86) u106 106),Z1343,Z1343⟩,⟨Z2357,(R Z6011 u68 68),Z2357,Z2357⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6981 u92 92),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4524,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5436 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6336,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,Z7126,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z766 15),Z4724,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1896,Z5615,Z1896,Z1896⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6628,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3730,(R (R Z7277 u82 82) u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R (R Z7644 u34 34) u92 92),(R u65 Z238 65)⟩,⟨Z1257,(R Z5098 u48 48),Z1257,Z1257⟩,⟨Z2217,(R (R Z5797 u102 102) u106 106),Z2217,Z2217⟩,⟨(R u126 Z3209 126),(R (R Z6842 u34 34) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z450 65),Z4358,(R Z7778 u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5343 u86 86) u102 102),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6087,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z7008,Z3327,Z3327⟩⟩,⟨⟨Z702,(R Z4576 u48 48),Z702,Z702⟩,⟨(R Z1655 u92 92),(R Z5492 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6491 u92 92),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3591,Z7172,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4809 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R (R Z5673 u102 102) u106 106),Z1934,Z1934⟩,⟨Z2961,Z6683,Z2961,Z2961⟩,⟨Z3810,(R (R Z7356 u34 34) u83 83),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R (R Z7382 u83 83) u104 104),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),(R Z4822 u48 48),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1977,(R Z5694 u48 48),Z1977,Z1977⟩,⟨Z2981,Z6699,Z2981,Z2981⟩⟩,⟨⟨Z261,Z4142,(R (R Z7650 u34 34) u92 92),Z261⟩,⟨Z1265,(R Z5106 u102 102),Z1265,Z1265⟩,⟨Z2230,(R (R Z5803 u48 48) u102 102),Z2230,Z2230⟩,⟨(R u126 Z3214 126),(R (R Z6864 u68 68) u104 104),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z478,Z4378,(R Z7801 u104 104),Z478⟩,⟨Z1456,(R Z5352 u86 86),Z1456,Z1456⟩,⟨Z2503,Z6120,Z2503,Z2503⟩,⟨Z3355,(R Z7018 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z707,Z4584,Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5511,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6500,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,(R Z7191 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,Z7442,(R u65 Z29 65)⟩,⟨Z1065,Z4860,Z1065,Z1065⟩,⟨Z2034,(R Z5722 u102 102),Z2034,Z2034⟩,⟨(R u63 Z3024 63),(R (R Z6738 u34 34) u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,Z4180,(R Z7688 u34 34),Z300⟩,⟨Z1294,(R Z5144 u48 48),Z1294,Z1294⟩,⟨Z2274,(R (R Z5843 u48 48) u106 106),Z2274,Z2274⟩,⟨(R u63 Z3232 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4444 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1497,(R (R Z5375 u86 86) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6155,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R (R Z7056 u83 83) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z727 15),(R Z4634 u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1798,(R Z5547 u48 48),Z1798,Z1798⟩,⟨(R Z2778 u62 62),(R Z6546 u34 34),(R Z2778 u62 62),(R Z2778 u62 62)⟩,⟨Z3661,(R (R (R Z7228 u34 34) u82 82) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3980,(R Z7581 u104 104),(R u1 Z90 1)⟩,⟨(R Z1098 u24 24),(R Z4884 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2105,(R Z5756 u102 102),Z2105,Z2105⟩,⟨Z3087,(R Z6782 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4278 u86 86) u102 102),(R (R Z7734 u34 34) u104 104),(R u79 Z346 79)⟩,⟨Z1320,(R (R Z5174 u48 48) u106 106),Z1320,Z1320⟩,⟨Z2330,(R Z5907 u92 92),Z2330,Z2330⟩,⟨(R u127 Z3255 127),Z6945,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,(R Z4498 u48 48),Z618,Z618⟩,⟨(R u126 Z1530 126),(R (R Z5401 u86 86) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2572 113),(R Z6232 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3495,(R (R Z7108 u34 34) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),(R Z4694 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5581 u48 48),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u127 Z2852 127),Z6583,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R (R Z7251 u34 34) u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4032,Z7623,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5078 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2146,(R Z5779 u48 48),Z2146,Z2146⟩,⟨(R u63 Z3140 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4322,(R Z7755 u34 34),(R u1 Z414 1)⟩,⟨Z1364,(R Z5330 u86 86),Z1364,Z1364⟩,⟨Z2378,Z6050,Z2378,Z2378⟩,⟨(R u127 Z3296 127),Z6990,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z671,Z4542,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6411 u34 34),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3566,(R Z7131 u34 34),Z3566,Z3566⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4764 u48 48),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1917,(R Z5635 u106 106),Z1917,Z1917⟩,⟨(R u49 Z2927 49),(R Z6640 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3742,(R Z7294 u83 83),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,Z7422,(R u1 Z12 1)⟩,⟨Z937,Z4828,Z937,Z937⟩,⟨Z2002,(R Z5708 u102 102),Z2002,Z2002⟩,⟨Z2989,(R (R Z6714 u68 68) u82 82),Z2989,Z2989⟩⟩,⟨⟨Z265,Z4152,(R Z7656 u92 92),Z265⟩,⟨Z1280,Z5116,Z1280,Z1280⟩,⟨Z2238,(R (R Z5811 u48 48) u102 102),Z2238,Z2238⟩,⟨(R u126 Z3218 126),Z6886,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4394 u106 106),(R Z7819 u104 104),(R u76 Z486 76)⟩,⟨Z1470,(R Z5357 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R Z6130 u34 34),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3373,Z7029,Z3373,Z3373⟩⟩,⟨⟨Z712,(R (R Z4596 u102 102) u106 106),Z712,Z712⟩,⟨(R (R Z1760 u102 102) u106 106),Z5521,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2733 113),Z6519,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,(R Z7198 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7470 u104 104),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R Z4864 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2042,(R Z5732 u106 106),Z2042,Z2042⟩,⟨(R u127 Z3049 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4256 u86 86),(R Z7692 u34 34),(R u15 Z309 15)⟩,⟨Z1298,Z5152,Z1298,Z1298⟩,⟨(R u76 Z2278 76),(R Z5850 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3238 63),(R Z6916 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4462,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1502,(R Z5380 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2535 113),Z6168,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3455,Z7069,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z732 15),Z4640,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,(R (R Z5555 u48 48) u102 102),Z1809,Z1809⟩,⟨(R u63 Z2808 63),(R Z6552 u34 34),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3670,(R (R Z7237 u82 82) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R Z7595 u34 34),(R u65 Z127 65)⟩,⟨Z1141,Z4889,Z1141,Z1141⟩,⟨Z2121,(R Z5761 u106 106),Z2121,Z2121⟩,⟨(R Z3095 u52 52),(R (R Z6806 u68 68) u92 92),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z364,(R (R Z4286 u86 86) u106 106),(R Z7740 u34 34),Z364⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5183 u48 48),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2343,(R Z5959 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z6969,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4506,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1538,(R Z5409 u86 86),Z1538,Z1538⟩,⟨(R u49 Z2607 49),(R Z6291 u83 83),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3505,(R Z7116 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),(R Z4709 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 Z1858 116),Z5598,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6604 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3715,(R (R Z7256 u34 34) u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4036 u48 48),(R Z7634 u92 92),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5082 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2155,(R Z5784 u48 48),Z2155,Z2155⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z6832 u68 68) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4336 u102 102),(R Z7761 u34 34),(R u65 Z434 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5335 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2401,(R Z6063 u34 34),Z2401,Z2401⟩,⟨Z3317,(R (R Z6994 u34 34) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z691,(R Z4556 u102 102),Z691,Z691⟩,⟨(R Z1627 u24 24),Z5471,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6448,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3578,(R Z7136 u34 34),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4790 u86 86) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1922 u102 102),(R Z5647 u48 48),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),Z6655,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3747,(R Z7331 u83 83),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R Z7429 u92 92),(R u65 Z21 65)⟩,⟨Z1023,Z4839,Z1023,Z1023⟩,⟨Z2022,Z5712,Z2022,Z2022⟩,⟨Z2995,(R Z6722 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z275,Z4160,(R (R Z7668 u92 92) u104 104),Z275⟩,⟨Z1286,Z5125,Z1286,Z1286⟩,⟨Z2244,Z5823,Z2244,Z2244⟩,⟨(R u126 Z3222 126),(R Z6894 u104 104),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u76 Z497 76),Z4410,(R Z7832 u104 104),(R u76 Z497 76)⟩,⟨Z1480,(R (R Z5364 u86 86) u102 102),Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z6136,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R Z7040 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z717,(R (R Z4608 u48 48) u102 102),Z717,Z717⟩,⟨Z1765,Z5532,Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z6536 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,(R Z7216 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,Z7484,(R u1 Z38 1)⟩,⟨Z1083,(R (R Z4869 u102 102) u106 106),Z1083,Z1083⟩,⟨(R Z2051 u48 48),(R Z5739 u48 48),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z3057 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4263 u86 86),(R Z7716 u104 104),(R u79 Z328 79)⟩,⟨Z1302,(R Z5157 u102 102),Z1302,Z1302⟩,⟨(R u76 Z2288 76),(R Z5857 u48 48),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3247 63),(R Z6934 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4478 u102 102),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1508,(R (R Z5385 u86 86) u102 102),Z1508,Z1508⟩,⟨(R u113 Z2540 113),(R (R Z6194 u34 34) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z7095 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4658 u48 48) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,Z5564,Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R Z6562 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,(R (R Z7241 u82 82) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z154,Z4012,(R Z7605 u104 104),Z154⟩,⟨(R Z1154 u24 24),(R Z4898 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z5766,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3100,(R (R Z6818 u68 68) u92 92),Z3100,Z3100⟩⟩,⟨⟨(R Z377 u24 24),(R Z4296 u86 86),(R Z7746 u34 34),(R Z377 u24 24)⟩,⟨(R Z1339 u82 82),(R Z5314 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2348,(R (R Z5992 u34 34) u68 68),Z2348,Z2348⟩,⟨(R u63 Z3269 63),(R (R Z6975 u92 92) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4519 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1547 u86 86),(R Z5424 u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6311 u34 34),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3528,Z7120,Z3528,Z3528⟩⟩,⟨⟨Z758,(R Z4714 u48 48),Z758,Z758⟩,⟨Z1892,(R Z5610 u106 106),Z1892,Z1892⟩,⟨(R u116 Z2886 116),Z6616,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3724,(R (R Z7273 u82 82) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R Z7641 u92 92),(R u65 Z232 65)⟩,⟨Z1235,(R Z5086 u86 86),Z1235,Z1235⟩,⟨Z2210,(R (R Z5792 u48 48) u102 102),Z2210,Z2210⟩,⟨(R u127 Z3165 127),(R (R Z6839 u34 34) u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4344 u106 106),(R Z7768 u34 34),(R u65 Z446 65)⟩,⟨Z1398,(R Z5340 u86 86),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6076 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3321,(R Z6999 u34 34),Z3321,Z3321⟩⟩,⟨⟨Z695,Z4570,Z695,Z695⟩,⟨(R Z1631 u24 24),(R Z5488 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 Z2690 116),(R (R Z6466 u92 92) u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3585,(R Z7157 u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4796 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1928,(R Z5659 u48 48),Z1928,Z1928⟩,⟨(R u113 Z2955 113),Z6671,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3765,(R (R Z7338 u83 83) u92 92),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R Z7434 u34 34),(R u65 Z25 65)⟩,⟨Z1046,(R Z4852 u106 106),Z1046,Z1046⟩,⟨(R Z2028 u104 104),(R (R Z5718 u102 102) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3006,(R (R Z6731 u68 68) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4172,(R Z7677 u92 92),(R (R Z296 u86 86) u102 102)⟩,⟨Z1290,(R Z5134 u48 48),Z1290,Z1290⟩,⟨(R Z2263 u48 48),(R Z5832 u48 48),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u126 Z3226 126),(R Z6904 u82 82),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z512,Z4431,Z512,Z512⟩,⟨Z1491,(R (R Z5369 u48 48) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R Z6144 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z7044 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z721,(R Z4624 u106 106),Z721,Z721⟩,⟨Z1788,Z5539,Z1788,Z1788⟩,⟨Z2766,(R (R Z6541 u34 34) u104 104),Z2766,Z2766⟩,⟨Z3647,(R Z7222 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R (R Z7571 u92 92) u104 104),(R u65 Z66 65)⟩,⟨Z1093,(R Z4876 u106 106),Z1093,Z1093⟩,⟨Z2084,(R Z5748 u48 48),Z2084,Z2084⟩,⟨Z3068,(R (R Z6763 u68 68) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),(R Z4270 u86 86),Z7725,(R u79 Z340 79)⟩,⟨Z1306,(R (R Z5161 u48 48) u102 102),Z1306,Z1306⟩,⟨Z2318,(R Z5864 u48 48),Z2318,Z2318⟩,⟨(R u127 Z3251 127),(R Z6939 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4488 u106 106),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1517,(R (R Z5390 u86 86) u106 106),Z1517,Z1517⟩,⟨(R u49 Z2550 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R Z7100 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),(R Z4678 u48 48),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1823,(R Z5570 u106 106),Z1823,Z1823⟩,⟨(R u127 Z2846 127),(R Z6567 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,(R Z7246 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4022 u106 106),(R Z7613 u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨Z1171,(R Z5074 u86 86),Z1171,Z1171⟩,⟨Z2139,(R Z5772 u106 106),Z2139,Z2139⟩,⟨(R u116 Z3111 116),(R (R (R Z6822 u68 68) u92 92) u104 104),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4306 u86 86),(R (R Z7750 u34 34) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1344,(R (R Z5323 u48 48) u86 86),Z1344,Z1344⟩,⟨Z2366,(R Z6016 u68 68),Z2366,Z2366⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6982 u34 34),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4534,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5439 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 Z2678 116),(R Z6404 u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3539,Z7127,Z3539,Z3539⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4752 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1897,(R (R Z5618 u102 102) u106 106),Z1897,Z1897⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6631 u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3733,(R Z7285 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4132,(R (R (R Z7645 u34 34) u92 92) u104 104),(R u65 Z239 65)⟩,⟨Z1259,Z5102,Z1259,Z1259⟩,⟨Z2218,(R (R (R Z5798 u48 48) u102 102) u106 106),Z2218,Z2218⟩,⟨(R u126 Z3210 126),(R (R Z6843 u34 34) u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4360,(R Z7781 u104 104),(R u65 Z452 65)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5345 u86 86) u106 106),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2492,Z6088,Z2492,Z2492⟩,⟨Z3328,(R Z7009 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z703,Z4578,Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5503 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2694 116),(R Z6492 u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3593,(R (R (R Z7178 u34 34) u82 82) u83 83),Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4813,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1938,(R (R Z5676 u48 48) u102 102),Z1938,Z1938⟩,⟨Z2965,Z6684,Z2965,Z2965⟩,⟨Z3813,(R (R Z7360 u34 34) u83 83),Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30807 ok30807)

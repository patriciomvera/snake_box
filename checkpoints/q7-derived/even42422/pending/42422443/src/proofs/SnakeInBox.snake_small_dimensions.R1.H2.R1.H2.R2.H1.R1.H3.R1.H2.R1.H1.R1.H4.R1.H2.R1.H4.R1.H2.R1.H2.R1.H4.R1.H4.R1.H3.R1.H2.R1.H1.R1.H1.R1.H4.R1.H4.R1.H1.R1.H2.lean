import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s34485 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309933) (lf 8707610890496253411364) (lf 155653)) (node (lf 1062944631225090188) (lf 7895981168451274506268) (lf 9003056046445689634876) (lf 1062944631225090188)) (node (lf 133605361377491) (lf 117653516058676) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445818464107210014928) (lf 122610311200816) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161436819) (lf 102265520603176) (lf 8560280132286187012132) (lf 14161436819)) (node (lf 64324987297813) (lf 1008901980485435432) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 1080977167783411776) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 111063492919370) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990878240020267148) (lf 95668451377198) (lf 909820589123387434) (lf 990878240020267148)) (node (lf 35738221912093) (lf 6715398563727063498796) (lf 35738221912093) (lf 35738221912093)) (node (lf 13060808272824844976162) (lf 105012756086796) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658067577) (lf 765688908372852748) (lf 8658067577) (lf 8658067577))) (node (node (lf 31339370061863) (lf 116559171977288) (lf 9002857882564526833714) (lf 31339370061863)) (node (lf 120410416439435) (lf 9150548925446248644652) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080093924) (lf 1004413778584485924) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473719) (lf 738671708655091732) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4765048839) (lf 3408249) (lf 990882084149395492) (lf 4765048839)) (node (lf 1071961176664260750) (lf 837755296893321244) (lf 8707908146763358076998) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 1080977167783411764) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 122607492595762) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237139) (lf 136352529055784) (lf 1044926379994775590) (lf 1237139)) (node (lf 9076653868811560468630) (lf 1008906378532012072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 136347764326464) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315186360) (lf 1062963874087403600) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1564823) (lf 136352529055796) (lf 846777889042399280) (lf 1564823)) (node (lf 516151) (lf 954857684640104492) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1044957718492545036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 7305739392490930634764) (lf 3195139) (lf 3195139))) (node (node (lf 90068884532266470469812234) (lf 1008919577168183374) (lf 8707709980683172020280) (lf 90068884532266470469812234)) (node (lf 663565) (lf 7822239238048180518958) (lf 663565) (lf 663565)) (node (lf 1941613) (lf 860285396503117862) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 6936777493816350752788) (lf 3178821) (lf 3178821)))) (node (node (node (lf 3020136461) (lf 3408255) (lf 8560118002699601379364) (lf 3020136461)) (node (lf 32439284424723) (lf 1080949679992668188) (lf 8707908148962381332554) (lf 32439284424723)) (node (lf 134154714497172) (lf 7822257256844736544822) (lf 134154714497172) (lf 134154714497172)) (node (lf 112434676543674628493180980) (lf 105015709204536) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3959644171) (lf 963864889196724268) (lf 8707709970787567370278) (lf 3959644171)) (node (lf 32439015923739) (lf 8322023464) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733455517) (lf 1008926169741606984) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329366077) (lf 1062977068226936936) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1466531) (lf 100066497888310) (lf 108857557303344) (lf 1466531)) (node (lf 696393) (lf 7822257251347178405932) (lf 696393) (lf 696393)) (node (lf 15906676901) (lf 1004403881905946644) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 9002857861673805905932) (lf 3490077) (lf 3490077))) (node (node (lf 26941055131685) (lf 1008923977362178134) (lf 1044936275599753272) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 981880382318772270) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 1062972118746890278) (lf 7584210991) (lf 7584210991)) (node (lf 3457359) (lf 8707709960891962720276) (lf 3457359) (lf 3457359)))) (node (node (node (lf 14026924173) (lf 927848736091652124) (lf 9002902910864219226148) (lf 14026924173)) (node (lf 64325255864371) (lf 927836086473162792) (lf 1062977062656868440) (lf 64325255864371)) (node (lf 66526426882133) (lf 1008908577555349562) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130803) (lf 1062954528037240892) (lf 16712130803) (lf 16712130803))) (node (node (lf 85835946946058649289785356) (lf 107214061174830) (lf 990885382684278826) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 1080980466318344232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 9150593983432754987092) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 7305649320498383061004) (lf 2105595) (lf 2105595))) (node (node (lf 56628003282983) (lf 113262784528448) (lf 127550328864816) (lf 56628003282983)) (node (lf 5973286983) (lf 963864884029227052) (lf 5973286983) (lf 5973286983)) (node (lf 15503777959) (lf 1062972117538930708) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 8707809035685718540300) (lf 3244331) (lf 3244331))) (node (node (lf 33538124849165) (lf 136352529088632) (lf 8560199080687033729084) (lf 33538124849165)) (node (lf 132506252353743) (lf 9150666020136072118318) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 1098983323848310826) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408225) (lf 1044916484390453268) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 6936741473815424745508) (lf 1204363)) (node (lf 1433647) (lf 9150359765465805717532) (lf 8707773038774536716358) (lf 1433647)) (node (lf 8929206034056162730178) (lf 8322023476) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731804368) (lf 134153237332016) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 46732801187861) (lf 13086818344) (lf 9003074047650059616292) (lf 46732801187861)) (node (lf 1499191) (lf 100059182432296) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1080980466318344256) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955257345633878072) (lf 1044946177043005514) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270359) (lf 10939269172) (lf 8707800044979138199594) (lf 270359)) (node (lf 68723570810925) (lf 7600842279266732589100) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876163) (lf 1004403881369075724) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 909804095509233676) (lf 8658034801) (lf 8658034801))) (node (node (lf 57727649128485) (lf 119859854393416) (lf 9002902918560800620594) (lf 57727649128485)) (node (lf 1053962173196812426) (lf 9150593961442522431532) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 1004418176631062564) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 6936723450620822208532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033517067) (lf 3539321) (lf 6789203550022498926628) (lf 5033517067)) (node (lf 62125695688749) (lf 837755300919853084) (lf 8707800062571324244042) (lf 62125695688749)) (node (lf 7852466261) (lf 1117009263874179124) (lf 7852466261) (lf 7852466261)) (node (lf 16846315731) (lf 1062972119552196658) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 878297596391964716) (lf 9002812839971183280166) (lf 14429642899)) (node (lf 66524279136309) (lf 102259413696552) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 1080977167783411784) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 1004423677276291154) (lf 8389615723) (lf 8389615723))) (node (node (lf 999903581216882830) (lf 100066497396790) (lf 945857082320945200) (lf 999903581216882830)) (node (lf 1564847) (lf 1080958476085526572) (lf 1564847) (lf 1564847)) (node (lf 860261) (lf 1099000914021089292) (lf 860261) (lf 860261)) (node (lf 3318163) (lf 828739303156154380) (lf 3318163) (lf 3318163))) (node (node (lf 102815948431499) (lf 113260637421646) (lf 8560181064089500958776) (lf 102815948431499)) (node (lf 892941) (lf 837765196524503086) (lf 892941) (lf 892941)) (node (lf 8389500973) (lf 1004406082137194534) (lf 8389500973) (lf 8389500973)) (node (lf 3342661) (lf 801722103438393364) (lf 3342661) (lf 3342661)))) (node (node (node (lf 95118293049483) (lf 89620666974236) (lf 7453331372673524531236) (lf 95118293049483)) (node (lf 102816619585683) (lf 8855364982673246896156) (lf 1044949469739286608) (lf 102816619585683)) (node (lf 48934106587207) (lf 100063880151094) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117027414004498644) (lf 1062972119954849848) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550643867) (lf 1008913530458210348) (lf 8707773021182350671910) (lf 12550643867)) (node (lf 103916399648939) (lf 119852807815208) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197329564) (lf 1080987063388209224) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419772) (lf 1099008066416705644) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078338053) (lf 107214866546746) (lf 111056580591664) (lf 29140078338053)) (node (lf 47834058006599) (lf 837764097012875308) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 909832138022010900) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 8707754992490189996044) (lf 3522847) (lf 3522847))) (node (node (lf 33538124898341) (lf 117660831416406) (lf 8707908139066776682552) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 95665833705518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 860285396771553322) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 9002902902068126203924) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1204243) (lf 1008895937198424092) (lf 8560199067492894195748) (lf 1204243)) (node (lf 29140480991253) (lf 1008900880973791272) (lf 9003074085033454960744) (lf 29140480991253)) (node (lf 53332287332425) (lf 102262903472186) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880279) (lf 909835989198389318) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736230924) (lf 927848737299611694) (lf 6936804527508742930474) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 1080981565829988392) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095537184) (lf 1080983765658763354) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105535) (lf 738667310608580620) (lf 2105535) (lf 2105535))) (node (node (lf 56628540203047) (lf 117660831105088) (lf 1062977062656868400) (lf 56628540203047)) (node (lf 57730333745223) (lf 94566322077740) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 1004393987374891044) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440943) (lf 1062926485121859596) (lf 3440943) (lf 3440943))) (node (node (lf 103915460059301) (lf 837755296490520604) (lf 8117504244514963456060) (lf 103915460059301)) (node (lf 131956429430990) (lf 100060390408244) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991999184944) (lf 105015708942384) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3514795) (lf 8707908119275567382548) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 8560054952304818077732) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 819740897712701468) (lf 8707800060372300988486) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 119852807815220) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 1004406082942500914) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371454885892) (lf 117658683621416) (lf 8707628905994274553894) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 116553870114856) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1117010363385823296) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 1099000918181838922) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778267) (lf 113260637044788) (lf 846774590507466800) (lf 778267)) (node (lf 103916332482716) (lf 8855220876281263800364) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892547) (lf 1004413776973873164) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 1044912086343614476) (lf 8657969217) (lf 8657969217))) (node (node (lf 1400875) (lf 131954482479176) (lf 9002956961756329164850) (lf 1400875)) (node (lf 761931) (lf 819750793317351470) (lf 761931) (lf 761931)) (node (lf 16846266603) (lf 1004423674189283364) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 846758097833033748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3391869) (lf 7748434241857140441124) (lf 13624254603)) (node (lf 35737416605737) (lf 1080949679992602652) (lf 9002956974950468698186) (lf 35737416605737)) (node (lf 6241820693) (lf 1117010363385823284) (lf 6241820693) (lf 6241820693)) (node (lf 2007157) (lf 1004406083345154104) (lf 2007157) (lf 2007157))) (node (node (lf 1515669) (lf 837764099630121004) (lf 8560118003799113007142) (lf 1515669)) (node (lf 35737953542185) (lf 4832362536) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 1008922871206674504) (lf 6510321693) (lf 6510321693)) (node (lf 8255135803) (lf 122610311200856) (lf 8255135803) (lf 8255135803))) (node (node (lf 1335331) (lf 927848737836482614) (lf 1098979471933243440) (lf 1335331)) (node (lf 96716463925156082222497824) (lf 819749695013699628) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693605) (lf 1004393986301149204) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 7305757406889440149516) (lf 3293453) (lf 3293453))) (node (node (lf 129204361715851) (lf 981901280086278228) (lf 909828285704781880) (lf 129204361715851)) (node (lf 44535523139655) (lf 963865983540789294) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957302051044) (lf 1004418176765280294) (lf 131957302051044) (lf 131957302051044)) (node (lf 3375433) (lf 7748461254658811691028) (lf 3375433) (lf 3375433)))) (node (node (node (lf 5301723143) (lf 107212853116956) (lf 8560136017098110894116) (lf 5301723143)) (node (lf 837769598262853778) (lf 8855446047466539712540) (lf 990907372917162066) (lf 837769598262853778)) (node (lf 118211661586583) (lf 1080963973643829302) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706416615636) (lf 909832140706365500) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627467) (lf 1116999921515298860) (lf 1044926379995103270) (lf 12550627467)) (node (lf 138001394393259) (lf 8322089000) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 136347764326472) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 7453151215494289850380) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88255274414891845003001860) (lf 963877535123947578) (lf 1098989367538040880) (lf 88255274414891845003001860)) (node (lf 12027736550504451858438) (lf 963864884029161516) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040927463) (lf 945860935041040404) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 909804096448970764) (lf 3260709) (lf 3260709))) (node (node (lf 59927477723179) (lf 1117012567442522202) (lf 7674737350748855124028) (lf 59927477723179)) (node (lf 7583965263) (lf 7896161322331974303790) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 1004411579963850794) (lf 16040911055) (lf 16040911055)) (node (lf 3211609) (lf 8707773011286746021908) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10134659219) (lf 94568939094056) (lf 8707800041680603316260) (lf 10134659219)) (node (lf 33538930286613) (lf 95661001654312) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438565960) (lf 116553870278720) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577650871) (lf 122608834773062) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386186381) (lf 981880387217866798) (lf 8707691958588081111082) (lf 103914386186381)) (node (lf 33539064504349) (lf 119855089664040) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709958095056) (lf 860268902083624972) (lf 123709958095056) (lf 123709958095056)) (node (lf 2023663) (lf 747674507178983436) (lf 2023663) (lf 2023663))) (node (node (lf 100067236438178) (lf 123158389325888) (lf 7453313365971596410930) (lf 100067236438178)) (node (lf 57730333810761) (lf 927836089560449068) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807456308923179341512744) (lf 860285396368900132) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162419) (lf 8707908114877520871436) (lf 3162419) (lf 3162419))) (node (node (lf 130304812884139) (lf 1008892084880736284) (lf 9002956967253887303740) (lf 130304812884139)) (node (lf 12470404365078758055954) (lf 102258876825652) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 111225898279994892218925104) (lf 122608163455024) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3309923) (lf 6789149506826970382372) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 2483200005) (lf 3309941) (lf 846766893926055972) (lf 2483200005)) (node (lf 131403384971431) (lf 954848888547082268) (lf 1044943972181147718) (lf 131403384971431)) (node (lf 48933972369429) (lf 8322089012) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 1004417078058942514) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295474325) (lf 123158389325864) (lf 909818389160394790) (lf 14295474325)) (node (lf 135801968418983) (lf 8321925160) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1117015860944044096) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 990906280049344592) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269903) (lf 119859854393396) (lf 97862440861744) (lf 1269903)) (node (lf 103916332482716) (lf 837764092583641132) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925283) (lf 122604942458892) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 6936777489418304241676) (lf 17248952545) (lf 17248952545))) (node (node (lf 32438747488267) (lf 954876383787122766) (lf 9003056040948131495986) (lf 32438747488267)) (node (lf 6241738765) (lf 954858784151732270) (lf 6241738765) (lf 6241738765)) (node (lf 16040943787) (lf 1098983323445657636) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 81369766428692) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624369291) (lf 3506557) (lf 9002812838871671652388) (lf 13624369291)) (node (lf 11216124826914795126824) (lf 954848888547246108) (lf 1098989367538155594) (lf 11216124826914795126824)) (node (lf 134704470319253) (lf 1117015860944044084) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329300533) (lf 936853738202202168) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1946378251) (lf 94568939323436) (lf 7453331373773036159014) (lf 1946378251)) (node (lf 16711622839) (lf 119852807749672) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 981902372551442504) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 134155384815704) (lf 16846250171) (lf 16846250171))) (node (node (lf 417827) (lf 981884785264377910) (lf 990895278289027120) (lf 417827)) (node (lf 96718788228421268019740704) (lf 9150404810258172526636) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906709733) (lf 122605479002132) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 846753701665669132) (lf 3293461) (lf 3293461))) (node (node (lf 8633859947400709554314) (lf 1117009268907638868) (lf 8707800052675719594040) (lf 8633859947400709554314)) (node (lf 100949364644900102929432590) (lf 95665833639982) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307833233580) (lf 1004423674323501094) (lf 130307833233580) (lf 130307833233580)) (node (lf 3391821) (lf 7305757411287486660628) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1695887) (lf 878304192388087836) (lf 7674737337554715590692) (lf 1695887)) (node (lf 8929061901273685835922) (lf 819749693805658152) (lf 9003002015344788996178) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 8855392018564662329398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147495) (lf 105015977639996) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 819750800632234030) (lf 846770192460939306) (lf 1286173)) (node (lf 138001260044443) (lf 1117005965339246632) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 1080977168588996686) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 6272631652368769122316) (lf 1007735) (lf 1007735))) (node (node (lf 125355869642914) (lf 107214866972730) (lf 1062963868517138480) (lf 125355869642914)) (node (lf 126457663250626) (lf 1116987273641459756) (lf 126457663250626) (lf 126457663250626)) (node (lf 16040911047) (lf 990896931314827284) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 9002920912068589207564) (lf 3211559) (lf 3211559))) (node (node (lf 59926672416805) (lf 123156242071648) (lf 7674755365147364638780) (lf 59926672416805)) (node (lf 6510223433) (lf 9150566940944269787182) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 122606955724842) (lf 1974385) (lf 1974385)) (node (lf 3473755) (lf 945837291514511380) (lf 3473755) (lf 3473755)))) (node (node (node (lf 12013723795) (lf 10939170856) (lf 990882084149723172) (lf 12013723795)) (node (lf 64325255864341) (lf 927837185984806952) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 131948912115776) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 1062972120894373958) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572181645) (lf 1080959579020197934) (lf 8560136020396645777450) (lf 121506572181645)) (node (lf 68723570860061) (lf 1117024657037197352) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 860278797688422412) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 6936741460621285212172) (lf 1958079) (lf 1958079))) (node (node (lf 1035927981531652258) (lf 136352529055808) (lf 9002839868166017318962) (lf 1035927981531652258)) (node (lf 7181295691) (lf 8855392013067104190508) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803303) (lf 860290893927120932) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 6789140490831622602772) (lf 3424565) (lf 3424565))) (node (node (lf 130303739076749) (lf 6862963500321660567580) (lf 1098981670956761148) (lf 130303739076749)) (node (lf 133605092925651) (lf 1116994970222805044) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419347177) (lf 114362027737136) (lf 141303419347177) (lf 141303419347177)) (node (lf 3260777) (lf 7748380198661611896868) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 9002758795676143108132) (lf 155655)) (node (lf 1062952877763674252) (lf 8043555121041219354652) (lf 9003074060844199149628) (lf 1062952877763674252)) (node (lf 120410953375891) (lf 123151745286196) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 127556167467056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 10939269160) (lf 8707854084876131860516) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 1080959575597105192) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733439131) (lf 113258019799104) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950812216) (lf 122609103208522) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282651873428) (lf 100066497314868) (lf 8560199070791429079082) (lf 990895282651873428)) (node (lf 68723839311917) (lf 6862972516317008347180) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 122604942131212) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 8707628891700623392780) (lf 8658067569) (lf 8658067569))) (node (node (lf 57727649128487) (lf 116561319460936) (lf 7453376416366379712562) (lf 57727649128487)) (node (lf 1053962173398212802) (lf 963864886579478572) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136355549880550) (lf 936853736860024868) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506487) (lf 8560027921910960783380) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9666409167489918418951) (lf 3424633) (lf 1044925280483147812) (lf 9666409167489918418951)) (node (lf 1071961176664227982) (lf 837755297430192156) (lf 9003056051943247773766) (lf 1071961176664227982)) (node (lf 6241853525) (lf 1117005965339246644) (lf 6241853525) (lf 6241853525)) (node (lf 16443662515) (lf 990896933328093234) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499287) (lf 10939760680) (lf 1098969576328527910) (lf 1499287)) (node (lf 1515577) (lf 1080963973643681832) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 954876376337989704) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410180968632) (lf 1099000918584492112) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1826967) (lf 10939760692) (lf 891813885987192880) (lf 1826967)) (node (lf 516143) (lf 963864884029063212) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1062954524816015372) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 7453313345080875483148) (lf 3219847) (lf 3219847))) (node (node (lf 102816082665643) (lf 1008919579315667022) (lf 9002857885863061717048) (lf 102816082665643)) (node (lf 7315628113) (lf 837765192497971246) (lf 7315628113) (lf 7315628113)) (node (lf 8389533805) (lf 1004400584578973734) (lf 8389533805) (lf 8389533805)) (node (lf 3195205) (lf 7305712375291212873748) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9887652997285959254020) (lf 3506559) (lf 8707691955289546227748) (lf 9887652997285959254020)) (node (lf 63225878470707) (lf 1116978477548503068) (lf 9003074068540780544074) (lf 63225878470707)) (node (lf 1098999269653364884) (lf 100060390490166) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187076642734132) (lf 122607895248952) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 6107389979) (lf 981879287706239020) (lf 909818390100131878) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 113254932742184) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890928797) (lf 1080983764853276744) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329235005) (lf 1062977070374420584) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1351717) (lf 107214598537270) (lf 1044943972181000240) (lf 1351717)) (node (lf 827477) (lf 8264979109117012951084) (lf 827477) (lf 827477)) (node (lf 16443547813) (lf 860290892853379092) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 7453376395475658784780) (lf 3522845) (lf 3522845))) (node (node (lf 33538393350187) (lf 1080981571400237142) (lf 1062950674377670712) (lf 33538393350187)) (node (lf 8191291231262545068174) (lf 1008901980485648430) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 1098983323579875366) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 9002857866071852417044) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1712271) (lf 954870333855924252) (lf 7674755351953225105444) (lf 1712271)) (node (lf 33538661834789) (lf 954857684640038952) (lf 1099005860212703320) (lf 33538661834789)) (node (lf 53332287348809) (lf 1116994970222854202) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 1062972120223285308) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280084) (lf 95668450951214) (lf 1044928579018031146) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 1117009263874179112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 9150666041026793046100) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 7453223273088327909388) (lf 2105591) (lf 2105591))) (node (node (lf 30239321546759) (lf 116559171977280) (lf 129749620555824) (lf 30239321546759)) (node (lf 7047028807) (lf 1008900880974020652) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 1098983322371915796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 9002956940865608237068) (lf 3309867) (lf 3309867))) (node (node (lf 59927477723173) (lf 774704900767809564) (lf 8707773033276978577468) (lf 59927477723173)) (node (lf 15101206735) (lf 1116988373421981742) (lf 15101206735) (lf 15101206735)) (node (lf 70926084153393) (lf 1099000916034355242) (lf 70926084153393) (lf 70926084153393)) (node (lf 3440993) (lf 1062930883168370708) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 7305676355290286866468) (lf 1335435)) (node (lf 26941189349415) (lf 774704906136551452) (lf 9002920943954426413126) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 113254932742196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011597586640) (lf 134155384815664) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182981046450943836164) (lf 113260637044776) (lf 765703199339659302) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 102258474123304) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1117009263874179136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 1044957722653294666) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270351) (lf 13086752820) (lf 1062942977796276266) (lf 270351)) (node (lf 68723570810909) (lf 7822203208151649861676) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 860290892316508172) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 936825693676109836) (lf 8658034785) (lf 8658034785))) (node (node (lf 57728185999397) (lf 123156241842248) (lf 7748542335944778924082) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 1008900882853265452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 105014367027236) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 747678907909849108) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597722763) (lf 3187075) (lf 6936777502612443775012) (lf 9597722763)) (node (lf 35737416622121) (lf 85766739329052) (lf 945866978328461386) (lf 35737416622121)) (node (lf 5973385237) (lf 116556554731572) (lf 5973385237) (lf 5973385237)) (node (lf 16846315699) (lf 1098983324385181746) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 94568939159596) (lf 6936804525309719674918) (lf 14429905047)) (node (lf 35737953558569) (lf 954865381221548072) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057749) (lf 113258019799112) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615707) (lf 1062972121699680338) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362346525) (lf 100066497462326) (lf 101160975794224) (lf 4362346525)) (node (lf 35738222010417) (lf 1116987273641361452) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258149) (lf 860277698713649172) (lf 7047258149) (lf 7047258149)) (node (lf 3457287) (lf 8117396131735627300876) (lf 3457287) (lf 3457287))) (node (node (lf 129205167038635) (lf 113262784905294) (lf 8707755016679445807160) (lf 129205167038635)) (node (lf 7315628045) (lf 95662343979054) (lf 7315628045) (lf 7315628045)) (node (lf 110016824881924623630630956) (lf 1004411579695415334) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162439) (lf 8560090972305744085012) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11611119757) (lf 774708756574732316) (lf 7674692301558441803812) (lf 11611119757)) (node (lf 133603213631667) (lf 954848891231698972) (lf 1062963868517204048) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 954863182198407222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136355885498596) (lf 1098983324787834936) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14698127515) (lf 1080958479508570156) (lf 936839987864404006) (lf 14698127515)) (node (lf 103916399648923) (lf 123151745351720) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160135155868) (lf 1117015860944044104) (lf 123160135155868) (lf 123160135155868)) (node (lf 114852675792889672658288700) (lf 666609713886167052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528894341157) (lf 927843788759089210) (lf 990902974870536240) (lf 55528894341157)) (node (lf 56630151028807) (lf 94562832351276) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274567) (lf 1004413777510744084) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 9002902897670079692812) (lf 3178789) (lf 3178789))) (node (node (lf 24741897609229) (lf 1008926174237950042) (lf 9003056044246666379320) (lf 24741897609229)) (node (lf 1712209) (lf 8265069182209072152622) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 1004400584847409194) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 7748542319452104507412) (lf 3293523) (lf 3293523)))) (node (node (node (lf 3422724115) (lf 1008913529384468508) (lf 8707773020082839044132) (lf 3422724115)) (node (lf 64324987412517) (lf 1080958476085461032) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769429) (lf 1008908579434659898) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577880247) (lf 1004413780866187334) (lf 16577880247) (lf 16577880247))) (node (node (lf 86322065875085) (lf 954870335063883822) (lf 7453313361573549899818) (lf 86322065875085)) (node (lf 35738222026781) (lf 1117010363385823272) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 9150666047623862812768) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 8560027917512914272268) (lf 2056439) (lf 2056439))) (node (node (lf 88859811120685952419553314) (lf 119857706909760) (lf 1099005860212703280) (lf 88859811120685952419553314)) (node (lf 5973352521) (lf 7822347323339725979692) (lf 5973352521) (lf 5973352521)) (node (lf 62129453998121) (lf 860280998322323492) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178801) (lf 1098955282677694476) (lf 3178801) (lf 3178801))) (node (node (lf 95119232770189) (lf 85766202261532) (lf 8560226102284798001212) (lf 95119232770189)) (node (lf 1728595) (lf 954863182198259764) (lf 1728595) (lf 1728595)) (node (lf 111225344864161882050265136) (lf 122607894986800) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3539297) (lf 9003056024455457079316) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 106663500726410) (lf 3539315) (lf 8707628904894762926116) (lf 106663500726410)) (node (lf 91277957943850287122137102) (lf 837755296490618908) (lf 9002947965552190685254) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 123151745351732) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645553156100) (lf 117660831105064) (lf 801731996492890150) (lf 10182981059645553156100)) (node (lf 101717107859607) (lf 123151745187880) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 117656066375744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 1004418179583852624) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 188431) (lf 116559171977268) (lf 891810587452260400) (lf 188431)) (node (lf 12685099180) (lf 9150368781461153497132) (lf 12685099180) (lf 12685099180)) (node (lf 1892515) (lf 945860934504169484) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 1062926485121531916) (lf 8657838145) (lf 8657838145))) (node (node (lf 32438747504683) (lf 136352529055816) (lf 990889780731117618) (lf 32438747504683)) (node (lf 893003) (lf 837765192095268910) (lf 893003) (lf 893003)) (node (lf 15906726091) (lf 1044940127917113380) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 891794094777827348) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476787339) (lf 3416479) (lf 801730899531415588) (lf 11476787339)) (node (lf 62125695672361) (lf 1116978477548437532) (lf 990902974870650954) (lf 62125695672361)) (node (lf 7852433429) (lf 1080983764853276724) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867093) (lf 891817741928415288) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12349259924) (lf 94562295316515) (lf 8707691956389057855526) (lf 12349259924)) (node (lf 66524816023605) (lf 113254932676648) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057693) (lf 1080980466318344264) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 129755190755416) (lf 16846315739) (lf 16846315739))) (node (node (lf 303139) (lf 954870335600754742) (lf 909830483788398640) (lf 303139)) (node (lf 96718788228421268288241712) (lf 7822239236948668891180) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 958565) (lf 860280997248581652) (lf 958565) (lf 958565)) (node (lf 3178773) (lf 7453331359479384997900) (lf 3178773) (lf 3178773))) (node (node (lf 129205167022219) (lf 1008922875703066708) (lf 8707773031077955321912) (lf 129205167022219)) (node (lf 61028331806791) (lf 1008901980485582894) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080994218402152620) (lf 105014501244966) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3424585) (lf 828743701202665492) (lf 3424585) (lf 3424585)))) (node (node (node (lf 5301985295) (lf 819744752848519196) (lf 8707709969688055742500) (lf 5301985295)) (node (lf 1089973376620322978) (lf 1116978477817331740) (lf 1044950569250914386) (lf 1089973376620322978)) (node (lf 1108007568553951430) (lf 1116992771199664182) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136355885383892) (lf 1004413780195098684) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 14698111115) (lf 94568939749420) (lf 8560280133385698639910) (lf 14698111115)) (node (lf 138001394393243) (lf 954876376337989672) (lf 138001394393243) (lf 138001394393243)) (node (lf 794719) (lf 7896161339924160348238) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 7748299120674179547148) (lf 1056891) (lf 1056891))) (node (node (lf 88255274414894044026257412) (lf 1008908582051905594) (lf 114355115524144) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 981879282807078956) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 1004418175557320724) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 8117477196528920117260) (lf 3309861) (lf 3309861))) (node (node (lf 59926403964941) (lf 119859854671962) (lf 891816086218522684) (lf 59926403964941)) (node (lf 53331750412361) (lf 8265096203806836424750) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911023) (lf 1004413778987139114) (lf 16040911023) (lf 16040911023)) (node (lf 3277145) (lf 8560226080294565445652) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10403094675) (lf 107213926793256) (lf 9002947946860493013028) (lf 10403094675)) (node (lf 64325524332597) (lf 819750793317302312) (lf 64325524332597) (lf 64325524332597)) (node (lf 12691900403601495457864) (lf 117653516124224) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9150697582724241866934) (lf 1004423676470984774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230797) (lf 981891932828155950) (lf 9002839863767970807850) (lf 121506572230797)) (node (lf 68723570860085) (lf 1080987063388209192) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668572) (lf 1004384090159480844) (lf 140752589668572) (lf 140752589668572)) (node (lf 2023647) (lf 8560036924712169029644) (lf 2023647) (lf 2023647))) (node (node (lf 1035927981531652258) (lf 131952334995520) (lf 7748461271151486107698) (lf 1035927981531652258)) (node (lf 12101532535098593321030) (lf 7896161321232462676012) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 108807751456828358694338600) (lf 1004400584444756004) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309875) (lf 9003074034455920082956) (lf 3309875) (lf 3309875))) (node (node (lf 130303739125901) (lf 1080949679992406044) (lf 990895278289256508) (lf 130303739125901)) (node (lf 12470512451469814947858) (lf 102259413696564) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 132507192107241) (lf 122608834625584) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342691) (lf 6936723459416915230756) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 172037) (lf 3342709) (lf 909817289648767012) (lf 172037)) (node (lf 131403384971407) (lf 1008892084880834588) (lf 1062958370959065158) (lf 131403384971407)) (node (lf 6241820755) (lf 954876376337989684) (lf 6241820755) (lf 6241820755)) (node (lf 111830139851395719213236274) (lf 945860937054306354) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 116558702747794) (lf 131952334995496) (lf 936839987327270950) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 100059853537320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 123153624596544) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 1004423677142073424) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1564827) (lf 123156241842228) (lf 1044932977064558640) (lf 1564827)) (node (lf 12684984476) (lf 94562295382060) (lf 12684984476) (lf 12684984476)) (node (lf 1990851) (lf 990896930777956364) (lf 1990851) (lf 1990851)) (node (lf 141303889133792) (lf 7305712370893166362636) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 58827831894059) (lf 963883580894396494) (lf 7305757431078695960632) (lf 58827831894059)) (node (lf 7315480589) (lf 1080959575597154350) (lf 7315480589) (lf 7315480589)) (node (lf 16846250187) (lf 1099000915631702052) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 1044916484390125588) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624500363) (lf 3539325) (lf 6936804524210208047140) (lf 13624500363)) (node (lf 11216124835161333661736) (lf 963856087936204828) (lf 8560280153176907939914) (lf 11216124835161333661736)) (node (lf 134705007206549) (lf 1117024657037197364) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 1004417078461595704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959660571) (lf 107213927022636) (lf 7674692302657953431590) (lf 3959660571)) (node (lf 16644513974) (lf 123151745286184) (lf 16644513974) (lf 16644513974)) (node (lf 8389369885) (lf 1008923970718318664) (lf 8389369885) (lf 8389369885)) (node (lf 16846119099) (lf 1044956072647655516) (lf 16846119099) (lf 16846119099))) (node (node (lf 1351843) (lf 981891933365026870) (lf 1044938474622779440) (lf 1351843)) (node (lf 1630403) (lf 819749698503360556) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 860285395295158292) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 8117414146134136815628) (lf 3326229) (lf 3326229))) (node (node (lf 8633913990596238000266) (lf 116561319788628) (lf 945857082723811384) (lf 8633913990596238000266)) (node (lf 114912858300615) (lf 927837185985019950) (lf 114912858300615) (lf 114912858300615)) (node (lf 131957302001836) (lf 1044940128051331110) (lf 131957302001836) (lf 131957302001836)) (node (lf 3359055) (lf 7748479269057321205780) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11745222795) (lf 89620667170844) (lf 891802892078989348) (lf 11745222795)) (node (lf 33538930286643) (lf 837764092583575592) (lf 8707908153360427843666) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 9150539923744552026166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 122608163684412) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 878301994572759086) (lf 909820588183650346) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 963886874261880872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 8265105231896812109908) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 738667307924226060) (lf 1007727) (lf 1007727))) (node (node (lf 1368103) (lf 10939334720) (lf 1098992666072973360) (lf 1368103)) (node (lf 126458200121538) (lf 94566322012204) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911015) (lf 1004423673115541524) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 936825694213242892) (lf 3227943) (lf 3227943))) (node (node (lf 33538393350157) (lf 123158389555296) (lf 7748542341442337062972) (lf 33538393350157)) (node (lf 7583965257) (lf 981880384600621102) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913457) (lf 1004423674591936554) (lf 62129856913457) (lf 62129856913457)) (node (lf 3490139) (lf 8117513229723985657876) (lf 3490139) (lf 3490139)))) (node (node (node (lf 14161207443) (lf 13086654504) (lf 1044925280483475492) (lf 14161207443)) (node (lf 33538661720085) (lf 954858784151683112) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 136347495497792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 1099000917913403462) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121508719730837) (lf 1080971124630487086) (lf 8707709972986590625834) (lf 121508719730837)) (node (lf 35738221977645) (lf 131949717749800) (lf 35738221977645) (lf 35738221977645)) (node (lf 876647) (lf 1004393985764278284) (lf 876647) (lf 876647)) (node (lf 1827007) (lf 7305676342096147333132) (lf 1827007) (lf 1827007))) (node (node (lf 26940786663461) (lf 10939760704) (lf 846774592386596914) (lf 26940786663461)) (node (lf 7181393995) (lf 9150539918246993887276) (lf 7181393995) (lf 7181393995)) (node (lf 136905372803301) (lf 1004406082002976804) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 6936714443421567451156) (lf 3359031) (lf 3359031))) (node (node (lf 130304812884109) (lf 774704902110019612) (lf 8707854098070271393852) (lf 130304812884109)) (node (lf 118211795902611) (lf 102262903357492) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507057856721) (lf 122609640030256) (lf 132507057856721) (lf 132507057856721)) (node (lf 3309929) (lf 747687704002871332) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155659) (lf 3375473) (lf 765702099828031524) (lf 155659)) (node (lf 8707709974640019669132) (lf 8264916049926136627228) (lf 7674755370644922777670) (lf 8707709974640019669132)) (node (lf 133605092909203) (lf 131948912050228) (lf 133605092909203) (lf 133605092909203)) (node (lf 1085498367919587536) (lf 129755190755376) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 13086752808) (lf 8707908128071660404772) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 1116988373152940072) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733373595) (lf 963886874261880896) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643491687329514818043960) (lf 990902981514461258) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990895282651873420) (lf 102265520603188) (lf 936842186887659562) (lf 990895282651873420)) (node (lf 68723839311901) (lf 783720897457799212) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 860285394758287372) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 828739301008605196) (lf 8658067553) (lf 8658067553))) (node (node (lf 57728185999399) (lf 117653516124195) (lf 7674737345251296985138) (lf 57728185999399)) (node (lf 981897982089117834) (lf 8855419034664868462636) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355549880548) (lf 1004417077119418404) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522871) (lf 9002749779680795328532) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3449251) (lf 1062939679261065252) (lf 1138699)) (node (lf 26941189365801) (lf 8264979100320919928860) (lf 936859779073704010) (lf 26941189365801)) (node (lf 64327672078421) (lf 1008922871206674484) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 1004423675128807474) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761431) (lf 13087244328) (lf 6789203551122010554406) (lf 1761431)) (node (lf 35737953558581) (lf 1116992771199516712) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869853) (lf 963883575726948424) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 115461539430482) (lf 2056315) (lf 2056315))) (node (node (lf 1564815) (lf 13087244340) (lf 909828284765110320) (lf 1564815)) (node (lf 1564859) (lf 981879282806980652) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 1062972117002059788) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 7674674273965792755724) (lf 3285391) (lf 3285391))) (node (node (lf 96218878664843) (lf 1080977173353726030) (lf 7453376419664914595896) (lf 96218878664843)) (node (lf 893021) (lf 7822257252446690033710) (lf 893021) (lf 893021)) (node (lf 68727060930605) (lf 860288695038050342) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 7674647256766074994708) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10537246859) (lf 3539327) (lf 9002839860469435924516) (lf 10537246859)) (node (lf 92487031301390908245950482) (lf 85770229055516) (lf 8560235120479169036368) (lf 92487031301390908245950482)) (node (lf 134155184283796) (lf 954863182198341686) (lf 134155184283796) (lf 134155184283796)) (node (lf 136905641320661) (lf 1004423675531460664) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537361555) (lf 981891932693938220) (lf 8117477210822571278374) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 116553870278696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155924) (lf 1117012562409111624) (lf 123160135155924) (lf 123160135155924)) (node (lf 68726792364093) (lf 1099005865245966440) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29140078370853) (lf 102265520652346) (lf 1098987168514752560) (lf 29140078370853)) (node (lf 1459221260487163908) (lf 8855274919476792344620) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1099008067021611172) (lf 1004406080929234964) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3359007) (lf 891789697939456012) (lf 3359007) (lf 3359007))) (node (node (lf 26941055131661) (lf 1117010363385823267) (lf 1098979471933505592) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 1080959575597318190) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 1099000915765919782) (lf 16175194347) (lf 16175194347)) (node (lf 3539279) (lf 7453376399873705295892) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1712269) (lf 963877533110681628) (lf 7748542328248197529636) (lf 1712269)) (node (lf 33538661834773) (lf 963864884028997672) (lf 1099008059235991640) (lf 33538661834773)) (node (lf 66526963769431) (lf 102262903406650) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 1098983325056270396) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 107214061240366) (lf 1062942977795948586) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 116556554731560) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 8855446079352376918102) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105583) (lf 7674584201973245181964) (lf 2105583) (lf 2105583))) (node (node (lf 56628540153895) (lf 116561319460928) (lf 134148203937840) (lf 56628540153895)) (node (lf 48933703852103) (lf 1080958476085690412) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 1099000914557960212) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 990868890010189836) (lf 3326251) (lf 3326251))) (node (node (lf 59926403915789) (lf 783712100156768284) (lf 9002920938456868274236) (lf 59926403915789)) (node (lf 16174948559) (lf 837769590141796404) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 105015306240048) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473761) (lf 1098959680724205588) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 7674611236765148987428) (lf 1597579)) (node (lf 25841409253391) (lf 783712101364776988) (lf 936857580050448454) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 116553870278708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 1004403883919212594) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645553156114) (lf 113262784528424) (lf 6936741474914936373286) (lf 10182981059645553156114)) (node (lf 93696104730989123407855638) (lf 4295393320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 116556554731584) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 1062960575552520266) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221207) (lf 10939334708) (lf 8707854088174666743850) (lf 221207)) (node (lf 68723570745373) (lf 7895990184446622285868) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 1004406080392364044) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 76971719917580) (lf 8658034753) (lf 8658034753))) (node (node (lf 57728186064937) (lf 123158389325896) (lf 936846584934170674) (lf 57728186064937)) (node (lf 663627) (lf 9150666019036560490540) (lf 663627) (lf 663627)) (node (lf 7181262891) (lf 122606553071652) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 801722100888240148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10403029131) (lf 3219847) (lf 7305712384087305895972) (lf 10403029131)) (node (lf 62125695688745) (lf 954848888547180572) (lf 8117513259410799607882) (lf 62125695688745)) (node (lf 64327403610133) (lf 1008923970718318644) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 1099000916571226162) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237141) (lf 107213926858796) (lf 7674674288259443916838) (lf 1237141)) (node (lf 66524816023607) (lf 1008908577555300392) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767837) (lf 963886874261880904) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 1099000918718709842) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830173) (lf 107214598111286) (lf 1044936275599491120) (lf 6509830173)) (node (lf 35737953509409) (lf 94566321913900) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852630117) (lf 1004392886789505044) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 8560117989505461846028) (lf 3195149) (lf 3195149))) (node (node (lf 129204227498123) (lf 963886879429279828) (lf 7674755362948341383224) (lf 129204227498123)) (node (lf 12249124504285802479628) (lf 927837185984954414) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132507057873069) (lf 1004413778718703654) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260743) (lf 9002812830075578630164) (lf 3260743) (lf 3260743)))) (node (node (node (lf 94568470126730) (lf 783715955829489692) (lf 846766895805202468) (lf 94568470126730)) (node (lf 133602945163411) (lf 8855419025868775440412) (lf 8707854109065387671632) (lf 133602945163411)) (node (lf 103367511432038939215052822) (lf 963870381587365942) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136355885498580) (lf 1099000916973879352) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12550627475) (lf 1080971124496269356) (lf 8560226090190170095654) (lf 12550627475)) (node (lf 138001394393267) (lf 131948912115752) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510666338460) (lf 123153624596552) (lf 121510666338460) (lf 121510666338460)) (node (lf 114852675792889672121417788) (lf 6936642381429482881036) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88255274414894044227608610) (lf 927848738104918074) (lf 1044946171204288560) (lf 88255274414894044227608610)) (node (lf 47834057990151) (lf 927836086473326636) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 936853735786283028) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 7674755338759085572108) (lf 3195173) (lf 3195173))) (node (node (lf 59926403964965) (lf 1008926176385433690) (lf 9003074058645175894072) (lf 59926403964965)) (node (lf 5436465225) (lf 8855364992568851546158) (lf 5436465225) (lf 5436465225)) (node (lf 16040943823) (lf 860290894329774122) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 909808494495481876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5570207763) (lf 89620667662364) (lf 936838888352776228) (lf 5570207763)) (node (lf 64324987412501) (lf 1116987273641295912) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426865737) (lf 1080966173472718906) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 1004417079401119814) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386186389) (lf 963865988708352046) (lf 7674674290458467172394) (lf 103914386186389)) (node (lf 68723839311931) (lf 1008926169741606952) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471083827036192) (lf 1080987064193646688) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056431) (lf 8707601870102859120652) (lf 2056431) (lf 2056431))) (node (node (lf 88859811084653856798556166) (lf 119859854393408) (lf 6936804531906789441586) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 8265069181109560524844) (lf 7047094345) (lf 7047094345)) (node (lf 66527500509225) (lf 105014366699556) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211569) (lf 8707854071681992327180) (lf 3211569) (lf 3211569))) (node (node (lf 130303739125925) (lf 85766739132444) (lf 8707800054874742849596) (lf 130303739125925)) (node (lf 50033618231379) (lf 1116992771199516724) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 105015977410608) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3162467) (lf 747687701318516772) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 2483134469) (lf 3178869) (lf 801730896981262372) (lf 2483134469)) (node (lf 91277957943849737030778894) (lf 85766202359836) (lf 945864779305205830) (lf 91277957943849737030778894)) (node (lf 5973385299) (lf 131948912115764) (lf 5973385299) (lf 5973385299)) (node (lf 7986896979) (lf 909832140035276850) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312403) (lf 119857706909736) (lf 828753594659766310) (lf 10537312403)) (node (lf 135802102669479) (lf 131948911951912) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 119855089664064) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 114362027802704) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614215221262) (lf 116561319460916) (lf 936846584397054000) (lf 86441664369572614215221262)) (node (lf 12685099164) (lf 783720901484331052) (lf 12685099164) (lf 12685099164)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 1098955282677366796) (lf 17249018097) (lf 17249018097))) (node (node (lf 32438613270539) (lf 13087244360) (lf 1044932977064869938) (lf 32438613270539)) (node (lf 614413) (lf 95661807009838) (lf 614413) (lf 614413)) (node (lf 15906726059) (lf 1062954526426628132) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 909808493555744788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624270987) (lf 3441021) (lf 8560090981101837107236) (lf 13624270987)) (node (lf 62126769446957) (lf 85770228989980) (lf 1044946171204403274) (lf 62126769446957)) (node (lf 134705007206611) (lf 1117012562409111604) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867061) (lf 1004411580903374904) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 94568939257900) (lf 9002839861568947552294) (lf 1269787)) (node (lf 66524279119913) (lf 116553870213160) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369941) (lf 1117009263874179144) (lf 8389369941) (lf 8389369941)) (node (lf 16846315707) (lf 129757338239064) (lf 16846315707) (lf 16846315707))) (node (node (lf 319523) (lf 963870386754863158) (lf 936852081955274800) (lf 319523)) (node (lf 96718788228421268288241696) (lf 8264961094718503436332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 1004396185324437524) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 7674692288364302270476) (lf 3195157) (lf 3195157))) (node (node (lf 6862972516324592599178) (lf 1008922877850550356) (lf 936849883469054008) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 1080959575597252654) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 122606687289382) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3457353) (lf 8560117993903508357140) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171595) (lf 878301993364799516) (lf 9002857874867945439268) (lf 1171595)) (node (lf 1089971177395601554) (lf 783720896249823272) (lf 1062964968028831826) (lf 1089971177395601554)) (node (lf 999917328870719638) (lf 7822347328837284118582) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 945860937725395004) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 95668450787374) (lf 8707908129171172032550) (lf 14698373275)) (node (lf 102816351084699) (lf 1008919572671741992) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 8855446074954330406990) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 8707529812508821061644) (lf 1056887) (lf 1056887))) (node (node (lf 11544076450) (lf 1008913531397734458) (lf 990906273405468720) (lf 11544076450)) (node (lf 1035945575865442498) (lf 1008900880973955116) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 105013293285396) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 8560199054298754662412) (lf 3326245) (lf 3326245))) (node (node (lf 33538393350181) (lf 1080987068958376032) (lf 8560181066288524214332) (lf 33538393350181)) (node (lf 62127843434569) (lf 8855392014166615818286) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040714415) (lf 945860936517435434) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 8707800032884510294036) (lf 3359067) (lf 3359067)))) (node (node (node (lf 12013707411) (lf 95668450738216) (lf 945846087607533604) (lf 12013707411)) (node (lf 31339638464533) (lf 95661806960680) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449987481672) (lf 119852807815232) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2039929) (lf 1044943978019749958) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 1008901984982138926) (lf 7305757423382114566186) (lf 121508719730843)) (node (lf 33539064438813) (lf 1117015860944044072) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564942032) (lf 860277698176778252) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023615) (lf 8707610877302113878028) (lf 2023615) (lf 2023615))) (node (node (lf 126455515504802) (lf 131954482479168) (lf 828760193877082162) (lf 126455515504802)) (node (lf 1663051) (lf 8043735273822407524396) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 860288694903832612) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326259) (lf 738671705970737172) (lf 3326259) (lf 3326259))) (node (node (lf 103915460010125) (lf 6420241642551826022428) (lf 1044938474623008828) (lf 103915460010125)) (node (lf 12470512453668838203410) (lf 954865381221548084) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 132507192107217) (lf 111063492804656) (lf 132507192107217) (lf 132507192107217)) (node (lf 3178857) (lf 7453232293481722200100) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 303109) (lf 3252619) (lf 936838887815643172) (lf 303109)) (node (lf 855780147877691534) (lf 1116978477548339228) (lf 8707854103567829532742) (lf 855780147877691534)) (node (lf 7852433491) (lf 981897974504865844) (lf 7852433491) (lf 7852433491)) (node (lf 16577896691) (lf 1004418177570586674) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 131954482479144) (lf 91265371078694) (lf 1237015)) (node (lf 9076653869361651925142) (lf 100060390408232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 1117024657037197376) (lf 6241869909) (lf 6241869909)) (node (lf 1153058410315284664) (lf 1044949475577888848) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1826971) (lf 123158389325876) (lf 1062947375842476080) (lf 1826971)) (node (lf 532543) (lf 94562832252972) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1004423672578670604) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 7748434228663000907788) (lf 3162371) (lf 3162371))) (node (node (lf 90067113590792198824411146) (lf 963883583041880142) (lf 846777890921480248) (lf 90067113590792198824411146)) (node (lf 761937) (lf 1116988373152989230) (lf 761937) (lf 761937)) (node (lf 16846250155) (lf 860280998456541222) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 1062930883168043028) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7674674287159932289060) (lf 7453250302387237781643)) (node (lf 1466419) (lf 981870486714122268) (lf 8707854105766852788298) (lf 1466419)) (node (lf 134155184283858) (lf 131949717749812) (lf 134155184283858) (lf 134155184283858)) (node (lf 112434676557187077582389332) (lf 945860937456959544) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107144219) (lf 954857689941966892) (lf 8117414160427787976742) (lf 6107144219)) (node (lf 1531963) (lf 131948912050216) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 1080981565829988424) (lf 123709890978005) (lf 123709890978005)) (node (lf 1130536563082215610) (lf 1062972122370768988) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 1062952873400696880) (lf 1368227)) (node (lf 1663171) (lf 837764092986343468) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1004400583371014164) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 8560136003903971360780) (lf 3375389) (lf 3375389))) (node (node (lf 8633913991695749628042) (lf 981902379597906006) (lf 9002956965054864048184) (lf 8633913991695749628042)) (node (lf 131405666967755) (lf 954858784151896110) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 1044957720237375526) (lf 1957999) (lf 1957999)) (node (lf 3408207) (lf 846758099712180244) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13892968591) (lf 107212853215260) (lf 8560181053094384680996) (lf 13892968591)) (node (lf 31339638579237) (lf 94562295316520) (lf 9003074072938827055186) (lf 31339638579237)) (node (lf 53332287348821) (lf 9150593966940080570422) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 1004423675799896124) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 936842186350526506) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 981901273039798312) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 8855401042256591503444) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 6789140486433576091660) (lf 974959) (lf 974959))) (node (node (lf 30239724216359) (lf 13086818368) (lf 115454627168304) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 927836086473392172) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 1044940126843371540) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 8117504218126684389388) (lf 3424553) (lf 3424553))) (node (node (lf 59927477755949) (lf 1117024662070427760) (lf 909830484728037436) (lf 59927477755949)) (node (lf 7584096337) (lf 8855446057362144362542) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 1044940128319766570) (lf 62129722695761) (lf 62129722695761)) (node (lf 3318163) (lf 9002956945263654748180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 12013756563) (lf 100066497314856) (lf 1062939679261392932) (lf 12013756563)) (node (lf 64325524299813) (lf 963865983540641832) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 8322089024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621024345) (lf 1004417079669555274) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121508719730829) (lf 1116988376039227438) (lf 9002857878166480322602) (lf 121508719730829)) (node (lf 35738221977629) (lf 136347764326440) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 860280996711710732) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 7674611223571009454092) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31338833174565) (lf 13087244352) (lf 8560136024794692288562) (lf 31338833174565)) (node (lf 58829979639883) (lf 8265105209906579554348) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465828) (lf 1004411579561197604) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408183) (lf 7305649324896429572116) (lf 3408183) (lf 3408183))) (node (node (lf 846771849111306380) (lf 774704902646890524) (lf 9003002003250161090620) (lf 846771849111306380)) (node (lf 120410819158163) (lf 4832362548) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303419347153) (lf 12818513968) (lf 141303419347153) (lf 141303419347153)) (node (lf 3342697) (lf 8117315080136474017828) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3408241) (lf 6789167521225479897124) (lf 9518673074317735018500)) (node (lf 1062952877763625100) (lf 8855211860285916020764) (lf 909835982286176326) (lf 1062952877763625100)) (node (lf 133605361344659) (lf 136347495432244) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837136) (lf 129757338239024) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 29139004465157) (lf 10939334696) (lf 9003056033251550101540) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 95665833492520) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003407855819) (lf 1008922871206674496) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445145505848) (lf 1004423676739420234) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270363) (lf 107214866432052) (lf 8560226092389193351210) (lf 270363)) (node (lf 33538661785629) (lf 783720897994670124) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990885) (lf 1004400582834143244) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 846753699786522636) (lf 8658067521) (lf 8658067521))) (node (node (lf 31339370061861) (lf 117660831105096) (lf 891810588660383794) (lf 31339370061861)) (node (lf 1053955576127045770) (lf 8855446056262632734764) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 945860936114782244) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 747678905225494548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885787659) (lf 3506553) (lf 1098968476816900132) (lf 2885787659)) (node (lf 35737416622125) (lf 9150422815860589019164) (lf 8117504252211544850506) (lf 35737416622125)) (node (lf 51133264076821) (lf 1080980466318344244) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 1062954527366152242) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 783720904101576748) (lf 6936777503711955402790) (lf 12282159251)) (node (lf 31339772813353) (lf 102258876825640) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 1008919572671742024) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615731) (lf 122609640079442) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826959) (lf 837769597188259894) (lf 936849882931986480) (lf 1826959)) (node (lf 1564855) (lf 1008900880973856812) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1098983321835044876) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 7748461250260765179916) (lf 3293443) (lf 3293443))) (node (node (lf 129204361732267) (lf 1117005970372755534) (lf 891813887195267128) (lf 129204361732267)) (node (lf 761869) (lf 9150422825756193669166) (lf 761869) (lf 761869)) (node (lf 7584194605) (lf 1004403883113906214) (lf 7584194605) (lf 7584194605)) (node (lf 3293509) (lf 7748434233061047418900) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11610988683) (lf 117660831105059) (lf 7305757420083579682852) (lf 11610988683)) (node (lf 92487031319405306755432466) (lf 8265069172313467502620) (lf 990906273405534288) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1116992771199598646) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 1044940129259290680) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537361547) (lf 1008900885470511148) (lf 8560199068592405823526) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 117653516124200) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008927827197329564) (lf 119855089664072) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419804) (lf 1099008064269221996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29139809902597) (lf 107214866481210) (lf 936859778536783920) (lf 29139809902597)) (node (lf 1630279) (lf 9150422824656682041388) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1004411578487455764) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8560181039900245147660) (lf 3490079) (lf 3490079))) (node (node (lf 59926672416811) (lf 1117010368419266646) (lf 8707854095871248138296) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 1116988373153153070) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 105014769352746) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 891794095985967124) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13959807116) (lf 981891931620196380) (lf 909817290588504100) (lf 13959807116)) (node (lf 64325524299827) (lf 981879282806915112) (lf 9003074078436385194076) (lf 64325524299827)) (node (lf 66526426882121) (lf 1080966172667084858) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130743) (lf 1099000917242314812) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663780156267462668) (lf 927837191689322542) (lf 6789203553321033809962) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 1008923970718318632) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095537232) (lf 9150666042126304673878) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105567) (lf 7748371178268217606156) (lf 2105567) (lf 2105567))) (node (node (lf 30239724199943) (lf 117658683621440) (lf 1062970465587003440) (lf 30239724199943)) (node (lf 57729796874311) (lf 1116987273641525292) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 860278799299035172) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 1044912086343942156) (lf 3359023) (lf 3359023))) (node (node (lf 59927477723149) (lf 85765396955164) (lf 936852082492309564) (lf 59927477723149)) (node (lf 16175079633) (lf 100059853537332) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991999184976) (lf 122607492284464) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3490145) (lf 9003001981259928535060) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 765702102512386084) (lf 1335443)) (node (lf 61026049810471) (lf 8264925057125391384604) (lf 8560226107782356140102) (lf 61026049810471)) (node (lf 8929206032956583854226) (lf 117653516124212) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255348851) (lf 860290894866645042) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981059645083369476) (lf 116559171977256) (lf 765703202024013862) (lf 10182981059645083369476)) (node (lf 93696104730989123407757334) (lf 4832264232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1080981565829988416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 1062972121162809418) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 221199) (lf 13086818356) (lf 828760191729549360) (lf 221199)) (node (lf 103916399599773) (lf 8264925065921484406828) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 1004411577950584844) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 990868890009862156) (lf 8657969249) (lf 8657969249))) (node (node (lf 10920940896786848227366) (lf 131952334995528) (lf 9002947954557074407474) (lf 10920940896786848227366)) (node (lf 7315529803) (lf 1080958476891324460) (lf 7315529803) (lf 7315529803)) (node (lf 16040960235) (lf 990896932388569124) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 828743699055116308) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11476770955) (lf 3375485) (lf 7674647265562168016932) (lf 11476770955)) (node (lf 62126769446959) (lf 1008892084880932892) (lf 8707809069770579001418) (lf 62126769446959)) (node (lf 7852499029) (lf 1080981565829988404) (lf 7852499029) (lf 7852499029)) (node (lf 9224480056519836713138) (lf 860290895269298232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1515671) (lf 819749701120606252) (lf 828753596807315494) (lf 1515671)) (node (lf 66524279136297) (lf 1080966172666970152) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 981901273039798344) (lf 8389402717) (lf 8389402717)) (node (lf 8255332443) (lf 120959097602136) (lf 8255332443) (lf 8255332443))) (node (node (lf 6510092321) (lf 927841589735833654) (lf 1062950674377408560) (lf 6510092321)) (node (lf 70922862534705) (lf 819749694476828716) (lf 70922862534705) (lf 70922862534705)) (node (lf 893029) (lf 860278798225293332) (lf 893029) (lf 893029)) (node (lf 3244301) (lf 8707691942095406694412) (lf 3244301) (lf 3244301))) (node (node (lf 102816082649227) (lf 963886881576763476) (lf 7748542339243313807416) (lf 102816082649227)) (node (lf 1695823) (lf 954858784151830574) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 945860936248999974) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293511) (lf 6936804515414115024916) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5301723147) (lf 89620667072540) (lf 8117414159328276348964) (lf 5301723147)) (node (lf 133603213598867) (lf 981870488995971100) (lf 9003056057440805912656) (lf 133603213598867)) (node (lf 135804116164807) (lf 1008906378532159542) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117027414004498644) (lf 1004411581171810364) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14698111123) (lf 1116987276527599660) (lf 8560235097389424853030) (lf 14698111123)) (node (lf 103916399583387) (lf 136347495497768) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160135106716) (lf 1117024657037197384) (lf 123160135106716) (lf 123160135106716)) (node (lf 114852565098911132447113276) (lf 7305577262904345001996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274378863047984037892) (lf 954870335869190202) (lf 1062960569982206000) (lf 88255274378863047984037892)) (node (lf 12027736550504854519879) (lf 954857684640202796) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 6912794663) (lf 1004417076045676564) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 7748542315054057996300) (lf 3227941) (lf 3227941))) (node (node (lf 33538124898317) (lf 1080983770423492698) (lf 7453376421863937851452) (lf 33538124898317)) (node (lf 6510223439) (lf 9150512897748741242926) (lf 6510223439) (lf 6510223439)) (node (lf 16040943791) (lf 1004406082405629994) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 8560199058696801173524) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5570453523) (lf 107212853706780) (lf 8560226089090658467876) (lf 5570453523)) (node (lf 33538930286629) (lf 94566321848360) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769417) (lf 113254932742208) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 1004418178912763974) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230805) (lf 963877534318641198) (lf 828755795830571050) (lf 121506572230805)) (node (lf 33539064504365) (lf 1080983764853276712) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345474257) (lf 122606687084582) (lf 141302345474257) (lf 141302345474257)) (node (lf 2056415) (lf 9002749775282748817420) (lf 2056415) (lf 2056415))) (node (node (lf 127005875364007) (lf 123156241842240) (lf 7305739413381651562546) (lf 127005875364007)) (node (lf 7047159881) (lf 8855364991469339918380) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487820872) (lf 122606552743972) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244337) (lf 9003001976861882023948) (lf 3244337) (lf 3244337))) (node (node (lf 103915460059277) (lf 954848888546983964) (lf 8707809062073997606972) (lf 103915460059277)) (node (lf 63228026216531) (lf 100063880069172) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225898279995991730552880) (lf 103360468844592) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3228003) (lf 6567788577942053109796) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 106501) (lf 3277173) (lf 828752495148138532) (lf 106501)) (node (lf 96218744414351) (lf 85766739230748) (lf 990900775847395398) (lf 96218744414351)) (node (lf 64327403610195) (lf 136347495497780) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255332403) (lf 1004413779524010034) (lf 8255332403) (lf 8255332403))) (node (node (lf 14295408787) (lf 123156241842216) (lf 846767993437683750) (lf 14295408787)) (node (lf 100617327796375) (lf 136347495333928) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 1080987063388209216) (lf 6510321755) (lf 6510321755)) (node (lf 141303956185273) (lf 122609505861712) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269911) (lf 117660831105076) (lf 945853783786012720) (lf 1269911)) (node (lf 103916332482716) (lf 819749693805723692) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925315) (lf 105012756414476) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 6789203536828359393292) (lf 17249018081) (lf 17249018081))) (node (node (lf 58827831877675) (lf 954876381639639118) (lf 1098976173398622258) (lf 58827831877675)) (node (lf 7315628107) (lf 95662343880750) (lf 7315628107) (lf 7315628107)) (node (lf 16040943819) (lf 1062972118612672548) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 936830091722620948) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476885643) (lf 3473789) (lf 8707664933691781955620) (lf 11476885643)) (node (lf 62126769446953) (lf 927827290380369948) (lf 1062960569982320714) (lf 62126769446953)) (node (lf 121510330785941) (lf 1080987063388209204) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528305913909) (lf 1004413779926663224) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1946378259) (lf 107213926957100) (lf 7305757421183091310630) (lf 1946378259)) (node (lf 66524816023593) (lf 117653516058664) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820701) (lf 116556554731592) (lf 6241820701) (lf 6241820701)) (node (lf 16846250203) (lf 134153237332056) (lf 16846250203) (lf 16846250203))) (node (node (lf 352291) (lf 963877534855512118) (lf 103359999082544) (lf 352291)) (node (lf 96718788228421268288176160) (lf 8855256905078282829868) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 827429) (lf 105013292957716) (lf 827429) (lf 827429)) (node (lf 3277077) (lf 7748479264659274694668) (lf 3277077) (lf 3277077))) (node (node (lf 8633913991695816810658) (lf 1080980471888609364) (lf 8560226100085774745656) (lf 8633913991695816810658)) (node (lf 100949364644900102929465358) (lf 1116988373153087534) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302050988) (lf 990896932522786854) (lf 131957302050988) (lf 131957302050988)) (node (lf 3490121) (lf 9002839851673342902292) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1433743) (lf 837759151358033948) (lf 7453376408669798318116) (lf 1433743)) (node (lf 1089973376418857106) (lf 94561490010152) (lf 1098993765584666706) (lf 1089973376418857106)) (node (lf 1108007568553951382) (lf 8265096208204882935862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147507) (lf 1004418178241675324) (lf 8121147507) (lf 8121147507))) (node (node (lf 8043618171440365453450) (lf 107214061076526) (lf 9003056034351061729318) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 1080977167783411752) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 9150666037728258162766) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 6125057699778824273932) (lf 1056879) (lf 1056879))) (node (node (lf 15302172834) (lf 102265521143866) (lf 1044949469739221040) (lf 15302172834)) (node (lf 117661570228418) (lf 1080958476085624876) (lf 117661570228418) (lf 117661570228418)) (node (lf 15638257831) (lf 122605479329812) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 8707773006888699510796) (lf 3162407) (lf 3162407))) (node (node (lf 26941055082509) (lf 1117015865977405536) (lf 8707755018878469062716) (lf 26941055082509)) (node (lf 62128917192783) (lf 8265123225404600696878) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 105014769680426) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 9002947938064399990804) (lf 3391835) (lf 3391835)))) (node (node (node (lf 14161191059) (lf 107214061027368) (lf 8560235096289913225252) (lf 14161191059)) (node (lf 64325255864357) (lf 95662343831592) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 123151745351744) (lf 1794139) (lf 1794139)) (node (lf 66528306077785) (lf 1062958376529264710) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386137229) (lf 1008913530592428078) (lf 7674692304856976687146) (lf 103914386137229)) (node (lf 68723570860077) (lf 123153624596520) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752589668560) (lf 1004392886252634124) (lf 140752589668560) (lf 140752589668560)) (node (lf 1958111) (lf 765688905688498188) (lf 1958111) (lf 1958111))) (node (node (lf 126456052375714) (lf 136350381572160) (lf 8560118010396182773810) (lf 126456052375714)) (node (lf 6107553867) (lf 8265096202707324796972) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 1004403882979688484) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375413) (lf 6567779561946705330196) (lf 3375413) (lf 3375413))) (node (node (lf 130304812884133) (lf 774704901304713244) (lf 1062952873400926268) (lf 130304812884133)) (node (lf 120410953392339) (lf 1008908577555300404) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 122609103093808) (lf 132507192074449) (lf 132507192074449)) (node (lf 3211625) (lf 7674593222366639472676) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 4764917767) (lf 3375481) (lf 90165859450916) (lf 4764917767)) (node (lf 1071961176664260774) (lf 85770228891676) (lf 9003002008747719229510) (lf 1071961176664260774)) (node (lf 5704933397) (lf 1008919572671742004) (lf 5704933397) (lf 5704933397)) (node (lf 16846332147) (lf 105015306551346) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 136350381572136) (lf 990883183661023270) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 954863182198259752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 131949717749824) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933496) (lf 1044957723055947856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237135) (lf 136350381572148) (lf 1098976173398310960) (lf 1237135)) (node (lf 516155) (lf 927836086473228332) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 1044940126306500620) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 6936804511016068513804) (lf 3187075) (lf 3187075))) (node (node (lf 90068884478223274941366282) (lf 981897981551394894) (lf 8560136028093227171896) (lf 90068884478223274941366282)) (node (lf 893009) (lf 95665833541678) (lf 893009) (lf 893009)) (node (lf 15772246187) (lf 105014500917286) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 1098959680723877908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3383707) (lf 828752497295687716) (lf 1155085)) (node (lf 32439284441139) (lf 1008892084880998428) (lf 9003002010946742485066) (lf 32439284441139)) (node (lf 120960574963860) (lf 136347764326452) (lf 120960574963860) (lf 120960574963860)) (node (lf 112434528969722038816768052) (lf 1004418177973239864) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3959644179) (lf 954870334929666092) (lf 8560136018197622521894) (lf 3959644179)) (node (lf 33539064487979) (lf 136347495432232) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 1117010363385823304) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 1099000919389798492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1400995) (lf 1008913531129298998) (lf 936857579513495600) (lf 1400995)) (node (lf 1728707) (lf 837764093523214380) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 860288693830090772) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 8707709956493916209164) (lf 3391773) (lf 3391773))) (node (node (lf 1417261) (lf 1008923975214694486) (lf 990893079266000952) (lf 1417261)) (node (lf 131405666967751) (lf 963865983540854830) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 1062954526560845862) (lf 7584211023) (lf 7584211023)) (node (lf 3440975) (lf 8560136008302017871892) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1171597) (lf 107212853280796) (lf 8707755005684329529380) (lf 1171597)) (node (lf 31339638579221) (lf 94562832187432) (lf 1098999263142838360) (lf 31339638579221)) (node (lf 48934106603593) (lf 102259413745722) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 1044940129527726140) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 95668450885678) (lf 93464394334250) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 1008922871206674472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 9150548947436481200212) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 6936714439023520940044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 25841275035655) (lf 113260637044800) (lf 1098993765584617520) (lf 25841275035655)) (node (lf 5436416071) (lf 954857684640268332) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 1062954525352886292) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 8707800028486463782924) (lf 3162411) (lf 3162411))) (node (node (lf 59926672416781) (lf 131952335093872) (lf 8117477222917199183932) (lf 59926672416781)) (node (lf 62128917192777) (lf 9150593962542034059310) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 1062972119015325738) (lf 62129722695729) (lf 62129722695729)) (node (lf 3375457) (lf 990873288056700948) (lf 3375457) (lf 3375457)))) (node (node (node (lf 14161240211) (lf 107214597963816) (lf 1098968476817227812) (lf 14161240211)) (node (lf 64325524299797) (lf 981880382318559272) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 1008919572671742016) (lf 121510733439179) (lf 121510733439179)) (node (lf 66527500640313) (lf 1004418179181199434) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 846763051944411276) (lf 1116999921649516590) (lf 7674737340853250474026) (lf 846763051944411276)) (node (lf 68723839311925) (lf 783720896652492844) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 1004396184787566604) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 7748398199865981878284) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241189) (lf 113262784528456) (lf 8707709977384637136946) (lf 57727112241189)) (node (lf 129207314800843) (lf 8855401020266358947884) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582820) (lf 909832139095752740) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424567) (lf 7674584206371291693076) (lf 3424567) (lf 3424567))) (node (node (lf 1062952877763674276) (lf 7822194192156302082076) (lf 8707908141265799938108) (lf 1062952877763674276)) (node (lf 133604958691475) (lf 116553870213172) (lf 133604958691475) (lf 133604958691475)) (node (lf 141303419314385) (lf 14965997616) (lf 141303419314385) (lf 141303419314385)) (node (lf 3178861) (lf 8560036937906308562980) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p34485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c942535d81a60154094535b8a7216029acc12d0fd6038c3a1c79f0e85318e0978c62a6af030c35883ed08f513b626984eca6ab11ac2308ae6a6a7155c2c053518b8e1714290534f864e028c14d534d8fc6208e4128822a697134c09684ad09d14d261c983a91eb14d1e7f3841f24b14d1600d808f168f4bfc1a2440d8c5a1032513c33f088128265a38a33144e0ba45044049818e012407f534389be4bec0bb866d08b14d066b2841f1d59457e7cf841f22bd1036040840c98c7134c38984e92592311a5a3cc6316b20bac5a3533f83f24a1299ec51102ed0b7e19282de8ecb1e443b2533b80ee103a99cd33102ed4cde20d842320e94cd612c8013035e0344170533389ba137c20453318abe156c37e424582720912631c2f50602318a997c1dd03ce3b6a996c33f00ee1032995c33f08194546051829ea28b45148a883b122b505ce09e855702e50b8619282e0a653032408253278b3e00ec0dd53258e0218d436553238096019a111c3290445056609d854302b14c862948572833b04dc013819ca63f087c98ec5d30b9e148298dc44908e54c6609b802703414c5e61d8c3525ee30fa7a9cf53262e0e4c7b6531787223d4e7ab83a51ea54c5637586e10d414c4e38186caa623029422b530f864a187c31182dca61b04dc01481a0a61704ec0fa81588f4f1f743d353098a86192a983c06d00320a04210929b25494c163ee8738a607050403c81770a1e0952980c53f0c954bfe3d4873b8f221cea97ec50d0a1e1af297dc56125a54be604480e2878b136c1f1805907894bde38186ab0b46128c36685ed25eb20c44198806a5e7015c03343378e0a0c740978303066d4bc63838334a5df1d7c3a552ed8c2610b4035808f048a1dc439952eb8676138426f835ca5d31a3c34b86fc833f00a40cf477190561dc2973c08108210a36190828ca5cb14f49424339863a0ce2971c29125a54b860f59284a5bf00c41c252dd89be16ec96dc013018a04a23b3c83f0ecd4b663f092d790661cfa0bac13d02e94b560188386a5a704f40bb5229a2b20e4c8a34f4d9e9a0e541c98f5e9e9b48a41d48f4c8b37166c1c3838300161acc29052d1817a11f2948c4e100ba4a42967c03107114b361d283a71ebd3d767ae83a924994b2e269812f067213ac964c79b0fcf1fa43f34339825e0ce2963c6b101860b12961c3250d72171437e52bf89ba0c9435d86fca57b18b40408254a57709b4219806b01214ad62958150a567153c0108350a56300dc28985110a1a06f4877c0cd00251c7e2e586068d471c7c8e0853923860e7c8da871f238214e48e183a925691a7e35186e30d3d1ffe07e804c8e5306fc026471f8e3e1ffc8df872921de00bc01d92c28fff0e9c1c892be8e53148c3ff91c3258e150481f912b25821d4c39487a70e3e002495e91c50a12140c95d91b100624acc794834507424ac295dc395071a4aea959c5090a0e104c20e92b2a58306240e0814e8fff4b0438f47258a12140c1ac471fa57a47143ff903f0e4a1c7a956c413011d1cde099801503ca054a392c50b0a120a041358fb322ea01d4009471fa55a1d4439287370ffe40fc00e92bd238a142c284801300d21c7c7d98433011d4b0e794839523611c7e03487530e521e9c3a5871f0f8e4af48e2852300ea01dc8ba91bb0c2610741f98345088e4b2a956c7ff207e00740998523258605423ffd2bd238a142c28485412386004c96492ad037e01a42a091c30a46142428283a91e5207d40f5919d21de1b042c585ab0ffe1c7c3e38393074a46c48df838908ee11fc8dd841d0c220fd2965c5090a060d8c1ad91a6a593142c0aa52c78a82007481f52c5859e04a295ec53f257a470a961c18922554b061c983a9257f46c40188f28a57b0ea41cf92bb9e524ae603291b4a56f01c400952b580ca3ca2958c363256246d2959d1bb08fe103a958d1a707760d62957c06d011d4ab62ef912aa55702b409452a98bf217cc37e52a78c561aec12b52a58a6a0a040a952a38ce202ac22b52a181224a7e3a8929d90061cda94dc7510e4a1cdc04752998d161a4437e52978b92181a94ac5cb044513de26d84f68c170cf494a42938aae0a4c0bb46058c0a1b9430552958b3e00ec1c3407180e601c409452938ee220ac40a52918baa0f12947c32904414a3627085d5079149d60a09274a51713841e25289a50204a23d7c7dd0f5d1eae38f87aa82af04ec0ab475f90561d7a3fbc0a502511f2639287c88e471c8c3fb52878bf615fa3acc82d0eb10876194821c8eaf20ac3ab4761903a1d82942c13b02b116ee05480128b6f16ec28285b6a507029c00952818142004a93fc6070a721822623c31d066d194e03a82548c9b194c283864c954b311c15982a505622a92623d27f188e0a9c55f527f85520ad454d527da4f63bdc0f290e4a4f707640eb81c11e0549e676d902503a6401293bd07d203e077c774527580ea188c12a51b3872a0ea48d95179827a14440bc414f8266053a814d02924ea45e278ccf191dbe09ac7a05275a4ea415412e9180a05340a4139825b04de40e293ac26104ee40aa939c33d23ca0e448fe5179a4e640a68bc826704fa40a28bcd04504c645e2939d03b22da09ac8d15271a4e217842ee913aa4e344f42f291fe994f0f6c1ee83d1194d49be20a84231fb549b60e881dd03c64012935c12f0669) (ReplayFast.packedGroup 6 0x202c36686db0bda1b5e1ed8c168be3026408045eb8be21b5c2f55317952e30ec60b856b07b630fc38185a3275217c440787e7262e30e425784eb265f04bc6035317982e2a5c61d83db0ad630fc9d485a30e0617c4403880310221e749d58a1d05ca4eb42db932f0d9a1b6c9d29316a75b1c0c172830f17f21ab499786cca75730ec1728c07274f04ac9d353a9846e301a9d3c711188d4e9625f9166a747015c94753a18e26311a9cfc05727214e763898c4727374b242755385814602ca97ac80b0bdd4b361d08f0ea58300c402652bb8b7e0d241dc50218f3a204219bc337187e4b049978337987e301c38392cd182e2a5c172938516560c4c11883250192408461c812f066e318c3cd84630fce30c427584df014a0f4c09480591845408654b8c07187e305c9669385165608c41728155204212fc95d92f4a70b1c1c1728921123e0c3c5fc86ad25ea30e409793850fc61f843f587b310061e74366879f188e16840c682ab046e08ac5f68c3b173a0c9c02b85cb0e3e4a3c1e583e5034a308c96e8c3108c64e661a48372a5eb4bd427b52cd987e28749668a1d182e30fc603831b062a1c1c09582e5152e4e54623879b0fce4e1461c82e5152e4e54623879910162a5c27b939787960f9c1f18c3b184615ac2df85eea72b08dc1158c3b173a4e4e02b81a32723172c947538f8baa4a3a9c6c23707ce30ea9c5c5c304254e262ab92d2a70b0f64275535d8aaa16028afd36522bd4d5e0fa8154a6871aac23d52f587960f9c1f18c3b18461c0c2b585a30b7e179c97a86cca6731b3499ac8030fc14cbe24a84f2a63f1e9c3a247658eca1d1a983c53d02ad4c0e0658c34a5e3001c3a252ed8b920f1a968c53326ed4b3624a9384a5971aac40952c1895e30e295dc6ab18694ad6040862d04ad4a9632f828ea4d7200c368515182824cd20bbc13d02ed3d761939150908b0ca498f4843827a4ce2420c13925d920fe09e9342907b0c749654833a59a3d72418c4dd26b920b626a93569057078c997482581464c0a40ec31d25e1205e0999306833f16340cf481389aa4b42406c01925491fa609992b48b370cf42cd47dd80364aea3edc52b258108461918210834304dc0d044eb89a613aa147c321051d05ae09a816a82db04d40b642138646084a161c31f05850856191821482a304cc0a8414d826605320a9c13302a5091e09c82468f3f0c749354335863a0cd2199c31d06650cc618e833088fb135423e43b789b20eda395c79f0e551e763cf879c8f1f1e7c3c747858f3e1e1208ac7e902291d063f487408f871fa43e147b78fd21f6a3c8c7e90f6d1d563c887548eeb1e443ba40078fba001a398c7dd0e611f2e3ee87ca80472034011480b901a202a3e0c80d0f811ed640687b48ef320943bc47cf904a1f3a3d9c8250f65200e41988308faf20cc3eb47b990661ee23c4c8330f111fb641f87ec8e4f20fc39347d5907e1f523e6c83f0f991eee41f87ba8f0f20fc3c3477b907e1dea3f9c803102d1f4e40187d28edf20743b7472f903a1cba3e8c82d0fa11db6416876c8e9320ac3a4471d90561c723e3c82b0f8d1b7e42286de8fe3210436f47ef90861b7a3f6c83d0dbd186e409861a8a031fbc28047498fda14023a3c7f30a011d163f88500822b1d1c08a472b8e920452393c7450229008e3958022800f1c9c00347218e42001a38ec71d000d1cfe09684d309d61f84419873f0176038c41886ad0d961f7c41f878704da0b1618f82c4858f0c7c163447b89aa11ea225c4d70895113626b844c876b13641da43b989b20ee2274c4d309d1139e26984e6a4df10ac9375367825e4d9a988c4df26214cee19f933aa6d3158497143398e260ce2986c58d26194b7e19e92dea5cf18b497352cf867a4b3a39bc5310e6d4a9e0a092a6a58f0c7c96352d5867a4b5294ac3292529087e194821e82ab04ec0aa43c989c20f220dac13f036906e609f81b8836f04fc0db448b89ba122a1c5c33d07150e1619e838487070cf41c146538282194a1e1c4e107850f0627083c0878f13841e3429f864e0a7a150c3270541102619f840885c70c9417142dd864a0b7216dc32505b505e609e8178837704fc0dd42518282094212ac14104a9104619f841088170cfc2054171827a05c21adc33b06b5116e26f845a88b3137c22c445789be115a14dc32705350a76193829c84b3050412c42538282094a12bc14104ad06f609f81bc86b30cec1ac435586760d521abc33b06ad0e1e19e838687130cf41c4440f867e103a229c4df08a5115626f845489e7136c279449389ba124a247c4dd091d123626e848c8923137424844f189b613c227ac4db09e90d7619d835ca67f0ae49b4533d8a824cfa999c33f26654c9e09f93268a3f147c99e53878a86055a951c4df25454af60a092bc852704f414942218b9618220bbc17102ee156c1105385894e12cc61a8c3909ba13ca9c1c49508794e060768128a6ff006c1a247398fba1ce4047537d8a1e192a3aec8250eb91dfe412877ea5274a4c122537b8b96180a9bcc0c901fd4dde31f9375868a1e9c40c537380d64d129b8d30510310d762b0835ca6df016c009536d8a124a129b5c51102e94da6193866701460a729b3c4d30e2613a29b2c42926c94d8e1759362a6cb10742198fd8881b0cfc2065363895a318a9b0c32900ae4a529afc13b02ee)) (q (ReplayFast.packedGroup 6 0x19fc8e64a03893212cc5015277a4ee50ec0f281d91e1950ee8b181d71ed150e6055845aa86f1aac99c54358cb61a0aa19cf53072a0ea491e543180fe01ec0945237a46e0e547b44a4f895e12c424b8a4ea85f1c1c35584a327bd50b619280c9025150ae25f84f4a853032417054278baa01741e35425839635b29d0d0191e0e072c86c538f813e4e3a3c4d3ed20510b1e0c982e90d62030c9d082c70f121e52a11c02f284316540dc541f837200cc0178066a5f304bc9d04cd787ba0f3c66b45858c46193a250c0bd09424be22c1c5830a061612a0ec0970025506e1fb8456a83307c42db53978baa4e5aa08c59d0375040e04c8102a81b04b41ee93eaa8131aac3664c3b9876038aa02c0a705354ff63e087e4a58f08fc96353f3847e0b129f6c07504a14f5e0558458a7ab4cd436553b58f0a1b7a99cc70526714ec69b78222a73b0cfc19e848ca72f017411153958c464c029c7c65f05194e3631d80891fcd4ca69eb87be8e571cac3e25303819e04a261fc74301c930ee3a0878c987302ec35693b101c91cfe259873e982f06949474c0780ba4e3a5fcc57316571c8c3d14a9783e61c7a50ec3cb09ed1b5e8fc84331f7917ae1808c28866f17ac61d83370796305c1ec8c388bd71b5c19bc5eb066e287460393b5152d247e097939c866f17ac19b9135123e2cac9818c0692430154033491f866e287402585eb2646248448f805501892e7606890ee943b287461f939717f22cac5ce8c0697f3287461f938d143a30fc2f593d518762fe461cd3ad18712fe650e8c3f180e1c1c25d9397265213ac3f092d710064e5401f93f117f14e5660387070bd60cdc9f686cd0d5a2fe65fc9395152d4fb61d48f34a7ab301ca0c93978bd60cdc89a938d860a301a994c12b180d311e3e787e2986b1f5c3f04c318f6e11f2614cc47184703943a0879a90234f3c1a245eb9022301c2f58b2b173b08c454b45eb8bd60cdc490891f1862012c6118b9d0b96015c94781a5018b004c062809501fd308e2f583e71872301c389812f1862501427587df0f76012c1f28c23182e014ca089401186a13041a08c28986317ac1f38c39180e04bc3898a1d096213ac3ef878718622e742e5805727264a3c5fc819101760bac16386ad187d30c64088c0704562a5a408c5eb07ce30e4603812f180e20445958c3126070c0c61f4c318bd60f9c61c9405273920462f583e71872301c3898811143a5014275939d0fbe1d9c3dd8c31173a4e4c5fc82ed187d30c62f583e518460cdc029940127fa30d40c880cb187e0bb49f68bf8902317ac1f38c39180e12c49ce8305187d17ae60388110bd64e3454b48119876301c38885eb182e204461887bb100a4e5c54b4c31980e04ac50e810b187617ac1f18c230b7e4f541dc83b718620d1c1ba8377014a30d422c80cb097e1bac24848119876301c19b940926522e7402b8c0718760cdc4088a1d00964eec98148119876301c38885eb182e2a5c9cb88110f3a506a994cc3b180e1c442f583e318460cdc029941f27e6507450e804b281a4ca4981541f98760cdca0453f380ca4fcaa0ecc0728374fbc61f53f380a616fc3c987990ece202c9f993fc8bd717ac61d8c07283308dc54b53e783224cbe05d93e68bd730e499785eaa8132cac2d39409187d17ae61d85eb1871505e0949415818a031c00953fb819a04a22f5c70f187e12bc2d184eb0fca202c2f593fb182d504e0528458a7cf0be49f35411866e4ca40828bf9016a032c61a9401279a503e3eb87bca81b170425f8c35187e50042d187bb100a17b2a05c0990165502618185b72279501e78783911e114c0e5fc8c3f0e220cdc2d186ad05da4f7c24a84a3260550162578c3ea807064c86c540186ee4ffe2e183b68c4f189c37e53fd8b8608429fdc56b152d4fe6391874ca7ef1e6c3f384eca77703249dd53f5874e0e548a55303a60604129f9c5ed0322168410153f181760bac07253ef860a1c1c62353ed8d760b829f5c4b30e0a13aa9ddc1a327764fa637682e0a7cf1ab416353e58e3213d29f1c595036d3bf60eb8efc8fef137c3fb53e18e0e4f7e62386cd27bb200c3ca53db8f6a1f929ecc09500254f5e3e7844ca7ab0f8c60b92bb18454f4e1fb9310a7a3087411185cf03754f3e3aa87a8a79b1ac41bb847ca797014c1dc53c98d76124a9e3c5af0a414f160238012a7870fdc26753c1813e11329dfc0a305394ef67728efd03823c2a127c6b5019a093c17153bb83464a3a9dcc5a30e0612ec05e86ab06ee1b349d4847ca7631b343a1c74310754e960f28efc97db030c35882c6866f4ec49d28c39180e04bc61f870517da2a5c17284af09d64e743f087eb046208ac401879d16562e7440e93950b96015c0c68187062a2fe49478337276a012c35681e9034a069c2ff83e50d9a0e1c834839b1dd54ede0de8200a76b08c41158b2b173a4ece02b9322a7634e9461c83d9182d4ce699c84eaa75f0f9c9d653a5a74a2fb49d6c71909ed4eae2ab8174a74b0f9c5f6535d8b920164304927f26ba0f1a9c0c54125094c5e2b0835a97db4c5c38d8a9718764c5c37f86e70dd24e946038237187e168c17293ab182e15ac2f588110f3a0ccc15182ab17da028c9c084f101f602ca9c0c0a30166018c9c053ab8dae30ea9d4c7b710714e966038237187e168c1728a1d09764e9c3ca87991006) (ReplayFast.packedGroup 6 0xe946ca480181fa0c523a2ccf50e8a200419294a3062a03f46c748019ae235e412d873905160c9c5f3832b1ad91f2e192832717ca2f9c1758a108e8b35c439c828b19ea1d142978d950f96097c4008d2a8f9752e46b583250f960afc6bc881983f60c4a3e5c325064e2f923a2cd710e8a33d469587cb10030c9412d8d7901ee0c523e5cd2b0e720a2c15186e90dea20040378d870f9636646978d8a900334ac39c828b173e20046cc8d4d1031200639c828b1001353621d839d1b1d2e7e67a80651b0520661938bea9003184c1228771102a18fc33d8d8a8f970c9c21c8bea8e8b0214a6045ab9a9a3b1ca3a8cf528ee361c1928327065209449f6825300d20024695850f0c1a14542838623037a36646b58b9f062a0c4c07e81fb0b56363c35f8d948b57107c0df81fb1b2a162c3e58739026a200440c87450b5618f42a685d90cea15f46c947cb883e1f2c1fa847707264b3c6bf4b9f864a145419481bd1ad6366469587391af209fc5cf9321841635b25cfc32506522e4c5ca82ed173d3b1e2998d4d064a0c9c29793211b32349c99e8ec69a9b14dc6a654c18546520a6a6c01d297e51dca628d4d1a2633c4a60948b1a4d35366a6806528ee522c00e81210dd21bd422b844109ee531c75b8ea529830a04a608150a98f10ac56d8adf08c62b126a6d4771aa2522c6b1841d00ca35342208d5506d62b12a62c73902f634dc39c817b1a021ce40bd94c705025312a63c325064e4c8470454c588661ce40bd8325064e01946fc82511bfa0daca61c06926895306210806d253552fe192832727d9066e0b4819b0e9152f61928329292952ee20e863ea9730c941948595292952de0f2814ea96b17942b842c7844e0b1aa59c54b0ae152c6310932aa95f0c9419494aaa95b09dc0a854ab840e07f42ca81bc8f5f1ebc3a247658b1a1d9498654a98a1a16e20f6c1ed27c51ce6a378738a94f14342d854a58a7e192428a85b084b30c94193807504b1528e2118d8aa94317642b84c5b8556316aa4fc59325a94dce2199372a9330074a4c8150a93b1a84325549b8a2a192a6d9c3271b6552663a687231b39525e4088150a92b00bc0de5493864a0ca4a48c59f007606f2a47c58b0e91523638e874b02a1522e192832726415226293826d29111f263e487ac9b4301ac1348da0a913184ca3c54878b264b3aa40c1ff009951fe23f92cea8fb4a6c0a954798cee10b431f5477864a0c9c040862d04b151ce2c985b09b4b0c941948da4a7c70c9419493e2a8e303dc18853218c46094a6e1c2eb17f51cbe397874e9b7f18843284a1f942a284c1768a1e9b5f19dc19b4da5805e06d26d0c08f253e1fa23b9c0190ee5367e37486f50d4136761b1854b2641359e2aa835a9a5f1a7433d833699f3186403783f295331ba437a869c8ee74a6c0a84739864a0c9c39c8d670ee6368412992bd27da51c43118daf1a5e2a646e181bf102d2e460a9863f0fe61d423b9c7391ace51dc3b94a99864e0ca454c8b91064a2f9439c8d67162e064c6ce81b7036a16540178dbf03ca33e23b9c32715322f9c54483291b3d1ce69c394751b422a646e18da51a5e521c00d843328e6184c12287390ee551d6192832704a6141c0ab5473a8e209b46d04da59b860c9419393ed28fa36840ab82610a7a36946d9d47b0575367ea3a8b90953351fca408d67153236cc0588d2f0856367c295853528e5367e54c80b11a5e521ca408d67003251fc33a9479011e4a74982875110320544a448da11b3e370c6ddc6130c7d367e54c94811ace51fc34a8dbb0312367aa44c325064e094c30686230c7e370aa43c325064e01a403582511b412a66a3f86e90dea1a746d294811ace2a640c38d9e9533520ca3c86e915322a4c279843b151e0d0454854858c424cea54ccdb328f22a646dbca9108d22a3a54cd479013210ec4f38a99096636daa41c121016552069c3947f0dd21bd49838698a8ff51e419383370576369415682af151951f66e1832702ae14f46dd947b066e0aec33c8da4a8f71ba437a8698a8f31ba419386f528e23684a3c8d67270e370c1308da502ae0aec29e8698a8f351c46d0947784ba09a46d280b11a5d51d61158d9ea8e30c941939470a8e736ec34a8dc2a8e3094c9f685070c4634bc0ab8dc30502359aa37c327065205c29d6c3e127594bb61f292eca8db0bfc40e546b863e1ab43f64bf3a8d62ff41768bf2a8d70bcc17f8c5ea8d30bb404f865f047e0a94146881d0ef61e4aa33ca1718320be45f953cfa79e053a202c50f06b2101210fc13f027a087a202c40508b5189e3158626a6df1ab43664c1780264dbc60b54658e320f9c27a5463814a13cc3718458a8c31b9427b53ff80a64ffaa2fc6e30de2180aa2ec7e70f6e13ac083847ca7ab12643558705025a4fac18593d4a8b71c5c34e545980aa004aa2bc4c328ab1c5c279545381761ab416254518cde0a82913c49706ee0f3c913428f8cbe027c147544f89660392a26c77f0f15512e3aa8746a89312cc61c54478a6e0d1299ad3350da130e617c8c38a88b51140c6818721095116812818b22d1510e2dd8458a56f00bc09f92b694930f7c1e98a48a8830f5c520543fa87e07940ef9022a87f3c440ec8eeaa87b50f478281d91db950f60f281df202d50ee79781d7208549a6842916903ae3dc28e6d1cd239219ec93451cd8cee))) (q (q (ReplayFast.packedGroup 6 0x4c22711c4df09ba01a4036806b1a2a341c31684109bc3137c26e8de09c3718849994de180ee102a6eac33f25cd37362a081569b93357c6ccccf70312340a6c3cd0f06ba33ea6b1ccf71abf07dc9c04d5d89ba13846acc5930705354626d84dd098934fe26f84e106c634fa6a6c4df09c2367469fc3571a1d34ee38286d09a671c1c35593de9a574fd4a034d279d960e547ca46178c2e1ab41234a49a69a1a0a51bca49288228da691c7150d41346e1b785290cfe06142b94d13837e16e2685c2bd03753416010816c99fb155c9714cf58aaa0d62614c1e11851000e1f9800306a133c613e81e102a5205e0e58816988316540f885b8985309ec06d92a102a52fee2c9838697eb18f42d1856e97df19dc2b74be58a1a05d25d2c59f07112e8626280cb099d2e7e06584928eb3162c0e993188e431d643904a1185220952406c0a508a9200601c803b05c11f2e33894388eb700740a947478352034416d416580de098c123816502a50fd60b682390ede1d6a120c0090099065e0bd814e832b0c940b4c0fb062900a63a285ab0052104c00e853702d2065c0ca8d0519e2342c691826900d6054c3a587530eaa1dc4982809101be375468d8247086a18646894195832a090413182691a8509060ca8537003a104c1208d4318823b1a120c1950a6e00742098d4d0ea64c14120824380d6023a120c739064a0ca41fa41958a6e007469d8e0f04f635343a993050826065406f8e23086a4abc70d41978a6e00742098325064e065c12182411c1e35343a993050e8e2f945f382ed17dd1d1e3a38e0f0f960be41758c088f97065469d47478e720c9450842418a6e007420983250482358c732806b1a9a1d2c3a98755260a02443a38bf1060a2fea3a3c0d90f960afc3a38de084831ce419283290482350c1faccf51a660afc6958b92848314dc00e806b04824a6c763424180d6184c29b801d04823532121c1970a6e00746828cf11a16348c693806b02a6184c120c74b0ea61d443b893050fe6091c3ee82f90c810656209809282d31d1429b801d005216ac0ca8d0519e201ac13492ad253e05a20cac745005216ac69f8194832f0fd469d82811c5506564008197032a357c1348e26832b06541348dcc832f14dc00e81690ea64c140ca92ad00d6373471341959ab20e946af4169864a054c0b3c1bf062505963b8874a80532e7c3a285ab005233c46cc85ab1a0a059467e806b04d214dc00e8739064a0c9c1948beb17ea2e64121815d02a21d2c3aa816882cb01ac1348d990e720c94193832917d62fd40b38b98805300a40ca843102c906560148195085620047574195900235620b2c4231aa9058e0958c288053058c0148d3302c63724134816506522ffc5cc8b21044e371a0b2c1631b9201ac1348537003a06fca3e416383de3692014c163005234ec71582811bca1ce4194820b1731058e014824107ea058c01483f50a6e007472a81c11c11058e0358537003a1ce409a83250652184c620880d02a206fc5d0816302ca05745d28195032e4bc2620c06b253509061fa8537003a354412081c11a6d09065d08739064a0ca45a08b0b0482059e0cc8166903314e42dc43f584d609a46b1402987ea00a440083911ab100a6014873906520e4c40c826900d635745d08b9902cf14dc00e813502ba059ca464ba1864a0c9c1948c411742064c5994819864a206471343f587ea14dc00e8e151a9209a469f8e8d039a395269fc32510310fd61fa8d3f1abe389c29b801d04d239440a981c11c09357629b801d1aa306fc72a4d3f83f6361a1fac1cd28ea34ec69f874b0f8e0e946ac80fd099a11dc23f8d5100de0fd269fc537003a1ce41938153029e09740bf8d3f05761a546ae5475839a14dc00e88011b9a09a472ac1531ca3066c3a54dcd874a388a400c32510010fd630c83f4973f1d142d58b9f1c1e350c685801d0a6e09a40358ec70ea64c146e68e611caa02441c980d91ca2524c01894809cab350c2158e589b9b007429b8e0f1a8609a4763874b297237340cd841f086639546b58e64a64314fc328419b8e7204d4192832706522fac5fa8b990486066a763c73902a236fe0bd8dec973f1d142d5811b173e341467880ff003a14dc1318d2302a61d2c3aa8dbe9bab0afc67e806b064e0ca417c82eb18922ee412181698e7204d4192832902d136fe03587cb1b1e36fc6ea82bf0e8e33f26eac739026a0c941948b9302ce1c7401294ae8e8f1ce409a83250652090c1758b9502d305a40b387470e3a161c01281bc9b7f28646ccc42b1a2d363e1928b1916360bac4fb4d23837e07240f18cfd27c6348a5cfc7450b562e7a002c005048d361e29f8d838b2616e26b8c20b1bf9353639c815102a605ec0df81c91b4a371a695c20b1a6d2e7e1928b9f1a9a34ec1318bf5057e34aa6a6c537003a0c9413d8bf517fe0ba417581530ea64c140494b9f973e34ec2158e1e973f2e7c695841f086610ac6b88d4d07263aca6b8d4b91bc237546b5c53f1b7d35366eb94931d0134ae6998cf5a92652e46a483931abd2e7e13182bf064a0c9c5f2873914230ca45c9815d151520a63ce88288e8b16ac6b88cf514221d146958d7904ca1ce41928329173e35ac15f8d4c8e8b16ac3a280b11ae935369908b929a5f16840ff4b9fa92652e46bf83931b29284667a8325062a0c4c07e81fb1b1e) (ReplayFast.packedGroup 6 0x72493a8dd305121654017816b037133fe26e94870a7e37dc3ed8c411ba533a6395852b031609742b98e170cea4e52663cbf50dce1bcc05886a11c7e09749ca8e1c998305fc0b5c20902d531b603a8c1d81ee026a4e2c47909b6137466084af198d1e9e09186f32559193e327825d04de3842327ce3104c63832306c60d1f2a1b12306c9c51a4214ac3628bf50a7e4ddc26e87fb290e00740a8874b0ea61e9c1a284132536193c3068c1d0722106c73f4c1d8a5604cca208e87183a1d225fac4391bc127163628d21031237aa362c13526ee34846798d2d138a358463686c50a5631b400e8bf50f461c8c3d487550a7e33a469a87db1a712fd626e94871a7e352a362cd650d8a13749bb8cf3138a3584a438d4b1a4204d4696852b0266528c00e8cff0a0a141c6a883450f421ea43a4875517e93546209841d2666354a67fcd2d003a359436284dd290e352c2958cff1a7f0d141c884131aa2356a60ec4dd09c20dec1bc8c1c99ff1374a438d4b0a5604cca5187a10f461d24391858d19d234d2676c52b031252d2674c52b294616540f99407294216d25fac58d1a6a07cc01781bb280e0544135827d17ea34f264ac4dd09c200c41c54c6da93a355a4e2d377138a33ca5fac2c91a89271626e84e1138904d61cb813517ea4cf46b04bf5872e138409a84dd138b4b7c1c98d4a8d8b137c26e86110c261afe6a98dd51a790e5e1cb813501f24c2231ec6f70dce136c270860307d104d61cb93771a421b9c3798cf30ff6349429281351a1e4e1c6948e230c7a1a6468c86770d8a177c681463da70e34a469081351a1e532468a86e709be1bcc34c8d190cee112420b8cde826b1fec6928d21192a138426f835d19f61afc29294c91a2a388c4e28135102a2fd431e86771a312fd626d84dd0d82132407d8d0c8d7f15342928413087634646948d3f0cee388c09a87f5102a2fd209ac54d026a14943a486bf0b1233fc0288d10938b105c68c46c58a96532468a84df0826346469f84490ade27143fa87ab0f8e000c3a446bf826e1494a474397a9be534c9bb83970d7e4d5c63693870d891afe68e8d250d7e32569c38d288d8b3b2475f86c51ccd31b664a86bf0d8634946368e62992b347475e86c11cba31b60fa8bdb81ee0c6a3b2c25505c50e5ea6f94d326ee348437b86ef0dce04743018155072e2f6c3b28d1d1d7a07d40f585df1cba0b8464f8c6d05ce30f25edc6f7024e137467485df1a4a07ac9478bdb19291d961cb81bf09be137467685df1a4a37040fa81eb2632398c6ef8e8f29c204dc19f92e71b9238a430682bf0a521d92676c4db19d90e5e26e84e11a06381c700839725be37da676c49719d9538674784791d55537e6ad94d31ac24ddc67984dd09c24b7c1cb8d4aa9a74ddca69933d1a39534e1c88d5d267a3442a57c4351c3552a607d84caa8733b0c738463f8c2218fa6e0c4df09c215342a58dc0a6ef4ddc6ae86f70dce180ca545377a87252bc9bb94d29bd7062c6f554db83c209f49fa53779aa23484209843b002a14aca6d87a90eaa53747058dff06de53246fd852b0cee18449bb82771bd702c46f554dd802a14ac0eb8189029d536e1a2836f297152a626d84e107d252a2a69c3a929a60e5474754d9837e0552a6bc1bf270153561f48e7ca9a70e546e68d8096572cac1a254d19d8635f26e0ce7906ba3702a67c0fb09b6137421d84c8a99b16540dd54cb86de0db474b54c9886e3782a63c54d0a9653166b4835d1af953061b79376a9730e5474154af872a352aa54c03f024e019aa51c4df09c215342a58d3106ba351aa4ec3691d86351aa46d48d0cf219dc721548d9d7219fc7264cc589b613746628ccb196a126c04c8a428e57137c270854d0a9636b41ae8e6a89f71cac1db400389fe13ec001548189be13846da835d1ce151f60588e4ca8eb137c2708dc506ba39ea6e4c4df09ba3722a20c4df09c215342a58db906ba39caa1cc395074e3a1aa03c1891a714fd6295801502a54f7e311807504ad4dc672982631b5a38dc70b934d852249d23adc5370eb54c6626e84e125bd4c2626d84dd09954bd630c83f2a5e34d3434352af83ea0562956d27501620a7a94fc50329514a6e26d84dd087613125edc22f17b53e5605886e70de61a82028c4dd09c200ec2cf838a809f013c028871c9d97200c3644ec789be13746ea4ec389be13841ab4e9fa6e21902745c623293934867618e8b072a0e3469080651d3d3b0e26e84e125be357469083a91d85395608484ec9ca31c441994d99a5ea1e626b1c12f0e261aac24c82ff28da35369ee86ca8ff7348468c8d630ff619fc0588d088ff734646b18e2b1a9a36646908d3f0a521fea715c413082a378468a4d999a424e1c6cc4d4d9a32348437386f31a521a6421486771a99388e26f84dd0c1a184468a8dc980ee10426a6cd3f0a520cdc6e487fb9a9a1fec3d38345003a388a6e4cdc91a1a09f4711cdcd19ed358e68c8d210dce1bcc6798e231a521a6433b833704fe0a046b18d0c9c4733cc6908d190856388c33a801b1a7e14a41a287a30e46353429f87a90eaa137c2708dc91a1a373467b817f04f633ec3ad835d037e07246878cff0a9616542b78e278bb216ca711ccf3003634fc2948d1908560d143d4873b19e6388c0478e271a1a4c043118d0704d2358a713ccf304f6099467b8d070c46)) (q (ReplayFast.packedGroup 6 0x4d1413a827b1c86396c293829125c619d40b8825504a614346ce820900120b241c581451bb2067c74140df87de14a4028836301be4d14034806d0a8e0fc46a893871b11037e1f7805106c614a400d83450f461c8c3d287d30f521cec3d087c7010a000c091938701be0534763804f0e4f19d429380b2809f367498d804e81bf4e1c035826901161bbca57806501bd05366f38d73029a019468346ef84d2362422492f48d5f01b40358e1c8cfb01ac13493448c2b2b6c2328ade8a8f137c26e84d18c4210421f9c8230d050fc69c3804e8767188c325415180324a840a84091a5fe024206fccf701ba3642027cd89031237ea00fc01f1ae609ec708401f84d209946bd40039b6a01441b484250dce1bcc2b28529185e007c09a86c51ad204cc0018db11bc2532421c84131b721a642a38cc48007112420a83450f421eac3e380030e92184430c8dc50f4e368a00fc565185e14a4028836919de109426d84df09a213841f783450f421ea43d287ab0f8e1cec3f987d301be36e437787db1b6211241f983f1130a329465d83510c2a1abc027801f06d2022c98d867d017a04b408a87270fde1f7c1d984ea8fb7137c26e833f25ce52bc3ed46ef89be1374036806b1b6237546d140df80a20da426d84df09ba037c65c84971975037e24a8565185e01441b4852907de0d143d287f30f521cec04284df09ba11246d8833f25ce1bbc6d1844500d630cc63680df1b524d1413492af1ad131b6035808a986733ec06e808a985f006c00e81351ad11bbe26f84dd0aca0cfc9738de11c36368c37786c48fb7368c377d4891b89161e0358613252652222a3cdc50cee36d2293c291057513f614892e30a1e151a1f7c3ef086610ac75c43ef883e104c70d842b1d4d0df626f84e129890d7603a809a829b0074295856526ee5374215881080a33b0c0288e6d0b0e143426e84e100ca33a41c183951cd5014676186ef1c9e37cc2f286e70796159437b86091b5601442c3850d084a4e1c6be852b0a4e06240ea8ce9192a39ac0a686c5003209ec27e414d8266137c26e84e117ea34e41ae8c21185e30cc0a6837d07de512a1aec26304de0d749a68d348ddf3b0c6f985e50dce0f2c2b286f70c1201442c3850d09ba4e1c6be81890dde4ddc3628ce917ea533c64a8d391ce639ac23c8aee8ddf3b0c0288dab270e35f437383cb0aca1bdc3048df30b0e143c37d8127003213f4134827506ba34d4148854784a60b240bb44fd8bca109426d84e1184230dc1e984fc8a4f01442c3850f0aca14ac9bb8527003230a42098e1b1a721064a40452789be1374034806d082234e2028c5870a2251d42938ec300a1149e26f84dd0c22184c69c92e706b901463778d7d026636aca3a85270b0e144c288850f0a1a10942b28d0b0fb64ddc362854719d231b464a8e6b0e9216346e8802f002601a403a8df300a20d723edc6ef1afa51d414080190a4e37cc0c481510ea21fcc3ed4d0b8a4e205468582810fb5342e3a58dab0a4e161c28785650d8a151c6368cff803a0542636c26b04ee0d7469a82910ca51bbe2c3850302ad161e975858719d20e541d48e6b1aba39e22c3d2eb09ba138496f8e6b071a01947364051847a04e4017805103de1dc409c8749048e161c6854051805e014473586ef023a393c16f81d5029a1d2c3a485870b1206ec0f98e788fb751e4a40460d95e60f4c56b4547831237ca27ec52b031233b49fc8150884b15942a3854d0a964bac21286c509fa0d7467f80b11a6913f62b285470a9a152c97584250d8a13f469a8da718da51d421d8623288218341d28dc089fb4bac27e44258a9a152c21285471b56376c3ed8157270e141ca3a827904fe09b469a8dc906b9376e134827506ba4b8c69a4cff884a159412e825f19fd372637b81271b56393c148825305924a3c0bc435d89be13841ae4c6d884a152c2a6856526ee04d43628ce90fb609741378e1318da393a6d3c4250aca09dc13c8cfe884b152c2a68425290133fe09a87da89fb4b8c6d544258a9a152c2128cff28e91096212854b0a9a13e426f84dd09fa34e45fa8621294610441b794c29b0f02c421f44fd86de109427e8565198e13e46b0c06d2689356e07c84c6884b152c2a68413084a51d470d84151a7110962a5854d0aca105c212842d1a725104a6486c489fb152c2a6948109fa34e420a854d0a9634d42b28d3f026a1f6c0c5948109f2354600e836f292d13f62b28d3f026a1f6c362854d0a9634d4a40867f09f213f45fa8de128ea104c00e94c09a7f048c04280b286bb384c1ae8da29a73137c2708db106ba39ba67fc6310a96153437386f30aca33fa69ac4df09c238d41ae8da699ff1a646d7948099d3137c2708d86998f02c43624cc18a2a141c2dc49c5803a525a3edc4df09c2531a0b5c6c5026a4ddc26e816b19ee521c94d8d8107223642395c02f0371183637386f3138905ae3628d210dce1bcc306816b0e564a6c3ed8e4504ba389431189c58d424c023edd29b003a2fd4754852b0a7e3ac420a83450f421ea43ab8755138a38043ed8c411bb5271694d94410dde047472e82631c4a4f7c93a82e105120a442ca81f3005e06e46608db88e574ddc3fd416b8c1a348429586c526ee13743fd9487198e2714395801d08360d143d087a90f461d5c3aa872319d233fc9b88e5302fe098c0a78e17037e) (q (ReplayFast.packedGroup 6 0x14ec2a190849faf015c10e4c3d95fe0bfc58a46c3877a3f5c284850521fa070c0aa92692112404c01786af0372175410d8c3d0386404c934802f0df21bb437b82350466488c064860b15822acc16f906b0d860ddc0949083157216ec24984c1081943f61de8fd702aa46647eb90fd046e29bc17f8a56a4071f9440585e6a1fb29741168b050baa41f45a583610e4a417a878c39524813f5e8ff853d20a50ef61de8fd70bbe43c40ee90fd0a8640ec0c69334a387019482550fd9fae0ef487885650de21b9434d81c703ba177c8e1818d157a2be41568679154643f40518feb053d470e0e381dd0bbe43a47f590ab03064cca878c5df21e2150c8e1903b14d6060c7f88feb231e490c59451c3831a29aa878c5df0dca2d5c2b286f10d362e3c5c691990bbe2ca431a82b323453f5e1de91c31fae150c8299269208606341958abd0bca01948384fd7a3860ef490181c325da3f5c0c693731fd643c2976c23504664bb2901c5650de21b9434d9203234219e40c691cd95f208d455f51c38dca0ef42b286f12386414c821832b0d4241f433f8b58a387159437886e50a861a6c97a934d26e24dcc52e8a6d065647348e1480190022d269bf82ff05ce2d229bfcb3d05e62d6a9b9c183031a42ca9b8c6ed0a123fac5ce82e0a69b463c9818569046e2d62981ca5d14de0bb452d52f5a406468433c818d14d94b9e1c98f32a5430ea41c98ee2a4871bb4a148a0705fa2d5a81bc3a907260e7c76f90492606412a7b9c3951e7d327e92183951ee52d16170942901a20132400cb2d16320bb458d43bd82aa20042ef933503060ef40ee81c71fe63fac80443bda06e0e7c2828b2925422d1464f83bca5430b9c5ab43bd9fee0e4c1de8ff4a06f14142818ff302ea17541d483931dbe4b54824480182aa40dc97385e510024a8281bd053030640047f59013038640da973c15520e24b9c03292689003055497a9052877b1bb41de8801070d4b9e0aa92e720a54cd653593338b522bea981c3bd25a94bd661e823525db2b041848a8ca5cf29bc52b82ff14b94aee1369372a55b1dc412352a1a0a629ac0c1903720013f5e57d83031579327e28385050dda3fac7eb82e1052201f412a4c3d987a0c241818c04987b30f417d8c9ea527493c82f5199a3322e3a934d26903ba076c77652699dbe077c829524f877e1c927f5c5031fd5488e11a8ac1061a27aa81bc5050a0605d497182191fae40dc809918f057e08dc59e521394de278c1828a5ca3332ca417f8b56a31f2e3c5a282ed16ad3fae10c81749faf1bb416e82df04323f2601b81b89f4b08b45b245478e0e151a0b2c61902c9305e10f8c16985300546144f95893250da6d0c0191b413afe29494989d6350fc9344ea9825a513a739c4b927191cfe179873e908751bc421484184da2102617c07d185d286e0968a1a87e3126c1f84e6b802a52da06fc52901bd161e13685869a37153468d4e5d80a65002722c30f2775030e06193cc9c770f5495d4e35886a35aa712c2f928a5388e09593ee9c3b04b49f5479f8e261e7a70dc1f328450e5e04283969c0310e4a424dbd80b24bb2001c0031b7937ae883820b2199379e08c80669bc337846f3895705d621b26f3c2ed060a215a6f0c94512f60be442d4ddf83aa070487b4ddb86e20d9c82d4dd193160f344d04dc99b92089c11588709b93220c11288b49b83050409f8db9862636de18d80c905c536d69e881b49b5303ec04d4da780e2026a6d1c67127ad36462a885530df934d62608d34851b19741464d85897e4f926b4c02f00564a3a6a8c4eb27fa0ee269ac3f71a6934e638785a3266a503269ac0cb091d342e37886ed0c5e4d4267dc5110a1215f2202c0a9080933be2ac835899db33b47d482631f0133b613d8265206533a61b1836d20b1335e66b836306be493a66bd22306da484a662c54d02d932e665c82690502463a65ccfd704d63e92652cca504d609a47e44ca59f460a048c44c95992a46641408faa992b09ac1348fea98db1ce40bf817d1c8d30ce6db8a9298634e1c0ab853d1b6530be08e811b0c4e095a5fac4e100b204a23e3c1170f8d286e24d84e8930b0e941c991de907b0b9c1758a1a8fb708fc14245eb825a1c4c2f547c78202011494047a78e2620f2393c5a50e0617b2377c5bf0771121601c848507111abe01781ba8c7b20c4009860189ba4c0a2eec3e700cd151e25186ab281250bc41c810718610fc605e83f08a4f04b407143f1825a03921f7c12b27e105ae3f5879d06710536140826d1ae5037e1b1937e809f159402786c517ea01441b1816b0aca1b1402880b10de6159437386a106c6037c75a814d073e3a5a0a6c5650c79037e2b2863d0dee1b9c26d84df09c2159430080df0cfe32fc6658cd708923a4a06fc6f70dce159430084df1c7e392471d84490bba32f2027c05106c6053406f93871d8e0fbc294801b068a1e8c39187a50fa602140018051009e048c39340df80a2053406f83ef06c614a400d83450f461c8c29393450a8e4e1c1f84547884a09a470c8ced1bcd149e03485470d5d0fc6028814d01be0fbc1b1852900360d143d087c71b0a35cc03586ef295e0e746c8414d87de14a40288363029a3884035934504d2067e9c38d8c829b000c1f7805106c614a400d83450f461c8c3d0875f09ba13847638623270e3a9c6c6806d0266) (ReplayFast.packedGroup 6 0xfc603291ec875b08d49ed434d80f63f4c02b81df038207640ea85090df21bdc0229289069a03c407e80f70f8e04a21a6c0570a12141c28286ed0dee43ec357942d01920b7c03c9150820f019427b407b80f603a6032946080f7077c03d817b030e03a45ab8b8704562c442ea8b6f0e2604bc5c78509020e281c18284b3066a1e6c3f383cf09d5041e1158b110baa2dbc02b8713025e2e3c37b804525122cdc1e784af09d61f8c3f5877f0f3a0a3c3cf8b7f231e16eca1640e982f606240c38509046e2d545ad80e913f616f497a85d5169a0f5c3878e1d0fca202c95040e9a5ea17545a683d70e1e015c2de86f1008a4a249b985a3095e179c404880f0efe1f9c3e1828f09d62d4408585bb1bb501ee0ef8a6b206e01ec97a85d514c2015c28385050df21bb437b8a6f01d2278c9098107062e4b549dc8a6701aa124c2489431097a1fdc995410794d612ec52e812b25ea175453080570e2200fc28385050df21bb437b92d50b464ee461c91fb14ce296c25e80d5092604a4a1880a5265503a653792f50baa015c52e85090a061be437b80452512168c083834d01e203a21a6d2f500ae0114944937323420a94a254107a5ea015c52e85090a060cac981942d0b760d549eb91aa81d304a4969937080f74bd42ea8a6114d20f5c52e812f0e2200fc0a181330a461bb42de8a6f00f6278c90984b31c3a17943ef87e100321eec96b814f07e23aa43a58a67021e02d405b80b91aa20edc38e8375069a124c24893c314c901ee97a85d514c20f5c52e812f00ae1c4401f85090a0e141437c86ed0dee16f402292d50b4612bc27587e10fca1ee440583ad0bce0ddc2b28a670a8a032c2498129092201ec21a85bb2655039e073810701d140de96c8a6b14ba1c4497a82a3007e077c28492ed13c604ac17e83350f361e543a08803206e168c25d86d1050203a2976c0570df21bdc02292dba502505a96cd44b14d54a862d185e6a5131be437b928325b5376e1dc8cc5868e116239fc1d503b2075c79f45e58966387496c80e8877b1c1439f42938bca05d20efcddb05260ef437286f103be14eca2741df9fa61754104852302aa418475894011fd60634a20854d25e6493c0ef8021198a1d5c3fa8eb1293a51e42b843bd85260ef428486f90dee3f4c9c6806500be4a2429e8fd30baa14147f592a1293233d4976538d877a0a4c9ab85090df21bdc7e9806500be4e34944d2891fad3ffe0c681811ffd4e362828feb25424e341b69498a51300bc10e9288a80350f482153db95660f5c55d52ed86be528a8e6d1cd046208cc64e5061a5da4f6a6edc2931bb63f4c1de94010b053df68308f7d04da40b2a51d00b038e417aa50d2b505410c6606380d1063151e675894790bbe182c776839520d552760ef83631d61376e14981551bb6493c03281df1d6249dc1b4949883bf3b840ef905ea88340040ef8ed69bb70ef41498fd300ae17540aa8505293251047f592a119de403c6ed836520b93f4e7e98235045208cc53a5497a92e08a41198a76a933526411a823315615266566823118f1525e5e2822718f1523e06a82e2a90b2af4579879f0e2604bc3cd87e709d612bc57d538da71a42127e9cfd3157a089c541548199020f4c64b460d8c1a2b32807d07d038e403aa3cceb10bbe4f6e80981c51dd94e360e39010a69b016c9a652ed83be071c76c52a1a0e23fa40ef82190e563b927f4d071038e403210ec119271a08727eac2cb04ad3f4e1188225176917862f08fd28bcb175467745e18bca17847f44fd39faa177c7e9429382aa4f6c1498a6b25422e349768b8d14d62d942c1856d20814a8637286f12542514e37286f10d414a8629d869ca5271c0431a868285274f6c1de81550525121683d81831ff50a4e53582e516ae08ac58894530baa2dbc5ab82a30a0a1bc45b28cf525260a4c5c3812f07a6488c231942f16fd0a4e02b85d50df21bdc37284f709e60194950860b090a08741498128a8a717545b78a6b0de250045c680af16ca33bc2b6845920ba0d245bf540180ae1bb437b86e50572210ca2053db82aa0ef4a0093db0a761b94378944f8d3a160aa25ca57046e2c6a9fbd3f721094f6e9ed86e50de2512c11b8b1b056a1a848cc544ba5ea015c37b8a5d14ae0a949b980a3062650b418d4fef84da3fbaa20c6f90dee3f5c057938d02514fc6a2085e127e1510684285e520e15006a0081550de24bd4a0385d52526178467a943700ca50bc9eb83a91dc150de836905986c24162949d29320f950060aa86f125ea501c2ea94010bc2177c837924f20ba4f5ca17c0af08b1508e0979222a81b00b4078804ca80f2d2c11b8a5ea80342142f29071249e4fde82f836920f94fc62ef906ea7df0d24a098b50a7d711343e687b0a7b7410c2ef9040a7af4dfc11b8b4d16960d245a8537f94c24dfc52f53cda7324eee9ed84ec86a31e843d58350a5270dac1b0929320e14e36167803727a14dfe1a48a64a6e72cbc11b8a58a6e3047c940934d805e087299ac0fd08894cce1a4844ca5eb4bd4117823714a94bd652e822d16094bc6097846f24454bb615b8b56a4874d9c964879ea4471c4c9fb879ea3332d6411b8a6ca1fb50c420846c38dca1bc434c43bd8d860ef2844d2f109d91b0e36181dd233207742d190368d870554361503794de08dc5ad46c38a0a40da1dec3bd0d86))))) (q (q (q (ReplayFast.packedGroup 6 0x10602083ee979308545464b5384562bfa58fc34727dd22ce10a870b00f617242e585bd0de22c6c0978b1d15fe2c7c23784ed0fbe1eec9e583470692504c5914827868e504c9bf434b85da1ab431986ca842b01ec2e485cb042a0d2c1bc82310ed7089497a83d317590de627190cd28820f4c1158b4c869701ec2e58215056a0d2c118822525ea11bc1bc8bb8869701ec2e58215056a43341a5822b187a4bc21a5c21500f6172c2e490cd0ada0ad45828b4d16b611bc38586ed0b7a18d434488270fce1f0c70e84e7279627ec255849906922d3c5a98d3516a1085603d85c90b962f241a58227042a148e97a83d3156508561a5807b0b96085423792f486f30c2425786d8842b2f241a582270e1619d403d85c90b9616f4378944f156618d41848053095e085436c815b05463d74552434b80f61724271924f00f617245e485bd0de20d2c159837925e21e7ca118b5d0f3611943e18b6127960294662437985fe29ba1a5c07b0b920c8c38584d30bb2148c2de8b4d047622cc5a58b5b0ed611bc25784e70fbe1eec9ff93cb06f20d2c3a486a70cae1fb210ac4e70fbe1f843b38803042a071c69d46d98c6a1c2c36c4a498e1618dc2548a48979301ec2e485cb296e3fac5e493c389c60f649e84feb8b960acc53a4bc98de2172c5e4846f1fd629d25e4cbab17920acc9e1863508d611946b18bbd177e4f4c5e054b780f652d62e58a549f0704bc17e8f82a94712bc273549da75e29a2a42c0a506b21162a3cc6890d061974598856d14b11b6627387e30fc2208c40186830db24c92a2ec0330371441e9fe8e5ca1ff08ac9218a6899d343fc67481c1220d513ea27945d044e0894560545d977208c4543544f962a29bc1158b5a99a3334465b8637183132ae1ec83cf1955512e807872b24ed492692483632419503e061940f1cb94f465e183cf1775442e0ec93d0a01f442c807544196120f4c587541780a6466604f919887e719741f954018d5602f43a1c6cb0e86038a9edc63b066d4f4688481c120e1306e1e68c1aa79b29e41e68a76a7870c0ca11534da78608949a653c3976608c454053b5879e0f646375399879e35429c6c57b0c0a4dce29f8698a357208c40191aaa6e30a8c318869aa6b30ddc355940928ba20e28d5c63523554d361138abaa3330d2432f9198a6534ca41188225176d4ca65428227157d4c0e6d18ab6a5eb4bd4118822517554bd653b822715614bb60329276a21707040ec910aa5b30bfc92152a18c0a15042e5850302ea41ca589ca6d16b208ac5895289961e08ac5aa527ba19a297a935c4af14d1493e92783d9079a2db2927cb63079e2d72524ca4909cd43365a5822b160d41ce83990cc86431ab419051b3a49e08ac8d9526195fe08ac52b50cda0de05ec866524f94d2484e1e78a60a3672c241e78b0ea0e706240c18ff6a0c349ec8305035859206da817c0ab05413dfe9a693d09efb4d642754c95992a3df481a9086997332e48398f7f04da40ba8d5c6c90db21a0a81ac26d050240d25c2c3df17090c86190865f276a0a3a03dc5b700f5466699483b8a31f07540ed8ee899d333a4837515189660c1492143ad87aa1c242b384670bce0eb49cc50ff99d207041b190fea06f045c1504feb85f6508a7c1c4b11f053f563898f83a7361e7a226c65b0899208640188209efb32547c14ca5994a3df25c2c56717092c461a48ca48a8b15147e992f516ae08ac588407b8a1601ea77ac3d328452e162378b849c774ee46084ddb87aa31fa682c2d5025130fe1f184f6970b1c3c90184ec8f671ecc34c4b3780fa04a2503d26b0f29202630587b9a3663cbc1c98f228f230bf4921473f81aa033420745e581560a7a1d6c791101d086e7b883631e91077e2a78d0481d301f47ea407b80f6077c37680e903b249ec0eb873f1fa63fac10d85d5043a3bd4305817b1eae179456b837715de12447e985d529320eb425e834115c117960eb81d91fa617540bd8143046a2acc1e88f5f1562493c7a4836124ed03a603d81df01d22d5c535822b030e06240bd8b110baa015c5b785090dca2d941e687b9170e019c92785e516fe0d2440487930f620dcc22f84f316f2130c5038b8f14cf04ac182881c90131be42de877b0f760a3c1da8b3706ee028c31e8b848f67191c5a74113a4c20ea47b340e9a5ea17540748237169a077c0c4805700f6141437285bd280e019c67783e90bca4f5c5a8811308be13cc5a784bd07062d4c5ad83770b464822089c3d106e61ec43d987bb0f9a1b5471d8113089903a603d8c3f14d24bd402b8067280e493c2ea8a6107a2297438886e50b7a1794532937f1bb61ecc1b9845f08ce13cc5319199097a515c53389e301d24ee453747b387a21ec43d987bb10120ed41c985e69bb7177c1b7921a987f138c97a85d500ae0fa403347c78fae1e523dcc713025e2dbc5b283d319de17945bf846327991796378941281d3297407489e28a8b3f4c97a8a6a875b2b5c37c860d1ebe493c7a483490fee2ba2074c2fd289501ee074807a869b02f461f940880f701ec7e981df069a0eb42a28231028a30122a2c1df00f63f4c1a683ad0baa075401f8abd15ae2bcc4f9812f0e2612c41e784eb290a1f8496b80e704ea2a521d6c5d503b207540a185bd046a08cc1d68abb13d61c3c09684b109d61f9440585e70aca15143188d391581) (ReplayFast.packedGroup 6 0x70c80648cd9bce040245dc4c328c922a604e82a0904f05d415048018b3206da3c8c07b25411b6695092768943071c8044453a87a50ea225c44b12ea08c444e444b846608d444243f382820a821bcc2fd0941085645485c70b9217141f988cd00f61b9437886d924f64ebc5e48379089608543448645160a1a7434c8463057217dc2298179250a2c4a225c8cd115217242e393af17920de493d85bd0de211a440088bb089652143c8444b8b7a1bc452e8a5514c2209c0978713089522ee2e386f1014605d414f480180f60fcc94288cd1152171c15c81790b8a1b6493d85c90b7a0de423488bb13f61e4658288010f2208ac09787130cbe2c242768c471c3927ee86885f7162522ee466927b08d20a8c58648b9917622e429044538b8e17242de86f110e221cc52f8a5913f6114c5324b13a0da05ec8654b0d94ba295c5ba944e8db31b646a84b0187a60d24225c44b09d922ce2a8857e87e7233458988cd07e64ebc2a24801969a2d2c1e988b288974ff49e543f39152171c2e485c507e6233403d86f117921604580927b06f22c341aa844b02ea4a142428a5d26fe1b64400920c961b171c2e283f3119a01ec3788689198a1b6445a935086f30de4909444b919a2c142e385c90b8a01ec2de88b30db2112c3c8480190020acc15b8a569003171437683cb28460b947e48800960b2d44532822b16192c0e02983d323312c06580846f16e61a244644b0196c622ec45c84650a421a245b049fb94d229545309213282d0fce1f993af115127d609582fd066922ce5828b4d16a2505c59748a9919a15121f9c8cd162623345bc83f308d62f223c8cb010456296236cc6d90a42372445346d9915208ac43943f3919a2f24466879116ae2de431b83f30e1617244668b870db222cc09791b309da1f8c411947891672e1c59788b30cba292236ccb87119a2de42e4807b0db204bc8d9922305ca0b9c9cd93d116051b6646685c70b92171403d86ed116a22dc29088b3170e513c25586d905ca3f245a443f396ae2de446683f30f23498458d43f38e16233431b8b87171e27d4256934b167a1e443f183f3165d27d64fa822b13f52cf631b870b0b8a233403d86ed095a02249a587910fc622d445b877910464d443428b3d03120a1a5c7c9e314ba295425682fd21fd2e1e15a82b314b92de6466821496af4e345c38b57171a2de42358b2905662e3c5bac4ab25b11e46159879096d712fca3247f189b2030c35887f096332dac1bb8b74842b0854531445388a64d424fcc9f913ee0bac58c49f985fa0b9c4fc4b3d85ca0bc47e48b3ca7a308ac52d4fc984960b747e482de842b08545a753c3823e019a9cdc5c50dda0324a1482df027e06e4125939a87f30fe422b539b801a4d423a1c4b90e854e3646693718bb2151269cc4b31a714bc62cc872a8fe31f5c3f84c3b9c4a0be405d8c3a8afb15442be52a18b1e16d2935c6310881112e0978713055a1194276844b0fc51a0e38086330d053dce7b991e2a437003402650cd861627ea819ca6b16c22d9c2308b5e9c3b027c999444b9046112c31894349aa322d445b852088a70fe41ac8452998b0cfc19d845296ff02ac15092a316df050419f862d0a41234646788d10a41232646388c90a4123362e585d300f61b94378862f206615fc66288cd263a2dbc5c686990c8a0d045bc4b6fa06617542e58cc516de01ec8858b7f0692174c1aa857f1aa133162e5807b0ba640cc2bf85cf0baa442c1aa8cc527ae08dc2b585b52442168c5ad4cc58ba640cc2ea85cb22160d54662807b0afe1b94378937f14ca387434c90cd0c8a117c531510b8ba617543789484a1a31b9437880a50d32188422b4cc58c5e173c2e9807b198a148411b88b6a19b172c2e7807b2432177c2da921aa067172ca038b648897197c04f86ed0de21f3c3bf844a9fd70acc52b4fe984da40ca70eca6d14ca4dfc6a8c6d508ce48625c0cb731712118c5c04b7388de119c5be4a6b94d6119c22f8b7a94d72dcc2368b808dab159c2b68a6a8c5f04fc09e8fd6890b12140c486d48897112c9c783eb047a18ba36ac17b21a11a261fc93108d0b1a2436a86849a6b18cc2d19264998b21c4439931c8ed701ec2da421584562c2a03dc21500f61dac03d82150b964ebc5e4d28914d12c7e8858fe88ed7172c9d7934c842b01ec2e485cb0ed62f2403d85c90ed622cc1e582150b961b94378938d26511dae10a807b0b92172c3b58b1f0462089466293290af62e540a28d350b522ee269acbab0a061b0c2a1835927ed2c7e03d85cb0ed62c7c1138215150a15ec538944f05f604bc38986e50de216a425784eb0fc21fac401879d0da24dc4a364b1f80f608542e5876b157e4bd42bd8a8d0d8618c43238ab508d2513c3828309095e16a436888390fce1eca3b5c07b0b961dac58f822b15fe2c540978713095e4e6c158946c963f01eca5a85c90ed604bc38984e30b7a1bc45308053104e35449358a6e8ed7085403d85c90b9616f43788b05169a2d642bd8a5d219a2c7c9e587bb0fbe1dac5ad87b38e0a528a3b5c6e50de211a43d9421580f617242e582150ed62f265e4822727852f26271924e8ed7085403d85c90b9622cc3b58bc8987b2eb41e98baa91672d341e98b4a842b085403d85cb116630f411882251729331629c85f5254130f603d85cb11662f24113821514e1)) (q (ReplayFast.packedGroup 6 0x3b8a321c533003610cc9ba8642a213442489d4bd5845608dc5ea54e9a03a455c0bf909aa21340640bf9096992f074c8844a9f855a2a7a62ec2ab056e31725eecc97045608dc5ee4aa395622b3c1568a9c91f723ec55d4a73953629cc1178aa2a4071c3c90184eaa9cf539c9d2cb6516c60f5c5ae41d383a607349d241d39dca074c80654e796961e9c5b154e595621e9c56554e3a4f2073493e54e183a6079c804525995762a841568af499c704bc09689ea969f15b42b58ce296831064213925893ff2d3c4ff82eb1681537e1ca904894f729ec55a822f15c120463ad8537003a2042a69c533210d531e7db841d1f612cbe15b82af165d5316036841f2689530e2ad8174a983184496854b78866107c8de54b5a1be07348b154a3a2ca10cc7cc5485844e29e2a40d2f507b24d32a3cccb319460f5c658544fa2b2073486e544b88ce11b44d7544395860f3c5654c97992e08b45d948fb95e608bc5404885910a23ec4ba822d11c123ee11b822b11f5221644e8877045e221265dc46119755106871913b0392408aa1fca77156208bc5665363957627c41758aac913f223c44b889f08d6223c44b888310924d8c440543b959e2b2c2328ac69bbf377c233846f15cd17362e692cf078550d61e78ca8895b2b1456584ad13d949765678ac508d62b2a92ad255082a10a492e5255a4ca107492a520d828248329fec01b08664b428a1d3fd06de0d848a153fda2820d8c8b050e5a1ca4ff259fcb3f14562d2c17a8c5ea4db49b41b6835f228549b689f836322ad439693690e5039240929fed0d9227a073480c53a7a7fa0f741ed8c769b331c446cc93a6967f50d418082eb167d50d64fe82e9144550be79f90fb0396414aa14c00b0099329e6538cc89fb710747ed541f817a126c2934c6f9bb631dc6378c789bb752041ef8ddaa80f44ac8b0867922c931be1eb8c6ea7fb31e41ec8c96a7ef04bc964c71309da4b2497c45e98e2217a29f7c39d071a477a9f3c08108814f5e01f81fca7a7141c12b53d1a836132a758c0cf1d610fd62a783f490530bfc41489f4a35b0e548d65199822e047c01e92808f1f1be437b8599037a466401981288dbf0c7c32e82a9047e1b7c3c2878f27530a3408682c49ea73d4c1d39432940f1c1c17680c327524dba414c4bb140d1a164148684a79b20a494953bb827e04ec0fe53b58f0e4f9a9cdc5a326dd4e3617882f314694dfe2c785b0a6e33ebc8b6826920754d2e09784eca667200c363520da41a004a7c1c7131f054226385865b08ca422296cc4c327c9308e61183cf07b225fa962c30506994a8611f8c3aa4f70d8c6525261a34e0d8c8e043f580420fd2911c2f118bd484e29f85b0a41b1be437b8079166d47360d4803ca39347241d48f2ca36701641f18066a33300dc70e510ba7760dca64dc281122531863868334945f28bc63082f91935441679c839523b943fe1768a22a1a347b42ef91ea9d633ac4249432189ae0c82865c62304a90f0e02c83c29f931c2c3868c969d6312441fe84ce9cab0fec22b4a4d8962125c5264e1d8b3206f2635c49b095a32ba2ebc5030bad2fde6629442945325741e68960944b0b9c17e82ff145120f641e8c6b144a0c2c5fb4cdd827e04ec1004ccf999e321e6438cdd08ca261a667cccf13ad33762378c8698ff48941c8924697a311b42338bd1045e3372623cc4718fe119c2308c70977f11bc2328bbe999f271c2318992990f2704233898c971f01d45c74c3d88de119463945d78a0a175a5c7cb8f28b1308e4d183cd1319294e17e82ff14a5300e09582fd184627d25c7c51b04a920066438c9b180639cc51747bf8df21bb437b86e518791b662cb83868afb257442f82fd121d0ee61a483b90f7e1eec3e787df1caa4cca291c02d005604a2202c6f90dee2004a2e92c4875b01f41658250820f085403d86e5020e08c411a83ad0baa172c02b862f19de4734225931d0a46019c2028ae909ee172c11882350baa2b5c566834908ce183490644058df21bc43fb8405005a004a291c07b042a172c11a8231159a17549428065199e2ba423386d8875b01ec9428215020e089c118854526524bd42e485c70b8a33bc2c083ad283e4f3467443ad842a4bd42a2807b250a0f9c5c7846f2699041e10a807b0dca0eb494285230baa172c8858cef0afa47340838215293201ec9508eb11c3a2e162b68abc8a4715149d783ad80f6148c2ec857d042a08cc94293710baa015c31791cd089652645598abb0ace0eb42d081d9287e01949f843ad8df216f45c283ad025a2adc4f594150fed387611985d929322acc55b8567069241740ec9220979316640dc4523842a01ec29192850a8a175467794990de208548e6807b0afa2af46028c970ada05145e4907a8a47172c10a85232651377e57a846315d5148e03d92850a452c161ac942e8a4717142e585c9042a4bd49a6846f0a462c145c7c5c50b962e3c10a4d51806e04a25c7c5f52895148e9a68523044a2e3a673c2251761333e3788cef282531fe63d845f1915311e6488c7308da321261ed33102f12f26a098bc919ce118c6674bc988de119465e4a4988d629225c7cc3d17652e1e0ec90fa96f314742074b738b2e4b525abc33f0879093e008800f049e4d4259ed3b518fe0f3463b4b0d92e20f3c4b04b05a0da075c0e08f5b0e5644124fdcddf2096) (ReplayFast.packedGroup 6 0x1b2628c850b0b610f1e9d784f10e421e043bb86c92766130c27b86e52a92024c03383c700aa01643408735277603123c0c5170a1216c239ac583294a03ec3c0943f16661cd23c0d26d287649223bbd3af09e2130c0498721294a1b249d984f70dca55246238583078e0f141ab806700aa1e042d885030a0e1424285854102ea10249ec87768f030d5c2c18c472766143428a85170a3205d420480c527b207dc3bbd4f10e6a49b466b943b17a253a4a884735a87e328c6689144878f3564a398059078e140c1ad4721aa9246cc033871d80aa1b7e1c28f4c8d93552436491b312420e12364d3af0b6e3d32340c35706b60f142868388850b0acc17f86350509029e19380a7166e199c14e461ba82a03fa2a4d3510c0505b6390816c8a4b099406d8a1288e30eec67a442783e24f8a162c7150c0d0b0e41983a1073a3db2146cda701de4aaa141c0a3064e1bf415082d7185d053e2e1941682670aac0ae9094822307ac0aa40c18182019427080c109ba044496f8e8682230e3474d410d8bf6019a060cd1d072a3a1c1d48d5d1d7902fe1ee953a81171c1c159881d0f2e46ac3ca4023855208fc32e86ad0e0218d44168777103e20bc3ed828325261a0436586c9003204cc21385252ac21e2c71282c50586043c0868111017e03042c581cd051a1b7c3c087850a92053c2b6817f01161ccc39a87d1095e11c43a4871d0c361124011414f8032053c3a993050115558631a86ad047e0aa441687770fb6021414486750efe0a3404e93a9857602ca416c77b0f0e4ea2323ccbf00ba53ba24fc49f1059191632386450a41557e19485d30df955769a88608aab715541aa555581a65552aacc5150ca100d601a8386aaaf032c0804c61879613c2248c6cb27ba31821bfc6b30a420dfc2484683906a208c341554b867a14fcaa55555819e004aa8ed51d0a414f2602c928a8d6f03549e446b38d661adc290555380b20f1aaa8c0390711553e02c9322aa9b154c3348520aa97164c29047f98fa61fe2aa4c4bf09e152b60c594aca67710dc99d55478062004aaa2c02f00251eb63e987acaa8700ac018928aaa8301dc009553f8aaa0d6c2c0953d8cca4c42122c619048906760ed82bf04160672205c483081e102c3349412832f14dc0cb553b8e1e13aaa9cc1572a6f140c0ba4fd5825e3f52a9ac3270cce1bf29e3c5ad278d54ce38c939f07ce177438f927f0b2a16e25d2c03b174954c6052863c88a311445fa529587ca015ca779294aa5f15ec2bc8520aa5b01ec93f4f459e8a0d8c7b354ef8ac20d62977d2ef02a5121624294eeaa5719b422c541185a25042a94c50d0a0a1602a93d4510b0133466688f6f181a18d465a4b918a6a2e4231bd5271376278431b8924aa4f3dbc4dc863512294f6e02d92d325293dbe31993da8c4b18a431286fc88b719a437e862908b53d667ac83911edd4e2e0588fe48c3b187c30e86fc9c871c5438f4e4180a64e2a54bce431c8204a22eed39f0e320f9c54b85dc8cc3198c3308520aa4b46ec20e91c4aa4719c4a50552185723d72a8fc6650d311b7638c86088bdf1b742f7551d80160e22a8dc1012a3300fc01455178cca11627abc40709253a7e29987dd0c263a7a2eec0570bb92a8e7ab8aa3031606147f64ae195c22b12a8ac55d0df9528e5f994a2aa27087c0095511866e2b8c31d8afcaa1f159c54a50b182f6061c85844d1888a134421f54a398fa0b9c6344b339666528aa86c51306b1542ea848b1d16960bfc5b45509aa122ff41818c18aa130bec1848c7caa0f117c4dc55058a1e0d62a81c5030a1a16ca7abd12d1eae405a570cae30ace2b82a80c6ed0dc2180aa50c0ab1b464a8c65f94a0a9ff057484b49f38dc21bac34c49eb8dda1b84303477381460a82027c04f1a41024e38b84f6811b14dc20f806d0ee5000604980010119203e2aa857e876f0ddc2df87030b46128c35585e7101e1edc3e1847d021e0eda4f2c9e513e608bc4f554fd955227b41758ab0945f27ac56082f9154d20f641e8a2e91f72f7447d54fb88662042a7cd2810c79538e0c0818d1de60e54863514d9e220e548a6543b879a0f6c5e68c8104562b5a9e5ca85045e2afa163c12f058d3d7e8308f5e87f319a41fc4fc98e123f22735c5c3279514c62988e6a8d1319a434445e58ce2179265fc56102e913ee26c84fa997744b41b19122992f325c65d8ccb08ba32fa551d0a102fa408a2adcaa329c60abc15b8c428527156c1494ddf9bbe50eaa71cc53055631ea1dfc3bf19dd3d5e0bf90949e0b44bc1d48f049e9b3d341cf8f56a37346e41cf83a91e4946e68dc83a11e5d3d967b2839524655206a03867b0cfe45aaa17d0e5228622e293ec0650c0933a697a948119d149e60f3942e9ebf49e4a71927d03963c4a65dcc9708d632ea64bccb1196a119465641d383a6325c7af81cb20e12cce214842b1f3d2c2e599815d161553de0328206a9c31d743cb49cf9386273c1f689b683cf079ca7045978b2e0e0a7abc3a1071a3d5a0f3c1e703a2078c76c54e1a9c23b7c0e68ef8a9c30794a7054f5959a0f7456554e9a0e653a2a79c07d01ad483e1b0836f06d6483aa78d365085610547ee54efa03e45840bf909ca9db14e42da543fa87e53b45e2822b18f153b61168237175553ae1af836d23a933561ed83d9079a33529bac0390912035a771cee5071a))) (q (q (ReplayFast.packedGroup 6 0x489ea1f83d909c621d42a28ec30676017c023804b278a4a044f284b108060d5c57493c908c64b3c0a88600880754f472a84032862131c74c4875913621d41178882952b2a541178a7095f72a1c57d822f1581163e2c785910df946de8db854495bb014c2e1939895a72b4c9138adc80570024005802aa48b140ca5351dd8a6e43428dbc1071ae146b67f28f8104d63ea2682c21727f6533214bc2971a0946ae2c785952745460682681d71e7145b6282949a836306c42e793a2a19f02a426f9431219e13da88fcba901024a8a015c33b0026551c01550d7a0ea107c7c04b7588ba2dd286ad25b073e4912869c2750856271272ac6651ca9434600e93cf0689433e37184568daf1b5c21584291f8542c69cb860a98cb0c2c6324ff9a8623fe40335087a4e24342574cae914fa08bc55b508188d611745755077a55e4cd2817c1e902a93da67b484151ec13ff62ae866506a93fe609f833b2a893fd67fa8183031240027fad08502f64352644c7d70ef92f5633382a08847121420a842308522f540c1817b20ee420471a908697ab2f540c490cf21a638d486b4bd5a0063fe471a8ffc975f2f545d7822d19113eb638a955c9f43133c2658f5b88fe1102758ceb1099537f62ca8dfc8fff07ec3ff4f2d9e5a06240bd90c69e5b41a40c18ff49d6f060c775403580b200d2015c02b25153ace8db83a11e593abe74a8ff103064102752c5b90c093a560c490b09d03410433b90449cb30e341c9924a9c3f479c1c691dc9c0338041c683951eb5380691283a11ea10afe37186f10c11001615f8005034137f6a6681b70066088a6ebc187138b14dc4e24d8b831a061c83d4d7180ae088a6aac0590b920f949454d178cca115a61cc12d093613aa1dbc3d1076d2f9e2ca81f30d5d2f961578be68fdf19743f74b858ace2e125a3c0a325a500065a3800090570b9441581d524d120ae415902503c23c4a5d4c671205d2e8e88f82691f3d2e4e179823f258e51349c74a1f87760d5a40bc0f509951e661c4874f17c91dbe2bd86608e9f2e9460383848a4b09ac13e82811f4113fe27f826904f6460227fcfc304c63eb2213c6672a410d36350869f0dd23804aaa8128848f12ec61c82390b421cf49da81fe847302ec17c80e483db129c1a6419d8a0a55620cdca1f144a4e34510416585f22fc20a8c19b1aaa059401f81511d2a3acc08d82391cb203fc0ce80db1c3e522ca3b8eb708824d9413f8a18833b3a547598151047239640f68dd7057e067211cc32503ee0c4a0cec19b1aaa059401f83250236396407f852483373a54759815103da375c39c83250652357ca5f8e591c3e0afc6fe820b17262e8c17f8ba882cb3a547598151267a345a0a8ce951d6605940a88d17033600a20a8c1651b16205c70f832502a209a418a8d5501f606720a8cd8b1d2a3acc0b284271bae072c29b801d02a61d3c3b78151072a109c6eb81cb0e723a042c992130bb237f40bd820b047105960a88d8b102e387c00e8537064a0ca472c8799033a45b413181e102a61d2c3b8875f004e0afc0d08165261a13fc7528e81048e188421a847f00d2103a3cccd8b102e387c72c8e951d66054429f801d0a6e0ca468b80291c36375c15f81c902ca3a9431084390ca106761d38eae82a3054475b41698a7217ec2d841519b16205c70f826b1d2a3acc39c8325065205440b48d171c36375c0cd8e59057e35c20cdc32503f651c20b4c325033610bc757819d02d239620cec8171c3e007419283290f321d2c3af819d22db375ca4883951d01067639c819d1bf9066e40b8e1f04d6007429b916d1cb207843cc874b072a0e9c7408eaf2926375c15f819b02ca10dc752516d864a0e9c0b48eae82a3362c40b8e1f04d614dc39c83251aaa00a4219806b1852396418a80d91bfa05ec0a84817a8ee3a94a458eb70b560c94193832927da094c1288d550a2a00240de88171bad35c66b88b929d2b0ea41cf8d1700ca3a528a2c50f0a0e1602831c23f22d933c601f8ea8934f0f9430548238a0e16c23ccc53519e10f16018946107891a1e4b0888d056e269a2f7c7090f2e1e64411880b0bde1a1a7b6c707017a129c0b14c35892e0ddc2758c3508f93c9613690269e471c0c9cd4f15a60e0802781c0571fae4a3c2e992d29ddb140c287865080470bcc0114d51836a00cc6a844098902102275ed4b7298d3a6e80e83a11db53a1e78a83a122b534769f7898523d90916037824499af0e841ca9062826708ac0994c2f8a32142c2dc4bd197a23c941c68f2297a30e848d6481f9dda072478142c3873e0b0a079c81f2a9213c426184f70dc603cc37493af09b602942db8cc508ae2de40948bf500aa017c36f4b3780ce047c059481faa9213c426184f70dc603cc04993b3103e2cdc02593c2966f331422b8b3716f301fc5bc9414966f012c07f830f29424ea2416c6c919b9207e025954909e213dc37180f30dd2136c07793c308ae1f4428e933a8fa3331422b812900ee51623c2c52929a51dde20a84291ec51cbe00a872f02a51cd600a93f50e5f1cbc0214721a376107c7d9454786ee151a1e3d36f27ba0cca079c4f70dd21b9427893af2a92024c26d83c70096017c02280fd01e616dc09486810b06028405187350a22145c284851b26da147c111872b0e411cd60099513027e144c28c850b02761474390c545285d) (ReplayFast.packedGroup 6 0x3d3218ec3f7063a0dfc1a68ec3068e0cec1f789ef0c12180c1e5806300ca0f94a86835706b20294286855d089a197c23e8a8115ea2b5438684d91cd6170c57b87bd0f861f5c3588aed257e18f455683270d5a1fbc55046b186ee128c35580c310262ab4a1689f088fb02941158bdf17960adc2b684ed0fee18f4a0a838317ae132c5078377094a48ea226c3ef13de0fdc1bf860907ca0d642ae8357014a5434301806500c60f2c1a68ec3068e0cec0978713089a08ac23e82b709da1fdc31e86fd016a1a942388bbb186a2f02276c11b0e72060c0bd8d1f1c8e364c1d3839501624e040fb93871d763a2407f8fa088fb1c4c09785a1179e2f8c25784eb0fc2200c23e8325174e12a6176936e88fb02943fb863d0dfa02d45ec86a5186911364f7837f0c120f941a68347089a2a1456c8add095e2bf2226c9ef06fe18241f283590aba0d5c052950d00c63b0c1a3833b089a18f42ae833b262250c42438012889b113423e846f02a111f60528ac514ee2b0c56e941b092e12bc578444d868212a453b8add15850fbe1a68347287e23ec1ec871b13ea11bc0a88347069a50fc1ec871b13ea04bc389846f2216159c27687df0f762a0c7358ad700b21f8c3f092d70faa1f3c761833b08fa0fbc3fb812915d2027422643ef90ea02d4aaa941501a2293457783ef13c911f643a92db00264a04a7c89e50252293457780b5019a0fbe55783ef0d620e5423e49f5a7962be238dc713025e08dc1158be108e311bc2b6910a87ef0fdc1a6871a87ef0dfc1fb84712a1a238e02c83e500cd11c61bf83f70dd20cec238860500c60f941ab8359014a1fdc28687d18c7a50541c185e389963d4a238ccbf069a0dfc1fb85fd00ce01641ab833b28b211c42f1465f978608ac56545e386fe0fdc2fe806700b20d5c6f393c30dd21b8c76187d1016511c688f82ba87ef49f402f86e90dc63b0c19d83f71aaa54341ab80a50a46004ca18931087ef017c37486e3067600c4a4394f90a260d6c3fb848926210dfe1a6833b0b06155467a952913de0d6c2c080591aaa0f94285927f0dd20dfca9892ce86ff0164033434d86fe018c03283f70bc60d342aa880f06b614e429e853b08e21514100869d0dd202944714471869a0fdc407853d0a720dfc2aa835b08e2019403185450402029405888e3076b00a41d483951d190d361fb837f00ca018c761833b076a04ec2a289f50dd20d3405788e3025237341019415173a0c521a6c3b50276178c1fb837f00ca018c65f8ec30676197c1a6835706b60eec281850d0b62538c3dc49f5876a178c3e6d3870d31108e259812d26710ed621187cd13ea0fdc43a8545076a178c1bf8063077e3b0c19d80b1015e1a645398a7f11c529ce0328063040207f45398a7f872a00a2539c6fd025218f430e858f05a61af24fac3f710ea1514151837f00ca018c1e58ec306761ba438b88fb15f602bc47181290c7a08040fe94150b420b944f28ce31f2a12cc7ea8ab88f9b108c32f43b588460ed432fc5e307ee0dfc03183cb197e3b0c1a3833b084e29cca1f8875069a0d5c57483e30cbe23ec23193c10f9a1f7c3d98afa869b54f4052834d01650ed61da83f706fe019419d83bb2a1a0d5c1ac87250a1a27d403180af0c7a1fdc53cc039071527d6a49854528e608021dac4230bc60fdc1bf8063150e0ed405880af11c61ba46bf8d490d32522c70a82691529238e09f8ec311c604a22f1c55d0cca0d6a2edc59d05a206f21dac2a307ee32fc057943f179a30dc1058a8314e2176c2f183b506de05421daca7507ee21d41bf806307963b0c1a3833b025218f4a0a89e514fe27d43cd87e70f8630e41da8a8107c629e261bc36f21852f361b79100950f0a8c21183f706fe01940318cbf1d860cec8638e8920d202c4057854510ea3f3c094941513ca238c8818201041616845418a7114ea2a1c38882811051238e761833b256200dc1ad8013286254f2211ccbf16fe238c2118f2c96ff3a547ff8eae88470fdc1bf8cbf07763ff41ab835900ca018c057854516fe08042118d5928362eba5bfd49325621fda471ccbf06fe01944714b539e5a238e1ca88e302f63ada471cef303123b5a1fbc37f077e1c541f28cf50c060d641ab8ffd2a1a018c761833b2a7a348c34c80b1270e38d46b580a52a7a143472a83f700260e0c243874580520e9c1ca8e84890f1fdc37e80d125f9100e1188b5288030f4c61b437f880632fc761833b0e2a27bc304927f0c0e155467a874506b601646aa86650b262dfca9e8067290e51fc200848709120dfc954892b110e238c0ae873893df172467747458e2a024c761833b0aaa33d42bd835b00b24a5c6aa86650b2654f4033803f290e51fc200848707ee12241bf92a90e7205441b58e9913de4cf40bd874493df223c25488968807100c033805906b2140c28689ee952b2a54546460d91f650fc1e98ddb07be2f34115860c93df00d42d88f4c8807024c47d943f197e0f644f784030a1604ec40794e8880727bc04988fb287e15141ec804b008e017c761833b278a4a04913835b080639542548baea44f32fc281855502ae41ca4f7c9ef012623eca1f854507b2012c023805f1d860cec43a89e5244e4f1494084b10ab2100c1ad49ef812623eca1f854507b2012c023805f1d860cec286851906b64f1494084031caa12a42588baf13dd)) (q (ReplayFast.packedGroup 6 0x112c4be89750e0616fc4a382f707a21c9c97b880712da200c38d8495144929ce45b800d0a2e0cf419f8a8714e6414c8f181c114fe43ea539c33d067e075417b906b14e6251a543c8b7001a145c19e833f21ca453c53fc1bb14e71adc1bb896c94e3149427f4295852a4b4a526c33d067e252435b8988946324fc3e589c0944b16949b749f593ea276a507c8550f962192506c33d067e4e7424581190dda4a3a4fac49b13a527c64f884a7096627324f8c86b0932219a4f2c9e5097212cc4da49e590c612ac435498585e6242a4bcc71b12d925a619f846f08c625e4a9e89688e87022431d874291f712fc38d45d585f24dba02ec5d500b923ae4a386ab0d6e25b202ec33b067a01741e447e5867e1f92409c51b0a121942402c66519891fbe19d833d0b920f223f2d251083a497a3f1c33b067e20323ebc33f08d211b422f89d70fa354f44e047cf867e494420f8fde8f7b0cf4a1947b58b920f023d8c341058d1c6e065939c8d6312d424e89d2858f218c35889b528ca0b1c3c086ef867a3d4a358c2c70d62032c4d880c9129e25944dd82ed0ddd1c3e117891e858f1ac406589b10192253c08c8509001a145c19e870f136a259402588bf0376125c17482c7130a47ec47593910b691c3e35880c9129e142428b9465009626dc45f85b512ca169c174823522791c2602e928c8d631ac448a46ef867a126479d839523bd1b7649987cb135d1ac608289bb0d620bfc4b246b18a36142432886b1136a515431b92728d63146c284865113764e744d8833d093247f4358898523f51ac638284990d56168499e86cd209e20ec13b879d0f3e25922a4c5030a1e15e42a4468185724e1232fca5d0c1b3fac536455d860a066a276c19b144a370a26cd25d090e2bd42368ade890f11bc2348ae288fb4c5c9cb835688e311c413e84fe88e311c47c282671eed11c6132827f20710f161ca91e086ff4e5c677822285274f44267408d86fe4c5c97d80ab011a00aca778c070526191c761833b08ae0ca40949431006e544a1bfc02b272e33bc6b84373a0a2060c7f9434d856629c21a3c6070c1215549ad431d8566490a119c30f26f1042e8a889ec82130f94302408d8aba19c41ad402b869a32fc19d831d078a042c238802b236e237c26c8bb2805711c4084802b06fe32fc0468347046611f45834347997e0f140468471021200ac1bf847d17890236084870b09c611c40858059078a0c741bf8347067650fc5c28bb511be4e9c237848706e6023450687b509da2ec2238c1090056042c02c83c5063a0dfc1a68cbf068e0cec11691b7287e2e144b9860d17ba3f2423793a708e20dcc046812d0f6a323c51884ed8fca012caa7941509ce0eec27687f68c1b25cc19d84d888fb11bc1edc1550909042601583c5063a0d3423e40c7a5560402015c10b00560eec1f18065079601641e2831d06fe0d341a38109287e2af44fa8b8511f63f2423783db06e6023467187b515d2031c3f287f709ce13b674483991a3d121e09683da889b03448e643db8e1e159c237910a8213042c01583e300ca0f2c1e2831d069a0d1c19d943f13ea21d45c288fb1f9211bc885837319c61ed4a0a93d902021f9424a84e6811b196c5c2910b06e604249f5402b821601641e2831d06fe0d3419d8067011a0d6c2ac928b005650fc289850d00b2019c1c494f90e7252f453a89f5170a082c6ee408d821601641e2831d06fe0d3465f833b07b60234282850b00ce46dca1f8a7513ea4f145c28deb1d3a525406687f687b750fc1ed8abc811b042c02c8067078a0c741bf834d197e3b0c19d91b7287e2af453a89f5170a37ac74e8e1b25c207bc7fc92b70bc2435483791eb04f602321fbc3d71585042e1ac855d19de0d5ca8683c5063a0dfc1a68cbf1d860d1c19d83f7089a23eca1f860d08fa3f24238846f0ada042c1b987b10f76121c5da8e6b1901121e11686ef175911f664e822d176d11362868503236e1134a1f43f7878a0c741a68347287e2af453a89f515662e1438485c107aa39ac3dd88050bce168c56043c5863a0d341a383c507960f941f3835706b202942ae83f7157629d455f8ab115661c2c2378e6b0f761f7c1a084e7156a125ca0d8ab887ef0f141f283590aba14341ab80a52a1a0f9c032806313de0dfc761833b07ee180c37487d10fed0fde1f3806500c617f41fb8739030213b21fbc0a50dfa1fdc31e92fd090e43ba1e2c9ef063a0dfc65f833b0c0a18243748719078a01646aa80670062521c99e94f912b625bc44183d929d10f164f7837f0c121c6418e834d197e0d1c1e28b3d0c0a373483943c5957629d455f8ac115622acc23783d31cd61eec3ef87b2863b0dfc18e83c513de0fbe1f386dc878b0c741bf8ec3067650fc23e8237045623e41e283bf07c61c941ab83590a1a15741fb43c588fa08dc1a6822b11f232fc8db831d06760f141ab83590a0614341f743c588fa08dc1a6822b11f232fc8db831d06760f1223eccbf069a46dc18e833b10ea11f426cc3e3078b46cc1e293c506764a041f18059187e1b9437490cf0c7a1a0223ec875287e32fc1a691b7063a0dfc761833b06ae0d6467785030a1a1574226c3ef07ef16c403283f702a20dbc76083a91a3d0fde03280632622143405294310c7a004c1c1848709de3d4a1f7c4f70dd216c41f78067219e4f121f7c05f006a) (q (ReplayFast.packedGroup 6 0x39623efc43b0ca1125e3ef849690bb0cf419f89b10e36122c4dd86e109e627923efc33d0f820e441ce80652449157619d833f015e1154058851b00221424288857f0b0236f434a82b9077a095448a89af1622266224bc3d106760cf490b835f248e01943e043d1867a0f442ae87df092e48cc1c68065248d125e38d851b0a12145c288804b00ca23140798497119120a604c843e8fbf243c2ae83d101f21f7c28d833d105209ec4b28fcd0a6e0e4c7f193210826217486848298aba0f4407c80fd0fbe146c00885091f7a0a0413a826923f246748bd88370c951d0e28d8509082619441de455d87a2142428b833d0f821eec2d088290aba03ec2dc8233017e12544ca89490e0e4dbc41c87e726ce2634261890b0e8520a605f890f05fe26522f6c33d0bd90f4619e882912da0f443dd89750afa15724bac33f087a142428b833d0b620c5435b8971a75e132a4b6c8290022026c3a1496584fa09ec7f248298a360cf441483d126421eea2aec33d220913b62ae84ec90532594318851b0a12192c1e8882892d31e043ddc7bb246d20a634080bf067a217c4878995125a1c1c3dd82a51051259619e843b07a21f063e08f6487a30034026806507a12586058844092bb02c41de4947867e130c21e490b8a361424475c64b28ae1942470d17504d6471245bd19d01623ef242ec27b04de14242888ced144e3ecc1d992e30d2a3e2c0bf8fe0906f0ae412a480b81623e02403c011067e104c99b90d7013603ec83c47ef802236a23efc33d20ce0e541c68ee90e4f019483643d186760cf41e187df12fe48941e8872718451f7e19e8e010096217c19d83c312fe39641bb81fb149a387c17580be8f770e4c3dd47d9876e06e23e1c5090a2e06fc2dc92768f830e441d38f508f770ea47a847b5865602fa3d8c893069222323a1c3bd13051c9e9d789908ddf0e54786463b8a12055a2eec5dd22c517b67b583952471177619e83932291175637586e10d39112e28b85b4877b0cfc9b283af9fca107c92b423996fe2a8a081c497281d02fe4be80bf10ba112c1d782390baa040c26089650c76242a081c103067617744b08dbd077917764b6844b076e177447045c181f611021d7c3af12e202fc42e8495093225e2225c3af06760cf41e583c3161908e608185a10472112a1dec5a312e908e61de85ed020616841d789710e0a08e41db800d0a2e0cf419f84c50b521adc45b85c1037a1f84101880305ca1b2a2f6c103017e21741db88e1067a1754260896d0b4625d46aa89610bbb441c2e045d582061684225c6ef077b040c05f885d009616a445b4103877a25d41d78103079613d45864103875e25c425783bd12ea1c1405f885d04720edc470844b0e3625b42e087df0fc21eec4018e5d0d9a258417287ef12ba046408187b089eb0cec19e87b488970ebc2258477098a02fc42e85c1013213d22e0c3af12e21ecc4b4895c89eb0ebc4b884af0e0a08e419f87e1100649ac363444b92da0ebc4b884af0e0a08e44ae896909ce1f8440186cd067e0cf435b8985128d0ef61de85d9076e22121dec5d90f020ebc4b884f5092a112c1db88e10b821c1405f885d047217b44038803077a1b1c04c8a2489eb17641d78971017e21741db88e10e3625b424c87810dde012c45b822922cd112e19d833d07960f5c1e18960875f02fc42e83af0986112c4b243bd92ca146c284833f0ca249521d7c3af28ca25d43c085a3017e217447d896d09460cf491e837707c625821d7c0bf10ba23ec4b684a306760cf427a93e50dca25d43c083c10b4648744b0924d076248f211cc33d067e1ab447540bf817e1e049d780bf0f020cec6de8238817f0cec1d78239017e36f44ba423992e204b438284bb076e238419e833f12c22c3427587df0fc21eec96b88031cba4ffc4b686b7128e08e41cd85d4817f0ebc4b8812d0e0a12ec06c83b711c20cec19e833f0b82168c1ee80bf24061f84401895d0baa251c35b84cb06c648721d7c33b067a0cfc1de82f9128e1adc2ee896d09760edc47083af06ee4b2c3ec87c1145239721dec3bd275e25d2381c33b067a48141c992108bcf0cec19e85c907c20f021dec33b067a0ef42eec96107c60f0a1dec3b711c2168c2e0870309760cf419f93b907a225b435b89471e4620e441b87c3101639ac39385e6876f242c02e89610bba25c41db83d312b90ede1db885d067e0cf41de86b712da02f44be86ab0bba25c4382830b025a1d0c4b284a71efa4f540428a258c62289a2eec5dd13eb172ca9945dd876e0cfc19e83bd0d6e25b442e897d061601744b093b912e90ef61db885d12fa0c2c284800d0a2e0c541de85dd116e4a140dd939f0b66486c93c45dd92fa0cec2ee878112ea168c8eb91f706c225721dec3b7128e25f442e805d12e22c341de45a593e227d4437444b868225721dbc97d0b4a1e04225896d12fa16944ba805d12c20cec19e85a306ee0edc904872786c62572225c97d0b4a112c9d9805d11f60fa22d2c44b00ae39144a393b3079601744b085cb2a6625c44ae84af12d21ecc3ef87d5018625b438d84c106822592225c05d12c214240068517067a0cfc45b897d0896172c9cf9533037616e49b68971161a1adc2d48a73095e1c144b682e526b1112e45b897d12ea169402e89610a12145c2d9833d067e112c39386b712da0ddc8a74727916e) (ReplayFast.packedGroup 6 0x476a142c7e30aba162428d80110a120a143f789af0e8626e432887490c321a1c14088068eeb118c4c147438b120a14a258982850b146c28487430cea0a1419ac64b144d0a163a180fb050a2194233885e850b15743a1808505ca125405f82b30e1a04ac19a87970f361de43a082850ef61ed44e947438e8602c43ba477b825602f407147758e860a8c28d8509144e192c3ba933f0efa0b9405f87b5137a274c49d938f0ef61e4c3cf8a67139a130c433477d8aba1d0c51386310a3614243258775267e1a5415182e50a2202fc9698783101627243be938e901712546b187cf106a20ec3bf879d271e299c4e084c310c91e0e24a89431ac61f3c49f883b09861e7453388548efb125419e87830efa1dec3a088030f261e7c3e789db098621bc05e812b01ca0cc41ca8f2d11491f3e35587070d951ed619e833f0d6e130418a4775944e146c284864b002220da3a1c55d0a36004419e833f0f6a1d0c12a82570d6e1dd44e386670d0210eca2d84ca8eeb0cec405881b0eea204c3e783951e4209d476747cf86760cf47e2827523491dd619e833f08921dd43e7833d067e09d476983951f95202e19e833f101621742249231072a3d8a42ec33b067a482c1ca8f4a90170cec19e880b102609dc8d283951e41204e19d833d20ae0e54770480b867a0cfc224877504ee1f3e83283951dcd1dd619e833f235e0e5479347438aba0cec19f87cf0eea1a1c21d880704ee1d0a403c33b067e464422491888f9f15744e3933f126e0cf405f82a51e2e0e548b847b58aba146c28480fb09861304513864b0c621ed43ba89c9138226f43408937017e0a946b147b58a3600443a4477586760cfc30c868704ea1d0e8b7844922e51a1e19d833f20621124816461986760cfc7d384491f4515762c487430aba18643f189168c33146c008861904aa243c2338463066e247415c866728b51866058868706761864224902d22de462400e867b2981186619f90310c3245ca343c33b067a0d84343455d8e8616242ae47438a360044284881b0c961d0c3a4c68104a91d0e28d8509067a0cfc3258805122e1d0c2248f1d072a462a3a1c33b067a1a1e8c183951e3518666eb91168b13104c008833f0b1236a4a7845898826204a0a5c14b203d15be026927688f3403ca5a901e8297052c78081d721bd052e0e081cb1e19052608e86fc80df1a1c0a4806f0e92052c19f8d871229052e058847908621f3a037c06f029625740a581490162157651389148297052434388db067a0cfc81f91bb2362471400e8619083a4b441ca855c80df1a1c0a5806f0ade206c8ce456f91b640fc1e881d5225501be0a5833f0d0e1c847d991bb00de236c81f85370676469c0a4934524c20d7c3da91b4829705242b780b10296006c2c4456f8a6e236c2b787748b1305240a5833b067e162419b87430d2a15bc403921522ba494c0c48ebe900f05241e8880703ae202c48583449017236c28887a10f521dc43aa824512da0a249698484900f052446d8511067645048b08ebf01be12143d092d30ee20a24122456f8272236c19f90750c3215ba2c4c8db0b121dd680f88db209a0f440df85090a2e07742dc907c8b130f440df85090a2e16240ea81e30b72458a2c4c3d1037e142428b913703b216e48fb414b86763f1c46d8f81066e1a547f08ebf03123e620a4c687047a0f4428d8509067616240a48263028a052c134826b116e1dd4403881b1f663f1c3a1864b0d2a3f841b18b2b1b39201e9c588e08eeb1624134868708f202c43a4c33d23620e448df4479867a0cfc21f8fcd1fb23f7c23c841b10b91626343823d11b640fc2c4904d016233b22c4c33f11b641d430c8687207e04e43ba856f20fe09b4405456f91b6201c19d905b067a419c1e881bf0a36142428b881b1f02192c34a907b118a14a42a580df0f421e8c3a487230b1215bc713907c8eeb236c19e897920cd1a1e46d833d0eea1a1c12d825f04ba41347c0906720fe206c4bcc39120f1206e21d87ee8d0f236c40d868712eb25d40c381811ff525d680f817d21391a1e40d823d11b60f44284851106760cf4969936b00ba0edc118901f229245040c591610d0e0ec48a98065250e49da343d33f0d0d25b629b8cfe9037206c46d833f203e457429b8cff0e961dc412282890516147c84e481b90360f442888289051625b41db8235113a4b4c9b0496d91b60f440df800d0a2e45e40dc8ffb0382423a40dc23d11424cfc43f477587a209844b6881b0a3e4dac14483b704621dd419f915c8eeb14cc3098774903725b4130861311b60cfc2998975051605f483a8775848a1dd440d94ba92eb236c7fd8187213925b6130887a91b70f440df936c8fff0aac46d472781920b6a1e8c63b07a1125e8e9836323e90f461e884970ffe157619d8727121615748d38f2906be4ae2485c33b1e8a01944b2455d81621424288833f0b02157434a84408fff0f44485836306be0cf41ca87fe92170cec19e8395240d125e1e8833b092e242c8a14965a4920d7c1b6921892170f4424b833b22820d7c3da9152918b416c1b1907a892f125c1e8833b067a481c1af83630fff489491a87b580ca145c19e88c48e4f0cec82d8ee906be1c9a24bc7b5092e0f4419d83950ffe474c79c835f00ca479a3ffc51706760cf43ff80651e8a23160b487ba8fff003419e8e010ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc44c833b228608dc05f4477a75e1f8c19a833b08ee33ec3c084c908ce27744f085a306de0d8491044c98fc60cd423b84610826086c264803f092a26444ca87770b46124624880be899311dc3f18335099212f4230c70f132611844c1470f88ce541a264c9d108ce2622248c12b0e224b1223bc86704350cd605f821b007e125448b88371382132423b89c7066a219424889c8866b146c28480f90669132641b821b1382245c24a851b00220cf419f89c905fe1c3c4ce88e1126e4cfc12b86b7137a241c43284c90e920f4c4c3490781f21a02470c70f133a0a944c383d31fa920de48b821b106e219e0328092906f271c10d803f092a2724248886509861622248c2ff0c6a0acc386833d067e04ac6018491016a02f4352849313791e0e214841523791dd608b80b289df243c152892c88ef26bc23589c6888f11743ba428580b20f2210dc63b08ee0a143c184ef088e086c11e85090a2e0cf419f898d199e1f5c4da933f127e16e448e823f12aa1adc2658099046511de142878309de111c10d845d08c6333c4c18837047a4cfc49684cb08ee293411f890e906f08f499f892d0a12145c04c85b9121e08cc11f8948900f0c1405f47b58d6e25523c1c7b506760cfc3c183951ec211247a444ef850a4ebc27785a1106e26442d1899489df13bc14293af067e201c3c0883713060e547b44807850a4ebc28485170b621e0a277c285275e0cf425e87811e9a13bc61f8837131226544c8880712fd20de41b87b587520e4c3da483786761e0c1ca83611e91206e4cc84c310c1204e2f385b0900f0ddc2d187828f6b0cec19e833f1e8611247a742858fc60a123bbc9830986217a142c285135e0d044c3455d88d2261a142c2850aba333c17284c3097a21944de89c9067a4ebc4e1878127723d341f1899c8abb0a144e482e50aba27042618717097a219443389bc8abb086c14280bf025e2724172823d067e245c3da89bd0aba18c4130826d088251b407d879b10ca1d04a0f455d937a27246b1933f054a24da142c9c90aba0a14432821b047a271c28d8509067a245c325830b0c6a3c64343c39523c9157614288650436125405f89c9047a245c2ae933f126d15763838305067a0cfc11f82a512a2299c35b879b0f2a26f43a088030d561dec13686ca850b086c24a84c3098227244e089bd122e02fc19e82ff0e1e26741e783771faa0974824421b8a36142414287e304361574432868711c21a1c19f8777013211023bbc9c9087618c448b84c1137a1a0405f893705fe202a343c687139202fc17f89168b1316244e34687935e272428d8509067e1a1c4e386490c6610548f84687817e26bc343877711f61c5c4de8377187e2672343c33d067e1a1a3bbc9af1392125428d8509067a0cfc4e084c5025e1c3c5cf899d0d4a0f3c99c865107521dda343c41523b518664ed845d1375157614287e30436157419e833f10261864209845d098a276c35b88b712a9186614288130c3220dc4dd4619850a1f8c10d855d1036146c28488e1050a086c3f1855d1026206c30c8925013203fc05f80c905da241a30cc51b0022186412a80990d011866343861904fa10ec403490b93b6247417f80be91c3026419a48b785da02fa42ec7d708ba263242cc7751369206e435846310bd15762ae881b1376117c4ca481b8aba206c23084671305206e2ae851b0a12206c4dc86490eee10547b7885c9037204c2ae833d067e206c26686b7017e0bb442c481ba75e206a41bc0bf05fe245240dc8fb116e1c5c3c0881b187e20da45bc9b108be262241bc33f06ee26644d283ed0b460e547b0481b867a0cfc3c185a3139e0ea47a7478386760cf419f87828abb130c2ae4783a45e1124904455d90de204c05f82ff10a1086e2ae821b08ce1e0c4ca830b121d1e0e40d821b8aba1f8c643821b13911626a258986843719d419d833d275e270c3c085a3130e33ec2b390f1043515763f182850aba20dc4e387170b1226bc25e89c9137a1e0c433cc3f133a4ee49d789c28f070c2c48b458981b216243c180be90bb0cf419f839524611dde19f87768c33186413d8686906f206c3a1c743017d206e142881290170a9440547d986760cfc7dc84491f751626008833f08261f622aec7e3050a15743be858910251f66215841501363eea2c4c0d9067a0cfc3ec80bf05d616244a747d981b20cf419f845d017e0bac2c489548efb26bc3eb89868b131adc263455d8fc6125419e833f0b1215744e089bd025a1adc4a889c90d5a389438282f918761e1c042882f144e18c4365455d8b12104c142833b067e206c231855d0efa1f6441b84491dc209f413d8f4b08763b3a41bcee704fa09ec7b1843b1da51f660068517067e1f642248ee7102206fc18081c9076e06e477f47d9801a145c19d8ee1102207240df83010fb23bea2aec4630826157406d8395106e20d419d833d067e415c2249064906f0cf419f8837089241947e5827d087648c241bc33b067a415c7e2827d0876482a41ac1e1102115761ca855c90370cf419f89cd0d6e25544ed82f9102715741ca877c8fdf0cec6de4783860a2722387c05d11de0cec19e8d550786270c1e5870e8efb0cec19f8f3108923cda3a4c3050e2604b405e8f7d09d602143f08a27100618c43e74743860a0bf4492458988ee0364265455d86760cf419f91cf0892) (ReplayFast.packedGroup 6 0x3f405f804b117e0c0c8fb437b86860044142894f063e0cfc19e86b71362128c06c84cd0e7a519424889b686870044142894f0b4a1c0418f833f067a1adc4d884a3043626d426282c70ade1f84401880728110b1e28d85090022192419f833d050a253c35b89b1094618dc163431f84361622142c21b0e1e1624387834300221b74431837b11f626c425184d50cba169438086ad0a361424324831f0c6e0b1c3638839105e1edc3f680c30b7a0a1440d437b8686004436e85a50e1e1c0428d85090c9218dc4da84af10c60b1c25786ad04360cf419a837b269203f445b91e486f7086c36388390fce4d9c05f4335895e0e341c983350f650b1e2848517067a48fc163839507263d6493381fb0b710d3e9a48c9e8697086c1bd87e486870d0c38784b50b4a18cc36e851b0a120044324821b06960d3c3f2434b896a1c0410d844710aa02fc156868306950d0e38784b50a361424008864904361f941a1870f0b4a18cc28d85090022192410d800d077a23ec1e887290bd90ef638785a50c66146c28480110c920dee267834f84360ef42f6434386760cfc3e582890e1e12d42d286330a3614240088649093e196c32b86590692211c1a184c504360cf491c821b0a12145c1bb839308ee204c932434386760cf491f921f06ee0dec1a183410f5e0d3a24fc70f096a146c28480110c92086c3f2833b067e1f2c38785a50a361424008864904361334262871b0aba12d438086ad063e179c24f899f0e861fb42e189f511e51d0e380882f069602fa24fc4b50c661c0418f849f133a030c3f885c30faa23bc417834b076d127e25a86ad067a0cfc1f6849f24621f541c9882f0d8d1c3e008870f13751c6e27583bd81f20ef2358c4950e361ac239ec03f28ca13aa387c34113291c0e25d84b713751b7606c821b001a0f44394821b07a2236c3e1465d8b4a004419d833f0cb6197436e46ff879e040a1a4c33b067e196c32e83488b4b00444dc8341132505ae0b5934a8a9714a406f854b263d15f61e983df13490a1619d833d050915be3858a1a808308c41e840118022146c284864b13c2249410d833f017e0acc1e88441008206fc17d809906364672008c21b0916004218ec2ff05661e7a008c011017e0bfc18188ac80830cfc4b04011817e146c284864b0ade0cfc00880412706086c2d2822711ee235c18e88fe8083004428d85090c9615bc2be85a5046201022d2c21b0a36142428b8511119222b418e88d08afb003428b833d067e1254221809913e21adc0dd8a0c808321ec10d889924860acc45040118e0e146c284864b0ade4a1410d8011067a0cfc2be86b70b46095c18a85a520520a8c199879b0e822d5c24a8c63008221aa2d2c21b123a21442598c628afb146c284864b067e15f424a85a50132110a2bec21b18c6275c48e89cd0afa0acc31a87cf10424a4a2b7c509250a086c006851707a2251c2dc856e8c77170c58046198456318a02ec33b00ba36f444245d5856e45422d1c4c10e3516262d483d08afb0cec19f865b0cba28c22aec4d709aa26f2275c21b067a25a2264c71907ce181a020c0d90a36142428b8511067a0cfc46484c900821ed426544c98a12145c2dc921b0f7912e610d848b837e0f4223bc33b067e24c43e5899c88c3086c1e8444786760cfc32d865d141d10f646d8478869326f43e5893a866b4ccc3f0421b8fc6086c19f8335088e0d24a2a886b08c210f421f8631010a24744ed830b08ee16944e6848b0e8220e43e780be89171dec05f4477888e086c1a4945508c2276c19a886b123a0c2c19f843f010a10f4318851b00220cf435b895504ae4cfc49f823f1c4a1e2c3bc87db054e2262230c3350022111c10d834928aa11844da43498436146c284833f0692192c21e444789c6333c23b8463066a217c3a1847708c6086c19f848b088e10f421f8631010a265424d812d0e0a5002223c44708ed122e096848b09721c4c05f448b88ee1174271821b067a0cfc21e89b10d6e122c4a786190baa0ae405f891528d224ca25cc47708c6086c28d8509067e194421f84c9097212cc4ca44c988ee118c4c444b9810a18c419e833f0d6e4e7424593df016a1a9499f85270e7a1d043c388390d9624944ac93f3128511de19a821b067a0cfc4328477135e10f421f8631010a245c25c89c1025a13244e484b30e0a0c2ca0089bd0d6e25449ef8c3b267e08fc49b44c988ee26bc66784b9867e086c21e851b0a1251543254477866a219410d851b0a120cf419f84130aba270427980bf28aa1bfc370812b138e122c4e48649137a0c1425c863316825002230c09b04360cfc937433588c20cd410d94550efa086ca2a885d0436515419a885888c30cd41a4c4610b110cd610d833f1051086e3f18477199e0cd410d833b09d626343eb89b5123a02fc1a480fd01f2241c2608a27127e276c48589cd0c62202c3ec863b06c209a4823434988ee13ac4c687e3066a0cec2648dbd13460d2448e821b017e21ac17e921b184615f403291d08afb07ec032870289d7132423b87e3066a118c05f84ef09d60f2c27a8c2289df243c158888889d7125405f8713025e13ac3f5879d121e51b44ca44c98fc611dc6678335043613242318991017e15f42778237111115f619d833d07960f5c1e1897e89df125448f87a70afa241c27744c988ee142428889d5131a)) (q (ReplayFast.packedGroup 6 0x447413488d483a713a424f80e1114e04ec09f84a311ea0f9c61781d2894713d424f84a311be12ac48f44f589d20384453813b027e30bc83044e9893e038c25180e111be50a407e946511ea13d42748fd489eb038c070942901fa519425588f4893f003407184a301c2229c46f851d0276142c28c8513027e0f2c277942901fa4f9447a812f079e239c6aa951d120230bc0f185a9095e443484188dd0382127a277c0e1185e0384453813b027e3d7a071c4a301c2229c09d813f01c6439427781c1170d13be09d813f0943128482944cd827604fc26684d509d73b7c0e2900889ab07040eb8ef8899b04ec09f93a08947038445388df05f62352071cc2f01c3237c09d813f01c2213409580e312021c1c18281fd03da00fc47881e3048e23720f6c13b027e07fc0fe85a1007e07b2071c0e11202213446a831501c6078c4784343a5ae1e5419840e181c2133447a83430945133625184ab895e2402251c4a311ba038446f849105ca240446a870709aa012c4718cdd11ce1684254883b140e1e74478879f16d623d224fc6ad27c111ee1ee8fd481c3127c46f8901099a2134095830511aa12ac3cd87930e821e1c07188f103c6237418a8e2501c211de042826d08ed038e46f812b09561e54401879b0f6e1d043cb877f09aa0c1409e80bd094e1aac25a932501c611ec47e826d07d6109ca9e88d9271e23b2070c8df060a04ac05d80e1007e4eea274c8d509ab237c09e82b3054a23f421388d8899b012c416449f893e23e225cc04b03f9127e480863111be147428588d50c96194417f849f11ea1c5ca2b884d025612ac3ca8803096a23c425e84f2896b129c3e7449f91be240446a82ff0c6204bc24f884d0946237435684ab0f2a200c25793128957237c17f8141027a207415182a5269e2362251c141027e0c3c393449f91be240446a82ff1a71124602593ba891704f484b44798d9207fa23bc141027613fc82a4461985e3d7a0f1c0d503c5112e285851d0ca1111e3908415237610ac7d8402d805a019a21ec00d00264f14490441d898604021e8c6d10da61b3a1e1d0b11fad0ef612482e2876f0b7c16d859d0e550ebe17d82ef154d0dee2fa85fd0c390d2e9aa861486931534295817f0ae50d060bf8da0867f198c2b1433da6ca53c41d7433b8e0e35341994335866a26fc22f89b2866b11a423189ac863f0c7c1ce832d871a452a18fd1470722455217cc00d0d6a1ae4a97428584d62e4210dc2f91811078e0a0813f0d760b8a05fc0bf05fe0bf452540bf98560c1450c406f9e120ea48a740418a7216c2006c21b001a0f42008c533068900360df800d0a1201042ec844a801b004433a821b00de236c0df8041001a145c05f83b7046a0a140dd901f22c644640f182c9226d0a1610d843c817f086c46d81bf001a145c0dc847880bb49ec64a4041866a017410d8041017d01761968335050a144496980bf067a1444969833b1b7a4d849d7805d127e0c7c498405d867e057402e433f91ee23a418fc3d3063d017602e833f11ed017602e831f06721e5c3ae836d031d0cfe02e8011067e268c72087690efe0a3c3e8433d80ba004419d892d1b7a4d844bf88e500a6170c0ae82130ed21dfc1478805130d0cb62888509132215fc1964335850a1444969889d10fe4d8443b8889067636f444685c30022086c19f953d275e224c5818898865f170c581431f80ba086c0b5c71302d50a16008805d0436003428b82b9267e109c051828507a206fc9b5939f00ae06ec16a8a96850b264400882b90676017410d85090a2215fc930405d8436122c02e8285017e4ebc1a0405d817e118402e88a50562249202ec0bf025e017418f821b06760cf418192c918c60f2c1e984ab096612641e188611332168c4cf4285817e0a1443982b111590a1614285090a2e0d242da832f0a12144418f857f26da017419d833524d90d2605f834191320ac448e433580ca20aa142c5090a2e0cd42da8284866b024c008432f817e017418f821b06760cf409792c907960f0c2be432d8676450a02ec0bf065e0cb418f801104360cfc02e8335110a54f49d783411126223444c863b10ed0d0619a936b0022109c11587fe866b017400885090a220cd440289f50afe0d0219ac33500ba004419f953d0683015c194831f0546004433a821b001a145c19d83d111b601bc6c59453037e1ec49d18223037639c48c382970a3d0cd6008833f2a7a0174197832d063e086c2b283d10462223444c87b107a6442a18fc4ef017d0b1e38284e8850b086c1e888db25d9004618f833500221c6450e401180220b1c1bd851b0a12192418f8335079613d4142833d067e0d2435b84c5071a0d021a4c955079e25321a0c33d067e48b420e923e866b0cd41de82c706820a1452683ed0fc6261a19ac335275e0c7a1a1c49528c90cd6163801106f61694142833f067a0cd435b82c70022146c284864912b218cc1a54335866a1fbc18f4335888e0d0c4cf85a50e160b1c10d89ab0c661aac19a434386ee0b1c2d28349017e0d0c48c4447939a0ddc4d1431f863e0b1c1a08990877b0cfc19e821b24550dee38184b50d6221ba18fc31f0a12145c1bd821b0bb90dee25c85b486870acc524431f8f0202fc11b851b0a12004432482c70b4a086c69a88a4858f00444dd801106860c7c1bd82c7275e218c10d878109d6) (ReplayFast.packedGroup 6 0x254c1e7894a81733bdc0e48eda813b0384115822d12e5021e11f88aa800f0384003809d0326021c0df813f185e02e487d409d813a001c0df80e1027604fc4a28227185e439205cc13f0276001c04380e1032640240ec85a121c9027604e8141027e0b6c0648007037e50a204ec087099a001a043c087000e06fc0a0813f06060c340e9872710b5021e0038141027e25ec04382e90602255c393886c810f001c070897b044e04fc451808702ba2504284940312ad021e00380e112f6089c245401585ce0052015c9410056214c41d879d1c4500ae4298927096a078c49c4015854a418a003c015000e021c4bd88b5128a00ac179890880574eec441837501c2082409e809d045a25cc6aa895f017200ac03290b7076242ea05cc0e1027604fc105817b2011027609d813f03fe220c28c813d0171021e003801501c204ec28c813d027e02741158087277607fc0258de1017344240b4838d2269021e070809d0456005428e81410276142c28c813d0a2604fc46988b1010e1c1c84b8def203243640ae820f02fa22bc1998ba90f262304a35865b016f109c468409d802a228c4388881277600fc383813b009621240958246810f08d445a4007802a001c04380bb013a02e405b813b0016146409f81ff22660e1c9d686c88177021c0038015116a234c42588b105da050409e80e110e20ddc0ae88af175223046e4813b0a16144c05d857f221102ee006851d001e142c28c85130e320f9c45d942b117a103ca8e88c307da476a043c01501c2021c6e488b511a621c445888c70e0e0bb4269812f25f21e6c3c980e10646050409e813f212e4364888815d041e083416088af28d6045432a88a8810f005404380b989223782043c007010e0276248885a810f001c043849110d9021e00380b70e0e02743ca8803010e4eec02584af10d102de070822b2776012c424409d828204f419992f9054613bc44b40878e0e001c00a813b027e021c69786cc810f04ec09f86ad0972215a003c01501c204c406c8de1013a07b4153812d021e02ec05c80b7128a22044a983e1045612cc3cb879b0f261e543bc87410ece200c07386db0d521a9c109821102ba05840af81a1124e1d8c3b084ab000e14041518905028e18e4043828681cf1c1c0708141027604fc28b86cb0b4218c4102803f01ce021423b412d802a03646f0809d03da0a9c09e81630f1a1e6c41c83e1128a25bc3568e250e0a04b425986cb08f2242495086351252109c4bb447984da24221f0c0e1027604fc383812b1c4608ac9dd81ff1102225c01f85a12891058e3a0801501b2378404e81ed054e04ec09f816312de4f5c75441638e820a9c0a0813b027e0f8471187951006058c4a984b31d52149c01f8085040a168469d863108ef241429284772055058e3a0816307c3038411593bb19e2225a0b1c4bb02c50a9e0708dc9116a22c446387071c461ab405d84b30f361e4c3ca87410f0e200c29383e11c4907b604e801501b2378407081ed1b9222d445887071c461ab43c98787054e4cba1f0c6cb04da22aa153c87101c20c8c0a0813d054e233c1bb815d041e22bc5d488c109ae196c3f6437781c2372424542a790e203846e4813d212e038409e815d084e22ba0f6d3af027604fc23c41639c461e544018707017604ec09f84a909fe058a04ec01501b237844698957013a02ec4bd88a301c208ac09d813f054e07b44ec42a7813a228c070897b04564ebc05d897b0276142c28c813f13be1c440b1803f0b6208120f6c71327ae058a04ec0bb092a07b44a0809d0962276204ec97b013a26a41f184f0813b04ac45180e10456318407080530b860c8c0a0813d27fe13ec3e2809d0f3a13d414d41ed92f6228c070822b027a53fa00ac015114614244a08141027e0b6c064886d01c205744bd822b027a425c17e8922802b050409f82db019200540f6885b05fe213a0f6c0e1028204fc16d80c9002a07b428482a702ba078c09d8305061622d44b584a70a2207f40f1896b01c204f41f094870a36431484f822d12e635541bb895e8a37142c28c89710b610f860f182bd027604f409f900121220f84864930d0ebe1d2c3ad4511860a22d409f813b1a5d0f86006851d0a161464289951c854f24a4182885283db220c1828848802b0384153801502ba07b443842a7828204fc16d80c905ba1a9428481e301c204ec49488af127221f4429822b0256129c2884015827a04ec7f98141214e04fc84682db01920b7435281e3057a00540f683e1054e09a485580b11f1107b60a0813f05b603240f18883112a2124383812b03d914467b684ff27c10f860a0813f05b60324427800d027a04fc0a082db0192046416e86ed0d4a078c070851d0a1614642898511218212ec85e851712d616c4265951d21720ddc4af83e12515145e115812b27c1144609e813b057a078c0a0813f05ba1a9416d80c9211a429c7f98d2f002b03846e488b510e2230c42582ab094e04ac7b6833b1a660054135853525de1d62284c141027a04fc16e82db0dd640da27fc5a1007e081227ac2a3066113be155934f1279038631780e089d34d3c43e44ab828204f49a744a3814a545a24fc5e92042394211ac2ed1161074e45a897b05ee2512071c51d0a1623aa070c4ef01c2229c0e988f90b4e237c11a85190a1616d40718141027650a407b8f9d204a))) (q (q (ReplayFast.packedGroup 6 0x169609186950165168e2318ef48b3309ac6bb45899c4209a46c6458780ca3a4a1cccead050236220a6c11d1aca34b41358d3c823b053471682691b35037626d84e101ba04741c8839d29a904766ae858681bb047437b86e70c120e4427084dd01ba0e0c1d380651a2104761c884e109ba03741c183a51d1e0e742fd8e7c81bb0e442c4859301ba0e7473e40dd8a1a146428a858908ee164c2fd83990b2a374c6fb8065092a136c08e84dd1a224ddc0e2808501ba04045278a04873316242fd839900ca1fea2c4c587074a0e44747458789ba138496f83a5074e3492257c4af0f4d127e15b8569093d027e636809e8afb1ce472f817f1af115de87f8a2a85db0bb49214575895e3f52296ccbf1b450016309852d0d82162c32088150ebe1dc4002456f8a761a541d9455d81c2050409d813d0aba15bc1058ff1216a09ac85244e9828204f4274456f828204ec09f90e7200e09ac879415382a6023a2aec141027644c480b826b221d129e2f880990ee902f625380bc879f26cc1e789968a933e7c7c6826b1ee9151e1b08f468a6b046ca8d45278a761942292cc0f18261174606403b8076167c0dc4521a0aa09b4815451f808a0c8a05ec0bd26861f1c533451b997e4a44a7745178a26142c2c0451185a60c52284c6e70dca056c39c812901460c8c6b481788a034b5435b44ff8de21b9434d44f98aee13e42ba44fb8ab254521ffc3ff0c46020a27ac2b3279a51b2006c00d1f5913be00694f889cf00342a444e5801a4ec226bc00d0edd134e0068b78899b0034aa044bf801a191225cc00d2a8d12d6006951c8967003435944ab801a5532254c00d2aa91246006861a89170034a894481801a198223cc00d2a5d11de00693c688e300349064461801a4662228c00d0c7910260068d0a880b0034a0a43ed801a305a1f0c00d28b10f4600693d8878f0034a0e43bd801a4ada1dcc00d26390e1e00693c4818b00340624379801a4d421bbc00d10890dd600692dc865f00349414323801a4a0218fc00d0b75004e006801285e7003429042c7860a299c9ee83d085870b0c0e08efc858740340e28ee4858318a42408410850f003494c859d0c890a16142808f827604f411c82870162023a143c13b027a08e40588f86850b04ec09e848502a602740708141050a057414381410276408c80a8587204d0a1e00c817f223621048b5428581c2050409d813d027e3fb485090932116428c00c861300d6522433b8285102a064c9564153810a02740a0813b050e32540bf80e39e4a405204ec13b027a00ac11c408f9eea05fc7cd402b8a161474003864b0192194420982a30c62038415c80b1013a023c0ae802b1206250449480e3127a358c49c81e309820c4c0259556813b0384115809d1251023e00382e5028204ec09e813f2116424c7f690a11f0e01ac00c852b04d2023c48489230e664a7438387710ea20ccc30b81530f2a0734765409d81c208ac046809d094636f49d7896712be25bc107895a857b0064142402b9252001c1728315057a00aa142c61305090a1e0a0813b027a0a1c801826921510a1e0a0813b027a0a047f7418588a233d205dc739000604a204fc7391b2606146ba4087810e06fc05d83cb000e14641438715013e03f4617929725aa0c7a153c6ed0c11052608d8148850f142c2898581010e06fc05d83cb185e1812123c141027a2f5211fc09d10e908d6172847084270f2c16142118a5652b20cbc01d032d083e231832e841b370400341ed819a0ef20e9c6290811068629b87848333033c7ab41699b9203820b1c3d30771058666a8ca682bf0a8ca4041478b9a554a098c599080904b60a08b8e822b118c31d410f85ce4e32081c12b06f1039e28e800f26560cf44c040bb810e027c03281bf185e02ea064c51d0a161a5432540bb827604fc05bd44f2039027e04381bf027604fc2304087810e02dc04f88d3000e0b94257891f116902de00585190096238c1c38d2b01760f9c25f80b68177146402588e3001633741c38007061e1684695849505ca02ec4ec891b12a625bc1588707078d02ee24a88e3000e0b94070891f128a25ec4af86ad02061c14366896b107213043f3896312b611a427340878a320f2c043809f00964c8caa78cdd006a0f2c05d8d851ba102ee2d0800705ca02dc4ec896f1342151c4e540b7800e1474007813b27ca4b6407180fb081e457c6938e9b19363a1a04fd3af118d021e043851d0a16146428983d91171021e0a0813d010e2ea427180d9000e0b9402580c90176337497c87130b421e5c3ca875d1006027c4a084af0951027e0708141027604f409f815d0556422c8498fed1de2063c0cc823f0e69021e1e580b7013e021caa780c9025e0f3c4d4892f122251a44cd408781c2050409e88af02ba021c849409f816e138c00382e501c2043c97c87970efe02ec46088af02ba027c15592a481770f2c05d8006816f138c1e5800705ca039c087812f25f21e6c3f380b701770c3caa780ba816f138c46988b1016e0b1c0f184991185039e073810f916a03261e5954f0191039e27183cb000e0b9497c87130f2a200c07384e5016e012caa78cdd0b4212a465540e7800e0b940708141027a186424a80e70096379c9e1810101620a6a073c4af11a502de0a0813d17522304463851d0a1614642898465016d03261e7895e8177) (ReplayFast.packedGroup 6 0x137c26d8cdb09c2334c00f82e501f203741e98fd51909044600c86e70de61a64088811d0287006475c82811b19047626d84df1bbd044600c811d003e08f437d81270bba13f40014019847a037406094af022200640a1816d0ade34840278425270e36246c6841f003614a41a287a10f461eac39186391afa4bac281826c82db04e400c816c8287006411e813902860dbc690856f02db4e1c6b94143833e00661308d2100320d8c1b79438803309840278d2102fe05b40a1811101ba0304a5780191d4e107c2d491dc803309840278d2102fe14ac212816d0222006406e80c1295e10ac1a291dd0f421ea43d187ab0eaa1c8c1a485710cea176413593950766140c975863b03ca345431c8d0e84d709840278d2102fe05b400f81391a0e14c40e58e291b9614fc31b42618b3208f20b6c64b003d044600f80dd0182533c11e81390d8a15bc69e401f847a007c0b6811104f6331a088c2b304d6007c0278d2102da05fc08881371cae098472d8e6308320dbc8ee81d91be10ace0b6801f04d60da413d82b286d30374060929b0d890ace0b6801d04d614fc00f804f1a4205fc2958425022204dc09c8e111cae098472d83b3083e0dbc33a8bf9068909b61d986750ae505b6088826b1b1a007c02781371b1234841b7852902da006c20c83450f421eac31c94d0803f09ac11e811104da15bc00f426d84d60374060826d0876104c2708cf5047a044409b81391a5a355c6a38d531a7a0d8400e8537068a1e843d5863919fa34c2136c26b0a7608f434a81110272161400f80b11a7909ae088826b1b36399c13d82651ac909ae13581111af60a04130426b822209f413f8d2d04cb02c411e413781ba03041f594af299218ca088c111026e4e1c6e683a91d9104de08884e1270e055c6e68d290a0a3b2496a85e682234c1c09a827f04da34340888dcf026e4c1c09a827f04d6137426f864504ca3754983813504fe395c21086111a42055c281854b25d6393a136d307026a09fc6e683a91cc509ae26e84e10b1616342d38e6284cb04e4708827f1a7908f607c823d1c9a0994718827d04fe09b2132c0f909ba1384132826b1aee4c2c68483a91c9235641ca8e3684d703e411e8e4d09ba037406084db050252a46a042658a0a037406082650a820acc07e80f909ba13841c187b884cb03e411e8e4d01ba03046bb82811a8203ec159423d81f204e470681230de613742708623047a013c0ad829f04aa002413285050a7e0e2c72483931c6d099637386f31d1508f609180b30a7603e409c8e0d0c4603743ef80c0827303e409c826704ca098c135823d04db35dc983813484d735946cd8473072d08f69c380b11a5905b606e80c109b6137409a86c526ee10ec6ad8cf6827308f4135826d0272007c9c38e66827309ac69f826b04d2021411e80dd018218f46908139029a52bc02785891b121064a6883690ca904e6135863d1a421094136806b02721bdc0939387205e055c9ab928f1bc6140c6948e0b2a72009c00d92eb1b8a39ec1058183004205b231ed307010a08f431e464b81ba030426d84dd01fa132a135c23d01f209841358d410d8a0df431ec14d0b331a5429d91450c950df698386c484d703e41be826b01624c1c6bb4473a60e366a135c26b01ba0304a6780f928f90df606e80c1299e03e41cb80b10b323932159c0dd26120302130cd4501f202c4718425ba1022bd207cc0f9260e0a8c09180f9072e02ca07cc25b054603e415882b50de61b9c34e865909b6137c6488c9908c631ea07cc25b0c7a037406082611b3603e41be94c91b120a8c37384df0de6196434e84490cf62baa130c25b0c7a098403a80dd0182532407c84df04ee09bc75694751cce03ec32c84490136104c29b801d06c20d143d287d308e60acc55b426184c2195c716425b85461bcc091825b053a188c06e80c10c9e10ec059425b8546048c12d80b281f303e415181230165193e37386f30c9a149c350463d8c7a366c13c8d2c8c7b09d413b8d6481f30a8c379812302b60a7c12d865905461bcc091815b053e096c13080dd0182532407c863d1b12366c20b867b09c233d46be83610c721eb498d463d81ba030413b826f1c5a399c03a93ed01f60b246f1864f0136104c8ee83610c7a39ea327c1c11c1503e615186f30246056c14f825b04c2037406094c9010a34849bb867f0cba09dc6948ead1c5a03e403a809b04aa104c28792eb06de346c3278e7a8cbb348433f80dd0182532415186f30246056c14f8d891b3635cc20b807504aa143c975836f1a3635f4327c7f92635096e15180dd018249d4a67864f1ae6096c6bd46599d7209dc6c6465784ee35ca130c26104ba366a32ac4490c721f2467c41ab83560c52328cd69002519260ad804f0a761a549a94645a60e0e5a320c42517dd18f626f84e12ab517360bd8dfa8ae717342b9463b9d5639e431cc449256518de2ca81f10b6512665928b2709322cb2319c4dd09be05346ea83991aa518a60bd8df28c2f184430986171b11186e26f84dd1c2e375473f461989be13747148dd51d55185e7638d728c2b09b474f45ed86ae158a2bbc577148917a67338dbb1c21179e1c98e908bbb34842e6c18302fe35ba2dec2b718b516ee26d84df06962b8a2dad3771a2916c62338cda8b5334646c681d71bfd13d609784650cb613d22d3cd591ca5)) (q (ReplayFast.packedGroup 6 0xe6605280b286fb414c6b0826922fe0a441be43978a6e19f21bed2fb23ae4b4c2af850f02e2414c9c491ff1cc209a413a917f2342209412992bd142211648f780cd23ee1124036821703fe43ec89e81c103122992008c4330fba4bfc00840eb827203ac036423d86520c9c11e873886f70514811436986d2106c2178fdc86d33f6c7f3428d80c6028c15c933f00da1144053828d080a035e01b80d686a30a04a7d40ab8ce202aca50911f00260f84068806c868b4f241ac42ad954a2a2419b82ad1519000600084fa868700041bd428780020a1a159c0011a09031e00080c6852f00042c7428d80020a5a141c0011aa109b6000955e84b70004141424580020a32053c001014d090e000845a831700042914183800218920a6c0010c39050e0009534827300046d3413780024aaa09ac0011b2104a60008626824f0004a16412380020ef208ec0012861044600093308207000442140f980024ba206fc0012531037600092a8818300049614071800201c2048c0010df901b6000812880d3096c571405182560bf41a18102809f000431290fc803f120434e4003958629dc5658aa90dfe2b22000c00307420002001c01f0006013c6798e2b1a31013e00f8001263201b406e80c109ba136c2098d5a800700041e5800301ba0304034931900a214dc00e80912992037c69094cb06fa2714a23804f03161e943f980b11c7e3934a46863e81bf00042708cf501be0d7c1b58e7081bf138467a80dd01824c6402880912992007400186f7138a511c3d0877101be39bc0888dab027a4e249d58289048a03e4709411189c233d431440df80a20074a2387a10ee21eac06e80c126320244a6480df1cfe04446d686391d05044606e80c129924c6473f80030dee04f49c493ab0512091470b80f980ea194206fc38d0001024600f800100db0e346a54051803e01b409a805080db4c1c02840698002137427080691a4a35641c68d1080d30e7c000401f81be01a4036841f003e006c000800301ba03041cf83a1071a3a3c688933d2612014406c8091288d01a607c800101ba03041cf838d01be01a4a578e7e81f3000407c838d01be186c00f801881f314cc00f813881bf00041d0839f1aba4c64692406989ba13847648d591d210146000838d073e13742708d971ab2360200fc00109be13841af836b06ae39c2000c0011d2e019468c94b900023a5c0328d191aba0ea475a400180021bcc37380dd018201441b083450892037c00f94af01f201a434e82a32992000c37b81270d02060c54782b317fa1e9c1158223172d01a606e80c1295e047400184df09ba160c8a285fb082201a49a2852f0a663b2207cc0dd0182007ca57811d2992019400184db19e6359409b80170c264b442328c12803f000c26d84df0246354c08880dd01821b9c379801f087603e4058869c81f3000c26d80f88247048c26d84df010a050c2d280b30c924e1c6ef8db10b9a36220a1c42b010a110400f40df80a20d142248e9300a20d8406e80c1295e53247638ea31c3200646a740018002019406e80c101be53243628d210a5201441b0814281bf000402883450892161a000c051068a112406e80c100021b149bb94c91a2900060288361068a1124121826d06d2348400180df0f4a1fcc1a880011d8e0e5c6cd867702990e5e02880df0f521d541b080031022537441a87370396382c02880df0f461c8c3d287f30a520d142248361000619dca4486410bd218646e585d928310006690805101be1e943e987a90eaa006c1b083450892090c1b4852900063ab46c4867727fa190ca6d860f0e6e11d4211800086d3348406e80c1295e013c1be8d88848734840288345089204d421580df0f521cec9c381350856006c69080030dce1bcc34c83691d5a3b1c1218e2c86d3000c6d7435181ba030468a94af1d8e34a4a448d0680a301447618e6d00ca343a028c3511d8634841b78051007e09b41be83691af90df6001817f13890da669080030dce1bcc9c386991b5e39ea1a8c4e119ea39b42708cf500ca343c26d83e90bf60ea473c434586c2000c26f8c0e85671b9c379815b2712013c34c426d81ba030408e8415085652bc2da426b81b6078439742658a1e141c2bf426198261194607423d989e05745e1419f88ca2efc0ae8c4c8307000c26d8c1282db118c66f414d8c2e4ff20a1c00301ba0304a628e93295e3b1c75180191c3104e600194c4826f137c26e86be823b0374060842b0852359420a94c91d590446209852481f3304c010c465066d007e0018c0c803314cc95d40038032008400f86f7024e4c1c817815700064a3ca9b4019803e008400c93571abe340c1d48e06803303e40ad81270dee088c0108019003e1b9c26d84df0de64c1c8178d5f1a421a6408886030306082c5418a85150229f42ef84651d6904460108645003204e437384df0de613746ec8dcb1baa4c1c2208d210d32060c2dd40f98042191400c813909be137407c8e2d1baa4d0207cc0210c8a10cc1be4021847a044401080b11aad008608e8111026e006411e84e104ca05343198d651a5a1b1420b8cf519fa351c69880210a9e110407c801d06a2511a08ec23d016204446ab801909c218cc362844919ea351a088c1370032138404283990286044467a8441023a112473d82811af9047600c81370732106426f8cad01f3) (q (ReplayFast.packedGroup 6 0x15841ad94ef06ea4b0494543b786da0fc2108c1d903aa070400e90fb00a6075c79f8219042e47fc2958189005e0ca42458123023a3f048f7818d883e27141be8275234100760df818d0b2a206400e806504210ebe29f85b88423014c2e693610b9a014c2e58609031a00745f381bf042e17741084391a3460a047d741c7a7de071a108c02f000e004c0668508803b014c2e69361031a16540df88190039070e2fc85390b2a155c179812927124cfc2c0401d8b9a06342ca81d703aa014c0df8f3d07224a54798852b031217642dc853f003a0d8c10894b31e3e1ff43aa87e903860a4478c439183aa075c79a8053031a0234a13860b071a3cca108c01d031217642dc853f1e8219e410893f909f10d360c68053043200bc1948007037e122c19182b284f3015c969848b019a108a0e3d1e9072247620e1c5070a7e3d0478c82810ca63b320c6c053273e014c0df91ab0ed64e8a029c1c703ba0ebc0c6827900a649a40df81c320261cac286850525e236541a641c7831a0ebc934827900a606fc6bc9053038e0edc80443af9fa609e40c685fb0b6a386c4fd83af0386161a1d7c18d0b6a386c13c8fd30bf60ebc4fd4279831a09e493485e70386077480981bf0e561434978803b210a019493e93c920e2525c1ac836720bd179e0c6827924d206fc82981c720121cac28692f100764144032927d2792412ca4b83590bcb0d9c82345df8386077480942798b6a386c03289fb031a177c0e182792021177e2da8e1b00ca27ec0c6827920a11776281850d1d49175682483b1208d0c361868c7c8b6b06fc0c684eb284200dc01993e309aa014a275c4eb0386076c76c44d5815e01b2195d05103b63baa0c6c053037e07540e081d903ae06342da81d5031a135470d81c106563f4a26ac1d5037e1354a1080330ba916d687d8e611e7e0ede978872b0a1a14141a6c59d01f216020c6c18d00ca07541a6418d831a07640ea81bf076e00ec70d92f10e5647b48ff860527921434a4b836706b2475a1dbc1c103aa27ec87c827986da4bd20c6c1d703b207540df84d51e7e5084019806680a706fc0c6803b00a60edc82485b50bba4bc4395806527921434825835904f2411a2eec18d037e0edc0298edf0076537a1dbc1d9037e063401d80530b6a0edc70d92f10e5601948f193c90a1a47b41ac91d704f30ec413c43b783ae07640c68053037e3cfca108033076e17560868fd2876f014c1a6c1d71e7a023497a83631e6109e6a428ab2836b09e482a41798e5600bc2868179036906360298fd3031a40240e39053069a17ec82583afa5ea0d7c0469046869b014c0e28edf20a24bd41b691c2831b3f4c02981c103b243ec0c6832b8bf627ec97a835f011a43d20c6c0530382135487c92f506da019487b4053838607541db81dd20263f4c2ea80531fa6076c0e181d5076e3b641a6832b202206340328715000e06fca96800d0c1213fc98783af1519014e7e981c303aa0edc0ee901300a640442eac5fb201a161e046900b06be4bd2029c34d031a014a1dbc007076e16547e985871a2614e42dd4587876e165470d834d03b6075499485871a2517360df85b68b77348c34f853f0901161e29c853f1dd619e477743b7837e00ec0ee834d065607544158d950b764bc4395859d0b0e3f4c53a8d550e2a4ebc559809102864d343328a9b156e083c97a4179800e004c0bc80cd04920eda2ddc181288a4eac800458780a60d362c381d5038607740ed90072086386c76e40539fa60ab402985e5069a0f9c6ef8065231e46021a6cf5d0cde1b8c0df81071fa654b42c0860882c701d40094053837e3f4c02981750a0614342ab8ea480a74ca4029834d14e9014e7e983e7269a4bd465f8dbd055a4ca41138ab30b86014c981870b08de196c0b145b58b0e061c0c0818d1fe64eac8284587a07607040ec81d721d2468470d8f1e81c7161c07145a98b7e36622d3c27504f2409a2d2c32301651666a0984e08b1f407478581e12269163609280668b171b8c37886068b13080416782068b0f0a045d1445388a6161a1b2d12306ca44aa2c3d43d225d09861308336803f12fc00f4585a25640fc0bd90ae8ae740f4893817b215913f65899152858706040c38ff6816f2c7c05b41cba77a00fc161901d03964372200c12904a90f561ea8a4687bf13f41ef83d508010f7e27e8c2107be307a2a7c427084616042a9825a831f0aac0ae818e8a972e0c5b48b71162a2e2c1078b3a89a7134c58e44b38966013a299c32505f20242297d01f1f3209a488c42618a5e0982298cb2d13ee2c6c59385d514ad14be237846718590b4e169806c8a5311440274525864a0c52291d1ad050209a48cb44f596ce2da45b08b4b09ea2d8a290c521224209ec7c7452184de097488844fd982a302c1eb8c1289f7019c6f3808307c113865c08b6716c211945b144df81a21376066801289b720f459f846f1411134e5938463164511d66528365197111ce9d58e4326a5116e06584d288b333bc9364449a4520e7c1c6914e885f0f9494b4425880a01b402a805f07a20402211c327014601b2210c00901a64a9c249441b9b6e0b7220cc05700d90ce653885211ef5063e0c794e106710fde20c841b1596554c1fb441b87be0f54aa98ad488332b3457983d32aa62b5a20bc4ab17ed0ef60d780d127d24a3a1d9c539101d) (ReplayFast.packedGroup 6 0x6e406685cb09150c0e031806507ce161c7af8303064a0b3c03680af08461fdc93b8453154a0982181c06502ce161a17bc30318fa0bdc62f430386060ba4634421180be36f46aa835b06ea4b020bcc21102f1072600e8dc7039235b2255c05f1b7a3554255831f1acd0c2617d8307061228d2309c01d037e4a7c1ac926c8b1f00742c740b9803a184c05c81e1039e401205cc01d0171186e00e861b03c2408c1b8901e8c373c441b88f0c8c330db48b044ab9b7a35546b38593095508960df93e30449184e00e93a08b0f007441590191e0e079489e44b18b2216e222ad45f1a4508c650b84b11825089600e8dc7284a3402111c3a1071a3c220a5c01d0295063614e810d0dc61bc493f410d8a120a72083c509277d01ee0948586803b01ec0df801d020e18647e94107821a015c194823100f606fc9729061020e0074112818d0446155c969828d00cd043600e8fd2820f00742c1807a803b08c403d810700ae043403d810726c2155c9cf862f06520074721828d25a5007603d810726c2155c9cf8057065200740df8b472a52106428081c1806e06ea083c23100f600740df81070a7217ec9e19285011a0edc0e092f4844f0fec22a4107846201ec0df81070af64ebc9a692f5250a0234251822708c649da083c23100f600740df81072a52451430985ff25ca018c83082a7036e0b3c1928091026a1fdc21186728c2708c403d81bf00ce4b943094617837e185a30cd1ab29d914d69a99450846306fc00e807b25ca05a429a831a844f089c1188ce68a6b011407e80f70a6a0c8c212422794fa089c55b46178a7254a42dc4613a8ba41820c1c14d03061102307c2cf0fee19ca259c4b30121177637886e50d3913362668029023915562aa952a81830c9404880c10bb912261af905a838307041af81ca80f7122403d860f24fa3f4a029c32300a5184602f8405008a029a307c07b1fa6122403293af037e4e04244807b1c360234674448980f64bd4a6c808d09110edea1083b727c6015403645e989021a622f3c36d238100f62dc8c410b2600f21bac045185e0dd220dc2970b650a9e2ce82a6863f00c425c831f023a115a0ebc0790801071635d948e838307140e081d71df50ee62a1869e869714fc8b685b28453062c026422581c208a4112889a85a3053498042a785a206da125d29f06b1087637082a680d30d2c03442178646040e030806c80f7085c10480e1003a06fc9d18fd70dca1bb403d810307720c4c125841a842f087410b936088630c6c2028422842f085c00e81bf0a020c4a085cddf15622b440858aca84832ac4a118aca843b0824070801d037e015c1208501293208742188423080a0c4210ec1bf00ae0ca400e821d044646dc20c85e5815e514a218c08d037e4d7c2444241837e0824070801d005e10c412080128863082407080f106c5071677081c520150da621883688bbf0da421993468bbb1ad41794547992a0dbc291d1ad0a463fa483f44898912174c0eb836f0a8d174e1b7836120b9173e5ff8c2b0aea30922e6c11d265516d61ca8fd08b3f3b541c98ed08b0f060c041400180020d62284c66f0cd60bca280c20901c20ca40d782cf014d13e610480e10ba6173c25f86c289d7285c60c8c151c76302a250c68d0d260242244cf4503ae231220fc11d08850fc61678310876f0b3c1d8c03729990df6167806c86cf0cf4606401da9b200721b1c3290646106210cc21906c6480433d91f486c719e433f91f8869b1ba437c860286570d841b791d4856749bc8f984311f790a66a7591eb06c6474214accb118d628e210cd1a3233e19dc8ce41dda1d60e3487641db8c163d320ecc55f052907560ad873902520a6414b82f2814f0c8c0364053819a01b200ec1d500ca014c0539397069a00740df805726c2088c03d85d319de15fca4c81d90bca41420ecc01d056606fc053805300ae088c03d93610ba60754195802f0afe4fc49cb86ed03b233bc1a681dd03b6417c1d8906a814f0acc19580530432075401781bf014e1814721855704f254a40dd40a783aa014c159832b005e0864245821729320d9c9c485830572029a1b3c2b30656014c10b81d5069a00bc00e8329000e06fc1db81dd20a20d9c1be9046876f0ca4842836720be0df623e94ef06ea4b04948434d8566007482581dd20e10ace02981bf069a4d84159434d869a0752186c37d061a28aa1bec303060229121a4cabf08ca2ada0ecc59f07160764244859f264e07645b782de865700742ef84a08567015c1a442118b9635a42458329000e2f9c15980cd065e01e49c482df0dc218220edcc21061233620ecc02f0b3e4c9c280838a83ab007402981d904224a540ea8ee124d217ec19583632a123b7a0eac01d03b208440ed83e503aa13aa1a4c7910445084600e85cd24d1077ea77837e83b34bcc02941d58c16537a00ec053037e077c02b801d26c2088c0c6c07b116500760ec81d5003a075c79f818d00ca47b4046835f23ad063602981d903aa070400e90fb03ae3cfc29b821900ae00bc194848b024604747e091ef031a107c0c3837d2341077e0ec81d5003a075c79f8053041206fc8ff818904224e5c86080570446041c33a81df0eae1fd41db834883bf077c67791d68423075400e81d923fe070487d81d71e7e00bc0298329037e085c10c821100ca001c8f6836723ae))))) (q (q (q (ReplayFast.packedGroup 6 0x11a42358b66856f0ac415b83368a5b28041828b8289eb2da418289fc89570bfc17e8a0a881b13d458e43338e1a0cca204c531066d02ae19380aa8717047420741b3836636e21c4c4230072004a190cb2f16b20aac59c43039696297c5838b63031e2cc20e4c1c91aa90086593802116450bde37a815119ea16620e4c389007202bc5fa41c396be2dec2378b7683732da45a58b6316c22dd45af41938d1e14ca018cb0f16da170c01841798a5a2ea2018cb8b16aa2c3c5348b7d166a2d0c383815d0641003601894d70019014e0298012801b003400381b90326070c0bc81c906060bdc6de939f275600c42f985390bf600740df929f0b724d6c2c880f9275e0e2a181c05f0819070e0dc80310bf6003400e8ded05ee36f4a4f81c285ef00c429c81b9001a001c2558cf4838744d41c69132832705e40c981c9037200c4032821d001a06fc94f8b4505ee08443094193837205e4006801d28824e7c032821d226a0db4204801d21b206fc8848a7703262d145544179837201940068031037e386c0bc9360837300c400680b90b2a089400381bf037217ec29c81c2837318f4018800d0172089400e83030372450ca844303801a163c31e861b2a1106e603183e5006216540df929503720d5a0e1c5f90be6070c9b08dfd062e0c0a31ec00d003a3c1c05c863d0b1e0f94305863f872a44ca31ec01d07423c1a31dc17502e2143c088842301a612a400980cd0d7904160038405020918e617a8a14881b0c3417b851f024d0c06206833c85d30ba41808a128c6f164c258954b00da02bc34f40d381a6034435e45c1864e0cbc009806d00fa0a82258c4a92aa10f36142888e86a74f0c27d432d8c4613ea176c32d22a9085e63e8c831892324c1078bb8807b0d4c6de400d806206fc617803d001a085c01f83cc858b32c465b857518e1052e5558adf156a0bb4572403d829606fc01882c5001a08946178063026201b405783230d3e14fc01e400d858a052c0df8031198230bc38a800c88e3111422080f50906132a006c2bf26e600321e6cbdb0051085e10b831a829f2a845408ae715aa0f340a74409806206fc94f8174876f483c4b2431986d60dbc74e4243848654ac17942278cda158a054c0a9044d0a0e26585c10989092e66b8ee283c3172ca6141cb88e2004c08e840882970b14018801d037e052c032805f281a108c617929f25a6072c37c85c908b213543fb861104724ebc2ad810a8397052c02f81bf00ca50342118031253e4b4c16282e5003a1824374871900da135410881e10472450ca21861c829700c400e81bf029617142e585f52786019c1db80350395052e0df803102964f0c6f38225003a019c20c88e300aa0edc5fd81ca829700c411282c5003a06fc1f283e70bfa018c12584b10a06141c285853f22860c6421892d326c20a0c0a58c971bbe08e405880af088a01b42288816863320343fb811d0632004a258c1bf0062089403183e7003a16e46178c410b2611840368451080a132c6954317890214ca162c317058a00c401f85790be617e429c85fb003a06fc25885b90286164c04993891aaa2f6c1ac802901f20e2c30b9443071a406c84c817d2249185e80e91531f2e449c1aa90d287170e2c1d183d9079a2b521d1d13f06c2454a1c5c35506d625d41b24355a03a426c0be9126862f00c42fd8539003a06fc2dc8c410b26072e11181ca858b185c01842ad864a01b213cd38926c1029e55282ac8063029c018860483c302941aa41cf80e2047422041b9837200dc3fb41cda4f2207c0e781e1202504c620280fd89be0c5a05bc03909520e2a018c03113de0732018c0fd037e4b9400e90251b7a04c405b80310db2073205bc0fd014e09e472181bf02624b9400e81cd25e2406c1c780b681fb04c407e8031039a172436c41cd84f2029c16240fd839a03f41d18dbd04f21c5409880a7003a181c1c68b73229d0e8e07e80a7003a45620e6cd5519e903f60e682790e2a06fc09892e5014e181c72192f1003a06fc05b90e507460e3c87090db01fa4b022a9c0af045109e613c8131037e4b942a9801d014e145c3088633809a00c42244279aa5206fc098802f0e561abc2e593610aae09e2314c4d708f2189e0a6869c8bcb0c8c0098071016512261b584888263029c0df93c325ca3d7c2c385e50e2a390c09886068bcb06fc05392e51ebe16349e18de708320c0ea94945d00cd029e03280a6854f2ac40b58aca814f17941538303014e199c38a81bf1ebe4a142a186988bcb0a9c1818715037e53642f2802f26f62f2430145e58b0e0a9c18180a70e2a06fc9bd86030b8a40d499f42a7860615ec1538065037e4a147af42a7814e0c0c38a85f7028615ec2bc8327027e16741798129267d029e03280a7054e1792312c3a925cd17961818715037e0564167c6c30c050a9e0df92e5014f029c7af4167951e2ac41528a9c814f04fc1818715037e139c2c392d326c2029c30185e50261029e1818715027e139c0df8587054e079403185f70af602442408167059e06cc053460f958e2b1422e8aca854f50449ed82a683cb00746808e0503ca35b2156c2ad066e0adc5f24283854e024430781b7050614540528672842f011407882168c3b156c5588ad10aea2b2a2a9c01d1b8e38140e68d6c88a70b0422043758aa619ca181c1bf02aa0c0a0ddc0370376) (ReplayFast.packedGroup 6 0xa8c018800d0bb2036420280ff020201b417284950dea1be439c946f02a20d347ea86990b5a38d4a4580292a7a020c00b835700260cfc01284bf00861cb43b680a92286174c0bd823a8153138c162845d18e5000e018843d043a0a1c302800917f616bc38a860906f2066437c800102ae171c2d680a1044e088415f84e301620edc34c84bf0c42188c2628083084a0334527800305da53a41c68f2c811716b42d784810e2a024434c814d264211dc35e941b0bd900c6018800d293a00c40068a5d01161c4c0eb860d064e00340188a5d025e21c438a8427267e297c0ea83e514c253bc2518a65022a02a452a41d58222172c0b7871f24fe07520ebc031001a29740458a59054a295a045c031001a5274006803114be29bc0eb8a6d14ba022c2b281e114ad022e0ec8031001a18142d081d701150a1e30280591aaa172447185930c12550c96786e909dd089e11087bf0c11084610583f4841b018c036411182b61ce40ba93ab043a04420ecc3e70062003452b8a6f14ba29a417f81d883c318d423786850639022e52b8a6f14ba29b452f808b03c229a2045c12f08de022a0f0c71926ba170a0ebc031001a1c549d78a6914ae29bc52e82ff03b2075c2bd800d006229a453781d90b72493c2ba41d9879615d20ebc00d00621c5430482150b92116452f40e3810a038a0ddc4ab219a2d6a045c2ff0115050e5a3841902e9037ea8c858c807b0d8465240318062037c01e93ab2a524e249cf80570376108a043c2b5056e2d6201ec143014600f4018946f027a021c9cf8057083200dc2f2408781be003401881e107de51bc04381431b461384051803d016604f40ba85030a1a041c03a83e10026108c31d83890316379c2fe87ba828700c40f083ef28de021c06f803d001a4b4c190855f0b32163c89540df80620784a37871501be15e49d59389168e4e7c20c81430b3a06ea06fc715006251bc09e86090c064a7c969817501530a349cf403d806202bc05482b9015e00c4a3780df275654a401e40df806202bc054815505224ebc0ec80b128de04f400680870b32037c032806300da114421884050812132c2918ced23e645b41d791f707563ce206fc00d00624ebc0ec946f010e504c1db840c810f53bc2b08086815351bc96981710a1a00f69cf81bb083100c60069361006200f497291450a2e02a437885c7042a17244f785f706f214ec0eb8f5d0366037a0ebc00d01622c149d781b31666138480f8f9922ca0a0440840a9806200f4a9480a910321322098cde902f635d2054c03d006204c40dc8cf525ca00342c285990dea00f40188131037233d428b800d0386138405480a50aaa20341f0801301664d6c21b806d031600e47a94169859a094a098c00d006200f40dc82f719ea02bca94851725ca4d840eb820d081a05a403280630bf604c2106c00d03720bdc05795290a2e1554582935b0b160194031813082d306cc27e816907a64a220ebc00d006200f40dc8cf509c2368c15d41b98a2e01646aa8dbd07ca238c6b3935d0dc61ba418f403d8062003401e86f10b8e08542e489ef03722c141ed93af09c106e69b0800d1eba450c06f403d80624d8400683ef007a14cc11c83e527024a14a2f87251eba166406f832124c100f6018803d07de003437a86e9069a054430484e107ca4a7c582403d815e0fbc018800d007a04ec9c092850c0a0424a2f927d0a0a1c940318599026301b42288a790f7500f61f78031001a12140e184e1007a04c45828671057504c624280af0a2619b41138457011a0fec1f0801300da0344098840509b6442201ec03d010f238c108810880634d8400693af084e00c42e285c7042a27bc04385650bee0c0c0d9c3a306d60d7c8a04087810e13fc0ac8238810f128c10a86ed0546055410686c3090a12fc2699143037100c69d7800d05f215e4972835507ca0d6425180870061037e5988b0702662d2a043c739064a0c4c0a884d3169236fc6bc4031884e00349d7936106aa0f9417c857906b2128c2a585fb00c601941e592e50062110c0d9808700da114420289710965021e2bc857b0e2a075c19180872052053406f85270b360a1c23041b396362c9c58b82ab080612ba043c087062606cc2be44b39ea60e1601c8384888703844578133116900c6213800d275e4d841aa83e505f215e41ac84a30a9615ec03180650e2a1a3c34a80af0162049c0368007092212a406084b312e2110c1518031067a280c58589ff21790d5638a86070a6200fc17c92e50af64ebc00688190b72493c2c882c3016200a407c42c38ae60b0c1aa45318e2a181c29882f88afb15ec38a80870626083418b45318af2238c033835909464f0c2c692e5084e4ebc38a800d185e206492783e1052e1a2c34780b309fa025409684d3063640a217cc427275e1c5400686090c060f940319381253e0d6411c84a30a6202bc269812705f20c945a4857c85f31c5430480650c064e0411c80b1185e018c057812709224a7c1f28359094600349d784270a62134c1518cc10c6e11442948971087e4c840dc833d22862c647964169969a08ac584408786260c6c17c8169010d16164ba8584824f0c6c09383128b870034304821508b116e66aa8d83252d14ce29986048b1f1a8c9a991c103124d7c81f4533a70208e2298d2d3270212120e1c1c30a622d8c2368b888a63)) (q (ReplayFast.packedGroup 6 0x508c24a83cb1199008e55f8a9b154e2b040118a8c8327373408a80030062064c18a800703fa065c0b8946f00ae053a0cbc031062a07f49b08239295604bc02a8037233a38bc3fb8dde832737340188115000617640c9813d02e210149cf81a506c5064e11c80bb030644ac79491c1207e42bc046852b29ba15343a6872324c215c20c1cddf03b20294a05414f834a1792024cc47009232ea069d12b011a4982000c08d06ae0d646f487f70a1e000406985e4822b000c22a80310b5a1c5400194531a4616ec3048665027a04ec07083e50472225c443887d11160326107889081772a8457b8a9315ea008c556408b829e2b2a021cccd1826332c31a82c6804b33b4005cfbd209a09a48bd400380164c1c001800b0086009400b806513d6017c0188047016202bc10b95190d2a15ec0e580f8802f00c498382068007002c021802527124d8405880af275e000c01885af0bf610f40048017007e012c02f933d042e00a426684ef0d2a54fc19e844109960bac400807b95be2f4c11581b2802f002c02180310bf610f42fc85f30b5a02c4057807b002d010e9d7851701921c540c1402580164c1c05880310086009401f804700be00a4029831480932b7c1158bd2804b010c00580250bee17fc15d8193062900964718025001600c498381db0401010e012800b260e4e249b080af275e000c018804b061e101415d88e304021e3c38a8cf52922181c031806d02a208f41b08e77072639a2012c00b275e17e401281990a2d00ae23a8260804b002c2fc803103f617ec05880af0be610f403d85ad002f11e415d400b801649f4005801700064cf40188047000e0c8c025803f275e019402f80b100260a1c0148601293e014c265883d038d005e01881fb24f9002e9d780030062238c0058017004a00ac302834d0406182c057806308a2178a015c0030016005c01280af008617d4001800b002e4ebc01580490575010e9d78031005616b40058de700ce087421e8419006a3ac402183b7011a34aa024c0af006216bc2d687150902182404885e91b9a018c30f81fd00da114416c86bc804b00c406280b10091002e01888e3275e04f4005813b1316225c66e950d17f62d4c8a14017802e0094302834d011617149d780af00c601b422884b10bc5022e30187150575009600b80250575010e63b8bc3159608ac695402b82a208f41b783611c06023473a4025806216bc62085ad0e2a17a418a80250bea093c21e4025864a1c5430484a100c602bc169401785761c5400b8d5f0229005e01882bb061e4ebc00180170df217142e385cb0d8600ac25f80af016210143c7806d084a08040318e35065a4c8200bc8e3275e000c00b80e11316225ca86896f0456450a00bc03105761c5430185af18824e7c2d68609061e036447193af000600342f480af016205c420280630202022c05d8e3502a200a4a45953d0106005c1ab8013004a010c3988753047a450c0cb85d2847b08f456542eb999a28fc6098e7319610b1e6668a3f18ee12ec163402b8056225a167c64d07fe4c0210dc21b17e1072e37c81ca858b173c05f8bfe821f043c63242b5856a11bc5298a32856b28ec2328a42851b15dc18282eb18d108ee25480130996107a113cab117560574621422189c60f64a2142178062145c1c3804700be00fc0dc8cf527124d848a29529005213340298451101a525435e837501ba07fa0cfc46f033d07865e3815d18a506f601b81bc83b3121c562846b159d075e21f811d09a1030627181c902a211441c180c08393138c64b816d88d211bc0b6400380060aea060c4c50f81000e2718715000603040ccc69503071a3c01881830bf6019466e4183816202bc003851300620664303842f19ba1be44f78b0500be01b42388182833302c4003800f0a2600c42f981fb11c6163467a8b050122060c229844483071474007813b027a4cac073833d03660cd41e78b13111d030600382e50a261c5427182a3015e02c406083e500c60d64251814903061a6401588871116220c2d1889083071bd4346847100d9052628e8141001e04ec225932b01ce0cf402e891281831c5415f86090d3227bc01580a9876e221a001c0030d1e15e42bd86950e2a0a8c01880af01624e24983936102920f2c1f285f70bf601940318cf5160a0304a7b82e5062a1014080806d092a05447ea82170152110426092bd0306118c1b08ca51801060e62f8bfd18ea31cc5c98c42815302a4231846919090526001938926c24c1c05880af0af61a5438a8031087a00240a48607085e1be41bc81cb00be08041038e1d059213ec20385971e990526018843d0012000c9c49361260e02c405785790af61a5438a84e30b5a17cc23b831700f600fc02f804b03f600a426684d50c0204a40c1953d067a12c45d081c9149e05245699139217a05ec827407b8b1a379c03d4165942e2ff41828c188293066c276823502ca085a097c4ed145d000e38a80031b9a04569c382ce8007000c0318065016202bc38a8031022a04bc1008603069a4deca7b837d0f1d04be031806507ca1c5427180310b5a17d42d784810bd204bc0a484e3025e12fc21f819909460cfca37852883330d5c046941b070634aa0a4c5f5264235ac30f83430292123c1c18744825f132c267829308a212fc1ab946f0ac504560318065016202bc1f283cb0e2a) (q (ReplayFast.packedGroup 6 0x131c7a9401f802e000419380311bce4f0c00f85af08324eaca93401f80024f0c00b858b05420c9c2ab8de70285005e0a5801f00020c9c0188061008e05041978016803f052c0818715003e050427380010cce0c9c094937b02ea109a094c7150282139c01885f70af6024409482f30b3a3c520a5c031028200040818715003e181c302857b06f2093421e41038282000419380a30296040c0b78249041a0344009416f81460c9c106807d27a6055a081c14b0002028c00f83270062040c0a58065003e052c00080a3064e05bc018410380f6040c16582d503fd05be100814100c608342288037080a53ca0a5c001003e0504018843d001201f412483630846017c3028031260e54a49db40dd81ba3c4c1cf8f0a81bb0e841d4915880f708041648206803f0004018801f008e050419783270282017c00bc01700d9007e47180310b5e00040a085ad0a120c9c051801f0be617e42fd80dd031e33d40948de7087a04240b981d5059a1af415182b91abe15bc20c807501020b9418a848d0f960cf42208495029605bc64b8c47039201ea0b7c4fd167a065c03d8cb08297377c0a5401f800200c40a085ad003e0ae42dd401f8002028c01885af028216b42848327032605cc2fe85f50252024423b801f03323d740b7818305ae08320ccc031000216bc0c981730bfa05042d68509064e17d4051829104b608320b9c0a302820c9c6f3843d083200241248172832700040518327032617f42fa812901d208320c9c031272a000405185ad02820c9c6f3843d043a0424040824909260c541418424831f00c42d781410b5a142419385f30bf217ec09493c308ee155c14f4187991a0c2c5164183a56a1af4210817382ae52aa045c62d0e7e4ad200fcbfb1ab20024953401780fa0e1a001cae3153e2ad2000c00104f200c400b80470116000437c801f0005022e045801700ca181c3748031002e000400f80470007000c097c517025d022e00f80a70115032603e806c8117000c0008017003e03240b9803103f6001c2fc85fb0b5e16b40238347082e377c0458221236905ce2fc85fb26b9032600f80a70006005c01881f903f6001c023805f0262179200fc00104f21c5400f80170062011c001806500be181c37c8187003e1c5400b80650c0e1be42c5805f030610bc0008031008e000c0fa8cf502e6063c2f280e1112e221c43e888b282603220c7c97505862cf415594130bca24d46e884631255060e0188017008e1c5400f80650c0e1be402f80030306061e00385e4830700c400b80470e2a007c21780650c0e1b640008173000607bc0c180e103ba112410590ad073e42ca0c1c01700621c54001801f00ca011c30386f9025f017c2f2401f800200c42d6801703f6001c0fc803f000604bc26b85fb0be615ec2bc87150c52007c34e8151030216ac6b58c3302ce54fc08a412f802e000401885ad0be607ec0fc804b000615ec38a8007062e18a47178131025d042e01881a7273d03161b08e32802f00040628017018a001c00080310b5a17cc2fd85f9021616340018629014d045608a818320da09748c64183891209741af9186822b0dac82c825d06c24612062c115018a029a0c0c73902fa06046b6414d9c0a0ea468040c5818a4c1c00040c58002031438a842f006208043058f530af615e466e8003029a133c0d5801e829b1c5421780310402182c7a680630bee3d4c66e800301f6060c34e814d0b3a0ed4048414d8e2a11e4a41814c8307000c01886f509ae06b42f2411580024c1c08a414f8b62338208ac003018a0452098c1310e71045601882012372269c3dc40c58216029c01880030002042c9c485fb03ee053c08a858d0af200c42fc85f30b5a000c062847709ae189a08ac1150585053e2fd80310b5a042208ac24b030e088a085c0010bf600c42d6800317a2042601a8066801b08ac0c74001801a0004018927d00ca07ec0f9821d000e0b74170807d0879012600383e08003003400180010092517c69180a680933734053800300624e4c0b88239018a012401840c590f221f41528882800300c400683250006000409d8dcd0c0a04240628202821300040068dcd0c0a018ca80813b00620c940f481570a0e014c069c00901a21d92000c031001a0c9400180010c0a337410080c58352018c2f24001806200341928001000e07f40d480c500c6000c2f240c5801a00c400081fd03520454001939302e208e415f821d2786379c16f92bd000e03140844001806216bc2d68115000600349c9817104720c94172810b07960f942fa85fd0c3a0b440a7806301a6377c05280010485053e2ae8878821700c42d78c41001a0c3c08a8003272605c411c82bf043a4f0c6f382e3257a042622b8ddf0216179c8da40c7951e27b45658f83156101262d685ba801b00c4024804b022a000c00685d924fa01940fd81f903e64e7c0b88239025e031c2ad925905320f640469134818f43a48559121042202348cd4023814e02eca1180228093000c08a80a703261814031803119ba517c1a68109029e055c28185050e4a1a8c2a192d326c2504c02483151012080a024c031080a031c036813701fe07a4230838308fe130419e81c90092325a0a7c003022a029c0c9860500c60f2c0188cdd069a081c10081830472053c0b84183862a0b9405380bb0046060ca114197a486) (ReplayFast.packedGroup 6 0xc94087419b84fa2044828410f8436066c276810e843713b410d819a85cf0b9c51143018ee60aea17fc6871e8103be077806c85f754f495182ba85f301fc9ba41f98dae07e4236816482db110495e823480fb01f412a414f82da053a043c39507524902019c0870cbd000e019800285ef0e4c7aa42a986420aa210ec30d04390b26209932b1d790596164816485e70bcc1d383a9238d0bce79783a51e550bb652e93f714d10bae3c19524856f0adc26c42d585aa183a0e2c1c509950ba62b58b8c85c312f497e42dd95a24ee456442d980f2095200aca5d14b2295c00a8a5a85af02946d1952b25a503de07b80070a3d0b5616a8ae708be2b7a16ac46308d22b6a154ca6d14b20aa452b42b78ab600cc234846d18ba3262043c2b7010e2c6a149c441088a113c14942d39f6a472c00c917685a30e4481d428d80f2095a0c3c28d044d02fe05f818717fd0b261648c7d061628aa167c02907420ea47504269a3263f7c1349078837714540dd42cd98f615a463c4173994632d45628cb318e216fc0b942c985fe0bf452242c5996232cc63882c519450b1e5f994a31831084e1098832858b0f5c3d342bf89520e120f3c44d002507360f381cc846b08d419c41938326414207ac0f500d90af6a748ff5071e3cb2116c01d045903060008545018235c20ecc1d922a5004669b8e090022379215ac029055f03c4036415f82be0cda156c32700f25012152c50326f908b60708871045a232a064c007070d01e603c80c8854313e46b8429f86d2177a14cc5d3118908ae5ff8a91046e309a065c0cb053100f601e8522843f08ac54a41ad835a087a14cc4c102010a5e52f8b670ad22d92143cfb5208209a48bb42838b3e0ea42da425f9f26097c8894281a196188c03ec07d00f20ab4129424d849a405c7c78281226109f619b827d151e15a460a427d8ada543a13cc4cb09a1085613d821484d709ac1d283a71e2509ae8b383a91e1d0856134911080df08540374267a3ba4062115c22b046e08b45ca423f847e1862131d3070772055a12dd0171f1e09a4887424f9eb611120eac1bf03a9074e06093a30a89020e0e98082849b169c7ba82771f3d08ae602822b1735092e1ab835b0ba24f22124c19d2425090e80e915b06a23e5a11fc36b04770dbc8ab407580ea4f9a055c0ab02822ea20c6c6930319038e0718548844749841b78361235108861078040835b15b40d68c9c82f70dcc0c4817b217d087e0d68abc843b13d45a5421790223a0210ac393072a3c4a108cc07264e1c22107c50d0a0a15fa105c0911ae2176a0fccfe10866498a0f9cbaf14f507761e583f6825f32cc562823718e1036e7888f9b22d6446c06d86c1025d07667cb901d22b6445421682bc83ab00ec7af41cb946e28fc1ea8a50839318bc11f41c78a7215fc28694ec8377141c2d941ab835644d20dcc01d160e3e9452f415f82be501c8968677226106ae7858f9701b606aa0d6c56b0ace2afa0d5d11522b600447cb41a7a8de05c402b817683331454411419788260c020c9c19304f6098c7d54193a2fa09a47df418f9f36408c134911a831b1a3414b84be83071bbc8a4418184f609aa0b9c237093d0016133800482df03dc83b4169800e12420a5c01d0bd5006e00d89f882930c240dd401b85f60ba2008c01b002104c610f84e4825f10cc30a41118c5e0dda086c1810261042e315816880b7016c1de410986521062083c07f0815033e7c7901706a244c2060c01d0429018613d827d1f6d010e2968b50806716f462282af191500c60198037026d00ae7cc901f06a2459200fc441088a1304208401786ca449a000d3af0002005c99f801f00ca0004018802b0b5e028c00b85ad0182033c00f81f3273e05e413081fb000e142415093ab008e32fc6de8bfb0546168402583b7087a08740218eb100c2071a015c01f005649f2030c2b505fa0c2c61e8ca08057007c0328001002e028c030853b0a7a140c28b801f0062033c023804b064e162c097810700be02c40dc8b05083233d411d802b192d033e00f80650002028c018801f008e012c00b8109000e10f406785ad0b5e07cc284818d273e0a8465f817502224eac6de850f0dc22fec9808eb1008e4cf4003843d007e017c05884cd087e148c1db8366819f00c40848007087a0004051801f0096005c19386050b160a8498393ab2726106408580cf00fe01cc25881b908e6132c21f853b18fe3474291833d1836519a084c0010146007c00b803103f607bc302858b273e4eac1504107802e00042c588268183043409e829a803f00c40a585af02ae00c40a585af0b5a238c00080a3003e005c19381090796018c10685fd0bea030409e851d000e54349a78ba9260202c423881488183028c1938509020e114420282a1054602c426582d129de504c222852901820cf4175805d05890426018814b0b5a0004051801f002e379c15f806702124efc15080550c8e02c409e801328260b3c1258e011bbe098465c8c950312088a0a5c8e30002028c00f8327006233743028063041a114420283850bc504a62c48314820744d4825818923d5018629a8580803f0004018801f0bf617dc2ff80632a52108c03093ab0a9e14f410085890379018600f85170002018c211840507ca028c1938451070a17dc2fd8031273e4d840d2848b26a601fc038853b0882)))) (q (q (ReplayFast.packedGroup 6 0x2bc05882a3000206b419382b900d6002c084820d17ea151411d8305092a0d2c2c394e680170c6c00381ad016202bc15c806b0546000408c84df0952379c0d083cb086a0d2c17d858709c205ac0608291001600940cb416b82d645820d0c327087e03440eb406b864e001c2098001088206840688243046a09f41308fe123ea3d9c8ca907b00d630a20d6c0b10826000417181ad06521ce4a45854504a906b6171831b057602bc2098001035a161c1338109041a05c42a2823b2a160c7a133c00105c60aec0d6831b000e161c057841309be379c087823f079605ec060826705da0dbc89d42e386360aec05780b100021114220816d1b6627cc24a92bd05c604241068bf5052615141ef913485c7001c26f8de7021e08fc1e5817b018208620f1c32503c50a9e02c81da810f0b8c04382f684830a1444341ad8a7e1a4c346841a831b18947b9416b831a0904153936302d606b2171c0871ee10b761f4838104f1006e00d819685970c8c16542d1827a08b411c824d10f10b3602a82cb878e02ca12bc257028311340b18141071200e49f68325026d0b1e1ab83590cda4c42150c31b000d086e1428870831b06340b5821a848309041508af515762bcc19985670bdd0a866719423156e2afc0d69088843706b4166418d8542086c0c642a18ada15a46644293846a0b7c0cb427f94da1b5452f4277800e081c0ff8233292909ce5618acd05ba27b2138c23306a609be26f820c84ab35b46f28d370682380a05ec1c9050a21244418895017a228a11fc17125a6069c084850d038103461fd8da307c2004c3fb80d1006e0444a9141e383c608fa121c1411baa08fe1fe8831002508ce02f818b00a508be13e82612381089608b831b062a0b8c09f81a90645008608787470291002e01084e1001508866ef82210ad2086a110ccc919ca119c675421b8ad6332a06dd16901b644ea10cca8d123e2a4a10ac507003d00667328e0f0032350a0ddc1bb264107ee7c88215203107e611f8400838b2cb424c833b1635008658d802128462c9a069c5930c160e0c5fd86bb01a502ee18382ef13d101a60e283148047029c01180bb00d207e424a84a683f33f541a441d183fa00c601883c682f705ec88440618f1201820b0ccd502c100160e8800483db012c11941e5844a07920b1c14102c5014e1928052801f003c2664185830a359a0f3c489286d06d603086532051068e1788a5a80370c1c00d82ef1441066e4f38a5705ea2a2a0cbc01b17e218e458d418d99d605ac64e406180c206340cb81b51ef5065e13982711f0901861688061208a09fc7bc418d84ea09bc13b8fc282e740a43a3810f04320cda0aec07904a103a609286f9251503269488cbf061100ae110802a80bb50fc10f803d032e095403a81f280570324015805d03f6063204ec09d110d01760158dcd015e02c406481f900ba0c5c19282c71bd9017606480b1015e37340fc802b287e0ca418b402b9b9a02bc05880c9033607c40d18fd71b6600ac1db9143041a072410f840500ba0b2c18a402b9b66066c0f881a31fae373405780b1037e50fc0158dcd045e0b942d0819901d22ccc0df820d17ea10f4121807502c2024c0b9402ba87e2ccc01580e305720cb45cb8a8f02ba2fa20d1c19b03e2373405780b1019206fc09e81a705720a440d1802b2286151c10f402ba87e00aa0d1c1f103f6015c8d58109180e101428880b7062a07b40f3419b9b9a02bc05880c903f2066c0d141f9800e0edc03281fd02d207e4195849683f3086c087820d035213720d1c007037e068c01f804b00be0e1c149802902ca073c18741a382d2059436b831f287e04bc0bd83c30542441417f8ace833749140038dcd016203240df946f02864b8c0ba92d3080a12a411a82b9061a356413e833703f2066c1db806503fa068c08782ff23e9066e0b2819a863f4424133418d8d920c7c0c681250b1a0c2c1f4422f828208bc4864293807e017c1c3802900f1094e15c864c80572ccc015423f864a0942064c23f0de21be41df8cef066a01649888067023a07ec064402b86aa00aa11fc25301624914364823f06b214142a080592792019c258803f00521352129c0af00ca018c1af8253270e14fc0cc86c9242651cc1a1859503fa4c841a2818d2a7a046c18a8e350be1094e04680b116660d7c0318065015e49140cc86c906b20f8c1dd83431b9a094c071834728f60d8c3fb840505250d8e5488c27181a15ac8a64253a6d2094c6b880aa86bf49141ad4345a6020a9432683f906b508fe9229473068908ee11f823a86ab038c1a883370cee204481343519f3645ac00c911a81230c541928090869b14bc1b7818e868f09f48a64343864a113426e87f6867f32cc2b48cb4867305441b78e02866b15641ad423b8476454a117c0e301c2263c117895a865f37340fe409180da14440484111980e1c940884231a8ce08c2196c8111fd90c861908caf094a28e2190c49d096e28f217fc2ff0cee0f1479e431f833206341249301064a515c18a431d8c7e3c1a18bc6c903190c3e36b823518190c366038ba50e1105860b083dd28690c2e0cc92450a7e552c9bf83c8831b0664922818d049108c660a8bfd182608c423d40c7a9ea031a184d4c30781044660394ef2a0a0442182c305259a4552182c3a7073a3c2a181c44d062906360c693008437) (ReplayFast.packedGroup 6 0x1a611c888680c30d6c125850d0a2612c202dc01b0083002c05980a1054200e60328013097200bc0d380c1089100c6032835b0496144c25c401b8162006c0184037847602341db401b8016017c01f81f5005202bc03680650576024c00d869508e1006e00580650576024c02f803f03ea00a4057806d075a07bc02382a30826000418a806900a6035400d843e80670f5c5654031801600fc05880af02aa0096014822880370fac05e401598262ff46088b1d142e126c0a5400b8016009400380d7004a001c005801500360c9c21185e5006e0cbc101401b802a002c012800700361a2405280b3012e0f1c12b8031006610e468b9300806700040058025002a006c05280b3012e001c1e3868904ae00c46e680db2a2e0ecc34f4031800e0f1c3a380390066098c54c8031040900ce05380328073001c9c38439040a4c4437a80308067043c8d083a91e3d006e0128007000200cc01c801b008210eca2a80d300cd010600d8025000e002c01c80331b9a005454c81d080370094003800b00720f1c04b80ad0066373400a80a70036432c21d874703fa016c2ca81bd00622a5c374810d09e6377a00dc0a70002160c00383c7012e06fc2098041003609f419b808107c6470410b8357044501060308141205100e60198025000e002c00080390292165402041498166000423085930083484c020869e80730094003800b01660c8c05080331b9a005400081fd0b2a06a4128921301b500ce00a800b004a001c0008033260e098c9c38157014e140c283835b044600e4101805b006250fc6f44039816611040508411049e1ee2019c015004a081a010c58302bd005609480148037160c053822e802b009400380150016028c0598423064e179401c801b08763d4a00dc025000e0054005842309be0c9c2f2803702aa0734000801b0b06010c01991c880370c9c99f869f04ca0a3200ac1550016005400d80a5016610ec21c8d17014e0bca00dc025000e006c010805b865200c47814021802a006c21d80010a8a09aa00dc0250b0e019c00a80070016000405980a10646432c0a4802100b606c400d84bf28aa1c5c33182e104d900862a281710042295c58b8b1b02662bfa0a4c001029211f402d821107d105262c3854502e200845918a57163a2c9c2318584804314840109018802b002c0128007002a1a2405281b501660f1c2c3814d14ae043403640158016009400380010b0e05240568097078e053403686e90df20c9408681f900290536012800b000e137c01c8061032e06320a4c0b302da111422081170142295c58b8b1b16524af41608293055608dc8904129800216da06dc58302e5034e1f4924506b60c2a040c58304fa3aca00dc583014e020414393710036010a040c58304fa065c8cf407b84f6065a012c00b0002009403d80810b6e066436491b301a6035e08f82cc81a7108c18a832501a611342f240818016035c040831a81af002c012831b01b6035c66e831504c60c9410081a90bc9036e29287f681af01ec8d9802500160d5c000858308460c54053807f044650fc782407f88461404781407b8016000418d807b03ee01fc08f805500c6016405983c70a2604f4285950d0afe02a611c80a881a30a6c14e855f02e901fe18d807b004a002c000806703e201fc03681370fee028436483e904f217941c0846080f7002c18d807b0103047c02a80b319ba0f1a03dc07b00ff1bd437486f90242024203dc00100ce0c6c66e80250016083409b87f70bca028416e830280d700040318545029a1fdc0358a1f00dd01ae2c181710a8a450c2ad912b225a42546ef8221033e0782021c04304fd013e116821a80870a5c36a82e8804b000418d8315105a137a005c0b100164e1c2208043004a02bc084938702764c1c02740198e720c940c38018804b02bc0218109004a02c400593870276055c9838503088200046d9806d041a2fd41f0835902c202041db943f0355010e005813b01624e1c220807f002600dc01281551b9a080a012c0b100164e1c220813b015e4c1c01280430212013ea9c80af1b6601b410683e109ee024c04086e30601010e09d803589be0c52012c315001602c49c38441088a02bc0f184ca80170004005802b040e0094000800b005602bc0588cdd006a0c54192807b04e2083421a8212806b002c000802b02510096000800b005602bc0588445088200d4100802523660c54192820d03b500d6000800b0056080401a82a700cd00d60588441001600040158201088a00940578063041a1be4a4983e9079202340a6402584021624241807f01ad002e000800b0b6e00942c1820f0572024ca2a938907c612f4060838300dd0096005831b000e00042db80250572013c152916d2366161c1ac8da300860afc01a8422808716dc0c68149043a010c19b84670f75013e01282b9064e0c6c00380010b6e02bc058844101a2090c11a827d0b0e036c58d8a57046e2ca2012c00b0636001c00085b7015e02c415d809328aa1c5c03183e3097a161c0128435058e013c192826e809f104c11f810f0182450c18f4025888236cc361951f009d002e05880010636002c2c182b90d2a4e240b680c1004a07946c78dec804b00040058583057202c434a8441257a4e24060831b02da02bc0128185041a2fd40d983df0355009600384df05f2065c18e400b8636)) (q (ReplayFast.packedGroup 6 0x2cc28380a30b9a0cf40438203034a01fa043d38700c6002c09c833d004602cc0518263000207a4781807e80f72d744fe8b650b522d2a020c2650a4d00d60b380868047002c000803500ca018c05880af041a008c2c192e504ca1a0434a807d0176038c59989131642137c18880b6804700d40328063015e083401180b102aa010400384df016e01ec34080bb02ba08fc1a6819702f6295a03dc1550162018c00580010576010c03d81c314d60f8ca9181df1b4501ee83d91f500f63f82020c00b07e20c4402084df01aa03348a185130a3a103c17d835a8047055401140bb800208b406084df047d02ae1a88b3300a1008e05780b10546002c00080ab000e114426f8b3f004608fc1488681016e010c0c98b1c816f161c1d880b8804703040bd80228157002c1f883110082137c06a802302a6243204bd463020e2032043c4ad29c900d600580010056019403180b1015e337403684df006a160c9838265041e1a543408201009a0a340de833d27124e5c1bf80b700de00f6097803d045500d603180010056019466e80af00da021c01a94f6810f0004015806519ba018c057806d08a2055c283804d270e02c419e8001005601941e5800b05f6025c1f1838500de021c81780bf0319021e005800103e63c0c3408051010d025e0ab850306b64e1c000802b01620a8c005809703e604bc05586810d864b4c6b840ab800201440a78112812f450c6588295012d0266a3380d305fa0b9a04bc7a718e1022e951808b02f101d61a7806f00ea0a0a001c583064e01440018e46802f31bca3c81f3002e0aac62b8c5907ae3152040c013041501fe2c18051000607cc8964075886607ca002d0e322d6446c8b48f9b08660012035c5130a1615fa029c13d00a5016e193855b1bd101460288ae080a704ec11c887080a32d3c19f404d801611441c540418002074a017c00b08a2035444f4025803a32d46598c0d0ad20dea011ca8f156227b456280511591007e0cd80bb0346278a00dc31b05b5004e2eb88b2801f082407080fc801700040058099001e0e6400d804b03da032c0b482e50166129c08f81210142028c24a84c3278620b41e583e9003e004c9c3821502ad007e00f8582802700940b8882d0472008ca2980130d3e023418583c9174a080200fc265041e007c35e84bf0d2204d200dc00b0132003c1cc80010036011403280b30b4a0284289813d0a1604ec11680808037003c0058099166e002c04c80cb001e0e6400080b3014216dc017801b0a261464285851d045a12d4037402fa70e0854942402588fa0c3200dc00b001e129c261800107d202640b485b7092a02cc05180a10242045c03183cb05ca032c1cc831300fe01ac2a28171002609941078d6705b2007c25f86310d22154409a83c90d4a0754012825b0036059c1588b4a804b2c6c52b8b170556071200dc25b0a5e0d8412f40138d3e08e4865821904b614bc0c7836f02cd003e0058099000202bc007804b0056032c66e8405083a004c991954f0e39004e000802b00c608341f48c310df208040148ba507920234702839b1be9003e057800b01320364000800f007e017c0098007080a184408480290b561514972938706720042009c03f02de0ad2007c0af0016026400080cb001e379c2c6806717ea01542db86de801f002c05780630132049c0b4400b8002002c00783270146062c02f80250b06006c09d8013270e073a012c0a3064e0ae412385e48037002c032805f001e028c193818b0826000401b801b0162009427b84f102ca013437186e5097a00ac017813d05221e64029928b0a360c5413984eb00b6064c081908703121754654402f87e6170200dc3270bca04f400d40258016019401b800f00be028c19384130162009409e845109960682012c2a300be108c03280a3064e000406394e902c24e5ca1f80ab050a0184228814680370a24156823909d2004a00cca4107ba28fa007c00b007e000400d800700be00642c18025008e0e1c1e3832301661a54983800f088100960058065000200642c1809300364e2400380c1004a025c1e380ad0972062c07481611bf10096020801925ca002c01f80b10052154a00cc00b0036001c00c8025008e0b2a012c00b00be006c0038075005e014c191802480eb006c005801900ca001c0d380c1006e01d41e380ad02aa062c11c832529fa37b203ac019008304a402040198016019402f801b000e00fc2098001054602c4057803700320644017805300262f9c01281bf03d600a4007845100f210fc5d2849500ea056c41f80c901ae112406193f10bc209ec40840c398a232f46618ca918ce0a3c64480c281af016c8438c51197a330c633828f289a2fb203ac03708920af456691dd27e1009611f8db48033002c03280370162017c00d800700023c0c0128387005607fc9c381cf00ea0062012c0af0162002c01f80d72702009206bc00b00ca00dc000800b1e0606e4032863281a7488c515405b9f2240641cb91108037002c000801b00b6025c032935701a607bc1c381a70a26142c2bf8069806e01a2069c05b001602b4209806500be00041888325024605dc11980c10a26142c2bf8037048102f600086170472077202dc0bd0252016a05ec01b001600fc000804703ea07bc014805f00ca069c05985e501420294289850b03920206018857f24da) (q (ReplayFast.packedGroup 6 0x15c10480e10002160c00a8681002e009c2f24017801e00042c1868100120824070820f002a02bc08484df03823c0a00ac0090412038402b800f003e002c00081bf25e610f402380a100f201c408e86010e9e17942c192910d2a19d40498cf502c24c1c19e803d03b1002600480010a8a005400f800f0b06024c10792e50016159409c835d0232016402f945d00360c6c67a80b903664e9459f807a802b005400793ab0002160c213806b001202cc0508017038e00e200bc0150166047c02d4015801e4eac0008583084e007c049806b04ca0024972800b016202bc34a85451666005c02c8bf5009a019c228807d016a359c01f80e30366005200bc56519ea06cc00680228013003c9838019275600042c18427003e024c0358265001610f400480a10bca02cc02c812d00ee33d429380250366008c161801707be31bc15882ea804b50fc0f9821f022a0baa00cc00100560062006ccb1177a312c0068c708033003c00093070b061a5c34780af2756007c035820f087a09dc004801904660c5200cc00100ce080402c8080801f007c00c8057001e082407085e50012009400581390166028c013c0571e06019c0d881af0d5d009610480e1070e4bca010c02d026d006600c80210002009c0dc8155001e007c00580ad02720d7404d805901a201dc0b88239004a024c01140218002009c0dc8155001e007c059811f0142029405181710042024ca298067006202f2010c001037205540288020804f00640198027003e003c00581390166028434f809d087900ce007800b004e04e405980a3014a0284000943f0ab60144019802080a3002c326403382ae141c03e82c900a20b4a013c00f003e002c000811f00aa0164059816301a205c4013809304c650fc11c8022804f003c08f80b300aa058c068800b013601dc0008025a87e156c03f912b082a44a2007c00f0033007c01b400f803202bc013820900ae042407084df001e0ae4030823f1efd003e05780270212082407084df00ae00640aa800b000202147bf8025047e003c59f825300650216013806180ae016e00f8066806702c436b4027804e00642a94027800200640dc8155015e02c400f800b004e024c15c81711bce2fd401194e9274a0f7ca3c81cb028a02247ba4027800200640aa80b10016193401281b9166500965af80251589006600f8027006e017c26a80b10016000400c8007070e12a426f811d064200cc04984c701320acc09791388067009c02f8019000e0e1c08e84d509be007c01b800100160aec04c80328033009c02f84d5016a007c01b803f0546000417281f503de016c04982b9018e3c0c0b894e9287e4e9c00c812b06621e6c3a0839d01c9016e01381ef03ea007c01b805f09aa000401580b10546002c15d805b0c5e04447eb93a30952137c6d182910dca0c8427b8231098e325c134405b803e00dc0058001287e022c03080850952051c02d4085813a039a02dc2bf089100d65628c71177a0144658800d189500ce058825319a20cf40289200804f007c9798001005600dca1f80dc80472b3456180330069007e000801f06520c9c09087390046016c03292e50a8a09940f28027016637a4086825914b20a2c6f2402780ca007c000832900461514680832500b6083c0db8dc7004e4b946b68537016234dc18881811bd9016e011801f0652002c00080650a8a02146cf833900b5021619485451c061ce40588d3702aa07946b6817f14c6278c0448a568047007c0a881210dd21bd400580010046160c10780750d2a14ec059880f270e504c08682d509e6484c0ca94f680eb002c000858300ca1ba437a83290d3a02c401593070402524c03a4023803e054409083270652002c0008065004602cc6cf807f010a00be214802e810b367c0a886e9270e027c26c84f3294a0654103402f864e392c762836f0ab5008e0118065003e048437c81250dd21bd4000802b0122081a011c01f270e36ca00fc00b0002007c020801f00c600042c1826500d601346b3802f25ca008c2ee800104ca01ac0268d67001604e434093891ae20212026c0a5009a345a017c01f001600bc0008040805f000400f8583094600bc031802300d617940048265001617741f693ab084e02162e6813900bb0cf402e824d00e72e645ff8a9102662faa017d307003f018c011800b003e0294039401f803e0234032800106ae0d6c1dd802f2a0601ba017c023003e002c1ab83bb07c64c5c0468065010e08e416a8182803f018c011800b005e007c05295170fee368c04b9413101a02cc33480850e7e013405d808f113d007e03180230016007c0518073827202ca00fc063001604e40118063005e055405980a1022e002c0008043050201cca29931501920b7c00f81311dda050a00fc1710a8a08e48a1801f03f62a3a039c0010c9a010e34f8021003a010c81982a9238100861268020805f018c011800b000202fc06180a52a2e1fdc04b82d7282620340598073047219a4207804d039200ba05bc62f016d030e0118063001604e405f8001019653dc12480c28197002c09c80c3001604e405980a305021934064d3150449030e34f80b3014606fc0058001014e088c06780e7287e02de05b85e4817f018c09d8087014a504c4068669009902de0d28f02810f018c011813b0bca002c03280010272098c0ab93871b9a) (ReplayFast.packedGroup 5 0x10016001c0028003016201046cf864c8007001c002800b000202c40a88a990b0600bc0014005800e1ce40ad811b0012036400680ff007e012c6d280c11bda01946fc80290b564b940ac9381000a0db4008400d800e003401f9357005100360038121001a0494093400d800e04840a880b3064e002c00082bb001a003ca45869500560804a49801308560a0a009c739065207cc12a400f800e048405980011b6601d401582ce801b1ba437a93070f99001e004800b001a003c0038009001a011400a800100d61692003c009001a004c00386108027003400480f100be1352006c0150002005c035800d00ce002408f805507a202ca006c0090002005403584050b06002c05880af057203fc080806d02122fd41f0801319ea03e4251800c802f0054004800b000201ac1328063080a083409b87f7084602bc2e69389260e005c06080010b0601042ee833d049a35c4039401780120054983800100d610142119389001609943fb85cd1ace04dc05b852700b900560048017002a0194308813d027601a200ac0170012006400d80ad012a0054082842501da144c09e813b17ea0d64054401b8032005c59b40198012002c0318019026e09140768104803300240b48063002e002c000801902aa006c202820d08461fdc2db80a10086432c3268eed28a64c549698d711b72030401d806e803704fc28e805305a24c847af40198012018c00b800b000207b405980a1014a028c12880b702e200649c38eed296208e41ad801b2286059c2238ac4803750fc0f9821f04460a6413a825d1f4e10547d440198d3e029c03f8b33011a088ca1f4017801202bc00b805f0c220abc0034017801202c400b8de702021254033805900ae0154079800b000200dc00c81b9003606ec06e401b83720a8c59982c48033002405882a3001600040f6802b287e0b145999387033a4eda00bc0af01620024005800100ca018c106816901ea101422d844b053e0f3400b801d009d005e0158cdc801f0254007401581f60124077400f81ee03ac60e8048801b042c04140098016000400f80090dd2048439c815109ee003c2b282650b06005454c80b30a764e1c40784a3265a0b5400680c502fa079a006c2d50e720c9c194823d044e003422e8415189a0aac71e4015801e002400f80b1260e037a007c01f00121ba427b8151064e002c000800f1b3e0adc00a8e4706e238e2007c009003e02c4007947b270e037a00ac4d90e720c9c194823d03c211ac01a400f816200240a88329003e002c000858d007e0c6401485ab287e4e1c05540098012015c00f820901c2003c05880210bc9003e00f8009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34485 : (runProg 6 (evenMask 217) (s34485,get4 s34485 0) p34485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h68 h72 h76 h88 h90 h96 h98 h102 h108 h126
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34485 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,Z7186,(R u1 Z5 1)⟩,⟨(R Z1125 u88 88),Z5082,Z7731,(R Z1125 u88 88)⟩,⟨Z2121,(R (R Z5536 u90 90) u96 96),Z2121,Z2121⟩,⟨Z2906,(R Z6388 u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z452 65),(R Z4206 u84 84),Z7287,(R u65 Z452 65)⟩,⟨Z1308,(R Z5218 u84 84),Z1308,Z1308⟩,⟨Z2327,(R Z5729 u96 96),Z2327,Z2327⟩,⟨Z3093,(R Z6610 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z719 u80 80),(R Z4366 u126 126),(R Z7463 u108 108),(R Z719 u80 80)⟩,⟨Z1514,Z5314,Z1514,Z1514⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6046 u88 88),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3265 63),(R Z6941 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z975,(R Z4562 u100 100),Z7587,Z975⟩,⟨Z1912,Z5406,Z1912,Z1912⟩,⟨(R (R Z2697 u84 84) u100 100),Z6204,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3577,(R Z7048 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R Z7211 u88 88),(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),(R Z5127 u96 96),Z7794,(R Z1179 u88 88)⟩,⟨Z2146,(R Z5563 u90 90),Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R Z6432 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4248 u84 84),(R Z7317 u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1393,(R Z5243 u84 84),Z1393,Z1393⟩,⟨Z2355,(R (R Z5752 u96 96) u126 126),Z2355,Z2355⟩,⟨(R Z3122 u108 108),Z6646,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4416 u90 90),(R Z7501 u88 88),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5333 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6092,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,Z6973,Z3319,Z3319⟩⟩,⟨⟨Z1048,Z4634,Z7641,Z1048⟩,⟨(R u38 (R u34 Z1937 34) 38),Z5436,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨Z2753,Z6242,Z2753,Z2753⟩,⟨Z3632,Z7096,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z3882,Z7235,(R u38 Z267 38)⟩,⟨Z1247,(R Z5154 u100 100),Z7815,Z1247⟩,⟨(R (R Z2186 u98 98) u108 108),Z5591,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z2990,(R Z6474 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z632 15),Z4290,Z7351,(R u15 Z632 15)⟩,⟨Z1464,(R (R (R Z5267 u84 84) u96 96) u126 126),Z1464,Z1464⟩,⟨Z2381,(R Z5779 u100 100),Z2381,Z2381⟩,⟨Z3195,Z6702,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4466 u126 126),(R (R Z7534 u88 88) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5356,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 Z2574 113),Z6124,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3456,Z6991,Z3456,Z3456⟩⟩,⟨⟨Z1077,Z4680,(R Z7679 u108 108),Z1077⟩,⟨Z2024,(R Z5468 u100 100),Z2024,Z2024⟩,⟨(R u63 Z2815 63),Z6288,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3684,Z7126,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),Z4160,Z7264,(R u72 Z383 72)⟩,⟨Z1292,(R Z5200 u84 84),(R Z7846 u108 108),Z1292⟩,⟨Z2245,(R Z5659 u96 96),Z2245,Z2245⟩,⟨(R u127 Z3045 127),Z6526,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z692,(R Z4328 u96 96),(R Z7407 u88 88),Z692⟩,⟨Z1497,(R Z5295 u84 84),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5848,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z6908,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z924,(R Z4524 u96 96),(R (R Z7558 u88 88) u108 108),Z924⟩,⟨(R u34 Z1820 34),(R Z5376 u100 100),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2636 113),Z6164,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7025,Z3521,Z3521⟩⟩,⟨⟨Z1093,(R Z4732 u126 126),Z7709,Z1093⟩,⟨Z2064,Z5506,Z2064,Z2064⟩,⟨Z2875,Z6346,Z2875,Z2875⟩,⟨Z3759,(R Z7164 u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,Z7191,(R u65 Z28 65)⟩,⟨Z1129,Z5086,Z7774,Z1129⟩,⟨Z2130,(R (R (R Z5541 u90 90) u96 96) u126 126),Z2130,Z2130⟩,⟨(R Z2910 u88 88),(R Z6398 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z478,(R (R Z4216 u84 84) u100 100),Z7292,Z478⟩,⟨Z1341,(R (R Z5222 u84 84) u90 90),Z1341,Z1341⟩,⟨Z2339,(R Z5735 u96 96),Z2339,Z2339⟩,⟨Z3097,Z6618,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4378 u90 90) u96 96),Z7472,(R u15 Z727 15)⟩,⟨Z1518,Z5319,Z1518,Z1518⟩,⟨(R u113 Z2528 113),Z6056,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z6951 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z983,(R Z4572 u100 100),Z7604,Z983⟩,⟨(R Z1922 u102 102),Z5413,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),Z6212,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,Z7057,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3864,Z7215,(R u1 Z213 1)⟩,⟨Z1186,(R Z5137 u126 126),Z7801,Z1186⟩,⟨(R u34 Z2150 34),(R Z5570 u90 90),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u113 Z2955 113),Z6444,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4256,Z7331,(R u79 Z551 79)⟩,⟨Z1398,(R (R Z5248 u84 84) u100 100),Z1398,Z1398⟩,⟨(R u38 Z2359 38),(R Z5765 u100 100),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3126 63),Z6660,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z4426 u96 96),(R Z7506 u88 88),(R (R u79 Z757 79) u80 80)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5337 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6100,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3326,(R Z6977 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z1057,(R Z4646 u126 126),Z7657,Z1057⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z5453 u126 126),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u38 Z2773 38),Z6252,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3641,(R Z7102 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z281,(R Z4122 u84 84),Z7240,Z281⟩,⟨Z1273,Z5169,(R Z7824 u108 108),Z1273⟩,⟨Z2191,(R (R Z5607 u96 96) u126 126),Z2191,Z2191⟩,⟨(R Z3012 u126 126),Z6488,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4300,Z7375,(R u79 Z647 79)⟩,⟨Z1478,(R (R Z5272 u84 84) u100 100),Z1478,Z1478⟩,⟨(R Z2397 u126 126),(R Z5783 u100 100),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3199,Z6712,Z3199,Z3199⟩⟩,⟨⟨Z881,(R Z4476 u100 100),(R (R Z7541 u88 88) u108 108),Z881⟩,⟨Z1770,(R Z5362 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2595 49),Z6138,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,Z7007,Z3467,Z3467⟩⟩,⟨⟨Z1081,(R Z4692 u126 126),Z7685,Z1081⟩,⟨Z2029,(R (R Z5472 u100 100) u126 126),Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6298,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,Z7144,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z406,Z4174,Z7269,Z406⟩,⟨Z1296,(R Z5204 u84 84),Z7852,Z1296⟩,⟨Z2253,(R (R Z5671 u100 100) u126 126),Z2253,Z2253⟩,⟨(R u127 Z3056 127),Z6570,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z697,Z4340,Z7423,Z697⟩,⟨Z1502,(R Z5300 u84 84),Z1502,Z1502⟩,⟨Z2477,(R Z5867 u126 126),Z2477,Z2477⟩,⟨(R u127 Z3252 127),(R Z6912 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z935,(R Z4532 u96 96),(R Z7564 u88 88),Z935⟩,⟨Z1826,(R (R Z5381 u100 100) u126 126),Z1826,Z1826⟩,⟨Z2665,Z6172,Z2665,Z2665⟩,⟨Z3539,(R Z7029 u108 108),Z3539,Z3539⟩⟩,⟨⟨Z1107,(R Z5061 u84 84),Z7714,Z1107⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5511 u90 90) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2881,(R Z6354 u88 88),Z2881,Z2881⟩,⟨Z3763,Z7170,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,Z7199,(R u65 Z32 65)⟩,⟨Z1153,(R Z5102 u90 90),Z7780,Z1153⟩,⟨Z2135,(R (R Z5546 u90 90) u100 100),Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6408,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z484,(R Z4230 u84 84),Z7305,Z484⟩,⟨Z1369,(R (R Z5228 u84 84) u90 90),Z1369,Z1369⟩,⟨Z2345,(R Z5741 u96 96),Z2345,Z2345⟩,⟨Z3108,Z6628,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z734 15),(R Z4390 u90 90),(R Z7490 u88 88),(R u15 Z734 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5324,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6072,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R Z6956 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z1023,(R Z4580 u100 100),Z7622,Z1023⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5418 u90 90),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u113 Z2731 113),Z6220,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R Z7084 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,Z7221,(R u65 Z227 65)⟩,⟨Z1193,(R Z5145 u96 96),Z7807,Z1193⟩,⟨(R u34 Z2154 34),(R Z5575 u90 90),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2965,Z6452,Z2965,Z2965⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4266,Z7340,(R u76 (R u68 Z605 68) 76)⟩,⟨Z1405,(R (R (R Z5258 u84 84) u96 96) u100 100),Z1405,Z1405⟩,⟨(R u38 Z2363 38),(R Z5770 u100 100),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3140 63),(R Z6676 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z811,Z4440,(R Z7511 u88 88),Z811⟩,⟨Z1627,(R Z5342 u100 100),Z1627,Z1627⟩,⟨(R u49 Z2548 49),Z6108,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,Z6983,Z3378,Z3378⟩⟩,⟨⟨Z1065,Z4656,(R Z7662 u108 108),Z1065⟩,⟨Z1978,(R Z5458 u96 96),Z1978,Z1978⟩,⟨(R (R Z2800 u102 102) u126 126),Z6272,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3652,Z7112,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z4136 u90 90),Z7245,(R u15 Z318 15)⟩,⟨(R Z1282 u90 90),Z5187,(R Z7833 u108 108),(R Z1282 u90 90)⟩,⟨Z2230,(R Z5614 u100 100),Z2230,Z2230⟩,⟨(R (R Z3016 u90 90) u126 126),Z6502,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4308,(R Z7389 u108 108),(R u79 Z658 79)⟩,⟨Z1482,(R (R (R Z5276 u84 84) u100 100) u126 126),Z1482,Z1482⟩,⟨Z2401,(R (R Z5788 u100 100) u126 126),Z2401,Z2401⟩,⟨Z3203,Z6893,Z3203,Z3203⟩⟩,⟨⟨Z888,Z4492,(R Z7545 u88 88),Z888⟩,⟨(R Z1789 u33 33),(R Z5367 u96 96),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2621 113),Z6146,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R Z7011 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z1085,Z4704,Z7698,Z1085⟩,⟨(R u38 Z2033 38),Z5488,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2849 127),Z6316,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3726,Z7150,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4190 u84 84),Z7276,(R u65 Z434 65)⟩,⟨Z1300,(R (R Z5208 u84 84) u90 90),Z1300,Z1300⟩,⟨(R Z2264 u12 12),(R (R Z5710 u96 96) u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3063 127),(R Z6584 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z705,Z4350,Z7432,Z705⟩,⟨Z1506,(R (R Z5306 u84 84) u126 126),Z1506,Z1506⟩,⟨(R (R Z2502 u80 80) u108 108),Z6030,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u127 Z3257 127),(R Z6918 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4540 u96 96),Z7570,(R (R Z964 u67 67) u84 84)⟩,⟨Z1835,(R Z5396 u126 126),Z1835,Z1835⟩,⟨Z2670,Z6182,Z2670,Z2670⟩,⟨Z3553,Z7034,Z3553,Z3553⟩⟩,⟨⟨Z1111,(R Z5069 u84 84),Z7722,Z1111⟩,⟨(R Z2105 u33 33),(R (R Z5521 u90 90) u96 96),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2885,(R Z6360 u88 88),Z2885,Z2885⟩,⟨Z3773,Z7176,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3848,(R Z7204 u88 88),(R u1 Z43 1)⟩,⟨Z1168,(R Z5108 u90 90),(R Z7788 u108 108),Z1168⟩,⟨Z2140,(R (R (R Z5550 u90 90) u100 100) u126 126),Z2140,Z2140⟩,⟨(R u49 Z2932 49),Z6424,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4240 u84 84),(R Z7312 u88 88),(R u76 Z498 76)⟩,⟨Z1382,(R (R (R Z5234 u84 84) u90 90) u126 126),Z1382,Z1382⟩,⟨Z2351,(R Z5748 u96 96),Z2351,Z2351⟩,⟨(R Z3118 u108 108),Z6638,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4404 u90 90),(R (R Z7496 u88 88) u108 108),(R u79 Z748 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5328 u90 90),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2536 113),(R Z6084 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),Z6960,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z1037,Z4624,Z7631,Z1037⟩,⟨(R u38 Z1933 38),(R Z5424 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2739 113),Z6230,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,(R (R Z7090 u88 88) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3878,Z7226,(R u65 Z238 65)⟩,⟨(R Z1205 u8 8),(R Z5150 u100 100),(R Z7811 u108 108),(R Z1205 u8 8)⟩,⟨Z2172,(R Z5582 u90 90),Z2172,Z2172⟩,⟨Z2983,Z6466,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z620 15),(R Z4274 u100 100),Z7345,(R u15 Z620 15)⟩,⟨(R u76 Z1430 76),(R (R Z5263 u84 84) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2367,(R Z5774 u100 100),Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R Z6688 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4450,(R Z7518 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1631,Z5350,Z1631,Z1631⟩,⟨(R u113 Z2568 113),(R Z6116 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,(R Z6987 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z1072,Z4668,Z7671,Z1072⟩,⟨Z2002,(R (R Z5463 u96 96) u126 126),Z2002,Z2002⟩,⟨(R (R Z2804 u102 102) u126 126),Z6280,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3672,Z7119,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z4144,Z7258,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1287,(R Z5195 u84 84),Z7839,Z1287⟩,⟨(R Z2240 u108 108),Z5635,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3023 63),(R Z6514 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z671,Z4318,(R Z7400 u88 88),Z671⟩,⟨Z1493,(R Z5290 u84 84),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5836 u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6902,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z4512 u126 126),(R Z7550 u88 88),(R (R Z915 u66 66) u90 90)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5371 u96 96),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u113 Z2632 113),Z6154,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,Z7015,Z3500,Z3500⟩⟩,⟨⟨Z1089,(R Z4718 u126 126),Z7705,Z1089⟩,⟨(R u38 Z2041 38),Z5501,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2859,(R Z6332 u108 108),Z2859,Z2859⟩,⟨Z3738,(R Z7158 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z4198 u84 84) u90 90),(R Z7283 u108 108),(R u65 Z446 65)⟩,⟨Z1304,(R Z5214 u84 84),Z1304,Z1304⟩,⟨Z2300,(R (R Z5714 u96 96) u100 100),Z2300,Z2300⟩,⟨Z3086,Z6596,Z3086,Z3086⟩⟩,⟨⟨Z715,Z4358,Z7441,Z715⟩,⟨Z1510,(R Z5310 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6038,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z6935,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z969 u67 67),(R Z4548 u96 96),Z7577,(R Z969 u67 67)⟩,⟨(R u38 Z1874 38),Z5400,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2678,Z6190,Z2678,Z2678⟩,⟨Z3566,Z7041,Z3566,Z3566⟩⟩,⟨⟨Z1121,Z5076,(R Z7726 u108 108),Z1121⟩,⟨Z2112,(R Z5530 u90 90),Z2112,Z2112⟩,⟨Z2896,(R Z6374 u88 88),Z2896,Z2896⟩,⟨Z3797,Z7182,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,Z7187,(R u1 Z9 1)⟩,⟨(R Z1126 u88 88),Z5083,Z7732,(R Z1126 u88 88)⟩,⟨Z2122,(R (R Z5538 u90 90) u96 96),Z2122,Z2122⟩,⟨(R Z2907 u88 88),(R Z6390 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z455,(R (R Z4210 u84 84) u96 96),Z7288,Z455⟩,⟨Z1310,(R Z5219 u84 84),Z1310,Z1310⟩,⟨Z2328,(R (R Z5731 u96 96) u126 126),Z2328,Z2328⟩,⟨Z3094,(R Z6612 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R Z720 u80 80),(R Z4370 u90 90),Z7465,(R Z720 u80 80)⟩,⟨Z1515,Z5315,Z1515,Z1515⟩,⟨(R u113 Z2525 113),(R Z6048 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6944,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z977,(R Z4564 u100 100),Z7597,Z977⟩,⟨(R Z1918 u102 102),(R Z5407 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6206,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3578,Z7050,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3860,(R Z7212 u88 88),(R Z113 u4 4)⟩,⟨(R Z1180 u88 88),(R Z5128 u100 100),Z7795,(R Z1180 u88 88)⟩,⟨(R u34 Z2147 34),(R Z5564 u90 90),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u113 Z2947 113),Z6434,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4250 u84 84) u126 126),(R Z7319 u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z5244 u84 84),Z1394,Z1394⟩,⟨(R u38 Z2356 38),(R Z5761 u100 100),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3123 u108 108),Z6652,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4418 u90 90) u126 126),(R Z7503 u88 88),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5334 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6094,Z2541,Z2541⟩,⟨Z3320,Z6974,Z3320,Z3320⟩⟩,⟨⟨Z1051,Z4636,Z7642,Z1051⟩,⟨(R u38 Z1938 38),(R Z5443 u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2767 38),Z6244,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3633,Z7098,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3885,Z7236,(R Z268 u8 8)⟩,⟨Z1248,(R Z5155 u100 100),Z7817,Z1248⟩,⟨(R Z2187 u98 98),(R (R Z5598 u96 96) u100 100),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2991,(R Z6476 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z634 15),Z4294,(R Z7372 u108 108),(R u15 Z634 15)⟩,⟨Z1469,(R (R Z5269 u84 84) u100 100),Z1469,Z1469⟩,⟨Z2387,(R Z5780 u100 100),Z2387,Z2387⟩,⟨Z3196,Z6704,Z3196,Z3196⟩⟩,⟨⟨Z864,(R Z4468 u126 126),(R Z7536 u88 88),Z864⟩,⟨(R u38 (R u34 Z1729 34) 38),Z5359,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u113 Z2576 113),Z6126,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,Z7001,Z3458,Z3458⟩⟩,⟨⟨Z1078,Z4684,(R Z7680 u108 108),Z1078⟩,⟨Z2025,(R Z5469 u100 100),Z2025,Z2025⟩,⟨(R u63 Z2826 63),Z6290,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,Z7127,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z4164,Z7265,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1293,(R Z5201 u84 84),(R Z7847 u108 108),Z1293⟩,⟨Z2247,(R Z5661 u96 96),Z2247,Z2247⟩,⟨(R u127 Z3049 127),Z6528,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z694,(R Z4330 u100 100),(R Z7408 u88 88),Z694⟩,⟨Z1499,(R Z5296 u84 84),Z1499,Z1499⟩,⟨Z2454,Z5850,Z2454,Z2454⟩,⟨(R u127 Z3249 127),Z6909,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z925,(R Z4526 u96 96),(R (R Z7559 u88 88) u108 108),Z925⟩,⟨(R u34 Z1821 34),(R Z5378 u100 100),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2645,Z6166,Z2645,Z2645⟩,⟨Z3524,Z7026,Z3524,Z3524⟩⟩,⟨⟨Z1094,(R Z5057 u84 84),Z7710,Z1094⟩,⟨(R u72 Z2065 72),(R Z5508 u126 126),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2877,Z6348,Z2877,Z2877⟩,⟨Z3760,(R Z7165 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,Z7193,(R u65 Z29 65)⟩,⟨Z1130,(R Z5087 u126 126),Z7775,Z1130⟩,⟨Z2131,(R (R Z5543 u90 90) u100 100),Z2131,Z2131⟩,⟨(R Z2911 u88 88),(R Z6400 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4222 u84 84),(R Z7293 u88 88),(R Z481 u12 12)⟩,⟨Z1343,(R (R Z5223 u84 84) u90 90),Z1343,Z1343⟩,⟨Z2342,(R Z5736 u96 96),Z2342,Z2342⟩,⟨Z3099,Z6620,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4380 u90 90) u96 96),(R Z7481 u108 108),(R u15 Z728 15)⟩,⟨Z1519,Z5320,Z1519,Z1519⟩,⟨(R u113 Z2529 113),Z6058,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R Z6952 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z985,(R Z4574 u100 100),Z7606,Z985⟩,⟨Z1923,(R Z5414 u126 126),Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z6214 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R Z7063 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3866,Z7216,(R u65 Z221 65)⟩,⟨Z1187,(R (R Z5138 u96 96) u100 100),(R Z7803 u108 108),Z1187⟩,⟨(R u34 Z2151 34),(R (R Z5571 u90 90) u126 126),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u113 Z2956 113),Z6446,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4258 u90 90),Z7332,(R u79 Z557 79)⟩,⟨Z1399,(R Z5251 u84 84),Z1399,Z1399⟩,⟨Z2360,(R (R Z5767 u100 100) u126 126),Z2360,Z2360⟩,⟨(R u63 Z3127 63),Z6668,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4430 u100 100),(R (R Z7507 u88 88) u108 108),(R u15 Z761 15)⟩,⟨Z1617,(R Z5338 u90 90),Z1617,Z1617⟩,⟨(R u49 Z2545 49),Z6102,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3345,Z6978,Z3345,Z3345⟩⟩,⟨⟨Z1058,(R Z4648 u126 126),Z7658,Z1058⟩,⟨(R u38 Z1944 38),(R (R Z5454 u96 96) u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2775,Z6260,Z2775,Z2775⟩,⟨Z3642,Z7104,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4126,Z7241,(R u72 Z287 72)⟩,⟨Z1274,(R Z5177 u126 126),(R Z7825 u108 108),Z1274⟩,⟨Z2212,(R Z5610 u100 100),Z2212,Z2212⟩,⟨(R (R Z3013 u90 90) u126 126),Z6490,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4302,(R Z7378 u108 108),(R u79 Z648 79)⟩,⟨Z1479,(R (R Z5273 u84 84) u100 100),Z1479,Z1479⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z5784 u100 100),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3200,(R Z6887 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z882,Z4482,(R Z7542 u88 88),Z882⟩,⟨Z1771,(R (R Z5363 u96 96) u100 100),Z1771,Z1771⟩,⟨(R u49 Z2597 49),Z6140,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7008,Z3488,Z3488⟩⟩,⟨⟨Z1082,Z4694,Z7686,Z1082⟩,⟨Z2030,Z5484,Z2030,Z2030⟩,⟨(R u127 Z2841 127),Z6300,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,Z7146,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4176,Z7270,(R u1 Z414 1)⟩,⟨Z1297,(R Z5205 u84 84),Z1297,Z1297⟩,⟨Z2254,(R Z5704 u126 126),Z2254,Z2254⟩,⟨(R u127 Z3057 127),Z6572,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z702,Z4344,Z7426,Z702⟩,⟨Z1503,(R Z5301 u84 84),Z1503,Z1503⟩,⟨Z2478,Z5869,Z2478,Z2478⟩,⟨(R u127 Z3253 127),Z6914,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z939,(R Z4534 u96 96),(R Z7565 u88 88),Z939⟩,⟨(R u34 Z1829 34),Z5390,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2666,Z6174,Z2666,Z2666⟩,⟨Z3545,(R Z7030 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z1108,(R (R Z5062 u84 84) u96 96),Z7715,Z1108⟩,⟨Z2083,(R Z5514 u90 90),Z2083,Z2083⟩,⟨Z2882,(R Z6356 u88 88),Z2882,Z2882⟩,⟨Z3764,Z7171,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3841,Z7200,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1154,(R Z5103 u90 90),Z7781,Z1154⟩,⟨Z2136,(R (R Z5547 u90 90) u100 100),Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4232 u84 84),(R Z7307 u88 88),(R Z485 u12 12)⟩,⟨Z1375,(R (R Z5231 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2347,(R (R Z5742 u96 96) u126 126),Z2347,Z2347⟩,⟨Z3110,Z6632,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z735 15),(R Z4394 u90 90),(R Z7492 u88 88),(R u15 Z735 15)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z5325,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2533 113),Z6078,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),(R Z6957 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z1025,(R Z4584 u100 100),(R Z7623 u108 108),Z1025⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5419 u90 90),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u113 Z2732 113),Z6222,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,(R Z7086 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3875,(R Z7222 u108 108),(R u65 Z232 65)⟩,⟨Z1195,(R Z5146 u96 96),(R Z7808 u108 108),Z1195⟩,⟨(R u34 Z2156 34),(R Z5578 u90 90),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2977,Z6458,Z2977,Z2977⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4269 u96 96),Z7341,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1407,(R (R Z5260 u84 84) u96 96),Z1407,Z1407⟩,⟨Z2364,(R Z5771 u100 100),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R Z6682 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4444,(R Z7514 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1628,Z5345,Z1628,Z1628⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6110,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3412,Z6984,Z3412,Z3412⟩⟩,⟨⟨Z1069,Z4658,Z7665,Z1069⟩,⟨Z1983,(R Z5460 u96 96),Z1983,Z1983⟩,⟨(R Z2801 u126 126),(R Z6274 u108 108),(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3654,(R Z7113 u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4138,Z7246,(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),(R Z5192 u126 126),(R Z7834 u108 108),(R Z1283 u90 90)⟩,⟨(R Z2236 u108 108),(R Z5615 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3017 u90 90) u126 126),Z6504,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4310 u126 126),Z7392,(R u79 Z659 79)⟩,⟨Z1483,(R Z5285 u84 84),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5817,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z6895,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z889,Z4498,(R (R Z7547 u88 88) u108 108),Z889⟩,⟨Z1808,(R Z5368 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z6148,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z7012,Z3495,Z3495⟩⟩,⟨⟨Z1086,(R Z4708 u126 126),(R Z7700 u108 108),Z1086⟩,⟨Z2035,Z5490,Z2035,Z2035⟩,⟨(R u127 Z2850 127),Z6320,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3729,Z7155,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z4192 u84 84),Z7277,(R u65 Z437 65)⟩,⟨Z1301,(R Z5209 u84 84),Z1301,Z1301⟩,⟨(R Z2266 u12 12),(R (R Z5711 u96 96) u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3068,Z6588,Z3068,Z3068⟩⟩,⟨⟨Z706,Z4352,Z7433,Z706⟩,⟨Z1507,(R Z5307 u84 84),Z1507,Z1507⟩,⟨(R (R Z2503 u80 80) u108 108),Z6032,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u127 Z3258 127),Z6929,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z965 u84 84),(R Z4542 u96 96),Z7572,(R Z965 u84 84)⟩,⟨(R Z1843 u4 4),Z5397,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2671,Z6184,Z2671,Z2671⟩,⟨Z3560,Z7036,Z3560,Z3560⟩⟩,⟨⟨Z1112,(R Z5070 u84 84),(R Z7723 u108 108),Z1112⟩,⟨(R Z2107 u33 33),(R (R Z5522 u90 90) u100 100),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2886,(R Z6368 u88 88),Z2886,Z2886⟩,⟨Z3774,Z7177,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3849,(R Z7207 u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1171,(R Z5111 u90 90),(R Z7789 u108 108),Z1171⟩,⟨(R u34 Z2141 34),(R Z5559 u90 90),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2935,Z6426,Z2935,Z2935⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4242 u84 84),(R Z7313 u88 88),(R (R Z510 u66 66) u90 90)⟩,⟨Z1388,(R (R Z5236 u84 84) u96 96),Z1388,Z1388⟩,⟨Z2352,(R (R Z5749 u96 96) u126 126),Z2352,Z2352⟩,⟨Z3119,Z6640,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z749 79),(R Z4406 u90 90),(R Z7498 u88 88),(R u79 Z749 79)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R Z5329 u90 90) u96 96),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2537 113),Z6086,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6962,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨Z1038,Z4626,Z7634,Z1038⟩,⟨(R u38 Z1934 38),(R Z5428 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2743 113),Z6232,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R Z7092 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3879,Z7227,(R u65 Z239 65)⟩,⟨(R Z1208 u8 8),(R Z5151 u100 100),Z7812,(R Z1208 u8 8)⟩,⟨Z2181,(R Z5584 u90 90),Z2181,Z2181⟩,⟨Z2984,Z6468,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z621 15),(R Z4276 u100 100),Z7346,(R u15 Z621 15)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5264 u84 84) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u38 Z2368 38),(R Z5775 u100 100),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3166 127),Z6690,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4452,(R Z7519 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5351 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z6118,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z6988,Z3420,Z3420⟩⟩,⟨⟨Z1074,(R Z4672 u126 126),(R Z7673 u108 108),Z1074⟩,⟨Z2004,(R Z5465 u100 100),Z2004,Z2004⟩,⟨(R (R Z2805 u102 102) u126 126),Z6282,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3680,Z7122,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4146 u96 96),(R Z7260 u108 108),(R u79 Z340 79)⟩,⟨Z1289,(R Z5196 u84 84),Z7840,Z1289⟩,⟨Z2241,Z5636,Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R Z6516 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z688,Z4320,(R Z7403 u88 88),Z688⟩,⟨Z1494,(R Z5292 u84 84),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5839,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6903 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z917,(R (R Z4514 u96 96) u100 100),(R Z7551 u88 88),Z917⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5372 u96 96) u126 126),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u113 Z2633 113),Z6156,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,(R Z7017 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z1090,(R Z4720 u126 126),Z7706,Z1090⟩,⟨(R u38 Z2042 38),(R Z5502 u126 126),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2866,Z6336,Z2866,Z2866⟩,⟨Z3739,Z7159,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z4200 u84 84) u90 90),(R Z7284 u108 108),(R u65 Z447 65)⟩,⟨Z1305,(R Z5215 u84 84),Z1305,Z1305⟩,⟨Z2318,(R (R Z5715 u96 96) u100 100),Z2318,Z2318⟩,⟨Z3087,Z6600,Z3087,Z3087⟩⟩,⟨⟨Z716,Z4360,Z7442,Z716⟩,⟨Z1511,(R (R Z5311 u84 84) u126 126),Z1511,Z1511⟩,⟨(R u49 Z2514 49),Z6040,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3262 127),Z6937,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z971,(R (R Z4550 u96 96) u126 126),(R Z7583 u108 108),Z971⟩,⟨(R u38 Z1879 38),Z5401,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2684,Z6192,Z2684,Z2684⟩,⟨Z3572,Z7042,Z3572,Z3572⟩⟩,⟨⟨Z1122,(R Z5077 u96 96),Z7728,Z1122⟩,⟨Z2113,(R (R Z5531 u90 90) u126 126),Z2113,Z2113⟩,⟨Z2897,(R Z6380 u88 88),Z2897,Z2897⟩,⟨Z3799,(R Z7183 u108 108),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R Z7188 u88 88),(R u1 Z12 1)⟩,⟨Z1127,Z5084,Z7769,Z1127⟩,⟨Z2125,(R (R Z5539 u90 90) u96 96),Z2125,Z2125⟩,⟨(R Z2908 u88 88),(R Z6394 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z459,(R (R Z4212 u84 84) u96 96),Z7290,Z459⟩,⟨Z1311,(R Z5220 u84 84),Z1311,Z1311⟩,⟨Z2330,(R Z5732 u96 96),Z2330,Z2330⟩,⟨Z3095,Z6614,Z3095,Z3095⟩⟩,⟨⟨(R Z721 u80 80),(R Z4374 u90 90),(R Z7469 u108 108),(R Z721 u80 80)⟩,⟨Z1516,(R Z5316 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6050,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z6947 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z979,(R Z4565 u100 100),Z7598,Z979⟩,⟨(R Z1919 u102 102),Z5409,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6208,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3579,Z7052,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3861,(R Z7213 u88 88),Z194⟩,⟨Z1183,Z5134,(R Z7798 u108 108),Z1183⟩,⟨Z2148,(R Z5568 u90 90),Z2148,Z2148⟩,⟨(R u113 Z2952 113),Z6436,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4252 u84 84) u126 126),Z7320,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1395,(R Z5245 u84 84),Z1395,Z1395⟩,⟨(R u38 Z2357 38),(R Z5762 u100 100),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3124,(R Z6654 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4420 u90 90) u126 126),(R Z7504 u88 88),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5335 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6096,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,Z6975,Z3324,Z3324⟩⟩,⟨⟨Z1052,Z4640,Z7652,Z1052⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5447,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2768,Z6246,Z2768,Z2768⟩,⟨Z3637,Z7100,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3886,Z7237,(R u72 Z275 72)⟩,⟨Z1259,(R (R Z5156 u100 100) u126 126),Z7820,Z1259⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5601 u96 96),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z2994,Z6480,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z645 79),Z4296,Z7373,(R u79 Z645 79)⟩,⟨Z1470,(R (R Z5270 u84 84) u100 100),Z1470,Z1470⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5781 u100 100),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3197,Z6706,Z3197,Z3197⟩⟩,⟨⟨Z875,(R Z4470 u96 96),(R Z7538 u88 88),Z875⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5360,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2593 u98 98),Z6128,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3460,(R Z7004 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z1079,Z4685,(R Z7681 u108 108),Z1079⟩,⟨Z2027,(R Z5470 u100 100),Z2027,Z2027⟩,⟨(R u127 Z2834 127),Z6292,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3688,Z7137,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z4168,Z7266,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1294,(R Z5202 u84 84),(R Z7848 u108 108),Z1294⟩,⟨Z2248,(R (R Z5662 u96 96) u126 126),Z2248,Z2248⟩,⟨(R u127 Z3050 127),Z6530,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z695,(R Z4332 u100 100),(R Z7409 u88 88),Z695⟩,⟨Z1500,(R (R Z5297 u84 84) u126 126),Z1500,Z1500⟩,⟨Z2465,Z5857,Z2465,Z2465⟩,⟨(R u127 Z3250 127),Z6910,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z926,(R Z4528 u96 96),(R (R Z7560 u88 88) u108 108),Z926⟩,⟨Z1823,(R Z5379 u100 100),Z1823,Z1823⟩,⟨Z2647,Z6168,Z2647,Z2647⟩,⟨Z3525,(R Z7027 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z1095,(R Z5058 u84 84),Z7711,Z1095⟩,⟨(R u72 Z2066 72),(R Z5509 u90 90),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2878,(R Z6350 u88 88),Z2878,Z2878⟩,⟨Z3761,(R Z7166 u108 108),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,Z7195,(R u65 Z30 65)⟩,⟨Z1141,(R Z5091 u96 96),(R Z7777 u108 108),Z1141⟩,⟨Z2133,(R (R Z5544 u90 90) u100 100),Z2133,Z2133⟩,⟨Z2912,Z6404,Z2912,Z2912⟩⟩,⟨⟨(R Z482 u12 12),(R Z4224 u84 84),Z7296,(R Z482 u12 12)⟩,⟨Z1364,(R (R (R Z5224 u84 84) u90 90) u96 96),Z1364,Z1364⟩,⟨Z2343,(R (R Z5737 u96 96) u126 126),Z2343,Z2343⟩,⟨Z3101,Z6622,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4382 u90 90) u100 100),Z7484,(R u15 Z731 15)⟩,⟨Z1520,Z5321,Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z6060,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R (R Z6954 u88 88) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z988,(R Z4576 u100 100),(R Z7613 u108 108),Z988⟩,⟨(R u38 (R u34 Z1925 34) 38),Z5415,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u49 Z2719 49),(R Z6216 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R Z7082 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3868,Z7218,(R u65 Z225 65)⟩,⟨Z1189,(R Z5141 u96 96),Z7804,Z1189⟩,⟨Z2152,(R Z5573 u90 90),Z2152,Z2152⟩,⟨(R u113 Z2958 113),Z6448,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4260 u90 90),Z7336,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1401,(R Z5254 u84 84),Z1401,Z1401⟩,⟨Z2361,(R Z5768 u100 100),Z2361,Z2361⟩,⟨(R u63 Z3128 63),Z6672,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4432 u100 100),(R Z7509 u88 88),(R u15 Z762 15)⟩,⟨Z1623,(R (R Z5339 u90 90) u126 126),Z1623,Z1623⟩,⟨(R u49 Z2546 49),Z6104,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3373,Z6979,Z3373,Z3373⟩⟩,⟨⟨Z1059,Z4650,Z7660,Z1059⟩,⟨(R u38 Z1948 38),(R Z5456 u96 96),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2783,Z6264,Z2783,Z2783⟩,⟨Z3647,Z7106,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4130,(R Z7243 u108 108),(R (R Z298 u66 66) u102 102)⟩,⟨Z1277,Z5184,Z7828,Z1277⟩,⟨Z2214,(R Z5611 u100 100),Z2214,Z2214⟩,⟨(R (R Z3014 u90 90) u126 126),Z6492,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z656 79),Z4304,Z7380,(R u79 Z656 79)⟩,⟨Z1480,(R (R Z5274 u84 84) u100 100),Z1480,Z1480⟩,⟨(R (R Z2399 u102 102) u126 126),(R (R Z5785 u100 100) u126 126),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3201,Z6890,Z3201,Z3201⟩⟩,⟨⟨Z886,Z4484,(R Z7543 u88 88),Z886⟩,⟨Z1783,(R Z5365 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z6142,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,Z7009,Z3489,Z3489⟩⟩,⟨⟨Z1083,Z4696,Z7687,Z1083⟩,⟨(R u38 Z2031 38),Z5485,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2846 127),Z6306,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R Z7147 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4186 u126 126),(R Z7273 u108 108),(R u1 Z415 1)⟩,⟨Z1298,(R Z5206 u84 84),Z1298,Z1298⟩,⟨Z2256,(R Z5706 u126 126),Z2256,Z2256⟩,⟨(R u127 Z3061 127),Z6576,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z703,Z4346,Z7427,Z703⟩,⟨Z1504,(R Z5303 u84 84),Z1504,Z1504⟩,⟨Z2479,(R Z5870 u126 126),Z2479,Z2479⟩,⟨(R u127 Z3254 127),Z6915,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z940,(R Z4536 u96 96),Z7567,Z940⟩,⟨(R u34 Z1830 34),Z5393,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2667,(R Z6178 u88 88),Z2667,Z2667⟩,⟨Z3546,Z7032,Z3546,Z3546⟩⟩,⟨⟨Z1109,(R (R Z5063 u84 84) u100 100),Z7716,Z1109⟩,⟨Z2084,(R Z5519 u90 90),Z2084,Z2084⟩,⟨Z2883,(R Z6358 u88 88),Z2883,Z2883⟩,⟨Z3765,(R Z7174 u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3842,(R Z7202 u88 88),(R u1 Z41 1)⟩,⟨Z1155,(R (R Z5104 u90 90) u96 96),(R Z7782 u108 108),Z1155⟩,⟨(R u34 Z2138 34),(R (R Z5548 u90 90) u100 100),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u49 Z2926 49),Z6418,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4234 u84 84),(R Z7308 u88 88),(R u76 Z486 76)⟩,⟨Z1376,(R (R Z5232 u84 84) u90 90),Z1376,Z1376⟩,⟨Z2348,(R (R Z5746 u96 96) u126 126),Z2348,Z2348⟩,⟨Z3112,(R Z6634 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z741 15),(R Z4396 u90 90),(R Z7494 u88 88),(R u15 Z741 15)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z5326 u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z6958 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1031,(R (R Z4588 u100 100) u126 126),(R Z7624 u108 108),Z1031⟩,⟨(R u38 (R u34 Z1931 34) 38),(R (R Z5420 u90 90) u96 96),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u113 Z2733 113),Z6226,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,(R Z7087 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3876,Z7224,(R u65 Z233 65)⟩,⟨Z1197,(R (R Z5147 u96 96) u126 126),(R Z7809 u108 108),Z1197⟩,⟨Z2168,(R Z5579 u90 90),Z2168,Z2168⟩,⟨Z2978,Z6460,Z2978,Z2978⟩⟩,⟨⟨Z618,(R Z4270 u96 96),Z7342,Z618⟩,⟨Z1409,(R (R Z5261 u84 84) u96 96),Z1409,Z1409⟩,⟨(R u38 Z2365 38),(R Z5772 u100 100),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3163 127),(R Z6684 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4446,(R Z7515 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,Z5348,Z1629,Z1629⟩,⟨(R u49 Z2550 49),Z6112,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3413,Z6985,Z3413,Z3413⟩⟩,⟨⟨Z1070,Z4660,(R Z7668 u108 108),Z1070⟩,⟨Z1998,(R Z5461 u96 96),Z1998,Z1998⟩,⟨(R Z2802 u102 102),(R Z6276 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3656,Z7115,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z4140,Z7247,(R u79 (R u72 Z328 72) 79)⟩,⟨(R Z1285 u90 90),(R Z5193 u84 84),(R Z7835 u108 108),(R Z1285 u90 90)⟩,⟨(R Z2237 u108 108),Z5625,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,Z6510,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z660 79),(R Z4314 u90 90),Z7395,(R u79 Z660 79)⟩,⟨Z1490,(R Z5288 u84 84),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5832,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z6899,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z4500,(R Z7548 u88 88),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R Z1812 u100 100),(R Z5369 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6150 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,Z7013,Z3496,Z3496⟩⟩,⟨⟨Z1087,Z4712,Z7702,Z1087⟩,⟨Z2036,Z5491,Z2036,Z2036⟩,⟨(R u127 Z2852 127),Z6326,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,Z7156,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4194 u84 84),(R Z7278 u108 108),(R u65 Z440 65)⟩,⟨Z1302,(R (R Z5211 u84 84) u96 96),Z1302,Z1302⟩,⟨(R Z2268 u12 12),(R (R Z5712 u96 96) u100 100),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3071,Z6590,Z3071,Z3071⟩⟩,⟨⟨Z707,Z4354,Z7435,Z707⟩,⟨Z1508,(R Z5308 u84 84),Z1508,Z1508⟩,⟨(R Z2504 u80 80),Z6034,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3259 127),Z6930,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4544 u96 96),(R Z7573 u108 108),(R (R Z966 u67 67) u84 84)⟩,⟨Z1871,Z5398,Z1871,Z1871⟩,⟨Z2672,Z6186,Z2672,Z2672⟩,⟨Z3561,(R Z7039 u88 88),Z3561,Z3561⟩⟩,⟨⟨Z1119,Z5073,(R Z7724 u108 108),Z1119⟩,⟨(R Z2108 u33 33),(R Z5525 u90 90),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2888,(R Z6370 u88 88),Z2888,Z2888⟩,⟨Z3793,Z7180,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3854,(R Z7208 u88 88),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1176 u88 88),(R Z5113 u90 90),Z7792,(R Z1176 u88 88)⟩,⟨(R u34 Z2144 34),(R Z5561 u90 90),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2940 113),Z6428,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,(R Z4244 u84 84),(R (R Z7315 u88 88) u108 108),Z512⟩,⟨Z1390,(R (R Z5237 u84 84) u100 100),Z1390,Z1390⟩,⟨(R u38 Z2353 38),(R Z5750 u96 96),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3120 u108 108),Z6642,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4408 u90 90),(R Z7499 u88 88),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5330 u90 90) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6088,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z6965,Z3317,Z3317⟩⟩,⟨⟨Z1044,Z4628,(R Z7638 u108 108),Z1044⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z5429 u90 90),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u113 Z2744 113),Z6234,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,(R Z7093 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z244,Z3880,Z7231,Z244⟩,⟨Z1235,(R Z5152 u100 100),Z7813,Z1235⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z5585 u90 90) u126 126),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2986,Z6470,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z622 15),Z4286,Z7349,(R u15 Z622 15)⟩,⟨Z1447,(R (R Z5265 u84 84) u96 96),Z1447,Z1447⟩,⟨Z2375,(R Z5776 u100 100),Z2375,Z2375⟩,⟨(R Z3175 u126 126),Z6696,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4454,(R Z7520 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5352 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),Z6120,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3451,Z6989,Z3451,Z3451⟩⟩,⟨⟨Z1075,Z4676,Z7677,Z1075⟩,⟨Z2006,(R Z5466 u100 100),Z2006,Z2006⟩,⟨Z2806,Z6284,Z2806,Z2806⟩,⟨Z3682,(R Z7123 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z4148 u96 96),Z7262,(R u79 Z346 79)⟩,⟨Z1290,(R (R Z5197 u84 84) u96 96),Z7842,Z1290⟩,⟨Z2243,Z5648,Z2243,Z2243⟩,⟨(R u63 Z3025 63),Z6520,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z689,Z4322,(R Z7404 u88 88),Z689⟩,⟨Z1495,(R Z5293 u84 84),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5840,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z6905,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z922,(R (R Z4516 u96 96) u100 100),(R (R Z7552 u88 88) u108 108),Z922⟩,⟨(R Z1817 u67 67),(R Z5374 u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2634 113),Z6158,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,Z7018,Z3510,Z3510⟩⟩,⟨⟨Z1091,Z4724,(R Z7707 u108 108),Z1091⟩,⟨(R u38 Z2044 38),Z5503,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2871,Z6338,Z2871,Z2871⟩,⟨Z3756,Z7162,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z4202 u84 84),(R Z7285 u108 108),(R u65 Z449 65)⟩,⟨Z1306,(R Z5216 u84 84),Z1306,Z1306⟩,⟨Z2319,(R (R (R Z5716 u96 96) u100 100) u126 126),Z2319,Z2319⟩,⟨Z3088,Z6604,Z3088,Z3088⟩⟩,⟨⟨Z717,Z4362,Z7443,Z717⟩,⟨Z1512,(R (R Z5312 u84 84) u126 126),Z1512,Z1512⟩,⟨(R u49 Z2515 49),Z6042,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6939,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z972,(R (R Z4552 u96 96) u126 126),Z7585,Z972⟩,⟨Z1885,Z5404,Z1885,Z1885⟩,⟨(R Z2694 u100 100),Z6200,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3574,Z7044,Z3574,Z3574⟩⟩,⟨⟨(R Z1123 u88 88),(R Z5078 u100 100),Z7729,(R Z1123 u88 88)⟩,⟨Z2116,(R (R (R Z5532 u90 90) u96 96) u100 100),Z2116,Z2116⟩,⟨Z2899,(R (R Z6382 u88 88) u108 108),Z2899,Z2899⟩,⟨Z3800,Z7184,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3827,Z7190,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1128 u88 88),Z5085,(R Z7771 u108 108),(R Z1128 u88 88)⟩,⟨Z2128,(R (R Z5540 u90 90) u96 96),Z2128,Z2128⟩,⟨(R Z2909 u88 88),(R Z6396 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z476,(R (R Z4214 u84 84) u100 100),Z7291,Z476⟩,⟨Z1314,(R (R Z5221 u84 84) u126 126),Z1314,Z1314⟩,⟨Z2338,(R Z5734 u96 96),Z2338,Z2338⟩,⟨Z3096,Z6616,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z726 15),(R Z4376 u90 90),Z7471,(R u15 Z726 15)⟩,⟨Z1517,(R Z5317 u100 100),Z1517,Z1517⟩,⟨(R u113 Z2527 113),Z6052,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z6948 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z981,(R Z4568 u100 100),(R Z7600 u108 108),Z981⟩,⟨(R Z1920 u102 102),Z5412,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,Z6210,Z2700,Z2700⟩,⟨Z3589,(R Z7054 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,(R Z7214 u88 88),(R u1 Z200 1)⟩,⟨Z1184,Z5136,Z7799,Z1184⟩,⟨Z2149,(R Z5569 u90 90),Z2149,Z2149⟩,⟨(R u113 Z2953 113),Z6442,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4254,Z7321,(R u79 Z550 79)⟩,⟨Z1396,(R (R Z5247 u84 84) u96 96),Z1396,Z1396⟩,⟨Z2358,(R Z5764 u100 100),Z2358,Z2358⟩,⟨(R u63 Z3125 63),(R Z6656 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4422,(R Z7505 u88 88),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5336 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6098,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z6976,Z3325,Z3325⟩⟩,⟨⟨Z1053,Z4644,(R Z7655 u108 108),Z1053⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5452,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u38 Z2769 38),Z6248,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3639,Z7101,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z3950,Z7239,(R u72 Z276 72)⟩,⟨Z1260,Z5168,(R Z7823 u108 108),Z1260⟩,⟨Z2189,(R Z5606 u96 96),Z2189,Z2189⟩,⟨Z3005,Z6482,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z646 79),Z4298,Z7374,(R u79 Z646 79)⟩,⟨Z1471,(R (R Z5271 u84 84) u100 100),Z1471,Z1471⟩,⟨(R Z2396 u102 102),(R (R Z5782 u100 100) u126 126),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3198,Z6710,Z3198,Z3198⟩⟩,⟨⟨Z878,(R Z4472 u96 96),(R Z7539 u88 88),Z878⟩,⟨Z1765,Z5361,Z1765,Z1765⟩,⟨Z2594,Z6136,Z2594,Z2594⟩,⟨Z3465,Z7006,Z3465,Z3465⟩⟩,⟨⟨Z1080,Z4688,Z7683,Z1080⟩,⟨Z2028,(R Z5471 u100 100),Z2028,Z2028⟩,⟨(R u127 Z2837 127),(R Z6294 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,(R Z7140 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4172,(R Z7267 u108 108),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1295,(R Z5203 u84 84),Z7851,Z1295⟩,⟨Z2250,(R Z5669 u100 100),Z2250,Z2250⟩,⟨(R u127 Z3051 127),Z6532,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z696,Z4338,Z7411,Z696⟩,⟨Z1501,(R Z5299 u84 84),Z1501,Z1501⟩,⟨Z2475,Z5860,Z2475,Z2475⟩,⟨(R u127 Z3251 127),Z6911,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z934,(R Z4530 u96 96),(R Z7562 u88 88),Z934⟩,⟨Z1824,(R Z5380 u100 100),Z1824,Z1824⟩,⟨Z2664,Z6170,Z2664,Z2664⟩,⟨Z3536,(R Z7028 u108 108),Z3536,Z3536⟩⟩,⟨⟨Z1096,(R (R Z5059 u84 84) u90 90),(R Z7713 u108 108),Z1096⟩,⟨(R u72 Z2076 72),(R (R Z5510 u90 90) u96 96),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2880,(R Z6352 u88 88),Z2880,Z2880⟩,⟨Z3762,Z7169,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R Z7197 u108 108),(R u65 Z31 65)⟩,⟨Z1142,Z5098,Z7779,Z1142⟩,⟨Z2134,(R (R Z5545 u90 90) u100 100),Z2134,Z2134⟩,⟨(R u49 Z2917 49),Z6406,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4226 u84 84),(R Z7302 u108 108),(R Z483 u12 12)⟩,⟨Z1366,(R (R (R Z5225 u84 84) u90 90) u100 100),Z1366,Z1366⟩,⟨Z2344,(R Z5740 u96 96),Z2344,Z2344⟩,⟨Z3106,Z6624,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4384 u90 90) u100 100),(R Z7489 u88 88),(R u15 Z732 15)⟩,⟨Z1534,Z5323,Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z6068,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z6955 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z995 u4 4),(R Z4578 u100 100),Z7617,(R Z995 u4 4)⟩,⟨(R u38 Z1927 38),(R Z5416 u126 126),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2727 113),Z6218,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,(R Z7083 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3873,Z7220,(R u65 Z226 65)⟩,⟨Z1191,(R Z5144 u96 96),Z7806,Z1191⟩,⟨(R u34 Z2153 34),(R Z5574 u90 90),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2961,Z6450,Z2961,Z2961⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4262,(R Z7338 u108 108),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1403,(R Z5255 u84 84),Z1403,Z1403⟩,⟨(R u38 Z2362 38),(R Z5769 u100 100),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3136 63),(R Z6674 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4438,(R Z7510 u88 88),(R u15 Z768 15)⟩,⟨Z1624,(R Z5341 u96 96),Z1624,Z1624⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6106,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3375,Z6980,Z3375,Z3375⟩⟩,⟨⟨Z1063,Z4652,Z7661,Z1063⟩,⟨Z1977,(R Z5457 u96 96),Z1977,Z1977⟩,⟨Z2792,Z6270,Z2792,Z2792⟩,⟨Z3649,Z7107,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z4134 u90 90),Z7244,(R u15 Z315 15)⟩,⟨Z1280,(R Z5186 u126 126),Z7831,Z1280⟩,⟨Z2229,(R Z5613 u100 100),Z2229,Z2229⟩,⟨(R Z3015 u90 90),Z6500,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4306,Z7385,(R u79 Z657 79)⟩,⟨Z1481,(R (R Z5275 u84 84) u100 100),Z1481,Z1481⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z5786 u100 100),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3202,Z6892,Z3202,Z3202⟩⟩,⟨⟨Z887,Z4488,(R Z7544 u88 88),Z887⟩,⟨(R Z1786 u33 33),(R Z5366 u96 96),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2610 49),Z6144,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z7010,Z3491,Z3491⟩⟩,⟨⟨Z1084,Z4700,Z7697,Z1084⟩,⟨(R u38 Z2032 38),Z5486,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2847 127),Z6308,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,Z7149,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z4188 u126 126),Z7275,(R u1 Z426 1)⟩,⟨Z1299,(R (R Z5207 u84 84) u126 126),Z1299,Z1299⟩,⟨Z2259,(R (R Z5709 u96 96) u100 100),Z2259,Z2259⟩,⟨(R u127 Z3062 127),Z6580,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z704,Z4348,(R Z7429 u108 108),Z704⟩,⟨Z1505,(R Z5304 u84 84),Z1505,Z1505⟩,⟨Z2494,Z5890,Z2494,Z2494⟩,⟨(R u127 Z3255 127),Z6916,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z961,(R Z4538 u96 96),Z7569,Z961⟩,⟨(R u34 Z1832 34),Z5394,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2668,(R Z6180 u88 88),Z2668,Z2668⟩,⟨Z3547,Z7033,Z3547,Z3547⟩⟩,⟨⟨Z1110,(R Z5066 u84 84),Z7721,Z1110⟩,⟨Z2095,(R (R Z5520 u90 90) u126 126),Z2095,Z2095⟩,⟨Z2884,(R Z6359 u88 88),Z2884,Z2884⟩,⟨Z3769,Z7175,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3847,(R Z7203 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1167,(R (R Z5105 u90 90) u100 100),(R Z7787 u108 108),Z1167⟩,⟨Z2139,(R (R Z5549 u90 90) u100 100),Z2139,Z2139⟩,⟨(R u49 Z2930 49),Z6420,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4238 u84 84),(R Z7309 u88 88),(R u76 Z489 76)⟩,⟨Z1381,(R (R Z5233 u84 84) u90 90),Z1381,Z1381⟩,⟨(R u38 Z2350 38),(R Z5747 u96 96),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3115,(R Z6636 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z747 79),(R Z4400 u90 90),(R Z7495 u88 88),(R u79 Z747 79)⟩,⟨(R (R Z1550 u96 96) u126 126),(R Z5327 u90 90),(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩,⟨(R u113 Z2535 113),(R Z6082 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),Z6959,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1032,Z4622,(R Z7626 u108 108),Z1032⟩,⟨(R u38 Z1932 38),(R (R Z5421 u90 90) u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2738 113),Z6228,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,(R Z7088 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3877,Z7225,(R u65 Z237 65)⟩,⟨Z1200,(R Z5149 u100 100),(R Z7810 u108 108),Z1200⟩,⟨Z2169,(R Z5581 u90 90),Z2169,Z2169⟩,⟨Z2981,Z6464,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z619 15),(R Z4272 u96 96),Z7344,(R u15 Z619 15)⟩,⟨Z1412,(R (R Z5262 u84 84) u96 96),Z1412,Z1412⟩,⟨(R u38 Z2366 38),(R (R Z5773 u100 100) u126 126),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3164 127),(R Z6686 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4448,(R (R Z7517 u88 88) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1630,Z5349,Z1630,Z1630⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6114 u88 88),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3417,Z6986,Z3417,Z3417⟩⟩,⟨⟨Z1071,Z4664,Z7670,Z1071⟩,⟨Z2001,(R Z5462 u96 96),Z2001,Z2001⟩,⟨(R (R Z2803 u102 102) u126 126),Z6278,(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3658,Z7117,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z4142,Z7257,(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1286 u90 90),(R (R Z5194 u84 84) u90 90),(R Z7836 u108 108),(R Z1286 u90 90)⟩,⟨(R Z2238 u108 108),Z5634,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3019 63),Z6512,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z669,(R Z4316 u90 90),Z7396,Z669⟩,⟨Z1492,(R Z5289 u84 84),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5835,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z6901,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z4510 u126 126),(R Z7549 u88 88),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5370 u96 96),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u113 Z2624 113),(R Z6152 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,Z7014,Z3498,Z3498⟩⟩,⟨⟨Z1088,Z4716,Z7703,Z1088⟩,⟨Z2038,Z5499,Z2038,Z2038⟩,⟨Z2855,(R Z6330 u108 108),Z2855,Z2855⟩,⟨Z3735,Z7157,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4196 u84 84),Z7280,(R u65 Z441 65)⟩,⟨Z1303,(R (R Z5212 u84 84) u100 100),Z1303,Z1303⟩,⟨Z2295,(R (R Z5713 u96 96) u100 100),Z2295,Z2295⟩,⟨Z3085,Z6594,Z3085,Z3085⟩⟩,⟨⟨Z714,Z4356,Z7437,Z714⟩,⟨Z1509,(R (R Z5309 u84 84) u126 126),Z1509,Z1509⟩,⟨(R (R Z2505 u80 80) u108 108),Z6036,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u127 Z3260 127),(R Z6932 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4546 u96 96),Z7575,(R (R Z967 u67 67) u84 84)⟩,⟨(R u38 Z1873 38),Z5399,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2673,Z6188,Z2673,Z2673⟩,⟨Z3563,Z7040,Z3563,Z3563⟩⟩,⟨⟨Z1120,(R Z5074 u90 90),(R Z7725 u108 108),Z1120⟩,⟨Z2110,(R Z5528 u90 90),Z2110,Z2110⟩,⟨Z2891,(R Z6372 u88 88),Z2891,Z2891⟩,⟨Z3794,Z7181,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3858,(R (R Z7210 u88 88) u108 108),(R u1 Z103 1)⟩,⟨(R Z1177 u88 88),(R (R Z5114 u90 90) u126 126),Z7793,(R Z1177 u88 88)⟩,⟨(R u34 Z2145 34),(R Z5562 u90 90),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2943 113),(R Z6430 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4246 u84 84),(R Z7316 u88 88),(R u15 Z531 15)⟩,⟨Z1392,(R Z5240 u84 84),Z1392,Z1392⟩,⟨Z2354,(R (R Z5751 u96 96) u126 126),Z2354,Z2354⟩,⟨(R Z3121 u108 108),Z6644,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4414 u90 90),(R Z7500 u88 88),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5332 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z6090,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,Z6971,Z3318,Z3318⟩⟩,⟨⟨Z1046,Z4632,Z7640,Z1046⟩,⟨(R u38 (R u34 Z1936 34) 38),(R (R Z5430 u90 90) u126 126),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u113 Z2745 113),(R Z6238 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z7094 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3881,(R Z7233 u108 108),Z247⟩,⟨Z1236,(R Z5153 u100 100),Z7814,Z1236⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z5586 u90 90) u126 126),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2989,Z6472,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z630 15),Z4288,Z7350,(R u15 Z630 15)⟩,⟨Z1452,(R (R Z5266 u84 84) u96 96),Z1452,Z1452⟩,⟨Z2378,(R Z5777 u100 100),Z2378,Z2378⟩,⟨Z3194,Z6700,Z3194,Z3194⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4456,(R Z7532 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5353 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6122,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,Z6990,Z3452,Z3452⟩⟩,⟨⟨Z1076,Z4678,(R Z7678 u108 108),Z1076⟩,⟨Z2009,(R Z5467 u100 100),Z2009,Z2009⟩,⟨(R u63 Z2814 63),Z6286,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3683,Z7125,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z4152 u100 100),Z7263,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1291,(R (R Z5198 u84 84) u100 100),(R Z7845 u108 108),Z1291⟩,⟨Z2244,(R (R Z5653 u96 96) u100 100),Z2244,Z2244⟩,⟨(R u63 Z3037 63),Z6522,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,(R Z4326 u96 96),(R (R Z7406 u88 88) u108 108),Z690⟩,⟨Z1496,(R Z5294 u84 84),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5841,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z6906,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z923,(R Z4522 u96 96),(R Z7556 u88 88),Z923⟩,⟨(R u34 Z1819 34),(R Z5375 u100 100),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2635 113),Z6162,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,Z7020,Z3517,Z3517⟩⟩,⟨⟨Z1092,(R Z4726 u126 126),Z7708,Z1092⟩,⟨Z2047,Z5504,Z2047,Z2047⟩,⟨Z2872,Z6344,Z2872,Z2872⟩,⟨Z3758,(R Z7163 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4204 u84 84),(R Z7286 u108 108),(R u65 Z450 65)⟩,⟨Z1307,(R Z5217 u84 84),Z1307,Z1307⟩,⟨Z2326,(R Z5728 u96 96),Z2326,Z2326⟩,⟨Z3091,Z6608,Z3091,Z3091⟩⟩,⟨⟨(R Z718 u80 80),Z4364,Z7454,(R Z718 u80 80)⟩,⟨Z1513,(R Z5313 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2518 49),Z6044,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z6940,Z3264,Z3264⟩⟩,⟨⟨Z974,(R Z4560 u100 100),Z7586,Z974⟩,⟨Z1911,Z5405,Z1911,Z1911⟩,⟨(R (R Z2696 u84 84) u100 100),Z6202,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3575,Z7046,Z3575,Z3575⟩⟩,⟨⟨(R Z1124 u88 88),Z5081,Z7730,(R Z1124 u88 88)⟩,⟨Z2119,(R (R Z5535 u90 90) u96 96),Z2119,Z2119⟩,⟨Z2902,(R (R Z6384 u88 88) u108 108),Z2902,Z2902⟩,⟨Z3810,Z7185,Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34485 ok34485)

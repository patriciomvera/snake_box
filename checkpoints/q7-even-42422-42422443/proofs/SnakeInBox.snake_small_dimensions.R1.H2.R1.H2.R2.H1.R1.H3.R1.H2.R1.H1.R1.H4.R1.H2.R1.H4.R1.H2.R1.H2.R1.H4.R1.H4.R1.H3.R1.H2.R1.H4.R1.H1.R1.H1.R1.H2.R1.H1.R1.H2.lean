import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440975) (lf 57349) (lf 57349)) (node (lf 221199) (lf 1134990677302902808) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 1008923978100293710) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 7305793435686459179020) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760605869320014209028) (lf 3473785) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 164933992292364) (lf 9150368772665060474908) (lf 164933992292364) (lf 164933992292364)) (node (lf 12396716465226405969936) (lf 122605479493652) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 66528306159669) (lf 127554489745446) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745222795) (lf 117660831105068) (lf 11745222795) (lf 11745222795)) (node (lf 1107986125593821334) (lf 138553498501160) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733439179) (lf 945863680263340100) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 14093746258) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 136354475565176) (lf 14429659287) (lf 14429659287)) (node (lf 98530627489893313900199942) (lf 1008923976355463220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 108860778528776) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 120952453791800) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 7379508360984463310872) (lf 2214797329) (lf 2214797329)) (node (lf 51132727140421) (lf 1117024664016584816) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 9002920912068589207564) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 878287698908119056) (lf 2885787659) (lf 2885787659)) (node (lf 1433745) (lf 9150666010240467468316) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 1826896) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 108863597101106) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956873) (lf 123158390014004) (lf 9731956873) (lf 9731956873)) (node (lf 12550824107) (lf 900822184887795756) (lf 12550824107) (lf 12550824107)) (node (lf 68725718605901) (lf 122608834936902) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599029) (lf 1098969576328593446) (lf 16980599029) (lf 16980599029))) (node (node (lf 48932092911641) (lf 79167790317584) (lf 48932092911641) (lf 48932092911641)) (node (lf 1646665) (lf 1008923976489680950) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 990866690986672136) (lf 15638241477) (lf 15638241477)) (node (lf 3457321) (lf 909834882774548548) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 1008908581313396760) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713499443340) (lf 122604673957896) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 107762072190996) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 89620398538776) (lf 24740957921293) (lf 24740957921293)) (node (lf 6863008549520194945170) (lf 918833285130780712) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134155184144532) (lf 882796792805621798) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577880279) (lf 884792) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 14161240211) (lf 14161240211)) (node (lf 2072733) (lf 1117010363385823276) (lf 2072733) (lf 2072733)) (node (lf 15101304989) (lf 14966161488) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 9002956961756329164850) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 1008908580776525840) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 7600977402648716738632) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 74774039166984) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375413) (lf 108857557385286) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 32438613270539) (lf 9150548914451132366872) (lf 32438613270539) (lf 32438613270539)) (node (lf 8781650092016033906830) (lf 122604942622732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 1044916484390191124) (lf 7852679251) (lf 7852679251))) (node (node (lf 918813498284261508) (lf 878301993364799516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443154581) (lf 1116994970222805032) (lf 16443154581) (lf 16443154581)) (node (lf 1108007568553853078) (lf 1004418177570586674) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445145505848) (lf 13288439878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516339658901) (lf 1135019269370642508) (lf 99516339658901) (lf 99516339658901)) (node (lf 11953832472922519257092) (lf 1008926174976098350) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101313244) (lf 120953527591004) (lf 15101313244) (lf 15101313244)) (node (lf 3293449) (lf 111056043720760) (lf 3293449) (lf 3293449))) (node (node (lf 10478164980977407000588) (lf 1008892088638734360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 58829979639883) (lf 1135030264822464584) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 127552744914956) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 134148203937872) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 516111) (lf 918817891967926296) (lf 516111) (lf 516111)) (node (lf 8634058124478159274122) (lf 1080987069696573518) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712109) (lf 882782498684698636) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567594852366) (lf 9150422815860589019164) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 14966669354) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681444) (lf 11408965674) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 138551552344108) (lf 13892968591) (lf 13892968591)) (node (lf 31339772715033) (lf 900815587817930796) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733373595) (lf 990899676537126980) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 884824) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 138553498501187) (lf 14429642887) (lf 14429642887)) (node (lf 127007486189767) (lf 1080987067951743028) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925283) (lf 9127526408) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 120953527566392) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 8043591147639215128600) (lf 1368227) (lf 1368227)) (node (lf 51132727140365) (lf 122604942254092) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 1098955282677628940) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 819744752043212816) (lf 9597722763) (lf 9597722763)) (node (lf 16107552912) (lf 109955994976296) (lf 16107552912) (lf 16107552912)) (node (lf 16443400389) (lf 1826904) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 11946098738) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 1135014320561684532) (lf 1543675923) (lf 1543675923)) (node (lf 16845856939) (lf 981894675969933356) (lf 16845856939) (lf 16845856939)) (node (lf 1567320846287716428) (lf 111057050468426) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1056879) (lf 1098971775351849002) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252200188107210760) (lf 918813493921382416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 40136939708425) (lf 1117015865104990262) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 7305793433487435923464) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 107758045757508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 7896107267041817853976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 122604674023432) (lf 1695823) (lf 1695823)) (node (lf 70926084186193) (lf 115458653700116) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 81000834017446539126980612) (lf 837759151089598488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8929061901273685835922) (lf 837769590141796392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587159) (lf 1044926379995160614) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 13153992772) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 1135009371618508858) (lf 29139004497941) (lf 29139004497941)) (node (lf 516143) (lf 138553498501164) (lf 516143) (lf 516143)) (node (lf 16980353229) (lf 990907373118521426) (lf 16980353229) (lf 16980353229)) (node (lf 8658034801) (lf 107757508788280) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 9150503874056812068880) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745161) (lf 9298077857433082495048) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129453998121) (lf 666609714423037964) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408183) (lf 111056580640842) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 1117015863091724312) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434569) (lf 1004393986301149204) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 81371108868116) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 1116999920441557020) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 1117002666804314152) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882073) (lf 107758515421240) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712122612) (lf 13556711498) (lf 16712122612) (lf 16712122612))) (node (node (lf 12147957909) (lf 1135020368882270286) (lf 12147957909) (lf 12147957909)) (node (lf 13758963909) (lf 7379517383576880857140) (lf 13758963909) (lf 13758963909)) (node (lf 876645) (lf 76974940848136) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 1044946171204288568) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 83565836828696) (lf 10537361549) (lf 10537361549)) (node (lf 99740291179273090748661770) (lf 8855365009061525962828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992019110461640) (lf 8560036924712169029644) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260741) (lf 134148204101712) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 286739) (lf 286739)) (node (lf 1269903) (lf 6641611576436974796824) (lf 1269903) (lf 1269903)) (node (lf 59928820162635) (lf 1008926177660452950) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 7453376395475658784780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 684626317392527492) (lf 3506557) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452267) (lf 8043699236229295472668) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 1826872) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250566708) (lf 115460130095146) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 18143082815497) (lf 819754099167117364) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279119913) (lf 918833285130780716) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855771) (lf 122608700719172) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 15570141288) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945346069) (lf 6641512492847125954576) (lf 48929945346069) (lf 48929945346069)) (node (lf 127008023109831) (lf 1008908583326662710) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 134149546344456) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 134148204101688) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 7379517368183718068248) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 9127583752) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 1098955282677694476) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 981891930814890000) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 136347495268392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832672917) (lf 15571083368) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 13153894456) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 123157517459510) (lf 5570453523) (lf 5570453523)) (node (lf 1126002723126591642) (lf 1135017065582231596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218715) (lf 111057922941002) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007679) (lf 97863783088178) (lf 1007679) (lf 1007679))) (node (node (lf 10268885128) (lf 123154966347792) (lf 10268885128) (lf 10268885128)) (node (lf 57730333745223) (lf 7527172404258653405242) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 882780301003620360) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 1098986069003206724) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 9298059816646293913624) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 1004400582834143244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 134150351650836) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 86321394720907) (lf 963859940656201752) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 963870381587218472) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 1004400584847409194) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295481) (lf 13154222148) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182836931262867980292) (lf 123158725681224) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 614467) (lf 1008905284254859310) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 122609640243282) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 1044942872669356088) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 1008926172962832400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595131529) (lf 8855365006862502707272) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 9395699724) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309881) (lf 111057922883658) (lf 3309881) (lf 3309881)))) (node (node (node (lf 22541666164741) (lf 3539313) (lf 22541666164741) (lf 22541666164741)) (node (lf 837765199679471754) (lf 9298275989428408090648) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388905489) (lf 1004413777510744084) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 11140530214) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 109964249595944) (lf 5301723147) (lf 5301723147)) (node (lf 100617327796375) (lf 1117004865827602472) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900403601495359512) (lf 14965932088) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389615707) (lf 14093533264) (lf 8389615707) (lf 8389615707))) (node (node (lf 6641530511650192507012) (lf 1080981571400237142) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15369609413) (lf 7527172400960118521908) (lf 15369609413) (lf 15369609413)) (node (lf 106994141370981130044981282) (lf 81372987424776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 5906235448) (lf 3522833) (lf 3522833))) (node (node (lf 121506572181645) (lf 837753097467265048) (lf 121506572181645) (lf 121506572181645)) (node (lf 113813212455051) (lf 9150548943038434689100) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925227) (lf 891789696731381772) (lf 1925227) (lf 1925227)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 8855220865286147522584) (lf 1826959) (lf 1826959)) (node (lf 42336231399437) (lf 1135030265761988694) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 7748542315054057996300) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 900803498022609030) (lf 3408255) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96218744414351) (lf 1008926173768138780) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 14966898758) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 11409391658) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389081661512728588) (lf 963877534721294388) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1531963) (lf 963870381587218476) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 108858027212870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227553884) (lf 7748434242956652068902) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 31337759285257) (lf 9297843639466133225488) (lf 31337759285257) (lf 31337759285257)) (node (lf 7896134315035445444742) (lf 9150485880549023481910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852630117) (lf 891787497708126216) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 8560181070686570725444) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137479) (lf 8855256894083166552088) (lf 56628540137479) (lf 56628540137479)) (node (lf 121509793849485) (lf 891787499385962504) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 91269397528596) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 123158389719056) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 123156979630120) (lf 133603213615283) (lf 133603213615283)) (node (lf 120960373522580) (lf 16375513183) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130803) (lf 14093533240) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 14161191059) (lf 14161191059)) (node (lf 16980074677) (lf 1117004865827602476) (lf 16980074677) (lf 16980074677)) (node (lf 139103053766861) (lf 6376063056) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 7748515314347014651954) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 8043591143241168617488) (lf 6107144219) (lf 6107144219)) (node (lf 57729796874309) (lf 1008923976758116410) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 74772696924168) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 990899677409542212) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 1333122667058085896) (lf 1008919576429838360) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1071978770998051014) (lf 76972190007308) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175186152) (lf 7305712375291212873748) (lf 16175186152) (lf 16175186152))) (node (node (lf 112710479126669) (lf 1116999920173121560) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716797751741530132) (lf 1135007169977434152) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116066455) (lf 1004410480989077554) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 115462009143366) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10268876947) (lf 123158993854540) (lf 10268876947) (lf 10268876947)) (node (lf 1663171) (lf 1008918478394589230) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 127550328922200) (lf 1843423) (lf 1843423)) (node (lf 3490055) (lf 990900775847247928) (lf 3490055) (lf 3490055))) (node (node (lf 51129237020685) (lf 9150666003643397701648) (lf 51129237020685) (lf 51129237020685)) (node (lf 127556839325832) (lf 9298122893429356281928) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789404873) (lf 9395896332) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473723) (lf 115455969345616) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 123155771621404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396576851988690042896) (lf 81370236518420) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16309182643) (lf 11140726822) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 98966985670700) (lf 9731956875) (lf 9731956875)) (node (lf 100617260679318) (lf 1117010363385823272) (lf 100617260679318) (lf 100617260679318)) (node (lf 104575551798932480008470554) (lf 14966161464) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 884816) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 123159933640794) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 93467615510536) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 134148203872312) (lf 3293461) (lf 3293461))) (node (node (lf 270363) (lf 963853888912687128) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 1117015866581385292) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 990868890009927692) (lf 7181262891) (lf 7181262891)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 90117) (lf 90117)) (node (lf 778267) (lf 810731499300421656) (lf 778267) (lf 778267)) (node (lf 8043708269824413548682) (lf 8855401038958056620110) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 7453367388276404027404) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122371432583) (lf 3506553) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 1008905283046899740) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1099000914557960212) (lf 1728595) (lf 1728595)) (node (lf 68727597867109) (lf 11140956198) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706443) (lf 15033720876) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813353) (lf 1117024657037197352) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139091) (lf 1004418178778546244) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 134154512400466) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 136354475827320) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 9298122882434240004148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 111059801817096) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 127550328864824) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 7527082313574408159256) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 1135039062526099568) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211051) (lf 76971720179724) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033271307) (lf 107212047745040) (lf 5033271307) (lf 5033271307)) (node (lf 1974447) (lf 9298275991627431346204) (lf 1974447) (lf 1974447)) (node (lf 14832787653) (lf 14093639762) (lf 14832787653) (lf 14832787653)) (node (lf 16712114405) (lf 111062620389426) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940489) (lf 1080962877555081268) (lf 9731940489) (lf 9731940489)) (node (lf 12550824091) (lf 123157785034796) (lf 12550824091) (lf 12550824091)) (node (lf 51133398229021) (lf 1099000917913403462) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599005) (lf 909818391442309158) (lf 16980599005) (lf 16980599005))) (node (node (lf 48932092846089) (lf 810727101253877776) (lf 48932092846089) (lf 48932092846089)) (node (lf 44535120453701) (lf 8855401025763917086774) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1044909887320424456) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 8117477227315245695044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 8855274908481676066840) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027404) (lf 945830694914506760) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856946257) (lf 108861583835156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 42333143965709) (lf 810737553325326360) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273753084066) (lf 123157382332456) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 1004410480183771174) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 16375513144) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 1080971125435793466) (lf 14161436819) (lf 14161436819)) (node (lf 138550948823196) (lf 123159932780588) (lf 138550948823196) (lf 138550948823196)) (node (lf 139103322218701) (lf 134155384815696) (lf 139103322218701) (lf 139103322218701)) (node (lf 137455464202462) (lf 1044932977333436466) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 12550643867) (lf 1008916277358034960) (lf 12550643867) (lf 12550643867)) (node (lf 57730333810761) (lf 1008918480139419720) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 9003001974662858768392) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 1044943972181082182) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 1008926173499703320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523156041) (lf 1099000914021089292) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 81371108671508) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095555379338) (lf 918841536836894748) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134152566751380) (lf 918844280247222312) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798001593970114710) (lf 122607492595762) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 134153707094086) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537345173) (lf 123159128072270) (lf 10537345173) (lf 10537345173)) (node (lf 97926681079912863791333380) (lf 1080987067549089838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101313244) (lf 122610311331932) (lf 15101313244) (lf 15101313244)) (node (lf 3326217) (lf 945866977925742648) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875768844) (lf 8855139800492854706200) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 50033081278475) (lf 9298239987019668127816) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803273) (lf 9396125708) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178821) (lf 120953527566416) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3211601) (lf 90119) (lf 90119)) (node (lf 778255) (lf 963853888912719896) (lf 778255) (lf 778255)) (node (lf 1679437) (lf 1117015866715603022) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 8117450174931155845132) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 110510650499205) (lf 3391869) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594819598) (lf 7896107269240841109532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 11946156082) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681396) (lf 107763548586026) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7600842263877932630150) (lf 878300895061114926) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 123156979630124) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139035) (lf 1004423676336767044) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 16375513176) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 138553499082876) (lf 14429905047) (lf 14429905047)) (node (lf 113812943986823) (lf 1117015864970772532) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990851) (lf 120955406614536) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 1098999263142838328) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 1008905282778464280) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 122608834625599) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 945832894810177548) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 837759150552727568) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 112155286667304) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 14764728412) (lf 14161584277) (lf 14161584277)) (node (lf 16980549813) (lf 127555295051826) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812111379) (lf 837769597188259894) (lf 1812111379) (lf 1812111379)) (node (lf 16845856923) (lf 123158724673580) (lf 16845856923) (lf 16845856923)) (node (lf 1567303803656044572) (lf 122609103208522) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 1056863) (lf 7305793452179133595690) (lf 1056863) (lf 1056863))) (node (node (lf 84122774184073) (lf 123154966315024) (lf 84122774184073) (lf 84122774184073)) (node (lf 48933703852103) (lf 1135030263614505014) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 882780299124572168) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 990899676335702084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1008916277894905880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139655) (lf 1044909887320743944) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084153425) (lf 9932832788) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 81000834017453136398098442) (lf 900803493189935128) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1482805) (lf 900819985864507432) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 91266713640998) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150697582724241866934) (lf 115461874925636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 1135014320964337722) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1597507) (lf 1117024657037197356) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 1004423677276291154) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 945863679390810168) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 1008919575892967440) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147973) (lf 7896134315027861192776) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 91268860657676) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 1044946171204337738) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 1135030261601239064) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523123217) (lf 122605479067668) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 81371108933652) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 10939105320) (lf 1140973579) (lf 1140973579)) (node (lf 93694038668630720082395158) (lf 1135017065582231592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426767385) (lf 122608834625592) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712122600) (lf 127556905664586) (lf 16712122600) (lf 16712122600))) (node (node (lf 10537312389) (lf 981902379597906006) (lf 10537312389) (lf 10537312389)) (node (lf 125907840344261) (lf 7896026217641687826484) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 6124949611188743929864) (lf 942181) (lf 942181)) (node (lf 3408145) (lf 111057922768952) (lf 3408145) (lf 3408145))) (node (node (lf 121506572230797) (lf 783709901133512728) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233316286277107722) (lf 9150512914241415659596) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117020816129425608) (lf 801717703244398604) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293509) (lf 1099005860212736104) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 6715398552731947221016) (lf 1826971) (lf 1826971)) (node (lf 44535388921869) (lf 9150566962934502342742) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722466349) (lf 891789697402585100) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 1008918477186629660) (lf 11745419407) (lf 11745419407)) (node (lf 16309215443) (lf 13154115652) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 11409227818) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361882121) (lf 837768497676632116) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279119897) (lf 123157382332460) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407790235) (lf 122608834707526) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419804) (lf 134155988795496) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48929945346057) (lf 7379382255796850196496) (lf 48929945346057) (lf 48929945346057)) (node (lf 118211393151111) (lf 7527172402059630149686) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315726437) (lf 765686707202113544) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 7453376426261984362564) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 7527091320773662916632) (lf 56628003282983) (lf 56628003282983)) (node (lf 59929625468941) (lf 14966390792) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 990868891083964428) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 123154966274064) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 138546786959400) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482261) (lf 884799) (lf 16443482261) (lf 16443482261)) (node (lf 8121147479) (lf 13288128568) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 123158390030390) (lf 10134659219) (lf 10134659219)) (node (lf 1532085) (lf 963882476215304236) (lf 1532085) (lf 1532085)) (node (lf 14832853197) (lf 122609103372362) (lf 14832853197) (lf 14832853197)) (node (lf 974943) (lf 1098976173398360114) (lf 974943) (lf 974943))) (node (node (lf 10268868744) (lf 1116971880478507024) (lf 10268868744) (lf 10268868744)) (node (lf 48933166964745) (lf 1008916280176607290) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 891787498379329544) (lf 15638257863) (lf 15638257863)) (node (lf 3440943) (lf 945863681135755332) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 1008918476918194200) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 882782499154460684) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 747678905762365460) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 112709673787531) (lf 963877532842246168) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864341) (lf 123157516566568) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 1004418177033715754) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926621122649) (lf 134153572876356) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10182836931263069331460) (lf 927853686511222860) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 680003) (lf 1008906383766503470) (lf 680003) (lf 680003)) (node (lf 778331) (lf 1099000918718709842) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 107759387836472) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 1080987065535823888) (lf 1286173) (lf 1286173)) (node (lf 127556839325892) (lf 1008923977697640520) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751488355205487591464) (lf 107761535320076) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359035) (lf 990902975944425546) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944579064422562) (lf 819740897712603164) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843418129) (lf 122605479264276) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880243) (lf 107763280150566) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239495) (lf 117660831105064) (lf 3154239495) (lf 3154239495)) (node (lf 135801968418983) (lf 1135019264605519912) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248486395928) (lf 122609640030264) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8389615675) (lf 720976) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1117010368419266646) (lf 1237015) (lf 1237015)) (node (lf 13758931077) (lf 7896107282434980642868) (lf 13758931077) (lf 13758931077)) (node (lf 1892581) (lf 8117233999950018412552) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 120952453726264) (lf 3178773) (lf 3178773))) (node (node (lf 14832345237) (lf 900803493189976088) (lf 14832345237) (lf 14832345237)) (node (lf 129207314784459) (lf 1008926176989364300) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449976939) (lf 909804095509299212) (lf 7449976939) (lf 7449976939)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 1335429) (lf 1335429)) (node (lf 122056126677134) (lf 9150368770466037219352) (lf 122056126677134) (lf 122056126677134)) (node (lf 59929625469003) (lf 1080987070501879898) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630434348) (lf 909804096448970764) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 900803498022609028) (lf 3506559) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403384971431) (lf 1080987066341130268) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 13556768842) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 134151828045866) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389081661512728584) (lf 981883680853491747) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11584834533905444192282) (lf 123157516566572) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029609626) (lf 122608834773062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050675347548) (lf 882796790993584166) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 48929945329673) (lf 702640709391581200) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486430125394151096454) (lf 1008918478931460150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 909801896486043656) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 891820485607211076) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3195229) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 9150404799263056248856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 1004411577682149384) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 93468420816916) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 1080971122617221136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602810945683) (lf 1116988373152940072) (lf 133602810945683) (lf 133602810945683)) (node (lf 134155184259220) (lf 16376389748) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130791) (lf 720952) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 927848738104918074) (lf 12013723795) (lf 12013723795)) (node (lf 16980074653) (lf 123159127375916) (lf 16980074653) (lf 16980074653)) (node (lf 121510733389981) (lf 14965997648) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 882803390747803698) (lf 2056415) (lf 2056415))) (node (node (lf 6107127827) (lf 1008905282241593360) (lf 6107127827) (lf 6107127827)) (node (lf 44535120437257) (lf 1080987068354396218) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1044909887320621064) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 1098986069003436100) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 8855364980474223640600) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 999912930287337614) (lf 122604942458892) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 7748434233061047418900) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 810737553593761820) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170901) (lf 900822184887795752) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568553951430) (lf 1004411580500721714) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66527500640313) (lf 13288276038) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312403) (lf 123158993141827) (lf 10537312403) (lf 10537312403)) (node (lf 1728707) (lf 9150503890549486485550) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 127558314950744) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 1044943972181000248) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 9298275985030361579536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127556839309448) (lf 1008926176720928840) (lf 127556839309448) (lf 127556839309448)) (node (lf 136904835915977) (lf 115458116829196) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 120952453791824) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 1116978477548240924) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553901283135817486237712) (lf 122605479329812) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9224480056519836713138) (lf 115459861659686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 102265520603180) (lf 9731956871) (lf 9731956871)) (node (lf 135252212596902) (lf 123159932780584) (lf 135252212596902) (lf 135252212596902)) (node (lf 104576584825608357357961242) (lf 891820484734795844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 16375513168) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 1080983770423492698) (lf 10268893331) (lf 10268893331)) (node (lf 47834058006599) (lf 1008918478797242420) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 97865662087176) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 1044950569250865208) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 123155503185944) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 1135030265090900044) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 1044912086343680012) (lf 16040943819) (lf 16040943819)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 155653) (lf 155653)) (node (lf 188431) (lf 819738698689380376) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 9150548944137946316878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1126030764498567338) (lf 882782498147827724) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (node (lf 25841409253391) (lf 8855256896282189807644) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 14966636582) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867061) (lf 134151559610406) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 15033983020) (lf 11745222791) (lf 11745222791)) (node (lf 31339772813337) (lf 1135039055815114792) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439131) (lf 107758515585092) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 14764703832) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 138553498501155) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 1008926175378751540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 9127460872) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 7248478264) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 7600869289869380583448) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 1135043460572610680) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 990868890010124300) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885804043) (lf 810737552788455440) (lf 2885804043) (lf 2885804043)) (node (lf 16174669969) (lf 98959536521256) (lf 16174669969) (lf 16174669969)) (node (lf 16443482323) (lf 14966997074) (lf 16443482323) (lf 16443482323)) (node (lf 136905641205941) (lf 11946033202) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 79724123619464) (lf 1080971125033140276) (lf 79724123619464) (lf 79724123619464)) (node (lf 16845856947) (lf 918844280247222316) (lf 16845856947) (lf 16845856947)) (node (lf 68725718605853) (lf 122609103142986) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549853) (lf 891806189405798442) (lf 16980549853) (lf 16980549853))) (node (node (lf 84626873552489231146975240) (lf 819734300642836496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 48933166964805) (lf 1008926175512969270) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155989721284) (lf 74774038904840) (lf 134155989721284) (lf 134155989721284)) (node (lf 3244331) (lf 909834884116725828) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 9150422813661565763608) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 1004418174752014344) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 111060607123476) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42334217707533) (lf 878300893584719896) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 1080962874132037672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 1004413778718703654) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 108864805060676) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1116994973108994106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 131956428636204) (lf 516155) (lf 516155)) (node (lf 123709890863261) (lf 115455096979538) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067577) (lf 891820483057057848) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698127515) (lf 9298059812248247402512) (lf 14698127515) (lf 14698127515)) (node (lf 48933703852041) (lf 8855355999663247949896) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642313) (lf 1098953083654602760) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 945864780647383110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 9150566928849641881624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434573) (lf 9932890132) (lf 62127843434573) (lf 62127843434573)) (node (lf 8255332403) (lf 909808495837659156) (lf 8255332403) (lf 8255332403))) (node (node (lf 918820095354028164) (lf 963877533110681628) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499191) (lf 123158724673576) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 122607492759602) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905708437736) (lf 13556645962) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 99516071190661) (lf 123159128334414) (lf 99516071190661) (lf 99516071190661)) (node (lf 11953940559313576148996) (lf 1117015864568119342) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1843422) (lf 127550597431391) (lf 1843422) (lf 1843422)) (node (lf 3178765) (lf 111056580591672) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 9150287705672744402968) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385855918146) (lf 8043708269816829296716) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9150666052579048063176) (lf 134149814779916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 127550597431376) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 86441664369572614215221262) (lf 123155503218712) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535388921925) (lf 1135030265225117774) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722662957) (lf 882782500026875916) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452199) (lf 1008916278163341340) (lf 11745452199) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 14966734898) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724918087124272316468) (lf 108863060230186) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187857) (lf 123156980588590) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 819754091852234796) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 1044942872669577284) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 127558113624156) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7896026202252887867526) (lf 1135043458626453624) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127008023060679) (lf 1135030263480287284) (lf 127008023060679) (lf 127008023060679)) (node (lf 1597603) (lf 127552476479496) (lf 1597603) (lf 1597603)) (node (lf 3490077) (lf 127550597431352) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 8855247886883911794712) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 666607518017028104) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 1044912086343942156) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 918841536031588368) (lf 11476770955) (lf 11476770955)) (node (lf 32439284441139) (lf 15032746024) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 14967079004) (lf 16443400341) (lf 16443400341)) (node (lf 16443547829) (lf 11946262578) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422724115) (lf 963877534855512118) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 1080973869248479276) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492372788972978204) (lf 990902975072010314) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007727) (lf 882803388063350834) (lf 1007727) (lf 1007727))) (node (node (lf 84122707067016) (lf 1116971880478474256) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729796874311) (lf 9150666024534118629430) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 882780299661443080) (lf 6912794663) (lf 6912794663)) (node (lf 3522861) (lf 1044942872669454404) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8855337958876459368472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806791) (lf 9396019212) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577380161132323242088) (lf 127553281785876) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017453136196747268) (lf 918823944382414872) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638579221) (lf 918834384642424872) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 122606687453222) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 13154058308) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331474) (lf 927851487487967304) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 565315) (lf 1135043453861691436) (lf 565315) (lf 565315)) (node (lf 16980353181) (lf 1044950569250971730) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 107758045659192) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 9150512881256066826256) (lf 14698111115) (lf 14698111115)) (node (lf 110514274869385) (lf 8043708267617806041160) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820872) (lf 93467883945996) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473719) (lf 111057922818122) (lf 3473719) (lf 3473719)))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 22541129293831) (lf 22541129293831)) (node (lf 129204361715851) (lf 9150666008041444212760) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 1004410478975811604) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 93469628776486) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 100066497314856) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 123158993141800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486510664) (lf 122609103093816) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16712106216) (lf 13556875338) (lf 16712106216) (lf 16712106216))) (node (node (lf 12147990677) (lf 123159664943190) (lf 12147990677) (lf 12147990677)) (node (lf 15369576645) (lf 1008906384169156660) (lf 15369576645) (lf 15369576645)) (node (lf 942183) (lf 630578718380752904) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 1098989367538040888) (lf 3457297) (lf 3457297))) (node (node (lf 14832345243) (lf 810731499300388888) (lf 14832345243) (lf 14832345243)) (node (lf 120410416455883) (lf 8043744298613848326220) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465800) (lf 7305712370893166362636) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 1106053) (lf 1106053)) (node (lf 1237135) (lf 7379481339386699038744) (lf 1237135) (lf 1237135)) (node (lf 51132458688581) (lf 1080987070233444438) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 891789699281633292) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 1008919576698273820) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 14966882372) (lf 14430134419) (lf 14430134419)) (node (lf 16712114419) (lf 120957688315946) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035172900632860393480) (lf 900827139937992756) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279021593) (lf 900819985864507436) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 945864779774967878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619436) (lf 16375513196) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48932092846103) (lf 1008889889078575120) (lf 48932092846103) (lf 48932092846103)) (node (lf 127007486173319) (lf 7896107283534492270646) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852597349) (lf 801715507710803976) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 891820483728162884) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3473755) (lf 872488965) (lf 872488965)) (node (lf 30239321546759) (lf 7896026202248525037592) (lf 30239321546759) (lf 30239321546759)) (node (lf 121509793849541) (lf 1004393985495842824) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 9003056020057410568204) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 123156242235408) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 819750793317302312) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443285653) (lf 884831) (lf 16443285653) (lf 16443285653)) (node (lf 8121147447) (lf 13556596792) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1080963977066709046) (lf 10403094675) (lf 10403094675)) (node (lf 1532061) (lf 123158993141804) (lf 1532061) (lf 1532061)) (node (lf 16980353243) (lf 1099000918181838922) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 7305793456577180106802) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 1008901983706660880) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 1008918479199895610) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 891787498916200456) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 1044942872669519940) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 8855355973274968883224) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813078204559) (lf 122604942393356) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132188991568) (lf 765693304271880212) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 112710479093899) (lf 123156242300952) (lf 112710479093899) (lf 112710479093899)) (node (lf 1387139475112869908) (lf 1080963973643681832) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804116164807) (lf 122606955724842) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 111063962566726) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86321931657363) (lf 963882483530252364) (lf 86321931657363) (lf 86321931657363)) (node (lf 1614019) (lf 7527172397661583638574) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 120952655151192) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 108857020432440) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 1117015862554853392) (lf 15944730714125) (lf 15944730714125)) (node (lf 110514207752328) (lf 8855401035659521736776) (lf 110514207752328) (lf 110514207752328)) (node (lf 108807751488355205353373736) (lf 108861046964236) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391803) (lf 1044946171472969802) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053937981793255562) (lf 900805692213231644) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843385361) (lf 945837291984273428) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846315731) (lf 108862791794726) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 15033720872) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418967) (lf 123159127375912) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794139) (lf 14965997624) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 14764703824) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 1135024766928781398) (lf 3691192343) (lf 3691192343)) (node (lf 15369543813) (lf 1008916279773954100) (lf 15369543813) (lf 15369543813)) (node (lf 1925349) (lf 666607518889443336) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 127550328799288) (lf 3195157) (lf 3195157))) (node (node (lf 14832345229) (lf 918817891967893528) (lf 14832345229) (lf 14832345229)) (node (lf 120410282221707) (lf 9150566957436944203852) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 76971183112204) (lf 7315742795) (lf 7315742795)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 1597573) (lf 1597573)) (node (lf 2214830105) (lf 6715425574329711493144) (lf 2214830105) (lf 2214830105)) (node (lf 51132458688525) (lf 1117015867520909402) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824868412175078228012) (lf 8117477196528920117260) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 1117015863360159772) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 14966931530) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 11945836594) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389081661512712200) (lf 981891933230809140) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11585104751532957909018) (lf 1116992771199516716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956382669815962) (lf 990900776048754758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824900700) (lf 891803990382542886) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 48932092846101) (lf 1008892088101863440) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486466154191170060422) (lf 9150503894947532996662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 74772159856648) (lf 7852564549) (lf 7852564549)) (node (lf 3375401) (lf 909834882237677636) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630618117) (lf 3244381) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 9297978751853001097240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027460) (lf 909801897895477256) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040714415) (lf 97866467393556) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 819754091852234792) (lf 102816619585683) (lf 102816619585683)) (node (lf 134154513055892) (lf 1004396186532397094) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130775) (lf 14764703800) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 123157785894970) (lf 14161207443) (lf 14161207443)) (node (lf 1482909) (lf 981902372551442476) (lf 1482909) (lf 1482909)) (node (lf 15101305037) (lf 122610311200848) (lf 15101305037) (lf 15101305037)) (node (lf 2023663) (lf 7453376416366379712562) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 1008906381753237520) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745221) (lf 1117015865373425722) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 74774039101448) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 909835983628353606) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 9150512885654113337368) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 990868890211549196) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986913395) (lf 882786895388934164) (lf 7986913395) (lf 7986913395))) (node (node (lf 702640716170477700) (lf 878300893853155356) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443154611) (lf 918836583665713192) (lf 16443154611) (lf 16443154611)) (node (lf 999917328870719638) (lf 1004413779524010034) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943288) (lf 120959567364166) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147925139) (lf 123158994116684) (lf 12147925139) (lf 12147925139)) (node (lf 1613893) (lf 1008919577906233390) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 14966161496) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 108858899480632) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875818004) (lf 702645107438092312) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663051) (lf 1080987069293920328) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 9395961868) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522875) (lf 127550328864848) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 164933992292394) (lf 1134992876326158364) (lf 164933992292394) (lf 164933992292394)) (node (lf 12396716465226540220432) (lf 1004423673115541524) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007157) (lf 11140792358) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 112163272884268) (lf 11745239183) (lf 11745239183)) (node (lf 135252212596886) (lf 131956428636200) (lf 135252212596886) (lf 135252212596886)) (node (lf 104576584825608357357895706) (lf 909834883244310596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 14093582418) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 131956429054064) (lf 10268893319) (lf 10268893319)) (node (lf 47834057990151) (lf 1008919578308886580) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 9127264264) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 115455969345592) (lf 3408153) (lf 3408153))) (node (node (lf 778273) (lf 1080947480969150488) (lf 778273) (lf 778273)) (node (lf 129206509461643) (lf 9150666036628746534988) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 76973062160396) (lf 16040943787) (lf 16040943787)) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3539279) (lf 286725) (lf 286725)) (node (lf 778263) (lf 900803493190008856) (lf 778263) (lf 778263)) (node (lf 8634058123378647646346) (lf 1008926177123582030) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930667) (lf 7748515293456293724172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567594852390) (lf 9150404801462079504412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63228026183699) (lf 11409285162) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528306044981) (lf 97867943788586) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892706439) (lf 131954482479148) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136309) (lf 1135043453861691432) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139083) (lf 122608700555332) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 15570108504) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 138553498820732) (lf 12282159239) (lf 12282159239)) (node (lf 118211393167559) (lf 8855419039062914973748) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 115457848393736) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 1044956066809086008) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 7896017195049270280216) (lf 417827) (lf 417827)) (node (lf 59929625501773) (lf 9298276037806919712880) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211023) (lf 76973062357004) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 878300893047848976) (lf 5033517067) (lf 5033517067)) (node (lf 1974417) (lf 100059182366760) (lf 1974417) (lf 1974417)) (node (lf 14832787605) (lf 778328) (lf 14832787605) (lf 14832787605)) (node (lf 16712114357) (lf 115460666966066) (lf 16712114357) (lf 16712114357))) (node (node (lf 1204243) (lf 1135006073083625524) (lf 1204243) (lf 1204243)) (node (lf 12550758555) (lf 963880277192015916) (lf 12550758555) (lf 12550758555)) (node (lf 68725718491165) (lf 1004418179181199434) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105000128732) (lf 93465736577066) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 84628054252200188107210772) (lf 900799095143464976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729259987013) (lf 1080987068085960758) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1098953083654176776) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 9002920942854914785348) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652258) (lf 7600959361861928157208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960037978252) (lf 74773166751752) (lf 120960037978252) (lf 120960037978252)) (node (lf 62129722695761) (lf 9932767252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42334217805837) (lf 819744752580083736) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929061900174174208146) (lf 1135006070465789992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426915254355) (lf 122606687289382) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781943) (lf 111063828348996) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1116999922454822970) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 136354475212844) (lf 516151) (lf 516151)) (node (lf 139103322218653) (lf 122609640079442) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 909834881834975288) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627475) (lf 1008918476381323280) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874249) (lf 9150503904843137646664) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 81373255860236) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 1044943972181147718) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 1080987066072694808) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523155985) (lf 14966489108) (lf 44535523155985) (lf 44535523155985)) (node (lf 7718199347) (lf 81369766690836) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 123158389817372) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339772796967) (lf 1080973869248479272) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106505241) (lf 1099000916571226162) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905708437736) (lf 115462277578826) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10268876933) (lf 1080977173353726030) (lf 10268876933) (lf 10268876933)) (node (lf 11953940561512599404548) (lf 9150666020136072118318) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 843877) (lf 134155384815724) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 990902974870536248) (lf 3293453) (lf 3293453))) (node (node (lf 10537361557) (lf 9297861658262689251352) (lf 10537361557) (lf 10537361557)) (node (lf 99739700883462732043010058) (lf 1008919579919499340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 747674507715854348) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227973) (lf 1099005860212703312) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 1269911) (lf 1116976278525018136) (lf 1269911) (lf 1269911)) (node (lf 51132727140427) (lf 9150666037728258162766) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727060930637) (lf 9002893890470824935436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110511187435657) (lf 3473789) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452175) (lf 7600977378459460927516) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 516152) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 11409162282) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9346855575561) (lf 123158389964846) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638497305) (lf 900818886352863276) (lf 31339638497305) (lf 31339638497305)) (node (lf 120410684874907) (lf 107759388057668) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 14764834908) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1253401) (lf 684626311150501904) (lf 1253401) (lf 1253401)) (node (lf 118210990497927) (lf 8043618185729653817398) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 9127690248) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1099005860212703288) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 9297969744653746339864) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 1004384089891045384) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 76973062422540) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 927848735286345744) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 131948911886376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 15570108511) (lf 16443482309) (lf 16443482309)) (node (lf 9298276040563618513076) (lf 134152364916786) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570207763) (lf 981884785264377910) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 1117002666804314156) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305051) (lf 1044946171204460618) (lf 15101305051) (lf 15101305051)) (node (lf 1007711) (lf 909824986230226994) (lf 1007711) (lf 1007711))) (node (node (lf 10268885140) (lf 900799095143497744) (lf 10268885140) (lf 10268885140)) (node (lf 44535120453641) (lf 9298276005921082507318) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 8560172030501967134728) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 107759387934788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 9150485864056349065240) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 14966423564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 9932996628) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017453136398098436) (lf 918841536568459288) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325255864371) (lf 927841584031383592) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 1099000915765919782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393817) (lf 127556503011396) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10182836929063844724740) (lf 123158725419080) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 581699) (lf 7379508373079091216430) (lf 581699) (lf 581699)) (node (lf 9298167940976811278492) (lf 115455969452114) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3219847) (lf 990899676335603768) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 1008923973939544080) (lf 14698373275) (lf 14698373275)) (node (lf 128106595147913) (lf 1008919579651063880) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 97865930522636) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522871) (lf 945866979670638666) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541129293829) (lf 3506545) (lf 22541129293829) (lf 22541129293829)) (node (lf 129205167022219) (lf 9298239960631389061144) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843418185) (lf 1004411578487455764) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662515) (lf 97867675353126) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 109962102112296) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 1080976068271767592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549287205854838808) (lf 6375997496) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056315) (lf 134153975529546) (lf 2056315) (lf 2056315))) (node (node (lf 12147925125) (lf 123159665205334) (lf 12147925125) (lf 12147925125)) (node (lf 13490495621) (lf 1008908583192444980) (lf 13490495621) (lf 13490495621)) (node (lf 942187) (lf 8559919828922833928200) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 115454224498744) (lf 3490065) (lf 3490065))) (node (node (lf 10537312397) (lf 819738698689347608) (lf 10537312397) (lf 10537312397)) (node (lf 129206509478091) (lf 1008923977966075980) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621449416) (lf 882782497342423052) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 1138821) (lf 1138821)) (node (lf 1826967) (lf 1008901984243531800) (lf 1826967) (lf 1826967)) (node (lf 59928551710789) (lf 1117015867252473942) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 909804095912099852) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452239) (lf 1008923974744850460) (lf 16040452239) (lf 16040452239)) (node (lf 16309248211) (lf 13288333382) (lf 16309248211) (lf 16309248211)) (node (lf 136905641320629) (lf 127554758180906) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035389073414974177288) (lf 927848737702264884) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11511308765289616048152) (lf 918834384642424876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8191345281055680184474) (lf 1004418178912763974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619420) (lf 801731996895559718) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 48930482233365) (lf 9150269686876188377104) (lf 48930482233365) (lf 48930482233365)) (node (lf 8486466157489772093634) (lf 1008916279908171830) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047258181) (lf 882780298319167496) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 891820484265033796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 1008906382290108440) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 882780300131205128) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 1098955282677858316) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 123154966536208) (lf 13624369291) (lf 13624369291)) (node (lf 133602945179827) (lf 900815587817930792) (lf 133602945179827) (lf 133602945179827)) (node (lf 134155184259268) (lf 1826924) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986667575) (lf 655416) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1116992774085738550) (lf 12013707411) (lf 12013707411)) (node (lf 2072763) (lf 1080976068271767596) (lf 2072763) (lf 2072763)) (node (lf 14832853149) (lf 122609640030288) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 7453367409167124955186) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 6715425569931664982032) (lf 3959660571) (lf 3959660571)) (node (lf 48933703852101) (lf 1008919578711539770) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 8560181037701221892104) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 107759388000324) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79187223900077411688054791) (lf 3178861) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1333122668064743462) (lf 9150503878454858579992) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 131405532717199) (lf 1004418175020449804) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 801722101290909716) (lf 16175194345) (lf 16175194345))) (node (node (lf 112709673787525) (lf 123158389784600) (lf 112709673787525) (lf 112709673787525)) (node (lf 1387172460663054386) (lf 1116992771199516712) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 135804116164759) (lf 1099000916034355242) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077753) (lf 13288210502) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516071190675) (lf 123158993141795) (lf 99516071190675) (lf 99516071190675)) (node (lf 1630403) (lf 1008916279371300910) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 122610311200856) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 108857557303352) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 1135030261064368144) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044945627757707400) (lf 9150548940839411433544) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803303) (lf 111060070252556) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440955) (lf 1098989367538319434) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578863022218) (lf 918820090991149084) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396716465226540220488) (lf 1004418175557320724) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16846315699) (lf 111061815083046) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 15033983016) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 123159664312360) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 7248535608) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 15570108496) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 123159933378650) (lf 5838675991) (lf 5838675991)) (node (lf 8412634141899923931268) (lf 8855337974269622157364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 7248412728) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 927825091356852248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206375243915) (lf 1080987069562355788) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315742763) (lf 76971719983116) (lf 7315742763) (lf 7315742763)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 2214830097) (lf 6862999526919656341528) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710733) (lf 1135030266030424154) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623227781164) (lf 909804097791148044) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1006739467) (lf 107214463729699) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 1135030261869674524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 120410953375891) (lf 778320) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582645) (lf 107764085456946) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956877) (lf 123157383241780) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957843482) (lf 1135007169977434156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 1044943972181205062) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 990883183661088806) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 48930482233353) (lf 9150287701274697891856) (lf 48930482233353) (lf 48930482233353)) (node (lf 8486466157489704943750) (lf 1008919578443104310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 74772696727560) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 7748542345840383574084) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 7379535382582227583000) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990904631520952460) (lf 1004413776705437704) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855513644349823500462) (lf 9932570644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559941) (lf 878287699444989976) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 900818886352863272) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269451923604) (lf 1004400584578973734) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130743) (lf 15570108472) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 123158390063162) (lf 12013756563) (lf 12013756563)) (node (lf 2072757) (lf 123159664312364) (lf 2072757) (lf 2072757)) (node (lf 16980386013) (lf 127550328922192) (lf 16980386013) (lf 16980386013)) (node (lf 2023647) (lf 9002902918560800620594) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 9150404794865009737744) (lf 10537361555) (lf 10537361555)) (node (lf 48933166948361) (lf 1135030263882940474) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1044909887320686600) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 945864778902536262) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 1008923974476415000) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998018190) (lf 76973062479884) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255348851) (lf 81369229623316) (lf 8255348851) (lf 8255348851))) (node (node (lf 7526974222789667537028) (lf 819744752848519196) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702322573461) (lf 123157785034792) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 122607492530226) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950812216) (lf 127556637229126) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86321931657349) (lf 1080976073842098252) (lf 86321931657349) (lf 86321931657349)) (node (lf 11953940561512800755778) (lf 1008923975952810030) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1827023) (lf 134155384815704) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 1098987168514752568) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875817996) (lf 7379400274593406222360) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 50033081294923) (lf 1117015866312949832) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789388489) (lf 120955675049996) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 7248478288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351139264859291660) (lf 123155771654172) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12396716465226540187664) (lf 1044916484390510612) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 68727597867123) (lf 120957419880486) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 113262784528428) (lf 13892722831) (lf 13892722831)) (node (lf 135252212498582) (lf 136354475212840) (lf 135252212498582) (lf 135252212498582)) (node (lf 104576584825607806998102042) (lf 1004413780731969604) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315739) (lf 127557442535506) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 131956429316208) (lf 12282175639) (lf 12282175639)) (node (lf 98531217821735768226848834) (lf 8043744285419708792884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 1098993765584617528) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 1116976278524985368) (lf 221207) (lf 221207)) (node (lf 129207314768011) (lf 9298276018015710412876) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 1098955282677432332) (lf 16846250187) (lf 16846250187)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p36636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1452204c3590811100e1ac840288030d64200445b8abe116a22cc55f08b1117e2af845e849708a412542478452091a126c229049909de1158276858308b416042c5845a0b12250c35b094109161148244873b0d5c1ce44e38aba138a270c55d09c1137e2ae84de859308b416442c3845a0b0a163c22d058d09e61158278873f0d5c1cf439b86ae0e6a1cbc357072d0e661ab8398880b0d64202440786b2101a26dc55d09b513762ae84dca00318c4800451d8ab6147228cc55b0a31145e2ad85168a37156c28d4ffd86b23ff22b1c5590ac543761ab9106a19308ac864458d8b1a437281bc55d206d416e116905aa257010c86b8170a253167c357477f90fe1dfa893ce27049616d41eb42498b7e09223c9c7930419449601f8364a24704bc874477990821de40a751218b3e179c88fc57f0d5d1eee3dd888510e61a323cfc87f0f3d44760398d7ca1cb060487281ac9043210c41047cb90fe1f2a88dc06104354466346911786ca44563f58876a22704b48745111851e02c413a479d8f5e1e72887d0ab10ed443603091052005442e2de85b50dcd44260e69022a20f01a42df839ea20b0414080803086cb0d341b251038b02009480151018d7e43fe0bf82fc8ac314fc2b050fda1ea196287dc1b703b943e60e680f904351e3e3f0878ea1ef16d42f550f58c5e18b42c750f382fe0be2878c5b50bcd43be02e8043012143b614682729c43105c2188e20a1d71cdc39350e9869a00fc0a790a306c9439e1ad8355097943962ae8e2721aa1b1427050e386b2180c2c750e1808e187a86fca6915fe01cc4ea50dd8b02009412550db803a009404850d9a1a6435286bc0210121435602e824aa1a716f42dc8742855f089c15750d180fe1d8642988410ec1433e17f817f030e025a866c2290b6a091a865c0ed0515432630180b904ed431e3a286850e2d42ee85d8264a18b165c2e850c38c7618dc2c750c1898a13c2132c225014209927dad0c11f6a0ed47cb474d84f61d32860c3c107523f1a85ec4eb17a5387627484e717bd105670e84151c16105c71944159c3a42f420a8e0ca17f0f042cb8364a17b106c70ece1f1c3a10b470150bba0321d9285cc7370dd542de3a38716a16b060426f50b3883a10647dc50b1807a0d9a857c20f03590d9e2cd83668e9b10c42cd85f7069a0894050803d0e991fae42087eaa15b083c0d850ab90821de2854c6570e85429e116817d0276092c2bf82c4a14b0c5434650a38fda1dee3ef877aa14315f42bf8708a13f15d42bb87089c4f16fc713509d8e721cec1c38458a137222c4468866a13318a43088650a12f0d34211859b06c5425637b8742a1270d5c2af855d073d42460538262a11f22143dd508da11a18443098bfaa11b2cd43078b48a11703fc09250899d62093c73950879da216647695085a10a3ebc2ce8fe8a10b16642cd8fb0a107050c25042ed868e0bb2840c03906c601ec83fc75d0fc941f601c8362849308a40348295049141ee7d4842d1fb541e67d484311c4541de0578402a0eb07140e084028f5f225c3d74787911a1e1a37cc18103611bde37c86f70b1d039e2fd863e81c7038c00b80e6a00708a41244f9d815e1012713c2292005385e70b8faf1c0a3e7270bce170832105c7134e179f9a10c470b50738b3e1a7c2f3507184020462837c1b909f9381620f84171c0911762af810908b941b60578406a0d71bfc24b8518a0d341a47d7842f1c4d41a621684331c093eae7128fe308623eaa833c047026600c2832c17f0361418e37a81bd06394186382862d0e85417e2ac85410ac141760258376a0b719e40a182c4a0b313dc2078beca0af0b440968150a0ab16b402a83848ebb221c3ae50538506043415450518e2210cc30e504f8fde1f8a1afc34d06bd4136020812301c1412e1a68366a09317dc13d8618a08f03740f2821aa08b0c9c10d504386c61874820c7e710b721e442d47a38c820aa23a9c75310ea1a3a3a6c2650f461d343f18366a07f1b240c582fc8ff31fe444287e2a07b06ac10d503b8b3a00fc1b35039825e054281bc6c90316137a3bbc8630eed40d63fc88850ec940ce3718742a06301241bb502f82ee1acc0d4902d8dc240ae3c08843110540a61a381750d6a0bbc813c6e10f8e225c43d50238df6146230fc0ad01b9026e1158d788133026c00a80988acb15642b2461b86b2408a2b4c61f0ad2186a811c60301721012003c007000a408a80dc0ad051a09d209ac171026704d4099821a8f37406c3cd445d8c7a1172812c55f0c7a11827ffc22d05be3ffa811c663055d40862af845c8fef21043fb501f851a0aa280ec8850ff11fbe3a687eea03722144255019910a1e8a80bc7f10ff540560c0821a90331d4c40c50138b520e0a426c5d10e9f1d3c42647f18e9e1fc2808c7fd10f2205a807c7f9110a215a806c4b51df5402e442879a8f4b21e43d2400980120014246476d90da1db2804c185031200c2803c187030600c2802c17d02f600c2801c069049540062ad83ed08b9082610482010de60c7c38c87d3112e22227ffc1370cde0b127fec1c1038a101a7fdcffb1ed610c47a34ffb883e10647a94ff9874e0f041de8db49fef1b6c0d18a569feb11a45f34ff388e2118c4e54ff188de11945e74fef80c2019410d4361869a0d827f6cfed1fde00d46e34fef9ae23fb601b803b1ad1) (ReplayFast.packedGroup 6 0x12e290cc60104ed485e0a4821d03b948563788718a42747840ee5211953a149c5fc520f8086024a906c18305f1482e17c86c3058d06fe0df815b03ed48261569062a40f04dc160520583161382901c18109c148063e787348413097c10451f9a3f247fe24887370a3147f61ad83590a2d42662a5820f02fa05ec8aa9187213147ee35b82eca3f3124428b84df07ea40228fbc3f5039a146a8fac02102e147ce3be81daa3e31d1c10f8611018243e28f7c759100d47b60bc86b7221947ae0e4821aa3d31e340ee51e78a3647961089020a3c7224c0ef51e18f1a1f6a8bbc1b70de645dc0ef51df808e03728eec2ab05f9476e108851aa3b3124481b51d7819247563b487ec8eab1d543d351d38e5a1c628e8c74f0fc9473e0428030a39b010c89380308edb1db408a51cba24e02428e4c6032041471e2dd839ca38b120c25e51c386d210fa8e0c7df03721bc410684c909f52e2e2b28b8aa37f389c1ec51bd82c646ee0bf81aea3730e2c22f51b7870e0f4a8dac549088d46ce0df81c1006146c60ba81a8a35f086c178829ea35b1db43c851ab90ca19428d4c163035d21863b48860a34f1b043a151a58c56113a8d1c6730e8546863158288a33f00f4066519d80be024a8cdc5190e6e137a8ccc0ed0c5243e28cbc1b70de60c7a80ac55d202946561b4843ca327057c0aa8030a323097c18f518f86d20f6a8c6d00107da041c081851723171264018518982c606ca8c3c0db02d607da8c2c74f10b113f637a83df09f9460e80382fea3031c1c28e517f892214728a3c627228d45f602380dea2f7183c3a3852703721bc41ef871922b213f28bcc7870f2545de38c88938f1e224a89bc1df226e04628bac6990e4d45ce1b483d4a2e3152c8a5516f86d211028b6c17f05fd45ae2da9166a2d30fb421e516780ba400a838d07103bd45962da9002a2c744dc08a51618b7e0e728afc211024945760dc85250de213f28adc51f0ac545663ef8890a2af023c845515582c607da8a9c3f101753eae1f6845c8f5f1bcc7d5862904be080643287af0fa6080414442098de61c6410488890f5e0a228a8c53d0ac5453e1f68729839e1c1c28d4655870e117c39e84e08c9f1954394864ea29b1c643968650a2970da422345478a8e158a8a4c45d0551451e077844ea28b06dc0ef5143815e03928a0c74b0fc51df63c3877c8403080418f513fa24e025289ec6270ca544ee315828aa1db16d486a411b823643b4329513983be047489bc76d0f1544d640c87e8a2671bc427d5131a1361c62897c21503611e563f58794a25b4244204512780b2016c10d51198eaa1e52888c3091d6d44361068844a1f3046432890ed8ee221c2872c7a905014366318845ea197010406e90bf803e0242859c6111d8142c62ce9118a14f08c4738509981aa00c2848c6310cb142061c384e0a0fb03bc08d506f828619e41635069808e04d2823c047208d410e1a69042a0af08a4893505184524392817c22921b140a61a69080a03713a48175013845244327d5c747213138161869028913b1664828489ba0d23eaa2b0c5590ac122662ad90f8912f107c8594895886242c2446c039217d222e11490ec910f0d24865488582fe429a1b3c34d06cd21fe1a6907c90f317e484848758aa641ba436c34f2025210e2088e04908300fc82b48378456406a144c3490511099e112826684c70894131437f869e0dfa1c2c34f07090bbe1a382ee847f088c11f423d844608f211dc22304750a2e1a4828a87d30d441f442eb868e0baa143c349050d0ac611382b086c70d341b147e1807e0d82246c35309190e061a7838087070d3c1c1448986a61222245c353091513e62a984f889fb154c27e444f8aae113a3acc7e10eb11f763f087dc8f9f1f843e747b98fc21ee23d6c7e10f591e0e3f087828ee31f843b8420d9086083202bc84300ad1e36421878c900b210c40247df908620da3b7c8430edd1e06421878080271f7c00947698fbe1da23b1c7df0ec51efe3ef87be8eab21043aa4811908220423b3c8410ecd206e420881a90d721b4435480390da200a3dac86d0f691eae43687aa8f4321b43d047c590fe1f1240fc87f103d218e446888a9063223441847d5911a1f523e1c88d0f851ea644687a88f33225c3cc4757912e1d5a417c897105d1ffe44b87fe8fa7225c3e947c7912e1f1a424c86310e920fe431883e9057218c415483d90f220f2406c87910191ff643c87fc904f221c413480b910e202a3cbc8850f2d1d2e442874a902722144094735913a1cd2423c8990e69211644d87348f33225439a4571908e15c23cbc8450ae11e564248570841b1e5c10647918f2a08323acc79904191d5e3c8820c80af1d6402b40138eae004a3aac75500251d463a880128e971d2c009431b868a0c6a18ec34506390c7e1a2831e89ff154c27f44fb8aa613ea267c555099d134e2aa84d289a3155426844518aae11427fac46f1fe90f9e1a883e687d70d441f543e586a20f92247c353091d44261159110a20f156c88450238ab6408a86ac22921a942d62ae90b4a1c708ac871507586b241d283bc35920ed420e33c9082a0db0d64836503b869a40ea831c34520c53e761ac8f9ca0ab0d3c82a505d86aa4172818c355206141ae2ad906a88c3157c2304271845609c213ac22b04e909ce115827286ef0d541bb45158ab6)) (q (ReplayFast.packedGroup 6 0x2fe2227d1ef089d10fe242837d0e950f8664a873f19fe1b946568cb119760f8436a8ca887c310fc1f04c058aba157c66390dd1a352fd602e8096887f165c2b685ab0b5210fc01e855d0abe4c843f488490d121c4466690dd1a4110fe2ae855f199e437469143e1885e00f42cb834d017a15742ad8c051a6a4c843f1901d1a1612dc1ad908319ce089c3cb83e1087e2fd21f0c5590abe0f846054d118aba156c9844d0b8aba156c2b7865b25764c246a94c05807a165c99087e91092301425b4d03826e0b1a602c5970aba156c09c84a10cb61a243888cb697af15742ad855f18262f5c602836907be2fc267fccff18cd0b7e337813705be0b1a67fc4ad096a02f42ac855b088a34446b18d0319fe342c27b889717e5358e656834d112a1f8c80e8c9d0bea4aec6524d11817a11142ac855b1a66358c6a88d1108324d3e27b8bf2a1af006486b534da4fa47541b3534b8ab215745e95349887241da9a3c0550b5a0e0a921c667091920ce3fe92d88ccb09ec93e40538cc61dec2ce834d05a22104096868f0d1a08740dc866505620abc29284fb02ea20cc41c87cb0fba1d649218053232d4d162ac855d0ab613a46085343862a406a849c05f21254cfe2ae855f267d1d4e3a987e8a683103c2258be6a67f017c1e68398a67b1fa41b0533b8832412a99cc36909ca2f6a44ec27b11394cde2ae855b0abe100c2008027266b16142505333a5ae1fb2998c55b0abe4cbe05c860308114cb633782c6a657007c06e532990c61c52993c55914554c962ae855b26094c8e39d8726a64310bc825531f93c2298c2928a6aa63b085c25881aea637085c04781b0a34303dc8d053198e764c5e3558726a62b209c3f253138ab215744e785590aba157c600846717dd493637a924d24114c4610c85590aba157c6008c1508d211b45e989cf261f023c0924d5b8ab215746ad930d89ca2bda6adcd5b18920f1c69d50bd8d9a15642ae90bca6170f4c04b530982721282983c4e91701314662b8c51260b0d6c841487780be0e62003c59d10e621dc84787eb000e0d92981c5f5258b166c96246658cca1bcc158516180d24582980d1d10b9d4bfe1de85970db609442e852fda536275297dc28d20054aee051841d25754be62d9839aa5ef0b1c97ac58504ed206e19090c88f7b206c3de52f38dca4bc639e8658a5df1b5427652ed8df61452975c6890c1e1732974c27525cf15f480152e58856191c30c52e3813e0832970c0a3083e032296fc321058d4b6605185f525b14b762d483b500a20e0a132c5f704f6099211fc5ab047d4b6e1e386470b9d4b6620f83e8a5af1dec0a752d588620d8a7e9c6c91fa54b4e1cb839f00be0f6a247c1310cce123a945c4170bea187242ec84910b9029621c928a80a7088c052805300254b4627b848ea59f402c11e52cd8032009c07052cb8bee1862964c01f01c14b1e00c802701bd4b1682590410c314b0e89a848ca583006401380e4a57f183c87c52bd8dae1a3244ec5f711394aee27b83eaa573009c164476180fa1d842e752b78b52173a80bd01707d11d9e3d3876724f94ad6097814ea56707bc07252b1a056069a957c5850d5d4ab6028819900fd4aae05080c8a553180c05c8278a54f17dc3cb52a3a5462fba952c5f907d14a8e5fc84e914a54a86097866109194a5e2ca82d1252d4a7e246929d90321fd294dc4e9139d29862628a60a533155c07b820ca52f198c94252959fe62f3c23389c2a527178c3725291803e037a947c1a300fd4a362d4837ea5171404836528980be0e72943c0a70bf20faa942c6d50d194a0e0a1867905914a061e8910f808a0dda855c663025a443c15787bd211e42ac43990a5a14a053a887c3090616053c887868ca4ff19bc161527d8142033293dc3bf06c949e60568270a4ef16cc1ce52758cce04c42465273833a053a938c6630d1949be0b481aea4db017412244cf89d2133a935c3450de61e628d1cbdd179e11b44e146778cee468a934c6f30e31499e2d19030a4cb1a6435490c2a4c7083c28e51a581ee4692930c1810359497e05980a908814976027803900fe41fc1b0525b839e1c1c28c52598d3e1ba292bc0f901f600c292ac089010600c2929c1b70de60c720bcc6b702f20bba928c25f232d133e0bb86b3099d493e3e587d6a49b1f54423524b940218444fe51ab836e46ac8cb5249a00e00c415a82fca0cf02b41159066a48f1ad418686dca48b36940cd8e62a48349048468b44a4870c340ba86b505dd49068468c230c2a2fda7f5d2411f1a1b647f552418daa1b6c7c8523f8b8a2bf291ed0bd14d2292c2728a5ea17b387485e8c16a4772d1c59584eb141948e6864822b0a3a02d40e482770b0e00c289ec5c722793f4e0c584e2963305d40bb8b189f47105444b8fa308623f4a09ec141027a086a91bcfd11c5e10647db52358c26183c5a652338922136a918c15d006148be87f817f05b606ba916c9d508ce302a8dcc1070c6246e2915c54b01b60dcc22351b180ea46c2914c54b230e06fc01851c984ea18d48e45227984227542368c0aa44b18f4084845ea2a7040c8a951fb82f247ea911c9d5181611ac5ef51e193aa30842398bf8a35747840ef45ef8f3246aa2f6c5ed0ae617ba838c21f0ede1e34838522182b2059c01851ada35a046290fc04101b9487624884de847f013c11f521b8932) (q (ReplayFast.packedGroup 6 0x11ac5cb40fb81f6086a6d4cda91b563e641da8db69b5736a46d98dab075a36ba6d4cda91f323e546db4da99b6636a27cacf99078e3e526dbcdb71f593e661dd8f989f870e9c1dc8ed69f330f041d48fc29b6f0f1c1d78f989b6736dc6dd83a71b6536de1dc83a31b6d446e869824b02fa446a9a0c21311a719dc16348d191a2234c2c75313907a205a8f5c2ad05b1355e31a858e9a971ce48104d3d8c221d1c3284cd781de11b43138450987f02b413b4c138e721c9a44cc89924aa2fb62ad91ea97cb03648454bd18d4e1bb25e6c41108962fa2548c4a31aad2a3e69a933119ad1d9633182ae887f0b44646441d988a0d3c109855b0abe170c60984a9179a2f4462d8d4707c200ec0a384af03ee355c0ec8be517da107469593310806335404e8d5d044a09ec21980cd15222a3c21f8764883b13dc20e8a9097cb170c1f08d5703b234ec1d6935c97a3304c2578cad188a0ec45e68c130ab21574109855b0a3e2f442628be5096a07dc5f68bef0a4630425f6c5590aba2a5a5f2c4c50ab215741b48bd297a3304c2548ca4979b304c2548c450ab2157c2e191ef095e2f345e892671a7a2f9469393411a6d2f9625484af096a499c69e8c6723de15742ad84c5187e2f9469284f717da106c6a04c3f896a085c2ac855d035a352c61f819b14bd352e2ac855d0ab613dc6084d3d9a9613141bc83d91a7a2f96091931297a347bc1b487410b8619641d8837917a213149a54bcd982612bc6ab91ef1a5612a46a384f7188a0de45e68be51a752f368f78d2b06d22f325f2c55b0abe112c2078be4a5a304bc96852c3a0ee34aa921c4c51ab7199c09892c299e3204c2464c57898a49d2609c5c318ae0f846278c91188a0de42e18c5718ce12b4678935719521cfc3758ca5193a304c27b8cf9896632b2678c73f0b861bac6ad8ca90ab233c436d8bde99e31d042e186590aba33cc67c8cf1098a191c5ea4c57992a31146ad8c571952490c9928597007e0d943f4882b26d3311465284c509dd490e62283790b8632a41e98c57190a4da402e8c951ab6165c01f83650fca202c3f4882b0fc6204c2ac8ca1191a04b492184a5261632b400c8421012a13cc572810d0b8e1202921cca5098a490a398c4fb0e621d5a985c55d0ab6387633684a098af32149b48c4506f215742ad85c3031e315c33684a1003201749854c579952063c9b48c95188a356c64283790ab2170c9b6936f098a352c9af8c5707a634dc2128e1d1786152c546536f988a356c1bc85590aba170c1e98bd2a6db051c28f84b8a6d34da4654936b833630ca9b4c147042e06b462283790b860f5c6ad855914954d9e33786aea6cb07bc8705363a14605429b0c18f26bf010402e92daa6bb15641b48a8c9c3b38740a486a716e94d6e013801901b94d662928a96a6af47bc1e94a8b898a2a2a9aac2a104894d4e1b480e0a6a3119457a52ad806e4ab2622c55d0abe311299cc1ef23bd49ce0979272a64301040918094a613128425e4c3b808a2fd261ac55d0abe30ec86e8c3498d315742af8c68a60f02b413a4bcd9a762f3468d52db8246024295dd3071455304e2ae855b0db6131460952a78ab6157c0578408a3df156c2af843720ed475642585cc97a3157c6a88d371a4e345c323844b17a1356e1d883a71a0d22763f7905490bb08942c992a6891f0b1419843e198ce32dc1f09331196232248ea8cad091e32542558ca51952217425a8cba90bb164c36a8661113a2174841448f9952356c65d803d086617dc13d80a10b260ef482183630e9a1f8c3f6831910261da416f80cd191a149424784ad194947569988c890bee09ec2c984b1192a00f42188ca9077a0d8c3f3885b25ca3282303c6070b99420e38886889ac747441b14d5b869a227482088949a4319843464cff826e05c2666c44b268d320e2d5804f04a608f263bc4b11929121e2cb8c7687c332dc64e8ca1083e0f8424380bd19621d042ac86470cb212c42208bf698ef0d8c638c3bd077234ea634c5ab0b52311664290dd19312f5e8ea8362890f0f846588c71090e2f5c6368597007a10641d383630fc64074639844b25b232025ebccb10e7e31142578c8318f61b9436a84a317ae131463b4c45876231ea243cc7107c232c46378c4519fe31b4640855f0aba4374634933f185e013c1298035094631dc11180a306a233342c985f5090e212c96d8c72890f1d2c24387969a1711042a74cff990231c4658841906ba02f43a085590cb231cc220864717ed31f60608b3a988b32c42ac873f0ab631ec6228c6d095e320c37286d5183931166588c7b0146165c01e8419077a0d8c3f1901d07d617d464043e199fe0f8463e8c71188a1302666c55d0abe16ac2d48c6921ba31ba622c41d190632c42ac873f18f61b9436a8d0b07920ec4617933f18dd2f362ad855f075a112c5e643e199fe32b41f08d211ab610742558cb10e7e1b9484184ab0ab247bc27b8c45199a358a622c3c90762311499f8d16a3df15642ad8c1ca10715642ad8d4709ee30726adccad19fe0f84690841d095632c484186d51a8e13dc65885590aba156c2af8c1117e6301c1b48bdb06f6172c68d933f1ab5420e2ac855d0ab6357c6a984f718224ce45f94d21996234d48418d210daa34aa841c73f0dc934866588d211a55358e2ac8bde9a43156469284290786342e5ef8ccd86d2) (ReplayFast.packedGroup 6 0x527e15688470faa494aa4ec7b50f99526ea19923ca933119c60454979eea1b547bc4fe19ee23f8436b8fdca61314cc98454498e7a51246ab54959b120ebc76d4fa99f523f7c20b8fc8a92704e425b5491a0de0b7c25c5291802a4a42733cdb91cce3dc28bac73922e9508e39c873d2845523e1569212a79b292c2348a5886031d0439e830104364f343a0813b27ed5236996906f0979522e275894ea423484461242eb82ea0baaa44cc2114ce521e2748c14a90b16dc1cf5483893214727e3ce4f05a23ab27e0c66f058936fe07f845a9b6b125426f43b5876a36fc1e383ad1b6936fe6df83af1f8d0ed66dc8fc1076a3f72733c1991ccd5206902923ca8ff16dc1cb5425a84a294aa19d441286550fe337943ea8fb48840d6547b930625bc2728950a8f3149c2928bf298271aa460954778b364e8a24dc7390e7a162c33d849b006151d62fd8404a8e702ac054821aa08b012406e44d18e825184a139044840b1acc1bd820509a151c62fe8274a8df0ab48fd546d816a086aa35c4b9098219b4357546986b60d5425b544585725112a33c015003e0392a1fd43f097951961ad93dca8c714cc28a4e1386f6384a449c6f10a4a06e444954618bfa09ca958d2b10dc1517e02d818ca88f14dca2352d3a5a60f4aa2ec5af0bd1431e1cf83d489fb155c27e86f51061224e0ee8893218d516e29a906aa8b30d6c1ab8fd31201515e17e82fb030e400aa2ac49309bd514e1b484c0a8a3011c0b8544f845208b417d48319062211aa26c5af0bcd484e92981b72425512e2d785e4a8930e1ca164d578c72355aa23c49726b9511639c873d09261a6c33d544389be136c0c4839aa8830d6c1ab84daa87f08b41ad86790b1d241648189050b1d50f615b90fea8770b447545439968e139459f54378b8a172c55754358cf212f2a19d00909c150c6155867aa85f124c85a542d8926136aa15c493206d50a6085821aa84f02c413a5425978613ac5fc54238a3a083c27154218de206e438b941f912607723c9c7d50f2550762a58446a8372cac59d8463166950667ba8f55074e3d223bec77d0349505e1908272a49b154c926541596b2119c5ae471d8c2a149c0f088930e39504e013802102155046159903ea81f062c180540d8e7a1b92926c3472499502e11089aaa8033934a008f12a8133bec72382d11d49501e19982c905c550160a481a6a807017c22d540185a23aaa9ffc3a31d9d4ff619b833f058d48061a386b7240205e29fdcbdd09d630828f9cef71f873f0c7644fb582ea0bb2228c21d23e6069a102c20508a136b67da8daca7f31ab42d253f7827e086a5a0c4e716813fee7fd8dfd1bde105c6f9502b8a3e10f236fc12f091906a60d4902b0dbd4fd60c582fe812700840495027a04e05e29dfd3bf168d4fce09f93cca7e3152c8aa41f98372478c90a41e386420b8a0f0c1e103f2078a9f7c4a5206d4fb683f80690c7a3e52862d0c523a347441af53eb85ce3a7a9f4c06504954b7e16e92dea7cf0b4471d53bd81564ef29f2cc3f066a187a9f1c05b09c54f8619a921ea7bf4e7c76884251bc54f7624a8030a7b718443098bc8a7b34f649ed83c5076e35fa9edcec9077e36129eccd891de60eec76647ad8f5a21c29ebc1cf066141fe0349002810341fc04053d58c22184c57953d3818e378a8d8cd89078e3c1a816c6b5205a46c29e8c04f2745320e2d58c830f371e6c2e74ba382ee05d45d14ff983ea03726d6cdbf1ff236b29e7c1cf038a0d0a9e6c323058d4f2e30980c707be387a9e4c533092212da9e3c4a509b54f1600b801f012d4cae00a932aa7873bec1678ea4a7830c4c55253bf89d22cfa9dec1e901b9033e02380cea77741041b353b9874a3b5a9dbd3b3276b4ed46bf83a51b014ed61d983bf1d894e6600b9398a767362476683a91db54ec61938276a75f0c3418a8aa6a75b2a9c558830d13d14eae0fa80e2a75315242a680e2819f07bc0b8802701b9032e09e84a08007033c00180caa74700e49d153a78f2a40ea9d2c3cf00be4be29d1c07d20fe21fa7cec4391f390a6e14d863ea7434e84763841f1ba54e8621884171bad4e7e211842b1ba54e7676484311bb14e6e05680e0a733007c04953979f763f5c20c8e36a72b04ec162539380820382582caaf15de185458253918cc642c29c7c05f07354e368648440a717198c09682b0a6034c041b15389825a1d929c3c01f04e942ae16990aaa087166c82152bd8b2a4af2841c59921054b962c992e4a607105c98151b1844246c29b6c59b26d94d0609f9340a70b048c90f533b807a4cea97fc5ab25fd4a2e2cd928aa5330d2494c44fd837a13f28c3c54b230d4df613d937c847f094c11f4895869a2252446c34d111921e61128878a70703fc86c5381875a0ee4762537f809210dc8a1537d81424dee2fb8262a4f7167493d53798a02101a9bbc3f126eb040c22d52058d9248129b9c5af0b621d0a97dc5b525f54a062d09280a6e31684818536f8a6e4dba176c6b505d94dbe248935ca6db105c1af5357a6ae2f6a8d1cfad23454d760e28518a6af27442358c06a697019c1cc4f97a6960eec1d78f96a69736d41d18dac9fe7083c0fb4fad9f5a11ac23a8c089f5b272c23489d29f3317ec2044f958b6e0e6a6dbc063043536ce7f989c708d62f9a6d7cdaf13a611bc4e34daf88ea11c45fb4dab973e)))) (q (q (ReplayFast.packedGroup 6 0x29665c95751652317c6458c310fca202c3f1901d0aea16442ab8039226a32d421183e508f2044c6268ca3014a326a62fc591186200e443f9135212e317a645c7e9107e32d42118b3d8a5232aa594ccb92aea32d421185910aae155459e804d00be0d7c3f187e90fde204c41f8381091214a468a8d1d094e2ca259eccb50846164459e87e306bd2cf64098489196a108cac085911652010c048818f06be1fa441f882b0aaa13bc2948d55094e3512594ccb5084640741f295810aea16442ab8c9b1946319481d957f0fd21f9441f880b08ee14a46558501014a313459e903b0fda1dec01f8b29018209ec4208c871036322a594d043165217dc6434b3d8c8240642ba86111652321c9be828305512ca62a98555017209d42048b292a662cf262fc421084a103462f5581821a1644abf8423196944d61b291350911317e2ba8d6118be34c40528d4eaaff155c23c9547aa8e0d7aabec3b9076e3562abdcd0d07863412244c6610aa61554244557980ba4bea989c5530aaa19842949313091114a62a98528aaeb55d46495577815e00c2abac3b7194d14a63888528891715540cd84ef091655ce4098824aae320ac3fa556f815202bc81043e58aae154c2fa83e4a51b155c2aa928caadb028c1f3556b807e0d8489a848a88fb11f408680948917154c2aa812f091555a609c8030aacf16cc944805f0bd6025cab2c6bd21692f065e290911781199e33382aeaac7020c0d855618bea0faa145c0f70515557e2368b7ca52b4a545e152a9a8c24aa4810555d8d7e1d0a816c4eb20594d0e1108073268555660349558aab717742eb858e9fdf3fbc12655598b7e0e6a4e2c9c500e629424c8c07900ee2642aabcb31161e1a1459755558d8a138290cc3292431554e72082d11d3d55462be85750bd5553e33b82c2aa9b19d43388742aa9716d412555498902551e40687e6aa8b19ac3348742aa87087c06081de8f7b198c09887650f7a1232aa0c6fd066154fe2f18658a8fb25bc4b6806b00e651f452f513b81ee44ea67accf50435221e3158231110d54f635d86b90b1d1946313846d0ca11b8635984e90dc154ee35e86e4aa73085422f52e18bc61baa81ad2e1206a4b62a9bc1090c7a54a422e55358bb6178437b5533870e48929f3d3e71d0d54c635e84e0a69b10c49a6552f8b761d0aa96c15f02aa441410d81c123252b162e28ac4aa5708a414f5529a1920a7a70ec4c11c3a12e220ec06307310a2e31591a5083a0a2aa93c09500b2017c22f5525872e0e740319020aa47017c04a5521843e03040fc551f89c24bf2a8ec7390cb120162ec85df0ded1ede2ee85d70ded107640287b682a71074658414d82a600140a6551b8b660f3c2f454b99836308c2928a9a9133401444c5419830249ba7a8d41929723d441d18f5a853717f414d54558d8251527dac30d1f6950b6360942ca4f700e493d543d8d8650f2a23c6ff288d50be360942ea7eb1b249fa507f8b7e41fa8e0c5532381113e2ab844ea3f347f48fc518da3fa46329f1c05f27c55466a8c9418a7db16e49f65519a9720edc7a8530da61a2b92a8bc5c70b962f72a8acf0704a239f29dfc42b082237ca70fd3bf1419385e70b88439c3e108c4214df5aa2a37be6fa8423085637ba6facdf508623d22a8acf771ea610946fe55138c2e5446820835e9e8f10447a3550f84a239faa86c0190042025aa85c98111aa13a44b651438b5e16842f44d6f9ade3be2701c4392285210e421842b1c053e966e9827b1d15387e70f8413084a3e9270fce0d081a387aa84c01b0046025aa83c05f1f29541657f8af709d227eaa81c5af0c7d54061c392049feb13a460544639fea118c5fb54ff88de2bf2231cff508c63022a7ec05d29bd53ee39c873d09c6083c28c483d907a1f9a44ec89d0fc553e601f8e46a22f167401f91170d2153de57e9351a6a22bb2a7ad4cb15c953bea778f08a9e753cc760429b8b720a6aa79ce8904f637426b7cdd904f63a3a6b5cd6f04a235aaa78c169036535e67608d8f049e3a0a6b4cd791ad153be749827b1bb935e613d8d78a9db10ac2088e1aa9d7119460554e99ee2367c1e38f82a9cf1ad4a4ec23129394a9605392a4a9cb093c742511980aa44629c8c04f00a239d2740c039272136367408d8d1aee09446be4e81a9ca09541278e80a9cb39c41298ebea9c7166c2cb8f10a9c310342118eeca9bf16e480154dd9df2105c77254db8b720a5480154d9807242c23cac6610f29535e331868ea9ab198434754d388d22bd27f8cff1178553464ac846f12f94c369868afea99f3adca66cd85049e39e2a63d4c71b09532e4fd84eb15fd53262e585c917f9531e77b82531cf1531672581991d75039e22980e6a98740140d8408190fe00e404054c1807e42c2a5fc59b210d52f60279476a97737f42098f6aa97350641dc83ad1e8952de3ec87b5234152d600d802901c952ce39e85b7288651fa7f8cff117b952c62e28fdc929b112c4a644fd92662594473895d127e25e435a852309f92e3e0dc81b7171d52be12f8286a93b0bbca4e8286a95b1a8437454ab81a6035c80354a9842a0492a53c35706aa0f52a52c1430979507e37981b70e33507c38c54a39842302c2348bdea9070724a41431d841e085405d900483ff0bb40ff831c912f14d43934415882a3e8c44b8433085e3e92a50c0c322ed) (ReplayFast.packedGroup 6 0x82c05283e7194e5124a9c84dc87cf32e4052820b0aca154c60f8555182240dc5d28557180e0f945ed83e7183a1a145c287f7097612f43b6910f008a10d483687fd204203fca9147fd8aa630745ed8557180e1554608873d0c6242d4a258a6309d635623b6ccb9014a082c2b28553183e0f942aa8c11206e2e945ed83e7183a1a145c287f7097a155c603876d17e640c4238908b13a11db610584bd097610d43b647f78aa6051c0b48a63061a2d823b6c5650aa60f9c60e8bdb041615546089037174a155c60383e50e5612ec21d876d09be1cf481080ff035a2744531830d20591db61f385650aa62f6c2ab8c070aaa30440528215030252a481087f70ed90f9e2b285530aaa304410580a50d7a137c1f38147097612f43fe8435102d1ff62a98bdb17e640c48878471295227421f3c20b0aa615542b28c110d7a137c5ed89770aae301c4bc80a507ce0f143fe881718f212ec6168435221d31e682e804b07e2402240bc5530aaa15946088557180e082c35e84db0722137c10a80a5204218c42f4953a8ffb15942a98bdb076e0f14105855518221af485a84df031212f46608c3687cf15942a9820b0aaa304435e90b509be06245ed89770aae301c4bc80a51972351463c8489102e1ff41f38d050776311c660c043012d0f9e2ab855320ba0dcc2059009013a0fc41f38d28986317ac32c4b6189d630c23b6c3e51ab20e4c1e283ab06e6312c8ce8d1e87270f941c9420b8aca082a1c9cd59076e3432105c5570aa6080c0fe820b0aaa30446038b6117b633041c98ccb042203fc081845513a211c45f991db23ca461c220843d153202f402380410a3e2d0c930954314c61e2c03a876ca3cb154c4bb855528ca30428edc55312ee1554608835b06e64f72665cccb0aa615546088cc109aa155c603839116c22f6c4bb835b07ca02942a8902123ca2fcc2378c1b23b6163c2ff90a9195d47962ab8553180e332c8108555182233041c8897706b602941f784930b1d476e2a9855509263042665c5530aaa30444bb8557180e0d6c0528cca9983154c5b08bdb12ee155c603855518220d6c0528cc108be332e2498d569983154c4bb8557180e155460880a5042a03fcaaa84e113a21cf4360847108b2163c1f78bf296c3154c4bb8557180e1554608835b014a329c9029225174a2d8424a944908b2117c10a80b3020e55548c08031049a2fcc1b78afb046233042118ccaa3035554840873d0d8211641f7858ea0db116422d873d042a138a808c4591b7e18c44e784751829403e22c845b0e72476a6aac5150a2e1ce48f24d2f839e4602696c51d0422116a68ec55512da155c6008553182225bc39c86311aae305424b846f0a2a34262998bee9a0334bc2068d0c9947508c22c4c9b8dfe1c0c2c74c5f8c62408262ccd0908463582618c73303fa081c39592b090a7347c1d18d0c907f03fc22f483b80a2122494e83809053155c2aa8bef18022f4c2378471182a4e0c4e7480f8aa254ba406c73d08a6138a3fbc631289514b61dd8c4a8a5353444a7447f8b621b042c7447d851a41fa1f2ccb9196a30c4323859507ca203423e852908fe14b42d4928d0fee214c2e686d509463412296c4a319f514a640686470aae109c62f447f8b2a3554ac08d1c88fb0f944068cb9196a30c4296847d08fe14a2406c3ad0786346223ec427262635141e1882887cb32e465a8c310c8e155c2aa847d0a5a0f942948427262635141e186d508ee2034276452d8aaa341468083c30daa41b427643e588fa32d40528cb908fe0e841e383c30a5a351420584351a52122480883e488ff32d43238cb90aae56344078d451a5210d42448815101611dc23f842b021a31640fa8049015e037a407ccb925de20944098489194514a66aa83c32ad911f665c8cb50c8e155c23e83c32b0e32d465c8c31192632d42138cb908fa0f0c80792ee88fb32e465a8c311a0a11f4213957288fb32e465a8c311a0a11f462c9573197232d46188d050092191c2ca80a50aae1c442948c9b107634a4405843708ee0e841bb447d997232d46188d050c8e155c4078c47008a017c1e684a31aaa14a441d880b08f9203e65c8cb518623414696880f107e14a4ab9c4a31aa930c62ca83b9186134b62ab83c71a592ca60838030905320a441292ef1a322ca46a248298fde204c94684891a2920364068828aadb35546a492ef20db55cc244500f904a204c2448ca3094632aa696c11308f1329e2ab85530aaa30441c38c0696534a343fa8819091114b68878c46814b029429685a1165232ba64dc5f507ca403c30b4b298786329a296c0a50aea32e4ab68b29196a191c696958d0a5a326c83685372b1a5622296c52d195556362ab841107ca11dcac5c80b0ff514b632385570aa6109c38884771012203c80e883f07ca14b40e99589a6fe326a696c6470aae102c21d843708ee2024407901d107e0f942948d2cab0f11dc407882b25dd56162b685ccab0702bc8264bc180be0f3404b4b3d90562142594c5a10aae32d46268647085611dc404880f203a20fc5948c9b06da2f0421a8b3c9783155c5e055818b524a3436a91d58fde4752abfc045079a548aab6c0a50b4232baaa3c4b118fd4bbe2aa92ee814b02946495135884e343a645c0af01c1317e23b880f107e14a2618c4232a8e155c211864708ed2ca62ab85532ad9)) (q (ReplayFast.packedGroup 6 0x343a1bfc73d0fee1db215fc56512b10aee64d874320421b041fc858e841710442118cfc828b15fc2c1839118f102962b2814507fe0e4c10580a51972155415d837f06ae0e1c1c5838912da326c25b84bd07ce147c29a85330a6e051c60c8bef152e0f941fc83fb0b1e0afc33d953d182e1a145c0816f24610afe2aa896d2442297c0a3872f040607f439582ab026e484c0188bb902de011c15f8b8117420c146f7871887cb15544b681fd1a5e40845dc873d1aae50c4909437f85760ffc105837f07f64dd21bfc20b014a0e4c1ff814507aa15543b6896f12da12f41f286ff096e14cc5f7804306fe117c86c873d182a19ec2398137239e273a1bfc0430aaa25b44b7837e87cb010c6ab845908be0fec1bfc0ff020e488404842bb828a0ffc1c9820b014a15442aa835b05760f54248896d0932125c6ab845907f6143c28091cd09810aee1ad814507fe0e4c10583e5014a15541c3838b071225b464d84971aae163c1fc90210422085407f81030a3612742998bef1a020f3c57b947d187a103461b414587fe0e4c10580a50aaa0d540a282bb070e0e2c4b68499092e0dbc0188d5707f6040c81042bb86aa1554248896d0932125c1b784a31aae403c22f83fb165105161ff83930742082c1f280a51972155c2aa837f09160f2c0a28c471a8a20ec68c41458aaa0ffc1c980a507ca082c65c837f09160f2c3b6836917de0e842ab8145102a12246218d1500a20e043fa882b09de066c63a84b11a92109c6a741458aaa0ffc1c980a507ca082c65c837f09160f2c3b6836917de0e8441384ed09de1b340a286390b62176422f8c15042a03fc239951e828b15544b683cb06aa326c69686cd06de15544b683cb06aa0fe41fd858f028a46e42f341458aaa25b41aa8031039241aca2d84b118321a145c082bb093654e40a2448b86aa0e842aa8d5907b2312c6a6848b070e0e2c1c48c7f12da326c258804b1aaa14641fd8d0486ff0e842ab8555079a0f449128d1f1a9a122440a87f106fe41542d39167199112762aa88b5139e0e1c24e8c7887ff0e4c10583e5014a155c2aa8c0112c625945d283ff1a120e84248836f072a0e341e58c9b1ab2312c6a685150916551a684c3ff174a155c4b289630aaa30041c983a104160f94052849106de0e541c7838d0796326c6ac8c4b1a9a122c63f84b10a3202dc682c1c900610ffe5d285550aae30041c9820b014a32e41ed83d50b660e3c1ff4ca788e630221ffc55712c6259464d8555180207f48ec8491096e12f49b78b9f0a3e14d40a38a95181a0ffc697851d29062edc0e68031242605bc1568b7c87ff155c29a8c0d12c6259464d855518024dbc54a81470a66147c8ec8b9f092207f430d850907fe10142c28ca7003205bc5be82c50662523c5db4ca78aae25944b185551802402401884df02ba1af45be868518150ffe2ab896312ca326c2aa8c0126de2a540a3849103fa005c01383ff0b1e11fca17867b02e20aac15c9213176d2e962ab896512c61554600839304160f940528ba5092212dc25e853300862f9c1ca83cf1a1a108c6b24ba58aae25944b1855518020f340228395892250b491984dd0e6e1b1410790090b1e0ffc28e4393841602942ab8555072a30044b18965179e0e4c5d28ca71872443c299849119971b1437bcc9b0dee163c1f985149873332c1d583c51871332e68c83af188d329e2ab839507261554600923304151bde24e8cca8727155c1ca8bcf12c6155460083930dee329c665c6c128850e4e10583e5014a1b142d98d5907260f14625910f008a14cc90e820f23f1329e2ab8395179e25944b185551802082c052839b1936163c9c780150dee30b41bb83f328c51bde248820a872b082c37b8491072931e66ab845908be0fe410a8c31aaaa163a5d2cba51a0a0e8c68c4ba587560edc67d4b618c6251721cac20b0aaa2f4c5b083ed18620e541c985b3251230b21cac55517a6082c5b083ed18620f9405283951ab216cc5d24c318aaa40421cac20b16c20fb42aa8bd30dee0f141ca84a3201d0e561058b6107da15545e9896d0dee0f940528395174b0e740318ba4872b0d6c31c85b3072a40846258103008a462a5b0c55517a6029461846f7841602942aa86f717a62d841f68c3190522fbc23889cf186216cc1c99031221e422a618c0a5073a4a2400a8377185b30b468283bb188d30b61e283b7186d2d862aa86f717a6082c0528b610a3a08445d2cd1d20412d861058d550aaa1bdc5e98739204203fc4e784711a11205e10782151a96147237bc20b0eda1bdc39e87f78e72114c93184de8def1db41c883570416029437b821520420fb43fb85071936006c1bb84b68fef1db43fb86f78eda0e441ab820b014a137c39b86c107ce40841fc83ed0b1e006c1bb894f07261db41c880a509be1af42f543e78422115428e420b814a155c2a98555041615946088c0707ce1db4653839117b62e9437b8b6109be03fc35e89d108ea205a5d2c5650aa6082c2aa8c110aae301c3b68ca707220f94052873d0c621ff42f486e496c315942a9820b0aaa30442ab8c070eda329c5ed839107ce25dc4bc80a520421bdc26f86c10d7a163c1f78bf308de205e6188c1a8def154c4bc89770aaa30442ab8c0707221bdc3fbc55109b21d0a3b6c4dd09b6085439e845e87cf154c2b289770aae301c2aa8c1112f2) (q (ReplayFast.packedGroup 6 0x147c299853517ce303415d87128703155c2aa8c010aa648cc603437f86122bd215dc42b0846314a105c1450aae154c6038537028a155c2a98c07038a258c2aa8c0104160aec1b991f88577082c0ef8557028a25944b185551802154c60382bb206201249b78395071a326a15dc0a5041612d42ab81450aa6301c0e281f6841705142ab820b088e0aec65a840b03a6154c6558c9303de319401f852b107a0d9a15dc557028a082e24c8be683bf32d4052859f03be191c65741df841605142ab8553180e02942d182bb09322f9c1fa844703be0e844b289630aaa3004604847710121fbc1bf80db07224d7424f8031009a0e3c1c08c9687231ce437f437f8aae167c2d18be7088e4e141ed42bb841615d40a285570aa6301c7ce8c4d06fe2f9c29d82ba86ff02942d18c36857702942d1859f0aea082c0a28f9d189a155c2a98c07152a0aec604837f181a14e45f383e517490dfe0a28557014a168c0ef83a10aea082c7ce8c4d152a0aec6048553180e140428f8b3b0e5e080c0fe872b0c22031c38c8d4f2ad6343a15dc2a718fa272a105c0a50b4605142ab8553180e19f4397820303fa1cac1c98be7087a110429d851f0a7202f454a8c0d23c61c5a0efc0a50b3e168c2b981450aae2f3c244938f0a5906a66d78852828b02942b281df035205143368669041641b41c382bb102e137a15dc0a50cda15dc2a9855117b612bc34a954507fe170c3fe420b814a051433681df0aa25514229876c828b082c0d481df0aca02940a285a30b3e115c15d8393236e14cc5e142bb828a15ec2ba8573041606a40ef85650aa21404284850707da1db41bf83e7070e0aec26c821a828b077c1058391035215940528551028a006c24884af0a661db41c38529129e4244ab38c2c87230d6c1ac8357194505166ab814518f2326c2c783f9204220ec3a1420b8352077c2b280a50aa615444bc8977094a12bc3b6838707222f6c1ff84571aae163c10586bd2aa1082e26f8215204217fc3a141a983be159405285530aa2082c4bc89770352122c1c3839108a62f6caa284570b1e17fc1f78bf308de306c84890332aa1115e05285a308ad122e0ef80a5091619b43b6448b8aca077c1058553091606a44bb89791aae117c10a80ff13a2126c5ed847117e60fbc618449b8aa61594105897912ee077c2458d5708be0854052876d230212a424c8bf2891702942a985a30b3e12241e98bda835315942a9820b12ee25e40ef80a50fee06a483684590cda355a0d4c56504161fdc245855303be029433e87330aa207f4103872b070e2f6c24d869b0d2a19b4334942f170a307453184eb062606a41e387fd0e85126e2b2820b0fee154c4bb89791aae126a3fbc0a50aa6168c1c9843d17e5126e10585650aa6077c1c38bdb0722122c4bb8979014a154481080ff0e86274435e847518361bfc2c795512121122e2b285530416077c05287370e7242748108bdb042a03fc4e8847117e610f425484de8417077c10584911aa9115e2cf83fe8417077c2b283ed0416084422b91ff0fed082e1f683f903be1594052848b04161cdc39c866b08be0e1c15d801b0af625641bb849a85770d64052858f0b46167c24d82ba8417077c105838708be1244a7d420b8aa202940ef880d09160fe41ac880f0b1e168c105480f87da006c2bd8377041520363368519041e2034aa2420b87da077c2b280a509221464107880d08be0e1c105859f09320aee1ff8bc28417077c24c82ba83bf159405285530aaa30444b7896d03be082c60c86990df61aa46ab91e707f2163c414880f08bd20a62aa856512de25b4052820b18321aa434c85531822077c37d8d5723ce0fe42c783ed0aa2084422a851926e620a425483d28417077c2b285550aa63044052820b07da3554254843c841715942aa81df0aa630440528bef152e3554254820a952f15942aa81df16be2a5c60a8bef177225b44b78553182202942a883f908a612642d195450b1d2a5e2aa8c1517de11cc4e780ff0c1e154c60880a508be1ce424c8d610952149c9ae8a969773154c2aa8c110c722ee41f68bef08de11cc5e989cf071220fa5dcc5530aaa30440528d55201e12a42d9838907fe2f4a5afc1df0aca15544b6896f0aa6304405286310dfe2d7c54b9447038a30f4621816d03ee2ee405286310dfe077c2b2855517de126484885d92061310e4b7896d0c621bfca2381c5187a1c2c35785d7212130f664d858f07f2146a5dcd18723192d7e0ef8565187a074c2aa8b3f16be2fbc1538527018e038c62e4b5f8aaa2cfc5dc855318223eac8008b5f0206097c1388c86987b155405285650aa630440ef925b229e12a424c8bee83bf02942b285550aa6304429a8537152e14cc5f78c19095e147c33e872f040607f4395871711221e340ef8c3788562e962128d0e974316cc9444b298d7a420237fc59f0cb114b637f852d1a19214e5e189c308e62f7241dc73709aa0f9a3fbc0ff042a15443a1883b06ae0e4422a8387014a1fdc64d859f072619646d78bc29077138c28684588fef25644a7847111691bfe1dc83c7186d126624c8c58893b26ac2398afc8937154424c87430a0e316224cc4212269122e31c839108bd122642983b9075a33ea1ffd57d2af50aee22f839120420fb41ac8551057e0aea1f2c4230c8e34321c9c0a50b46082e1058d31081a) (ReplayFast.packedGroup 6 0x35843848def004a0d542c0835720be353c2c682a31fa2468c04a85e91f753f461aa835b0972058c7e4d0db294d3eee6d494c711e1254e015801d01ba254a7d8c02f06aa00741ad84b9096e1a9c0b84fa58e92171c9a149539bde0d541ac8445082a254c47182a312be11b447e80c11bb13e8e077846d0c4e47c27cec8e70a4a25e27b0c02b003a0382776c16d0d5d38de1ab835b1c67060426e4e298d7a5102706c69f28d11c4e1aa83570e260f4a6f7c63d06ae0d6408484609b6b0d541ac8fa31b5f11144ae4d658c6211626b0c1c523f9356608490249aab4cb4837813f2045353e35f82fd05f6085c0c394db0e85279e551831513cd35369cf939c9a97006400b81ed03a135265ba84eb145535169e7832b214134c62dd86c92511226604488989a5b375c01e8ec69a5302dc2044d1f8b761af4944450d8a1a12fa68ec6312a0d3466aa98ed29a2b14cc8fc4d0fa8e650a2686c6bf24b1342622e85389a0b11cc23289ca9a0333f4768840d1dd933f621184111d8d33ee2ba92ae8287050c81b4cf7882e3d82674c6bd1b69332e39e86ea87fb040c1fe4cc9a9c63b442c98ece8d3b1a4c34e858e99733c1c36b8f0a996b54b40d74caf81721102655c5bb0d7a0e7a653c425007a0d8a651c1ef28a1325e01e91d69927153c28084bc871b0d5c1c6942b0b1d321e2338af498ff00fc1b14c7da82a26d263ccdd118eb109475b4c658b2e16ac9804c5d8b360d7a62ccebf0daa3b0a1fec3fd2041314e2b289b0885f00fc217936306c53136318948498971af43754c478d7a137a621c5b5135f05fc9f4498f935e310c4d08079131d310e03b807513d126be55489af00e6281a61ec6c9281d1d9e3b38264907b3e4441e8dfe902b0ab4904924f23f51fc602787f08a7314e486e47f1849e4a3a344c28326f9181e2ee953c8ae302e43018274802313142d4834f0daa198440a8011001a0e143fa87ef0fe2212442585710c0e1a2240ac6610b52166426286d5091a2054409874f10e64baa61cc7ef25b930de1388103255130c634f8726985b12bc0fb4239a11e088c331812d0f2e1d2c11c8764977315fc2bb85ea974b15748d34b5f8cee0b2254bc747257d25de26093790979233e20c8360919b0a4c801487d86460b2241bc0ff0caa0e1ca5483d5086e36fa0fdc0432ad1047614692e7106d045e08b81fb023921ee1a381750eb121c65338a5308ca2962431c7a90f611eb613e87ad0c99214e12382450afa4e1a3e7c7cf10e120f613d8f28907709c4058946c90531e843e648178d7e1baa407c57d0b0a0b1ca2b47f78fee38dc70784231c5120364068b8b062a2b02406c30f06262bc2404c8cf119a00c23fec429084e3832333c1310ccd1fde3fb842508623fa23fbcfbb08563ec23e3c73d29fa0bfa244c42309111f0621284311df11cce83c842b08463822209cfe508263f52397c72f29da3f2420f8e228e5f3f7c71784131fa11cae91a8b4b0c2a309a38cc57d0aea179a389c5810af2179a37fc5830af6179a37bc22b2a5514e681b8e268a5b481483f93f48a57060c9fb86bf05f914a615a82f8893f1afc8b6449b8b4216cc1e585ea89333e94768448b8b56173a244c35d113610942108e3288af17dc30e43ff86be445495e43e790c249f21f2c22501421d2a1c9c22322310e062368b3a86ff344425b437388960eac2628bca85af475c43f420b807e38f2103c4370092037a0ffc307055a1bcc34281ff0f820b5a0ffc7c70fa607fa101d07f021255620fec6bd09b5077e35186950b1d072631d8742828b16cc1cb40a58aca051405285570aaa30040ef820b152a081c1b9838f071a07249d283cb0b86155c2a98c0712ca258c64d8555180219f410181fd0e56124481b8b9f070229641bf869b0d2a51545be8c0b041e0524923906b1106147c8f44381892225944b181810702146425981ac8703073491090ae86ff155c4b189650b1e15546008553180e124481b8b9f0b86326c33e872f0e560dfc605924710f621f43e388631f6a0e040e782bb176e0ab45be86ab02de303425c851f0e2d0e064b289631936146428f85350e2e30321bfc4910aa21af490e820f206617ec28e41c983be05142ab8553180e25944b185551802081c1b9838d19360e3c052849106fe0f6c0e48a59216a023c046873d13960aec28c853317ce1964653437f895e0dbc28c82bb839a34120e4c5550aae051460083730aa6301c2488207071e082c54a896512c607f439583db06fe07340e781c9176e00c4021808b008212e44e5851f0a6614d45f38c0d057652821bfc5550aae051460083730aa6301c2489037173e0dfc0ef896512c6081c1c68c9b0a3214cc1c08be687230104abb438199d2108c67b43738aae05145e79575028a155c5e781df12ca258c2aa8c010aa6301c0528491095e0dcc6d9910f206252a48af919a86e712441b986f723f21b14107921c840f077c2ab814512ca258c2aa8c010aa6301c0528207179e55d461c84a9221e12bc6659232840f05142ab81df12ca258c2aa8c010aa6301c103836f0729081e0a2855703be25944b185551802154c60383d5040e02341ca420783be05142ab8553180e25944b183d307aa01ac2aa8c01240a2e7c2e180a50cfa1cbc0fe82070e5629641bf83810d7a302c923888310fa1e0443181a509220e540a380410972))))) (q (q (q (ReplayFast.packedGroup 6 0x99c0798725097903ce2c5857906aa0d6c35784bc80af0014165858b0af2015c36680f321ce1c9435740f3800a12cc02b80f30b160b2c01782c503761b6474e41bb8b160b2c01782c51e6606ec183892c81e70b2c00e81f3005e05c4259858b01e60b1c9fe820b064251644ba8685107a0c4447940f3882a440c8794057800a0b2c2c5802f0af2161c2c080f300ae0b14105897311a21afc8dd84b30dd1082e2c582cb005e0b1c1908319099212cc266835506b20d6c2628ecb1c923b9c6ed8e91074a106410587e08993162c165802f058e0c8418c835b099213ec2628f0289f70d5c77144c9899213361aa83571d8a3a346ea874d1dc113261aa835906b613147658ee71bb63a442ce84192676082e3f1901d254a112c77840578416015a0ddc35706b63d042628f3e80af06ec6e788e506aa0d6448080c700ad06ee00282cb0a8206ec105896e8377162c0178335058d03ce00282cb0b1600bc2bc85870b02063c13390e70cfa1c9435780f30376417c2a5898b12ba0cd448282c70c2a3ab20ddc4e70596063c13384c9037613ec0a488af099913ee1ab835b1cb6131472c44cd86b206740a48deb0e363cba264c4c90292159447344c986b60d642c582cb005e0b1c697818f04ce439c2bc87250d5e0b1435f867d0a3e159447389791316254410e942125c21d1c4bf4267805e00744a640f3800a0b2c28f858b005e0d641ad80f3058a0b1c35f8d0d1a5e0c944ba896b102e0cd44728149043a50843a3897112de156485440f3800a03cc472905f12dd03ce0c782cb005e00740e9814902e2395c18788f280af11044aa40058a3e015c07981f304ce132416d8eaf00ae03cc0f9851f04ce132427d81470b0e16040b485790b162344472852f05b60d5474f8357000a13341d2896f1bda14f420c8954800b167468586610d1a42c4439800519e114be10e851f06aa0d644b7853d0a5e14fc4aa896b12ea1d14a1086d91ff513ee079805703e6147c13384c902d20b6c0a3835506ae0d641ad8fd31c5213ec47488bf11c20c344738f2d1bd63cbc29e871b8832238a27dce291d3a0ccc19f84fb0db23aba27dc8d9131a251c10e9212899b0d541ab83591e6e0e9479e44c9805e00740b88e371231099e2c5802f003a0d641ad820b05b633fc46e82c5058e34bc48e826709ca2e2c242c6bf0dd1099e26681b90aaa051c48a94a7011e229c10f891703ba1e14133875709921212266c349082a242a242c35706b63b62133c82f0aaa1314266873084170d5c68584c51d4106ee1aa835706b63ce42628f3481e7439c02bc58b005e15e433e872509663824357820b058a0b1c190892906b60d64697891d0de20c647148919113e147c1a5835703761314264848509f63acc6ea8e431daa3a3401e819d01461d342fc9273118a1c6c3b981b3093e224480c874b00d608bc02b80f304cd13ee1aa83571d8906ee1ad83591a5e24741aa8ecb12521bc435f851f06b20d6c70d891525c2249485b88911d72376c7738e490fbe067401e88cf09f61fb40dd92d69c370d5c1ad83a5076e3efa704c2dd04170d5474f8d0b1c12082c71e83a506b23a746e78ea324e6428c4674e0986ae3a82685c35b1d4d2a5e152809492f7084c3a1494d83e605c2478c415129a00ac2c3827511e20d541ac94ef0246413490f81f5087925a60919047035d1eee2ce86630f76199a4b3c6bf05f51fe61d1844b194e1fe496c496182d212f24afc98b0a4225e248bc0ef12be245c6f7890a929748dc4a58fa1083e38224afc0ed01ee229c45e8916929b162c2bc85870b021594482494b882e10c470d48f186aa0d5c9d988f092870d541ac84409277094c73e48f19b12529c75d88f10af216041ab835904aa3ba476d8f070bd23bcc456894c921312f439284b8920f12cc22248ff8b3609ec30c904110fd23f639b86e8917b0d5c1ac8dbe9177102c7b044c7898e13ea458c5e307a522b61ab83591ac922867ce898a8a63152421e44158542105429888ad0a822282456c02b003a037445688af8a7a239a456c35506b2385c471411b8e9203bc23686270b8e046a450c8a1005600742a580e091430d541ac84411c2e25722a1c6111b1d14c620a88a10a62150c0e9802b003a03741aa8359115e030c45648af9bde23fc0778909043e0d541ac82a3120e11b43138a97115b110447e4543854614c406081d30056007406e821f0a3e37bc1ac835b0a86259c07788ad02321dac3c39543228a06e44a18d2f12f522b61aa835908ce11044af45438a62030410f851f1bde22b445789690a86252a457c0c1043e1d1c30891771f4624ea456c35b06b234bc29880c1115a0d541ac8de32742184429e8960915b074c451c35506b2342a450c415054614fc2988def0a3e0cdc10f858b0af2161c2c0890512ca24fc4bf80c10a8703bc23681b7226d14c66f7802b003a0d6445788b9054622ec4518fbb1142037445e85430a6222b49e588b0917b22ec77688bc9f7700ac1aa801d06b2151445680e11c2d3bb629e852f115a45ec45849538c2249a220ac4150ac622e220ac95306821052404c9830e9225fa2c6c58b0af20d541ad84b91dda12da20ac2a30b1615e41aa835b067a163435784bf03de058c00e802f004a00ac1aa8359088a1054404896111fa257c40690b28b1b162c19a802f067a0b1c2bc801d0b0e) (ReplayFast.packedGroup 6 0x1c76063871c8fbf118c7f844d18bfa13423dcc55524011e8e9c08fc28a77111c29d84088f33131c489825f11f11e3e07f90208f0b1ee441c477d8aca153a3acc03d24f91d5e116822912cd1cc6116822921e51cb645588fb119201cc2c3471b85061e8a38bd5151d751c4e1278e7c8def230487988ec8d0708b41148c3d21e6259ca85458d830254c22c5c69f0dd9160672782cd1d59131e26382a30b1616343418565116a1594263858108da258a341c5650d06240a35bc36907a51a0e2b280290456006c6b780dd03de0cf448f822d0cff3a9475b85ad859a391a2c6c56512f9162e15084c68b0f08ac0124581821218f437b4579845653ba2a3c51f229515162a5816d28a515062f190908a5f1d1c308871489fb171c75f41a5844201cc0d244fb855a3a7227cc74712a5133611684c982d20b8a263c5651219113e10e877d21f507e60e781f888330fb48f3415f8c6e0a7a068c00502be464c92b80d10249105635e920303020a9c37c81af0086548a100c25f0c52080432642bd857a0cc2003c663000e1a321efc03f0b3a42aa1c9c0050d3e1cdca9a86e486b700142f190fc86b328b43088a2e86af07c4057917c86ab2f84546852517b50d2e8b08d3122d90cee31987c686731aec2e042ed808a0252152c54f1c39099e00287010e0a556a105c5ad072507e6116822b0e0e0cc20ddc59d06c904c62258eea81eb1afc17f40f181da45e4aa1402f8d0619fc9d3402ba72e38847d3841f1c1d00966b48d8e803b0c3c18a8b8a800b23c41ab835b004a1374002856302e638dc7148fd3005e0d5400e88d7130624cc18684b7097219f40a3802b13161aac0b88921067624fc15682ed0f921f0c8f5402b800a0d6c1aa80251c5212dc25c858b0af21c2c17086ae804b0014015801d01e206ec2b182a501ea25fc01288a1054e03746da4025800a00940dd8563054a262c07888e7041624841ad83550972051c25b867d0b1600bc1ac8d2f127e0b1c8808933055a494c3eb87c523d60c0c47b40f5800a00940dd8563054a262c1058921026203c447382670aaa162c017835906b603d43a381f91a5e145449f82c70dde440449986b7293d07e600281bb0ac60a944c5874701ea03c4473835b06aa12dc33e813104ce1554450897903721bc485b889111121f7c2638798837700940dd800506aa0d6c0b484b8837706ec0fc892083770d2c0fc947b11ee0c443898025000a51ec13380f100560d541ab8359037622e41ea88ad12ca0ce423393851b5d0d2e0fc8982863f0c0c85342a5800a3832133c96f03f300142b140f1804a00141aa835b02c612e2012c005004a158c4b74025800a00947d885650695009600280250696151c2c64025800a35842c585790b0e0d542c0835b0ac6235c4bc84b709721334273867d0d3e248420a89511316243c378833503de241449f825f037a0c7c3e98889004a1d1c4bf85e3102e24cc1828814804b25e44c586f106aa0d6438b895f1b5d00160128005005600741538ff8804b15940788005004a15e41aa8581003a0d5c4a885e903f202546d441f986aa0d5c0918da881e303c400281bb00560074070802b003a152c06e40f19f921594133897f0b1615e42c38581117a25940fc890508161594078852f000a00ac00e861301ca132429b83df12f107e62b288d7000a02f428f858b0af2161c2c084fb12ba08742a48533131625e448287470c2207e2133c56501e214bc13382a50697235c274898286730d5c1ad8f55098a3dba152c35506ae22c2133c35506ae22c413381bb054a10542b280f10a5e155428f895d0262260c48786b301da22b44b285490a9614cc315898b11ce25e43a286f1043e470442242a58aca22e2133c1bb11760012078c2a50a82099c1aa835707aa03c4002802b209903c615281d30a8a03c2152c357000a00ac1aa856504ce4e141ea42678e362542113c20f035d03ce2798057a62a0d82002c00500ae03ca105c35506b6099a098c349082a243a07ac6270c5225946f7890e81e7250c2b2895c80af0d541ab835b01e6015c07a841f0262381a079c35706b603cc26484191c56131470a4131898a380207ac35506ae0d641ad820a80af10c420b805681e70d541ab835b1f6613147cd405786ae0d641ad8e11098a3862002c52f000a015c07984fa81e3152c473405786ae51041ac835b09ba083c39b851d03a6015c2b288a280af14fc2a4895c800b0d5c29794410e7a0d641ad84dd042a118410787370a3a015c1a381731c6e38a47e980050a3e102c07a856510121cc446b81d30a9e260c10e81d308160d641ad851d06960d544bc896512fe06e41ef84650c4e34b407884fd10720ce43c79217124103d62b280050a5e1d5c1ab94410e7a0d641ad84dd042a118410787370a3a015c71b851f11ae05cc1aa835912f225941ef8d2d108606e42a9821d068e0d2c07888351072200c3ac91a501de243c15288b881e306e4113887509f21cb40989275089e207407880f500251d5e2b2873186b638a42c5857906aa239c2a6833d0d5e07cc25e471b9c521c6c27589828e3738dc46b452f8aca25ba27dc8e70a962572266c16d0d4e439a264c35706b20d6c7e784c51f79099e353896084173e7c2628f928377023ca5340f38a7a1504471405786ae0d6c7e98565126500161aa835b000a0b2c02b8e291c6e)) (q (ReplayFast.packedGroup 6 0x8642ac855f261e1f7a0d3c40f0ab225bc0e98bf712e225b40a3851f0e764c5c4b181a70e9225e20d3c55914a625cc2ae873f034e496495141a7843a15742ac8bef02ee156c5f981b90e76069c228878107c2220c2e186e112f330c45fc49738ab20c3c576496f92de25ca4bac51f264525be2ac834112dd25ce2078559152525b6633851f042625b40fb840f0ab22a4c0ec8c4e92e3103c2ac855b17f62fcc2928a9292db147c2ac896b12da25be9208cb692db1cec393930b06824b024b5c55b0abe41dc4b2cc9d194a103c2ac855b269d258e207855916f510fe633843f197525862e38aec92bf103c2ac855f17cd0dfe1bf84c092bb2c043428afe92ab0054964440f92aa103c213841b1a49103e699840f1a8125562ad855f20ee255463084291a812556213843318a9254e2a4869f21d51436283850c92a31cf431c8635129f1a5c37446a58082472a34bc6a50d2e163a4a6c549254525266008bcf14b2178c7fa494786d22f824a2c103020e236a4a1c13719451d4e2ce842d0e221d4c1b349139226061426e494188724eaa49fcb7b0a422e1249ec565125924e635e86e8926f3a1c13d8eac926b09ec78a46f7803608b411486f6926714f4a294931a2aa058c113492f84be52dc928492d803623d20d6c7c9035924ae0338db6925317842ed858e924f1494a904925818641c2491c69f112d248646481f6923f03642a5891d920207da175c7d70f960baa48cc1070061245e83f845d2ab1245623689aa9227136c90286c105890036000800d029d24466e08fb707763f7a487c5dd04ce24140e8490d8e8e183c90a40d182aa03422eac0d30249174e2ea85670ba522662db952e800b001444c490b800a32d234ec0050d39181e002860683f700140fd41df800a077a1c8c005072124160028c9a872b00141ca447f800a11fa15dc0050575240600291b291f70014a9a47b7800a1eda47cc0052a7923de002952c91e700148c14805800a2012478c0052ab523b600294c291d30014a55431d800a0c72473c0051aad2396002926491c7001492a48e1800a495a46fc00524912376002919291b7001491048d9800a48a246bc00520cd234600290c2919f001484c48c9800a4732463c0052025230e00290f4917b001484a48bb800a401a3e4c00520091f0e002900880630014018458f800a163a16ac7c90f860b5245cd2bb171522d633a8503094122a600290330c02077a452c2d310921ddc852401b80361e662b289028b0f1af42bcc6a70dd10c7e2928f1e83f30d34653803d2281026e4a7898109ca25b200dc4c7013608c418f84c7045215e412f801b03f2048c6bc82a706660cfc4a08611129115e6263809b046208a41158e6c813715e4116822921e6006c0fc857b0b0608ac2c38e6d01363a2404788b90d070a9c2f44587898e097c199892a803707e42bc84c7005208ac00d8333067a1cc406e8587046222a449588df04be03046e645878052006c0fc833d01ba0c7e114822b115507e62bc84c7050608b40148229003643cc3cc82a903f208c4341833501ba0c7c45288db0182372a0fcc4c7004608ac00d891103f224ac12f8e891172230c18880950bc624da0fcc4c7115203b4014801b03f20cd419b892f01ba237c49c8587043e03040dc852500d6458caa147998af208b411490f3098e1e6445a8d791186097c18f82a711750c7e2638229063d22ee4958935066e233a45ac7990af208b411490f3024622d4181856512611e662bc822d045243cc263822b122208c415387991b1a048c455cdcb11763a0a3ccc923045a08a487989110af6160c11585e9011e35e485686830c225504493472d8b3640a2341c4c7046208a41158e711cda0c0c3cc4579915615e439688bd0246231c2b28682918f231445a48bd915615e439682a70aca1a0c45e48ab8e5a131c0118029003602442c380dd066a230c12f879911562324039830f1af9230e114822b013639b22c3c2291af208ac2c388b5049e23066e588bb84f639b22bcc5790e5a22ec116857b0452160c09182a70bce259c45ec4c7045235e445e8231118639c245ec4c70456244449a88c70c220c3c49c8e89066e097c495409b84563a24127809a8e5b131c011822b00360ccc19f872d0122048c15388b529de159434188c1117a08c412f89351272184474c472d867a0cfc19988bb098e08b42bd82290b0635e439682a70bce259c4608231126a233e30889389183131c114822b1ce239b412f88bc8e5b131c01482290456006c06e872d0b0e22d412f824f1cd922fe1b4854e917722ec26388bf04be0ccc2b2893c9177131c45f825f118222ec462c8c3118e0c3c48848c386120c0c46148c18036008c1148d8d0122048c45a48bf845622e474448bd92560c2446448bb898e0a0c11682290b0608ac4b382f928ae083c39b8331128a0c5446448b9845208ac73682511d2d22d611594f29163023c88748af8246111a29dc53b088122b601e8360914f178c62548a39bc23a5c13d8f10901315dc40447f98b361fe244bc6fb112d22866d9929489a30a4426842bd838e0af243ec13f10f9227e0be9562840f02bc1034529830614a21fec63507f902960528d3e90eb02946774835814a327a417c0a51a71154e0028283098e4412029c55300a5205698484c0901315fca1f420589ca0812401c5252841) (q (ReplayFast.packedGroup 6 0x32a40d785590aba1baca82494384f64d32370ccbb05a6319a269c73f02a632a4374873f042e08bc17f8153001232b425384d3194a32ec36c8ab10dc225ac63b46e182a6069c64682cb240e0c8464489430dc2313a4b5c2170abe063c0d893a5193225961d289592ae24302269c153034e0b2c0f8ccb10db6051c1f08009195a129c39f8217045e0bfc6528c4f191a011c0f8813719fe0b140c781b1263a15fc64a9093077a4bfc64c8b3d2181054e0048cf882970b6c4a1400982a6002464a84d302960da400482170ab2157439f84b50dd606bc91e8ca882a7002465885970296102c65483bd02a60d7a4b0c2d12225054e64887e50e9e0024658815325fe32a20a9cc910fd221240048cb102a632ec36b878112c9084e65292b518cd00260a5855f04260e841b48c91001225849d2896a92eb05b48ef496b8296102c6548c95188a30cc0d1824f24b925860048c9892b71b642ce837f85ce001a10cc55d0abe103a004cc910296084c1b4851f042e157439f855b00124c9417e837f035e3874010821912c231b466c819d12b60b9caa58cc292c300249928c8d06fe32444b082cd18cd258610c855d0296084c1b4851f0ab60dfc70e812719220e84205883118cd256e2ac8a369063067440fc03f26661f822a3c19d21d108662ae814b04260da428f855b06fe387401081270032085c0d78009264a32441d0840b1a0e338c63d82cd007e256c1b081d90fda316c3bd814f25b608621bfc37f0296084c1b4902a86ff00246888585254e052c2a38212834f0b3c65d400999520dfc109851f02960da425c84b70012321411485b5042e1cfc0d382fd0cde163c09b837907aa08a40a583690a3e0174021803107ee10f20d3c2130a3e052c1b484b9096e002464283a108163ffc8768ca5192a32346198c570072206499e400982960da41d080091952256465240098a3e12dc25c814b08161fbc3f180091a0e0d7c2cd8d5c80131fbc3f187f510321cfc10b822f05fe3ffc1bc814b0816207c0d38cd919c20d7c1b0856b0011207e3fa881918ae3292207c5b3073d0ebe2628959253a49d2109cc911952207c4b0895f075e32a4109840f0e7e085c0a5851f0ab215744189259247a059c0b181b10bda25d415384b5012a111c00f91de9063156441881631495207e4af8c98881f1cfc10b82ff0ab215740c7923d0dd21a9c25a896b0ab22dd41828b96842732a44af851f042e15642ae82130e7e06bc91e9259103e067420781a3185e026409181f712f231ca40fc73f0aba15646548217035e48f437486a724b2257c0a5851f0426156c98f932703ee326463382cd191a4c1425c8437103d25e61d5883092d732641d28c94881f346c0ce8c6e8433086410b8213081d0ebe2da837f0bd208bc4af896b12fe0ebc4bc497f8a3e085c2ae873f0ab6017486a916705fa2a5c9828045008612e24b5c37f21ee1cfc92c822f12be052c10b82131062461c4bf81af17ea25aa4bfc14b0426461c4bf816317e90dfe2cf837e92ff257c117896b92f232a41d78217036215642ae873f247a1ba43538b7514962f4c572936b098a0c3c63584ad19e50ebe4b583af189125e610b81b10ab233ac6028d13186a068c1e28a4a92e74c1468b49718546459a4b7c04302e10ebe1d78d3a86ff147c2bb85a106fd25b62da85e892d70ecc1d58c40903f207c6504965a10632da217c1d9085d258e99a840892c30eac650495f8aba157c0a2495b807e0544851836092b3131482a4957990a32dc64c8c95189e32946548895113b131444e48318ab2156c1aa42d782260b5a410c4c517a5207e2ac855f193a32a43eec44b07562f3a3c9c4f715f51e0633086630997132c652473b8bea17dc64e933119111cd633187528deb15742ad8cdd260a349a27fc55d0ab633949828d5089a732ec658851f0e821cec2ac8ca10e4e196465b87110c8e308a265d325191911362cb803f209510fe81d803f2665103e67a8c49033231ea1f1ccdd19be112c66d43999042134a1bec0ef0c4e184487c435b898a112c265844d106213fa0d3cce1098a336a0a5c1a70ab2103c0a586f516f5069e2ac840f02962dec19e89708297156c2ae814b260a156439a414b8e76147c0a58727087e25c20a5c559081e25642ad8bf312b6255c2af8be70aba2fbc0d387810f26074c3ee84ad266e4c2c2548127004215642ae855f196e32546338c9d195200fc1b383e30fc61fb43a5877b06fa052c64c818f07320e7c951857306b51f762ac855b0e6b103c5f98b3512d6313c39a9331196e09ec64447938ab2103c5498b35034e156c2af879312ca41dc15389c70182313a3c9c40f0ab22a4c256930b2582313c0ec8c668f0315642ad840f17e6157c2c284010cda1cd664e84f7194910fe2ac840f034e32a421f873502c6294a39ac18f0aba15645f7873f2546139c9498bc281ef0d1407b879323211bd628f93188dc309ec65b4451824601049648094840b007c04a41a7881e25b44b781d312be25c40d3816912c6156439f8bf724b22fe41028961196108162ac8bf70e7e2cd4313925917f21d242ae8bef0d66074c2e1820508a2038c98d85ec88a315642ad8bf3042e154439f8c29066e2ed437a924d0e6a2e6c3ee91dd20c508162ac8bf70e92189c2ae8bef017a03044e384510ca621a4432931b103e1ffc1028bc288a3) (ReplayFast.packedGroup 6 0x1dec3f1908f02a6002411a866312c204b442082b10d1e08748d542e987d2002c1c14235899607e610b859d103a00fc1b287e910921fb43bd87e3102600bc2e188330eba01ac0a9812f0cc240e4a6a9123114a1b7ca60821d0e1e406a066c02f019a121c0fc82e90e1e190c11a42e9842e167440e803f06ca1fa442481530f021a3a11ac55f0eba4e94650821719124cc437a87f9193107e611182170b3a207401f83650fd221243f6877b0fc6423c4198ca102a615443318961025a1d9442082e905621a3c10e8347046a07548cb81f925c61f6a243c0cd090d190e10b859d103a00fc1b287ed0ef61f8c40987e9005e170c419875d00d6054c09786612072448c36f94c1114a075c80d4487842e167440e803f06ca1f8c847867d0abe1d7401793a51942054c39f88270ff2215c87682e527121bd4998896519a5033610b859d103a00fc1b287e710b61fb43b487e3211e1fbc80c867d0abe1d7401793a5028e32841ae81530ab215742a885f701421d34824827b26fa410c1a286f30c86192406680c9050603b40eb81d508da45ac60091ed104e12f49c49347264a32fa017c217007e32c44b584870fce216c0179331145e085c2cb8ca11912313c65b82138c8e4122017cc9d0e82196410b803f196225ac24387e710b61f943a787ed0ef6165c634881d028e0d340a98009195a15642ae898d0b9a25fc6228223196e1cec30b802f195232eca4384a5042525fe4bf898d994232c43238cb692ff1d046508659042e00fc658896b090e1fb43bd87e30fde31a440e835d0eba054c2af8ccd089632141c18be9001a4d84220485d842e32842128423145e3182419c81d042e00fc419885d1962165c1b2485d9066207410b803f10ba0d82439c009195a357c2528d4690bb32842ac855f081653dc43985e310b925ae6508217084632da42ec85d19421d742ac855d0abe5414047895f990e26aa439c55915c9217610b8ca1084a21ca419c8330fda1dec10b803f02a600246568cbb094a329465492731921215e6629331197920ce0a9881d042e1e04a6086cd0cfa15642ae873f19523294a829325031e297a413cc2b042e19f43f488490fda1f8c847881d007e054c68d873f1a2e4c9466d866312c2014c9a294c0903b085c650875d0aba157c1d083a3076e21dc68d47758cde4b7a39fc217028e0d748e246e584620a2a370d04f06bd12369168bf8842f32a464a8009195a1d7410b85590aba12341e884b10dc206bc91e46e18dc21cfc374448d903a12343ba8c950dc21d042ac873f0abe32c432c86e50daa0da4a51481d903a123464a8009195a1dd421a875d267e1b843a0855d0abe348c6b38d35075613142258bcb07a232c432c86471805207664a8009195a128c652448d992a1dd43708d431a8234ec2cc848d12d634da246c6e1192a350c3308009195a10ec62a875d267e344c26284b118e604bc01d881d09191dd664a875d267e1b842ae873f250232c43728775104e350c6898d41106634dc1d886d50b2a13140088bf0906725ac64a48278eea32543ae92810dc21cfc3728cb10ab2157c41386471ace1b54a758bf8904f1dd464a875d25021b8439f86e50e821964658933f0ab215742af948918421b546918d67179a34d48f79337262213146a94775992a1d749408cb118d21d0432c933f0dc200242ad855f1522357c68d8d471aba34ec1a786610c8e2f34695933123de100466a8c5b0be209ec3ba47f385461fc619982728eeb217442b92e48ee715fc2bb85e88dc31b8464a475f999a112c41987f28ebb0024656875d18ce12cc3ae8c67186632a44af8c9102a600246568cbb0f021b6425894d919291d766198ca912be002465681470eba1d7c2529325131a32ea3afcc33192232a40d1875d192a00dc0a3895f02a63294109812f22461d7c3b9856b12fe33c23aecc33006e32a44af8c910346054c4b58ca524e61dd43ae88270fe24da2530c113084a40a252fc961191928be0048cad0ab6157c9a448bf85424332439cc5b0ab6157c205840d25852076097866102a6002465685590ab62074409877b10e6053c81c868d29aa074c85e870b117d27e626287bc931b32346338c95033625824c5c5770bcd260e0048cad194a129c633497988764dc24afc3a107920ecc1e28cb112be344a4b5c009094632b24b0c59d12c11d7e0a987f10ebe1d8c3bb87ed24e60d942cd8c8092cb4c9466846e1801212bc65644d3a64a339a10cc3b3075d07c61d883ae834f00548fa4153992232a40048cad034e12940a9821912fe157c128824f1962329461984c5274a32620a9c219061e085c2ac855d02a606bc52f415382a6069e10c83110ab2157439f86e9182e1b844b284d300860b2c10c8311001232b4654897919fe12c425381a7194a32544bf896b03e125fe65284c5188925e600481f31959134e10c8c33049e31140048cad0dc2129c6528311061e085c2ae873f19521ba40d88a608433134c3708009195a32ec10c8c45094e32942ae873f19521ba426286d915f125960d38c8c89a708640048cad094a085c2ae8965028e06bc6548ca5188a06742694965801232b42598c6689a713144fc42198e7e085c11782ff09a6002465686e10e4a12941658ca9194a319c0ce82cd191a19bc1628021095e32544bc859f04324d9c64c86cd12c925e6269873f042e)))) (q (q (ReplayFast.packedGroup 6 0xc7e517831f139626f44dd89cf136a0dec11883031e390c7e2358dab16ba2df454a823106060c7a627c9471893303423589d68dcb35bc58d8aad16761b945854c4587a20264002805b0b4217b42f485b10dd212d40d74c418aba17aa61ac905019530ce1338234986319849684729a0de1ca4982420b825e0d442fa8c3106e63bec6ec820b1cf130c62fa812f06a239f46ee8f0b0417028c01d86610b32082a617cee91dca3b9c7778e771daa30ae1d584c5025e198494f89589853391c7228e4b1c920dcc721491f923e2dd2002c3d105da0a9c002491f89ca2e02341c8e10062128406983f585760fd405d400587a21a0c2f680050b621ba2002c6830b6a16bc2c183d105da011404b93a5250212d425484af123e0a9c2f6869f035e1f2400282e88ecf3bd40ec8dd8869f374475e81d91c7d01561fa8516800b158c069809d0b06102c221800507ea428418c8055069e30a477a8dd91df2391c3b38e8e98532cac1d58edd1baa3b847218e8d0ecf00ec0ec8766869f35bc1a783ab0eab3754770827b1d190d3e1aa82259d2a377c13d8f0e80ab3c2476d8efd1d2639f47258ddd069e0154097822504ca00ec3aa4c17a8722caa602c1cb038e00c2341c3d105da16843414c038dd21ae41624bf18b420f445b08045039d2a3eaaa9531151d28be4d5846b15e9136626c91c681bf011c0d5873b145e037c0f284ca97d302dc2034be384620c2c8134bdb82fe086a5e7c629295d2f360ab81650aa52f2e07e821a839f20fca934005824202e49978005012e132c0e790c8976b2bf45728469135620fc57a4b5f8c0608ac2d888f91772438a59ec47f28652be68718440952f1244299925a952306e43a38525242a45648994a8f8b420f442f54a5f864241ba517c93d0e76011c46e80de931b06040d749838aa60a7a4bfc28d0ae125ce0328061043525ae10890751ffa18d422f42d78072109416b496980b602144b2c059090d255e2328b3a92571674892492185a24e22485c043026923de05a821a91af1afc37348d391922cb4592860f166123269ed8bc50c2a2f8a45ec405080617fc28c48a98436240409a48a5866e2dba44cc73d0b761e3c1cd485d90ba21ce43981a3033638fa439cd7d033a35c242ed4c51b110026004892a90af00248e546a580121a9241dc009113120ce0048920904f0024454481d8012553a09ac00902691fe600489688f03002468747658012242a3aec00910751d0e0048b5e839300240e4452b801214aa3a0c00911a51cfe00488f68e770024a3946f58012553236fc0092a891a260048fee8cef002489f464980125572321c0092079157e004911a81f7002407d455d80124dca2adc0092151156600486768aa3002446b413d801204f227fc0091191134e00491ae8997002489344878012411a1f1c00921a50f86004902e8707002445e42e9801240ca158c00920c104ce0048132855f0024834423580121d0a10dc0090435085e7f981ae81970024aa680ca83f323e4374415380824b6a08ecea905ce39f2066c45d239100be00485fd1151003e09581d502a100262af8009195a1d7410b835d1942003c01780bd007a0f849d28cb718ce326425383a30ff2425c64e89570fc64cc48b590190d123222017cc4f042e00bc2cd8cb6805f085c0178cb118e2003c4b5835f0fd221244c18c6702a600246568ca9096632ec3309284805f328410b875d0abe4e9401783a3193100be2af875d274a28bc6508217005e01744b58c99193a0d7c22587e3203a4a9408e8c88805f157c3ae93a5190a32645178ca1042e25ac64e835f209e3332007c217001e00fc40e80cd10ba0d843f19019145e4cc4241855f0eba00bc9d2835d1912255c65b8c4f26fa0a0c8b540cd842e32840668423081a34ca066c217001e207401f815306c21fb43bd80cd1a5649cc67640cd8abe1d7401793a5019a326410b800f007e20741b087e3102640743f78ca1098a112c15886de819b085c01f881d06c21f8c80e87ef005e157c3ae93a51942346c2258ccd254a331cabc8cd4801f03342af875d005e4e9440e8217007e32840a98009195a07e4157859b212e1f8c80e82e9046a129468b8d27089617d41f4800f10e6151c679423585d2085c01f881d19420abc84b87e3019a07e469a8d53046a134a174c217007e207465082af212e1f9c42d87ed0ed21f8c80c859b019a07e41ee8a2f05d22a3c63180a1209209ec9be864120a60322174c009195a129465242af819a00246568d67094a354211ac12d194203342af875d005e4e94691844b103a054c3f7908f203a33341588ccf046a0aba158c56f0ada0ba211ac2e521d907e66508217001232b4211840d10ba359c2528d26819b328410b8235019a103442e81f90de908d633e873e819b033427f81f9842e167440e803f06ca1fa442487ed0ef61f8c847802f0b8620cc3ae806b02a615642ae855b0cc6258409683df0eca2104a60868f068e08743a2805320363042066c2170b3a207401f83650fc640742af875d005e4e942ae855b019a07e411a82250bee0ac41c18a2f18a10e0e650855d0ab61bd495283e3089625ca158c2170b3a207401f83650fd221243f1908f0fda00bc2e18833069a054c3318961025a1d94a60868f0f2e0d1c3a2823700a64d147024235819a085c2ce881d007e0d943f488490fda) (ReplayFast.packedGroup 6 0x3c7e978916c9e3b0edc1af4eef97b64fcc8794eed99961962774c59b2a221862773d0891b2d3b7624a942d00620fdc2c74ed9876e0eac7a24c1398263b6276dc3e3048d3b668ba88c28d9715f42c286cb05613b5641d8ce49bd70ce40ef4d1d9a3a1962286c2350dea14346f54ead816e00c274ac20f017622ea746d56f073d12fe28884be9cef55bc6994be98b56388246cc2bb17d103ee06c94a922be049407d88d89ac7165c6b185cc99df457c8458cee98db132c6364e6d95f6148c53c4e6b8df24c32732c8e92951397e00f839e9bdb149c53c4b5595c637b45aa4e218b2e388272dc03f1b8d2f060228bc0892b061424a4e5984a239ca72bc63329f9391619883428f37019c0c0839e847f16ac3cd823e9c6f00c4718c133027a12f2716c57d073d38ae65384252a911d8612987609c530b749b34e21a3a2173270dc6db29dd38662048509088d385605b82bb0811384676b83b11de534ce69988ec9b7f36fc76b8ef307663612707c43726e138361b492a29c1339f476d85f91dd1381e0918d769c0b39d42258e76999b10342fcc5f9199937be2cd87112a253336053844b202e33326f6c231172537ae2ff87089b831f240188133035d36fea4a83c5075636026ded05d0962110a643cc8707560edc7624db7a7723b22691d23d1a4617aa460d4f3004a093c4608d789b6b39e47528d851dae08647784db38cc63bea23dc44b25b2562c23d4daf9d6e36ae9df94ba9b5309544514d7184e232643ae4d6986420ba41714d679e0e09546c44d6183021b2a6afc8b5097935762d886ca9aaf1cec99c4d53842a40826a8ccbb05f9352e65d90fe9a9308540d74d47816a4ec24d6c9ad00ea2ba2683cd0717111a2683290ad0d11350e26a82349a8318142c74d3f8aba17a269dc0b504ed125624a84dc9a730f2c9bf8dbe8e031c1438089289a6f0da425e4d3595be1bcc5804d33808e06ca698c017026934be2ce94bf1e2934b62cf86df0d5d1a262da8688917b0c8482d88bd0c0934ae36f86f5097930d661a82349a4f02bc30248d981f22362548c6111521349639e86e88287050c81f4d238b66555268dc235199f0ac46674d178c0a11fa689c15d006124464888d131b620edc6de4d13877e0f147d74d118e020cc2687c3bf078a3d22685c7371a15321e76683a31db5142e643875c86570cac2858d4a9a1b139c60a4ced8c0233b2685c6051975341e533814915351c1e38393d68f471e8c8f993ff1dbd33e602093bd0d4933d62d585a91e3933ce66e864899e31cec0724c99803e32623c0c1e90e761e0400a80e099df00241cf4ced865209ca675c3f12041330e5d98b9719862dd2673ce2d0dae38c2646c6b519193396004839c99c700549de897299c325cc1224cdf8e4608d266ec737064a0bf266dcec31d3a0b4471f4cd9a582514266ac6851d85334e1f1824a99a33adc759844b1d69244e82d8912999f1c042c74ba5974a1b142c74cc79c9650ec7854cc59d920f0c7674cc383fe2f7a639cc731aea06746e04cbf9bee1b546fd4cbd90760e6a65dc6c70d86163a65bc283098e09a419387c9043532d697e899499630aec28d4cad80924d4a654c585059118ee14184c70c7618dc652c1df281932862ff8234993f12bc3764c9d8e922f7264dcd891e0e0f047664c99804e063264acddd033a371a648d09f04693236313924c991308d419885590d95321e193821a990b241433587088f7b0b9c3de44d980ce1362640c0b10215319e01e8c6698f7186c70b4c7781560372639c1a3033239aa638d56f21b931be12589011176086a5f1c7370dcd07ae0f5821a80fb00e4027807c8acf2f8c723407d80fa4e8c3ad8567259d31b60c6821a98d716a46334c6991f20e0a633c59726011d8602785ab0ec1318e39d80e098c3240410d4c5b826e00c262ac11f04352a2e02c94028bcb42ec955434f9d660d3c75d8eb907622a2a161d32d0586060c2f24c518f9206ba5afcb5f1361313e6a48b8a985f02dc10d4c2b85761462614c9050a292f8e1698efa8bcb03d417f85b10bc92d7e595846b16752a3e72f84b51ef11f7636c8d208f4b1f0c26e475f88fe136a3a8c6bd288514f648f8b8a863f077c0fc4265816e02cc321420b8d6a2f8a026d06b081100161e893a5000a013402e831f095e128c2589281087614f421a805b151e313c2998021003e152c0e88c51041609943a88e651e463f347eb8c2b1f791d46770837316bd09969d283d11f9e3f643ee8fc4841730a4617820b1cf63bc46ed8ed907561d7a105c351063204bc1058e751baa088c01d80a30ea20c9c3d282651d1931467848e4b1db63ba41058efc989f132c0024c458ab20b125afcef91852082c76b4b5da2da127c2d885ea863f001418f84ca921f0084011801f0bae243a54ac4691529272e5ba8b7d08d22e2218fc5a107a2272c2f4857d063e0014091801f2502110c20485130ab9272e153831e8ff3195ca2e46e58bfe102218fc3d1000a01142d0831f0bd655445dc805b00b2007c940855d01321fe422184090df619dc9de832b0886144c384431f87a20264002805b063e06ba1bdc95307050c7e1e88099000a017424f93a50b1a311432b856300b2008c00f92810b4212d40b481630dd243ac47c938508860f745af83f3053e1b949ab8c4f063e2b945ba8b9716ae0d5418182311e3d)) (q (ReplayFast.packedGroup 6 0xece4cc82a711fa1c9c3768ec31afa3af4760871117c20efc1d98eb11d6616844d1c5b30bd126665688b8311fa1c9c4cc89a31e1236244c88f0b1e0a1c445bc49a393462afc4f680751b11266647e872715a22e0c78490db061e36247858f050e22266403b8a50a1b723f4692864913f60c145694ad19a4a23f45688ac30dd2192435e90db16d728ac273830916d52b4669288fd0dd2192435e90fd15ca27ec273830515a143f618790f9860628da5c1c8fd1a4a439c5c1872721f1439e32490e721f743ec1878303140943ee4f48305154d43e669282a711fa43e432490db15863c241ac80791b1143e615386ed1a4a23f478486490542433456a90f58e26362256acad5060a492a56acad50c222b625c1cb8312723cba5c1c8fd1a4a1bb4153872721ea1ba432482a10d7a436c8668b89158635e4308835909ce2e0a87ac6ed054e1dcc69288fd0e4e1ba4324855d05421af486685e90b4243d418783031af228e43088a3ca1eb2b9426084b7027212849e78ed5276d439e5018aa506122c3286dcb6914420c2455f50d3827e0b1a582d3d516093e767ce8bc2a18748f4a7a8c4f0a5a409e00e8311204d42fe622905b026e12ea85ec473137542ee4738458a16f12f428084c0a1573c2c75489211c9542a6864845ca05720548155079a83a242a7dcc4470882141c3724e0b87860edc7674a8da0f20e7244dd01102922a323fec3bd1ded122644d84890ff930066008cb48ffb1ff47dc842b1c15429632c909128e93f1e6118ead93ae11b460642bd8e0e0af42008739107d1fde3fb84231f8d0af619882bd1d5942861e884bca13b11945be50999dca107c77c4db39b663a9284ac6292939424e2be90d502bd420e3238ecea1034f7c8115035807a40d283cd0a1107541d614f90718c7a521213fc0c704fd14162608505097941b60208e2f01c141a6390855c99e30394ab794f69933039464c8cf09a0b34147e2506783d2086a831c6a70a893426684907ea0b3131482c5061827e4832829c73d1a15413e2b9911ea08f2e2c50e8b8b157a0c344f65043a75e0c2458e503d827e00c281cc309175d170631785c0a0670fcc0e85031901a27d2593c1c5164d2d069f38e9a90072b0c4fd8afd160229e457d8747043a200a50ec31514392c9e29b81f694172afc18989f289d72c9c2758b41141d13ae27284eb14152cb65548b2f0b8e2cb2817c6a90e4223945d2502d99421002815c4bd098225dc280933496ef3f0409fc13f0276086a562cb8b158a2afc2e38b76958b172c5624bc5978a532457785c515e1141628284a0a04f0c0c51d4ad7803a0c1456b502595624f044f450239d921f046ec501b862a28aa7e6c6ed1a4a3f32650c5fb1941405e2fd8ca58c723292809c533243540469e68a66a01f53f441f446388c62f0a804cb892abe26ea64bcc97194d401e5e081cca00b23443e350018c92334a7fdcfc31e5d3fe609c896e9feb04dca524ff396222aac1878a08943b0c2c50e48038292200a593cb27140e13a45974fc99f9215c2682cd052932274a7f8ccb508e652227f7c57d0aea161457c46c78d8e459a7f4ce2f28653f5e2be85750bd13f561718fd3a86a20527cecf9d14a53f4636386c919760fbc1cf4fcf8ada38827e6c3cf107d3f26912861a9cb700f472d4fc5938e2f9c2368bf69f870da459a4b33967228242748b32952b15c4220498b8afe262a546ca8d152a2a6a5dbc46d176d245657e891515e92f1e473845e978b2b8c5e385c71789333685083e28d13392c01d8ddc877745ac34442d787760b5a4b4c01f12d1084e2c9821294c30eec53048ff886223fa008c3b100212fc61d18ccc801f00ec007490d8a4224322eac0f90ba9250e01e89429013161440441cd97e2001202ac1cd00a90d5e21c835699d311b48a34ba1879e2e823dfc18519d1014e3df805281e3087c07843ff8b3a0ffa7dfc8d5293523fe2fb88fe802316540084fb78e9244f2641c2531905237ea2788de9d8f4c7c18a92109803119c9168a5909d23002717c017217d31ee2058c7a99ef1ccc7db8e2f084a3f7a206c40d084633da206cf6b081a3dda5e4c4231dd126064c08bc89c133a4c7048ef29d173b1c7398ec51d9217e47454d41927a35027dec2e3250612f27ddc0b1016a190a7d9c4bd098214dc2504fb18ace3ada70cce1908813ebe22084091f4f14cc2234fa390fa0b8a102c01704093e8644b8535095a14526a8cd5104520be24c0c9810842109c7a94f4f8afa007c8014ed98a9e141425e48f3a89e23ca6dbc3b31e8926067bb8f49085a3dca46ac98129162352643c1491b912f267c48f4f08463dca5d8c8f51a65253e2eb8607129d2e4e5c98c871de52e4e6438db695e73b647a483a51ea9123e01381cb091d2b765608af3159a2b740ff8af082af055c0d74b7196e22f1c5d88bc903fe2e4a7cfcad316022b0c57f81ff15bd330e6618be09f3b139c5f74f938b0a18046ae82349ec31f0c26f4d41918635027a0c4b9027a38726afcd5f0981140e28184bc8b1b16340c093a503612e965d28234979726bc4b98bcb20053cfe02392b29e7b02dc3024f39816e100a79bc97320053cd62ef858e809b01342c74f2f96563cbc5064f338df608d2797c4e7167d24ee6c4893b1e0d345e626865891c71cdc68b416582ca055c01841c7838e238a791c6f9182d) (q (ReplayFast.packedGroup 6 0x3b0c45b89cf116626f413584b1094e3ac475c859d24f6198426287e31d661e5c71382371ce109ae4de8ebd217e3a7415689c1066e0cd413589d7133a1c1c336c52513a10ece03a86ed003621cc03685db0bc2349447e82a10c9208d486686bd11f239c42f882a104c2080e1118ec31afa080c25884a71d623ae41a6859d0f2a49ea130c23704662d4a101cd7d217e3a7410183cb0956086675982191d71080e25b83d50272328c67741fda4823b0207ed0551ce101d6036887300ea03e625a83da80eb006c6be807310e601b42f086e30bb601d415480f90d2623441c140f993a642cc4eb40758bb601d408f80fd01f253cca388ced05d101d634f81df005e3b04a79924101b20aba036c06d076601b4556806d00ea2c4a03bc2a7058501d603a806d00ee3aec389848521f501de03a806d140e0c3c75d407580da01d479789030d7a01dc37586e90b3e175c34a84a503be510c4618c471942354a03bc06d1e5e1af403a86e90d46129426e81fd13463632036c203158601b410194f504c2362403b82a7135901de0368261040653d403b85ed0cda32e44ff466d84c201b410189c484c301b4812820380da080c6278b8b20363aea101c06d0406265c75d420380da09841018b7884c3292c0368a0b04c20a9c8898d7c84c301b491e80750bda21cc6c684a709b901de036807729ea2e0c75d407780da01d41308a0b00ee313c5268bb90e4a44a203bc01d14160c441818a3b0cda430c03b8d888cdb4fbc91e426180da01d475d923d11aa129426e8d8d0bda55445dc91290b3e195c38f8ba480db19b4561866d13f60984036866d1a4a23f4182864915a519b6130806d0cda349447e8a2b061219245b6466d84c2349447e806d06cf192487e426184c201d425793d884c32dd4572866d00db3aec3a88ae5149601b46be80730dda349447e89c3054219248668b57214e2e5a036c07500da3634259885d146101b603a8821054e24f42eb86e30b3e35f43fc8c330dbe3b0447884af094a12cc4138ca11d623ae442e8e3f1d1210341a6803906ce232c4c98a3f025e09843f1806d0e950ece91d8a031d7501d61d98075132229245108203170629366c69133054641fc1da4a499442264488194e8944301d45248a0b941600745278311144129261d9807513223aec91e94f51b1a1374256885d1495137681b8e2709b613742de93e8932301d45dc83b32252167c3dfd0690bd501d63df8b2b00ea3aec3df8ae513220ecc6c687bf00ea2934518ca212172332c37586df0c9240041f186bd1462091c713802114920a347598fc1098a3a7475c82ad09421c1c51f4a4d80ea35f44c887bf00e6399c4e149918f7e01d41d9882115ca259e15391191af9208675d859f0bd2259c8938821149a184434f8a50904316cc7598873132212b44108eb8932316cc25681fc92cf2b9c34f90b315d5245e1df83a51b311efe03a875196f23aea133cd8d2172205c1518eda80eb0ecc03a82670ea21c4e3898d8d199642e43248e2707691c4e899893d0b3e1b8c2eb909b0cd6163c6508d8916c21c4a133c26700ea1d465ba866d861e292a133c3b300ea24f4336859f0dc6099c7978b130f7e43ea336c66d102e1bac35e8b6a8cdb205c87e4267876601d44b3893d0b3e1b8c33689911b42175c84d866b04ce1edc478802f19423d8448b93b7217612a43a88a2b09ce2e027b0c025299e0edc1d583431afe36040f484a90092499c67280d51ec1426e371855a9b434414893466d87661b8c2cf8075127a0c3c6d085d70cda0ba436f890511e232849ec8b610952533c1e28d8b1b06361c27b8a6296c3245c6df466d8b3e230c5b0866d296636fa4b3c2a72136399c2cf86e328ba44d411a8967162544d600d82a1054e167c371945d0ee617a489382350b6a16cc3908ced1a8a234c460811f18aa2f1ca678e6521fa272a899cd8904aa093c7838e7d0b3e25b2893c59f224b17a42da8d78a20b2e24308869f1719426e8828e679b1a42e440b82a11db501d603a8ae48587263c6c44075858644944fd8d8900ea26aa161c3b3054e399c55f89f3060a2b2c40b86bf0b3e51743b985e9046a16d41614e67958644941d9911f1cce27ea297c6110a5e426c32749678b3e0a9c2f485b50ee643ec161c967064a0b0a733c2a70b3e51742f485b3021a2ed49db84b51ccd44961d98ae51586447c49e8ac313f61b8c2cf84e7060a2bdc56987bf8d2a1efc296903f27ea090c468932d1a3617a288fc9fb060a205c5695105854e36862cf85e90b6636fa1d9cda11d7644141d9511b8a5a091483f8247031255521d9c3b31b4240946be8b792233292c889c07313852de65bc8d7ca20b368475d83b31b420a9c2f6910318b22f7a881cd7d07923afa03cd3fb00f217246d15025a9ea3aea4cbd0c3132d36861d982032206368400e8a2b132f00741888d89149e01de03b8996935b27ec18989ac9407409400e8a0f0622280a881c3b30406368400e8a2b2187007415385ed0622293c53685c91e0d282e5058ae89b430ecc5c1cac315a327ec4e2c31315fd26663088f08840748f4a7a8c4f2186007418183111476520481f818b206e4fd4101945514be4fb49f984d28767266475d8999076623f43938ad11d8635f475e8ec10e2227145bcc3c51d6d2b4657288fd0e4e27ec4d58b0100ea369c6d087111b49) (ReplayFast.packedGroup 6 0x1d475d42d58c8e3e12053c33724fd01d60178ac315a200bc561950500da01d4a80852d240a0de4a82903f05560a8457f89fb15fa2bd431387491356502c48a8cd71002201c3ff87c50ee2219483e865303361b5416c407580ea029c0178ac300da27ec57e82d5068229e40a4918f15da184c0638e6319b237f216acafd15fe1d244fd867d2a0a2c047cf86111b4a0cd40cd880314f21c7454b8aec80eb00bc5618aff13f62b4c03a834114f2052419b8adf055a0b547da40a7805e2b0c56880a684cf099c4ff830713dd099e1898ad6814f00bc0538267060341a48394267aa0a029c4c5830104cd04e62a483690e4e12dca298139194605c4a7980172431099e57f826715f90c0681f814327f9099e3a4889715f62b4c35a82670c4249341c1426795a63b043098aed0a920cdc85f84fb15bd029e890807595fa257458086111f2100be0178ac3005e2ab4053806d00ea052e665953e814f00bc03a86ed0d3e447c0178b0121662bf203ac02f15860ecc13380a700da00bc305869f00da00bc05382670766182c2f1807513fa266450040758dc6178c2ed84ed289e01d417488270e02077ca7786931b12033ca6240758dc6513c2f085e30bb61ce46a7866f125223442fe94ef0552047c03a8301029623a45828c728c17178c47e8d250c9213b41a08337103a331c0d3954b023a2b4a276cad51e110ece1338eba86b30a44a384267805e2b0c133802f06b21a7c86d435984ce029c036802f13f6068c2f18afd0a862c02133c2670d3e00bc03685e315fa27ec13386e3014e176c2f08b010c2236940cd8e6309663e2447a84ad03be3df46508c290f263daa133c02f13f600bc561806d0bc21ba401786bd11ea23e435c88fd1a4a19240538d7d03360d644a98aed0bc6170c57e8ad315ee184c1d9864f04ce4d421d9c8690f9651bc1c1c33715bd0d666be819f0336064c01786e90d7a2c0403685e111ea23e435c80a70bc62bf43a386111d6e178c57e85db0b86099c57a94f7122a189c1b482a10c9a0f5455c886f073e4a640da800884cf178c2f08267093a2bb41f7914884cf0ff41b3908b07de3cfc73140a7955a00be036802f014e332c85c8ebb1b1a439c40b8e2707ae399c1338cd30f9e0aa2053c02f1d76029c1ac90f914550d66187871e814f00bc053806d1d7643d411485db0bc6178435f86e900ea0aa41208295051a0a4c80083830dbe1c0478494ef1b12033c8698e4b298a3aa4166835884c72e243088b8c814f00bc0538eba80eb1afc150874a805f01b40178d8d237e205c017c02f00ea029e589830f141900be131860b00da01d4017869f0bb6130c2f183b3168900be58d8a0d1626240c37185db0bc613b434f81df005e17c46508d79014e490415080fb161645bc53f8231023e0abc135c1491ca5098e30586e300da176c03a87570d3e077c0178ca10be2178c3ab85db168a029c150875b28ae0c8c410826a814f28341d089b100e6364c6d28d9b05524904053828306d2098c6cb87a70fd64db23adc75705421e543ad908d1af1182e036807511fa349437490e70c921ac435e8d7d0c162c4c5068b1b09da01cc4d882a1066e2c2c591881d04621c4e1568f168c17178c2e18a0d168a2c6c5a48b3f09da2c6403989b105422c2c3a3862904621c4c3dc870d1e4113b659f8b1b141a170c11790cd02f20a843e689b10f4201cc12d43b396921b341d08b3f09da0ecc4158d790fd2182c307924106be0da4773436791ce1e3a135c0f51af23994920407580da09ac03a806d06ce42e440b86eb0d7636347338e2719a6091c1eb87cf803e0a34656852f9b5200921b3c52f14560d9c34f8075034614bc5c4854317191a4e150811f101e1d6c830452f86ce1b8c03685db0bc201d4181830f0a5e231434f8a39147a18446bc8e27219a0ecc1498ee1052a28d461a84c51e0114be03a830f06ce1b8c03685db0bc21d5c297869311f61a7432488d11a9e0cdc9fe875b030603d2297c75700da178429787391a9e19bc49488d10bfa1f3c53782a90eae4fcc41080f51af2230430a88e914a920864b991648f9f29ac3088d7922ca4fcc4b9452f80da1d5c33e85c305d21bbc380852e8f2b03ec1a1475ba2ca0084407452f94ce29ac520852f0e8e184438a8d8f0402223c50b87ab05420a04089899486cf01d447e8d250c920d9c3a8ca2b0e3f0c245b6407b895a40da03ac06d04d61c7c34f807b00ea0d64760407580ea1c7a3a5d16528ae25cc33793f28e3f01ec0368a2b0dda178c37488fd1a4a19242e18b890d622db40ba871f06822a0c3a589bb00e603046b6895301c51d2e15088a516a2097c84a471f82ea2e245c687470c221c4c5a882a1137601cc6d247138c5208c432687cf05dd0ece71393e92a6101ee036807b04d74b842f186bf046f46fc6c6420394ce42cc535407b80f609ac1014233809e39c2101ca6721661a7c535407b84d61b3403686ed1afa3b0c03d82a9074213cc41587e924f63ac41e58369244a341475b407b8dda006c03685db0bc2349447e826b0542192411a90cd0d7a23e473885f1046635f4027810d1d860e841018e3f006e0b4403d8e9d0eb6311482d87ef1fea3ae44ac83cb1d6508ce11b8233142509ae036807511fa349437685e11afa21cc00d83b30552192411a86bd04d623e212bc25710520bba135c5f100e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fd4171406380c627eca82802f067e2bf457f8b010c223b0436c830d034631cc569807b1b89018e0178bd113f600bc031822115c9018e06b8afd00c62bb430989fb00cf068c6c7406381ae27ec0d1802f00c626ac57e86a70a8a361447e8d2514f2245403a8afb00ce06563088747124d01d6299841880c7176c2e180d713f606740d18afd005e0da403186bd295a2c0430886e905c235d2031c02f00c6019e58089532959018e1ea89fb032a0684308874700ea2bd41cf862700c6019c326886f0542086c55c81b5253101d601783d513f601d463940d7805e2f4406b802f15ca27ec110c4e70b0e2bda03ac8f500e9035e57e80d7021a08845768613093a3dda110c0d711ea27ec1b4810d0bb617841108d9d122a0aa422e83ef063d08861ea810d005e3adc48a811312a20e2c439816f02ba00c4ab78dd081af2bf447a802f1356035c576861304c60f2c110826b92a220fa131caed13f600bc3538d2510ba3adc6fa816f02da33c2110d3511eed035e1b48d7d07aa102c4d589fb074200bc42e8eb101ae39c407dc2a120fd035e02793a30b3a0b84761407592a21e3c1c583f100db05bc689402f805e01d4501806d1d7501c65068073136101b606b802f00ea387c5018071054e01b41ed80fb06d23adc0cfcb351362119c59d40d780ea035c50641438546047e29690cc80eb01d408f819f02860c44515414382863aea0cfc07513f5050e038802f0286047c151819f0622287429688b8833f5414561852d04cd064e65f8dfe828701d4038806d02860f640cf89fa828701d4038806d13f617641538641132a35f475b811300de195c6e88ec10286294c07184270c2a3af42a68a6a82873adc4ca8d7d022637440a183cb086e11646688a588287102c7608eb7132a35f40898dd107420f5475890970fd21f94415880b08ee11240a184c309dd050e1cf806300ce419c995411f85b201d60178075003a080c017819300eb3aec038802f023e01d40a1807100da0f640cfcd8d02730a8c83f407580ea050c038802f00da0a9c4d5950507b603ec1b48af515da119c7ba8d9d0daa066c54740758286067c03882a7005e01b403a8d8d10ba04e426e419f805e2bfa0a1c02f028600740cf820386262b0a0cfc143005e064e00e8afe82873aec06bc071005e035c08fc01d2a0a2b0c133811b854614b206bc07100da0a9c017807501ae046c08f911d1375047e2e182a7127a35f403981930cae047c40282350d621b244de825704620a8c4da411f9a5a33544eb411b80e200bc15390df1af9035e0388eb7005e0a9c03a806d0bbe24f45618aff135603ec57a846715da0da41ea80d70a9220148da8727019e1a6425c88c31a85035e4ae80d681f724f48dc8631070e117c24a83d502060dbc01840d7854e26ac43a85df0b8624f41b483d5070e2bd407780d70d92050c81f942b071a0b1c382855a81af2c043a282a728162b4c7cf834702ea491c54b888315f608340dc833514f101d6a82911d196901c60388a0d00e22d14017807114063aec03a802f00e2280c0368e1f155a363426e8b470b8e080c6d1407580e22d14017807114063aec0388b13005e01c470f806d14062ab437f871900ea03ec06b8b35023643c426e859f0b42047c260854d14fe05247318e5d08463ec208fc4a71301046e9fa8b1b02360a841a08b0b14fe08c4135411ba7ea2c6c4c582a116160cdc1188d030e262c8a06bc0d704c503ee5a386ff22422d243428f911b4e42340cd819f06d24f245a180fb112629fa03ac071005e2d1c70f806d155a26c4039822102360aa4a998b3a80e301c45158071171200bc0388b8b00ea171c00e806d023e3e0c6c68da311721374101c19b1cc204e625583da823f01d4017801d1d7600bc38c8075003a01c403688b9023e04e4101826316f6184c922426386d220dc2a484b904c210f424880d30811080e017820281af0da441b854904c203ec21e80d301ae069c70a8d15081104e65c589bb00e6088408d82a92a662df208fc6ff003a2e341318d791b4a1374039819b090612444dd8e63170a129c5488f89150603ec49f407180ea00bc038811f003a0c44536411f80e2299c038802f00ea3aeca44885d023e04e46c68c59095a137209cc06d005e01d4038811f1afa01cc4e9813910ba080e38c82a106820abc19b827329e504e661181fd0d0a463c8908ec2823f01c40178c2080e300bc03a807106220074534407180ea3aec038802f00da0e0c2e38ebf040604e41a083b31c7e262c38c82a1066e09cca79811f21a63a7416883011d850ece086802f0e3201d400d8d7d1d7601b41d081a71d82184c30682af29e64bec738804f20523ac42d08e0d09560f2c3af4139868226544f080c11ba2038c180813884073aec038820287073aec03882d9805e29a207cc5d504e101c6017807501f2171c75f8719003635f4039885d00e201b41a081a71d82184c16c82a122ca0cdc13988c1055f047c15742d9a5360aa44e3902f027103e643980711afa00bc1a080f884c30da48da40f9a1be0a845b28337177a097c744875d04e208546984071805e01b4038912101f22172038c07500da0b6427483a118b235f476181fd00e201cc34386810d0a251c76089d71312261460c8eb10c120d943f18797054214b486682611ce10b6601790b3184901d6561802f15a2) (ReplayFast.packedGroup 6 0x38c87080a9015e102c1b4843d07aa147c2998d090eae4fd414f84c311c651543b88d1b02e603c20dec3b7000e195c27382a7005e15f4aa88545056208d438083d50ebe06f408d8fbc837b139caa88007005e0a9c32b83b70b0a151415882350c021c041ea857d0ebe0e3c261870319420e8443a893d02ba05b40b7803101c602a4110840b087a057c9fa851f094e0b2426f81730ee203c65698adf13562ae457d8a79068e06f407847719af23b9ca5f835f1d3a356c75c475f8eae0b8c7de82b51abd1d5e0b6933926563a32380c369067a038a2a2d5510b0a15d42be8657054e00bc39b867b1a8202b465683d508fa151426a897509791516aa880ad195a161401795051f263b9c294840d254620542a291de8cf70a9c0578cad0b0a15d42be82a70e02250426043b7800e3adca79865709ce0a9c320875b0cf653d41db8235065233b490c888b2192117400f92f91b7e1d2a1dbd23d29ea53cc49e847f0d9216442d0868b1dce37441db8d7d1ce2444c0278a608cf73adca798657054e24f42ef85d90b1e156437a87570cf60a8c6764757927a11fc3ab8cb48eb7001c75b94f309ce0a9caa8860322de36ac4e387579ba2044c6be474b9ba2533c6bc842b1afa3ad4759811308f5139e01786a7000e1bb42f186e90d72349447e8649005e24f44a785dd0bae139c389c2a70e020b8c389860506424a0c7de897909751c4e4a08e0f09811c06153816d02de4ce4071861f07ee3502273c0070dda178c37486bd09ce1ae469288fd0c9217742eb802f0e022304871871305c6078c164871d804e1a4a389cdbd0d62385c7ce47018546091a358cdbd0881139e57289fb09ce2bda349c2a304e11a4636c86db1e251a2e14688528d0f007c0e889728d0308a416d8047026640fc63880308ca70b8c7d182c90032009c09d8c5501b9193ea728d908c1b32ec17d460b81c6519c150916482f30b8c69288fd067a4004030806526563154191855902f1182616d8d4f200222fc671405780ae13c22b5c24f211239bc7408e848a87379449a8e9a8a03489415444fd9b16093c73f44fb849e422473d8e850cc25362276c5970b363e32227c6a7005d10662cf85e687670a5403c82a8871b00bc1718ff5098212f40fa838d102a350c1ea438d80f2038a1c1c92905b317f430082e884c737ec6b682531bcd07765e8802e82f31924082c13f0591035e0e8800880f30a84033d07f07a9018e5ec861117a9001e031802f000e019c03c810514ce29a42e3833f01ae3c42082c3150346308419f81dc80f3019c003806300f2299c27e8a6880f301e442e407b866609c203cc1fd00c6019c7608d8d000e490403d83db00f24fec3088be080f712ac1b484dd2479019e00380670b3e01ec2f685e70b6605e41ea40d794ce1844535407b80ce1aac0174067800e04145338a6903fa29ac30880670db23c52033c063020a299c0fe8a6b0c2235e40bc800714d21d242f683a113161c642e1802f1ea601ec3f187e9203a20ac27784c300ce12f417184c100ea4c14280840d14a5019e5338a6b0c22051c0b7816d13c2035c1998a4111161bcc03394f31e4e08042929287142e3dac15080af01b9088608f84dd051a129ca7981e1815e10f2082c1fd000e018c0828315034630840eec543184904160fe8179000e17b437f8063005e21740ee810507a907761ea838f070e051c0b7816d02ba0b6c018903f1c4e35e4a67924127920ccc2ea8fc70c22274c54d8bbb18362e9c039852502ea113a082d489033618446bc907f00d2437423e845d29e6041405781a5808e344a0cdcc2509d230620bcc0070bda018c2d090f11af20da49204007805e001c5e8410598e64912033c7470c221bcc100941f142e087c1508994800f07f40038a6b14ce18440318067149624442d0912480cf00bc3538d2503fa001c5358a670d9a018c2ed806714d6184401786a71af20b8c69288fd0dd2156435f90011f4643349f481050435019e1d084f310561fa4533861100c600bc0b6815d02de27846bc88c700ce363c78a927b1da1035e3a38611018e149c0f0878b0f1a21ac44891d30c99019e1e583690962117c52988710a4e3f8a003c063005e1a9c47e8d25000e0cfc033830902f21a9c47e8d2500ce0c240cd81a30a85019e35380d71272019a06bcec10c222de45f040679a1a2f72003c02f0d4e349447e8063000e07f403380d7061205e63248ba681af0da43538d2501ae1ba469586bd00e9035e8318a9b043a1a9c69288fd028e05740b780d70a3e14cc60d81b903ba1e243bf87cb0dd2192435e8ba7174630540bc81a50462274c1508b6281af25f48ca8369096e0f5422380af00620e3c1c580d712c6125c49441fd867e00ba003c02f067e001a0d0c6910ad61a2a003c00700cf490403381fc800f00bc3538939000d01ee6d28f9124f63d4a003c02f0d4e349447e8063000e184403d8309033719245d5407b805e018c00386110c1a0da43538d2500f612f437a807480f700bc831898706d2176c2f086a70d9a0b2c0ae816f00f60c7c06bc58507e6180c25094f31c0612da03dc36907aa102c1d0843d094e3424773835f0fd221243488ec2800f01ec0d1830906d20e8435386cd059631cc6d88dc50b3a001c16d8d9480f70da41d086a70d9a0b2c6d28f911ea6066ca6c8e630cc60b6c7984075902a)) (q (ReplayFast.packedGroup 6 0x4cac27dd4df0cb1139e01780f7076b0a9c151833d2656459207bc007005e03dc1da833d09ce24ec27d84ef854e13bc77944fb92760a9c4d38a7501823772277d091145d139e15195510fe253ba1dbc109053d0ed607b82a7000e00bc19e932b076e139c49d951d212232f41da8ae489cf126c75d90f51b7e2b921dbc02f000e03dc1db82a7067a3aec87a932b0cb218c47ca84939b5a2b921e2cacb061a2ba21dbc2a7067a3aec87a865706660db45dc932b0b660e7497c85eb27ea55bc2cf91df0ca50db69db8ae481ef0edc07b80071d7643d41b643b781ee0a9c380802e81ef0f6c003802f1d7643d415380f70e020db600394ef054615c4397836915d908961b480e281ef0f542ec85df000e00bc75d90f5044a03dc67b94ef0fe6161413140f7867a176432b82a701c64cac07b839f2ade03748ef80191fa903de19e82a30bbe0e1c19989fb054e502c93c93f501c620bc32b893d1f7a4f2416d91df015e1cec47181730ab61bbc08e8acf15922ad45398b8f01ed08962ec85df0cae001c36f822519ee53bc131caf915d90896153802f067a17fc42e89fa8237098c6b58255049e37a2037c3091739001e03784e7005e046ca828d8d000e0ac408fc28d066609cc7a78270800f001c037811b09ce48f4a828d8d07b60a9c656801f07b23134638411b80de046c08f822509ba0db415884ab0cf50db6146852d0d150896273806f1b1a00bc08f811b000e0894a7a836d127a0a8c32c88c3288a5182158c52f29e50896a7983b70049046e03784e7000e047c11284dd0956001c273806f023e089426e811b005e12a4171833325050896153802f1b1a1c04a7a411f805e047c26e806f000e24f424993f9118601bc32c8006823f01bc2738d8d07b653d2078d02b0c0901ce49e85850d82346c13b406f81e2167c2738007054e24f401782cb0cae1b7c08f9505247a32d41d085d90b1e01cc3ad82b106de00946b782e105ba068c03781131bc6371c6e7812d029e1ddc3f49097093212bc706842704490dbe14692fb003e01ea158d23d0bb2541446094cf21c645bc2a2407381e2167c00382a7127a195c36f84e7023e48f42ec858f005e01cc158836f0e020f521b7c93d00d2437483f810908ba32847e882f720ce038a158ce272a960f5400f8cac82870a340a1407381e2167c00382a7127a195c36f84e7023e48f42ec858f005e01cc158852906de0b8416e82fb1a1602bc4a08cad1c3a0cf41f980e286df0a8c0a142b189f65412039c4e7023e541400380f10b3e0a9c49e86570dbe48f42ec858f005e01cc29482b105c20b7417d8d0b015e25046568e1d13020fcc95142b1aa0a35e4a67923d005e02b48718cad07aa3b9c21192a3087a152c995839f08ba050e199927880e735e4a67859f054e24f432b86df247a17642c783a1196a0b2c6ae8d7d194201cc75a82e105ba104471f8e9d1c1a04b440f8ee6823f050c08f82b08287001c0a1811f01e2167c003893d0cae1b7c2ec858f0eb600bc27393f5078a438c300833d054645bc2ad84ef1c2e126c25a84af06de0e5427e89fb1cda068c0ce8d7289df2bb41108bf8823f001c32b80f10b3e139c153893d023e53d4aa890f70bd6348ca67847f174a16cc10a845f2466136c45084a9094a10f405786e4823f001c15180f1000e0a9c1d084c309ce00bc08f852d067a038c20583690bfe1d7c33d8d791dce166c1af87e9105621cc277475f8cf6088442e8a688d2710f425c84d5194119ee43989fa8bff038c25981e123bd13ee170822110e629a2110c315061628da0b7cc01254503c607884e7000e00bc11085ff29ea55445dc923d0546130c32b82a7127a047c296833d2656038c19f83330ca605bc8ef93bd1a2a55bc39d8709197a156c5d284d70b424ed427d45ff8442001c153802f0bfe0cf415190e103c649e22ffc00709ce03c41108693098617642ef83a10cae24f401785ff0b1e1bd42ac942d09ba0b8c1e5875e8bff001c27380f104421a4c26183a10cae0a9c01785850cf61c142ff87010546047c296833d0ca6038c21e84a70ebf13ec1db8aff0db2364227dc2cb05b61d7c12784fb0db23a123afcd771b22361c3de8d7a8d2717642ef8657054e24f401787710ab2163c3af80ad1f260acc349477185c605b43ab917301c51d7e153802f0cf61c14380875f07a919ee33d860484430884158c00709ce00bca7a923d056255443f942b182862302110c00701e2139c01782b10fe60882158c00701e2139c15886010bfe35bc8b7854502860f122a2c657054e4a8c70b8c0109361162158c585000e176407884e7005e156c15886c90546091c1e286030a8a078c17192b904e11516003916f01e2156c36485d909ce0a8c12383c5005e0cf42ef893d02de13f45768e17093612c41ca8e6d13f6068c6e186d915fd13f619f833304e21d7400f84d72472153c76384fc878b009446083b7834627ea158c585054e54146ae8cb505620b8c17988c1299e35e4301916f254603142088dd685630a9c65a95050cae05b4110860322de4a8c70b80c5093612c4255845921d614546008ec71c49088601281a30a861b6453440f1800e139c15380f129ea35f411094f50b4243dca6783c512cd08866879118837b0ccc7de40f1837a0edc00388750cae0a9c49e802f0742177c2ec858f0ab21bd4171816d2672) (q (ReplayFast.packedGroup 6 0x1dc2f68071000e1e6403c802f01f209ac2d98aad034a08ea07cc07500e2001c161407780e2001c03a807680f3001c07c82a702ba16842f485b500f1057600380f9054e3bcc7eb85ed000e00bc5958f970b66051434b893881f3263c5af8db880eb00bc0ae85db01f201d40d2c2a1219a1afca2b82dd0dd101d60388ef3000e05742f1807507960aa49128b4512ae3f0a03ac0f902ba17842ed8075000e1e6401783d500d2437483f8e270492117435f94ad066640046508c850dd10576038800702ba3aea0bccb39062a28220aecaad023f283418a8b4681f3001c038807984762ab203ac07500f216d488d82a30bce0ecc2cf802f07aa389c81f941109ba135488d829509220b6c0bc407980e2001c11d93f5156227a49d78eba80e7117c083916480e3001c01780711e5e161c91d407180e6001c01783cb00f2178c2c38aad1ff61a9c1b488fd1a4a03e4a678071054219248664071805e01cc00380790b0e2ab41e585e31ff60da407c80711b0903e63cc80f704d6255c5a240f785524894682407980e60f2c0038e1f155a0da459a8079076635e40fe924080f3481403c40d7a99e35e403ec42b1ba101e61538007005e0a8c19e911b01c6533c6bc842b168e08846e840758b0e00ba039c073005e001c07c807300f20f5403985e10bb6001c3cc802f0d4e23f469289390c9201f418f8075155a2cd46a68d7880eb161419e86a70bb645bc7d3807507ee0fbc0ae839f0666035a03ec6a70f320cf403e83331932011c7de407d8bb6178418f8585067a1a9c69288fd07aa01d4023815d0eae034c199807d00621814819800880f300bc1ea8e270d7e15e2039c007023e01cc5568e1f0bda00bc1ea85b30bce167c07b8e2704921374a0886c923b201e40bc84a7088e122459a41798982337c6484079800e387c03985ed07aa2ab408f80f71c4e4764364802f282240fc17884dd20fe0a4c12485b30bce262c03c81a502da129c24381e10c1503de00393f501ed047e08f800700e617b45568e1f0e320f546fa85b3070e2cd42f3916f1f4e3ebc2c88d29265e027492f817920fe389c12484d3207d05e6a678ee71ba20b5c6be411f80e617b40038b45155a387c4c587190f3200bc1ea85b3071e0e1c2f385910b3e047c0bc8e27049240fca0886c923b20b6c0d2c59f0982337c84f838c82f3387c6bc93f5299e3b9c4ab8f1d166a1f8c3f38ec31ce23a2480c885b08ae1c4475e84391d6a21e41188b1a823f02b461f81a503c501ce003802f023e01ca0a1d043141e0c2c502411f8bc603e62c38f2e80e7001c70f8aad028601cc003923b07aa387c1c383a1155a19046fa80f9166a4f248b7932f0272047a039c0071c3e2ab40398143854614b407b4073805e001c32b8e1f155a48ec1d085df0bb201cc32083b5023f35e403f85f71d1103e6003923b07aa387c1c385d90bbe0e8455686410f3200bc34d858f0be201fc29c84ad094a1a4c4c08b3480ff35e4a678bc91dcd01ce3208799028602b49fa80730b1e438c2f8807f01ef410c1108a0e80ff35e4773840d1dd101f619982a101f1001e03e802f17a201f4003802f00fe047c0bc94ee80ff01fc2d0807d01ee00bc35388fd1a7e01f4017800700fe0edca77822b047603dc1e58ef3089e09ac131444f8552489448a43b780fe168403e80f7076e23f469f807d076e349447e807f009200bc19e86e90c921af41b48c98876f113c03e423ba1ea3aea03fc007005e01f403f8ebb0dda1a8407b84fd05c20f6c64d89f315ce2bac3088c7280ff00bc03f811f000e53bc017807f00fa05e635388fd1a4a18240bc407f805e001c07b8ebb27b236247668f0900fe108c779407f9cfa013c2cd803921ea21fca3b87e30fda04348058763055201fc141885d04760b6c08e43b38b4243c21cbccbb05fd0dbe9fa8397269616ec17f41dd818e03144cd407d805e001c07b807d09fa077419f82b515ca0da45828f08856b46c477941dd87b6326c57240cd88ba033203ec0f700fa1684a2690f10bda126c0038ebb21ea077441f80f7000e3bcc131c36929ed077600390f501ee0aa491280cd922a3bca03ec0f70bda0e84003802f019a53bc1b78ebb21ea01f40868d891d9a3c246ee8e7d0b3610c49e8407da9de0aa4141833d066643244a58d891d9a377473e807d018229e2066c0f7000e3aec066810d0bda0e846c48ecd1e123bcc21181dd21ea52f473e41dd80f217b2066c0f7005e001c75d85ed07420b2c6c48ecd1e12166c066833d01c6102c43f87e3211e03dc15485ed000e00bc77983d50b66179c2cf81dd21ea245411ec63d076d07761ea833d26560ccc1548e2705260ecc172868121560ad417882f309a612f439d82350a220742066c2a905061c6480f910921ea39f46c4804f015a3b3401c85ed07423bcc1ea849d15da245484b85b3019a1f8c2f384392016167c782823d1e1615b43a940f7805e03dc5e881dd01ee24f4003802f0bc6175c2ee894f0cae1614297826329de0b6487186011b7a19246b482e30e3a1d0a297c11f29dd098e07b802f127a253c2ee85d703ba001c67b85851d7653bc87a826283bb14bc0ee80f68a5f03dc49e802f0bc6175c2ee894f0cae161435388fd0c921c4a1e2c3c513e5139e1868acc81ef001c01780f7023e139ca7744fd9ace3aea273c4e7005e03dc15382a3067a) (ReplayFast.packedGroup 6 0xaa48ab863e81f333b411a40cd805e001c0d981b102fa44bc2a8812505524194aa5898b0df2357409985ed00c608d490c832901f202e43a1844f07aa033403cc4ab1b6900be003912f0cae42b437c802f03c2117c8328063261a06cc1538ebb261a05a403c811395d22b2c1838abe80f328bc779402f805e195c0318aad000e06cc0b18007036205ec37c90650bbe1764153893d0366018c85689ab02d2059c6228ac300f253cc0128d6f063a044c08f86df1bc634441a188050e4e098425884990846069208fc58f023735746504079927a05f446d956f02361e6c1ea402f800e00bc5dc90650df20a8c6ae8ced0ab500be2ef85d9054e24f432b800700c642b483286f905463e4c0178ced0ae24c1c2c78333066a0cdc37a851d22de1df4556807913562b0c08f81a595e20c1c566411f818a39b46ef40799d6e36ac57640778bae181c41386e880c7047c00390ad20ca018c85c855f1b19018e08f800720ca006c0d980630b42012c476816902c612d425888fd0dd21c9c35c88f9068609bc2474063800e06cc0b1800700ee06c40be90652a96047c10a806300f20a9c11d81a5024907862d98ce4834b006c69980d32ade506ca67407980ee047c0038063036641940d8817d2a96085437c90ad00f20aa411d829f042a05a40b38cb70686496426c823680f3195c2eb8ce5299e117c5af4063800e06c40be90652a96085437c801b023e01dc8568d7900f2043415382a100c6230469980d3015e533c0d2878f08b616bc67241a599fa118a031cfd7036205f4832954b036635e411082150df21b34856818f0aa233b42b88273282e3b542ae8337276e17a403188c90b22167c2058445094e06940f08d81098a361a0d2cee7034a35f211bd4cf244a468a03cc007036205f4832954b0366085408f801b00ee05a446d80791182038c057823705520a7c11dcd250b3e517211bc5dd0cae175c1bd831f06861c143024079800e006c0d8817d0366236c0b3816920ca552c10a811f00ee438405c8079055232dc1a1925912a613646ac88a1299d01e60d985dd0cae0a8c03c94cf0d62228208fc23700ee001c85690650df206c40be811f0476389c67082a1036613f49128169234614f475b8311060636fc5cc423b9b1a08de03b85ed000e195c2e181b320ca1be415181b1077605cc11d8f2300f205140b4853d1b7e2f7c5e98b9716ae0c44359823104ad08ce7488ddb04f63c0203bc00720ca06c40be807709fa0886aa5823a80ef001c0d8817d00ee088466590b920023632110c00700ee006c0d8817d20ca06cc2f1954b0bc2088402588ed044b12d410a88fd1a4a1ba447c807f055252a42a88d268433178410c4221800e06c40be90652a9601dc2f1801b04420894a5482a8844b06cc0d880c98bb6178406442218bc2001c10cc1b102fa4194aa585db0bc61be40d98d3301920aa410c8585063d08660578367218d0786127856b1d0a0b3c73741a5a72240a2064c17d042a0c7c46d863700ff09b414f4077800e06c40be9065036642b403b816902c62c4c0ae807f1b1a415c670836909620a840718ec11d7a2cd42198dd080ff001c8328077036605a4589815d036205f410a954b0f32236c03f80c90b420f2c1b4944d08be533c06bcb4512ae2cd2064c00703661be403b816920ca2c4c0ae81b102fa552c3cc88db00fe35e404e82151dce035c6e88431112a00f43f68769019204340d282a881af001c0d986f920ca06c40be879911b6552c10a80af034a0aa42ea840d166901fe0d981b10c820a9c15185d90cae01fc1b4811b01ae2cd203fd4cf1af2027410a83a107aa3b9c03f879b0b3617dc810956f0ae2374416b8d9282bb0c441818b1c80ef01dc0039065046d047e15182451b1901de00381b102fa05ec10a86f920ca06cc856954b003601dc153898b1aba047c1e5804b024a0344a6788ed26fe12c42ea84b502d212ac162851702ba08646c08d871b0641646c5415d9afa0574738411faa960a9c6bc898b0e320a841d0818f03c205a4162811f22ae07f4460411f854e047ca5f82191c0e35fc6c88d7b0db20b3c1bf4219849e3a1473786d9059e2e2a0f0c3a103c23b9a0fecced046a157431f41e19af20434a6784231afa08cc3964077800e06c40be90652a9606cc00d82150df20e8403b898b055235740f085a10796012ca269225299e23b414f9227017215440fe83110db24024170864e83fb533c6bc8daf0e963f14308844319be3ab20f0c007036205f4832954b00ee07820f9c709068607cc28b41e18df241940d8817d2a9606cc154801b042a236c0d2c0f907a9057610c8e9c823f0c0489040f98b660e7c838845d01720a7a03bc01b036205f40bd86f920ca0e840d98641054617642ef8657299e53c46228079073e0f5425a811b118203e42b88f930b1e1bd403b8d911aee35ec6c38d81059e0b9c4fc411b83de089207cc8c10ae21d2a03cc01b0362085481085711cee230203bc24f1d0a381436c8c0a805f3e4c1394007800e00bc55640718c7a35640849528805f00bc03884fc805f01c40178bd1000e2ab408f80071c3e01c45568d8d22360a844d88077168a48ec1ed8369166a11cc75b407780ee01c400384fd155901de038802f17a2001c038923b231e2cd415389b1155a387c01782a3067a446c071811b00eb030c53f407180ea)))) (q (q (ReplayFast.packedGroup 6 0x56e0b5815b00611a1e13582fc8d032bfc569830d13f519ee0618aaa853b0a74a1346538afe1b0ca2b464f98721f8a31cc08d010e00c2291ca9d0a46307230ccfe1292e1b6436d8fe6824b04947b2460f9f163e0436a8f868c170c740d84609827e0b02288d4790a21181e2368bea8c03408422d8639073915162a28b7489cf117483f84e68bff4fcc0fb446588ca11cc2338c0e88cb276423289cc8bf3391c01d8dd88bab25148104591928a117a2bccff51fa515ae0f384ca81270064049455f8b56165c86245518cea136a26ac4d508bd15165c4847513750f2e15d83ca8a7300c426a8cea8a5f24f496383908a4b059c80144ef896e13bc250451d88fe480a28bc55701de21ec41c451197f6148c60f44efa9261302127c24f1849139e22d8459020e537a26ec99514b211b453344d9893a2bb226ac1031231124e09f8742891f113c26f447181761f0a197c21b065e434a231cccd2005115e3fe8cc488a700f46ec444f8e6e1cf45d24439a44a389c11e440f96f642f45c4440da1da389c1e9426d84da18621fcc5730afa15fc6818d4a87af079c85743cb920a147211bc04f0b5608da1ddc2b515d901d603a89b0876f271c0608a92876b1b6436d8e3487670fe465d43a997f213945f7438fa77615a21c6c0b111ed069623889b082bb06940ae8b8b06162c321bfc0db01aa1f221bdc73b23bd0dbe09b874086db2bc427389f48287050c9d6436787fa397a16bc0af214908961128d9f05ae3d32194cad315860c144fd4301a04242ec083839c83bb077453b80c113510b5e1d48f56858717dc96242b588e226aa137ca9529dd09b6820836284d7085474a4267901a40c4511831114ad098e10f899484330864813904684af257c576424f8a4a30720bcc179155509267598e891d6e39c42fc8eb4846f43442e74225922e36dc6cb421984ce411a0f9cfdf1c4610cc7ed41c9881a3d4c7a38f4882cf008434341259ed21b547b6411f8b922d2a072caaf1566183c5554081861628ca03bc3e31e6d018e36c8542800f1594003402faab20dba003c007231201dc00381b3005e018c37690651ffe227c85c90ad05c21bac35d808106620392040c69f05c20d0c11581df04de236a03bc081055200bc03186ed0d3e001c0178063199644bc85690652172157c14f81670365018e0318aad000e4194092833f03660cdc90390ad00ee0a8467086f900c62bfc00381b3005e018c0e48ebb056a047c11041c9800e06cc0178063261a2b0c1ed81f3096a3162092c007215a419403b82a119c21be40318aff000e06cc0178063024a3aec15a822105c23ffc08fc4b5023e0f6c1838aca824b02040178063000e06cc986918f07b62c1425a8fea80ef049400386f920ca020403182a900ee0cfc0e480d129e5072649e8007036205f4897802f00c6038c0e4821915fe088665c8eba84331c844728cd3053d01de0318aff0102049400386f9005e018c03b94ef29e6072436d8b051e2101de04082a9127a001c03b863d1ced01de00381b300c600bc37c808101c6072448a807706860b847f0407780c62454003802f06663f840d8817d0df206cc82784b5073e0f5c03b41c9a31e4c32092c0070456072489781b300c6020483281b102fa0494154821902ce0cdc854421984322bfa0b3c16902ce32dc1a14219845605a40b388db158632dc05c834304322bf45698af515be2bec3a48c8c84331bec7d040d181a22b0a0f9c30715a507260568d3281cb1a7c1a14081805e3bb404040d3896a241a040c007036205f437c802f00c6345c1ec8e6b09de2b9203cc181240a555412540778df206c4735934b092500be03c8077000e44bc04080e5024a001c03b808103620604017912f036642b40f780d30476078422f40d3800e01dc03c808101ca00bc69c80d3296a0862069c063000e01dc03c808101ca034c5d840e5a25e0aa431e81b118860a7a040c081000e44bc0928007036607bc0408007113e06c40c0840f00c603945d880d326e20db2072c081000e06cc023889f03620604207802f20ca552c03b85e107aa45cca5a822501c9020603c8077005e001c897893d055241940d8817d2a96057c14f8d250b5e077a03cc08100f2001a064c22b104d02060408077005e001c0d98063215a0aa406481e1039216841b641c98ee63f5c11585e911f2072437483290e4212b417090c903e503260038077036200bc154828d045603240d940818df2001a03bc0070366018c897802f00ee178c85686f90102195c15381e108be2ab46b780cd945e2b92040c0070df2001c0d98063225e00bc03b893d0bae17742f190ad1a66078405780810dd212d41b640818e6e1ae46a040778cae0a9c49e85dd0bc601dc04086030d6236f470b8aec810308ac02380ad0f92121a03cc89f036644bc2a88124805f00bc2f68719000e06cc031906500f216bca2685910b42033408682a10c7e0f542298080834b2ac455383071549047e08e8abc810317b41d0818f02d22b0c04080d195a60c1c57f40819afa3ac42068080819b00bc03c944d0b42001c0d8817d0df217b4154907107a901e6017800720ca06c40be954b019a44bc14f82a9036604cc37c85ed0dfe018c09280d1008e34cc2ea956f19e2103c1ea8ef3131605a41628078819b001c0d8817d005e17b438c912f0366154406685af0522) (ReplayFast.packedGroup 6 0x26a10bd0f322da19cc777409b8136082e0918006838f166430e9041207505665c58ac516d22dcc55f8b4f0a7a3274105409b8aca026a065d2590d3e242439e88970195026e0038089038e026c0bf873117b605640d7409b8542001c04780890106071c02a82a70242086c321901502f6026c10b82450c0215c434183fb0ee62e845e3845f0b3e3492122c21b02f64054122934b0fbe0c741158ced0ae231ec16483cb1fae157413981df06663ec45bd43cb8dda332c34f86a3094a0ce41e582a4863b05ec341831d07f63f5c20090b70d4e1a7c7e0870706850fee37690b90d4e1a7c7e08e44842f071c003812104364054150808f0112015415384410ae2085c8a987c90b0615ec00d879919ca17a447788a30a1235ba10bc2a100aa11042b88007010602240e381210c86405410d817b0136091404782a72696193c01483f7042e1dcc40a86a70d4651745c98b2b054e0434a798d6f13962ed41818b96874b1d54a7783a50931085e3768ccb1bd5026e0e380070242086c0bd90150c86020c150808f0112015415385ed01361aac30085710d061f241fd8f41054a1c943918909067e3b5498287a3042e14f43e68bc28d5717b43ef86ab18f62f1477b409b8242086c80a82a1011e022402a82a7088215c4355915301361f22355c5ed26961e8c59588a329e653bc6b786db2945193e3e485891f5d143e572951717bd05660ac88e0838f15940e3411f823e1aaa284c3ad077238047cd827b1e55071e28481c6823f2cb4a1b811e838f143c8af808f0422083c15382a10a161a0c0e3864f06851a0e00d879911de53446b7464f8422083c150850b22be143c047808901060154153864f0bda3f5c92c88d90e7a347c70b90210fbe35bc5c98b248c9f162c8af820f04220a84285850f011e020c02a82a7044e236c05b8e17178a228c59a450fa2be01548da8343125a071a284c20f24dd13be2848f38899b153c277448f84e209cc00f8e2c86e7126445180250eaa193c446434fa2c20a7c11e947e8593146c7a04141828202dc287896285731f2446d81ae80ab001c0918007011e0ae41a7805502d20b8c8878577237606bc0bd833305910d3e00381210aca001c0418089011e0ae4887857b1b8215dc2ba8573054e0d3c02a848f0956190c46c8373216a22647194373a51218041b9448f804e1bb40d7820f030205fc67282c5091e18047e48829104d0ae61538007011e0d3c044808300aa454415c84b1086a06bc10a817b030205fc3008683099a0b8c18e82a110191a0e0bf818102f6123c11682c106420c72247c6ed0fe614f47d8940129461b6c62c42b9800e023c8a88371057206ac2558683125a123a341c007057206ac02a82a7011e0d3c376915106e2020c090868304350dce37687f30fd63b7c77b8eff06e63baa3f9c6ed1de60884a5146839b7a02dc46d822b0137026c3f942b9a2a20a9c003808f069e02240418055035e12ec0bd818102fe20bc26682e325060ae40f18682905f05fc82d81810dda20bc29e8216905f1bb4414ccc70fd65002413cac511462c4a407c877271e1b1485a480d864232a4a0b480790023c442cc8f12900316542c98f148f9f1f3c5bd47fd97f23edc5f34703a4b6432413b87030a2911a65d38469173d1fdea7f8ae48f9f42745c446ab956250dc55445518c2a09fa1a7c5a10f9d085e6638ac51e0d01562d184b5095e06cc458805501b2085a02ac7fd054e168c25a81b3011e1f3c4589151035e05fc0c08089113e12bc254834f0d560a84122880100aa048c75d9515088615c41d5d4ef15590d3e3fe82a70b4612d40d9808f0f9e22c48a881af02fe06040bd820f095e12a47e087f7066e1c8409184431daa43241a78ac50a7a3c1a1a7c34f0aa20574a778755261a0eac1888bde8fef06bc0d991510302083c0478089054e413c3578bcb20d6200402a87f690032004401cebd2a1e3c3202ac1810136139402a87c890034c34782434f869e3afa3fec2a70b4612d40d9808f0f9e22c40d7817f02f612bc353869f0d2a3f0485c820f02461bac1a186bb0662438c22147cf934607320e3c1cb038d123e85a8e330f9e123a272c355049f093c2728c1926b230423fbcf0506aa093c7839517247d1fce00d94ef11d51fae98687f30b8e1faa3f9cbdd182a139461047eb8b922f7a3e7c6c5271e017c1f7889884c708741314067a2d6019a3e6cd190fee50223e2c8052a391ef61478cb68f73032ca0984a08f4f16ec1cf47a1a40a244a3cdc54909811e560608aa28f270054010838a8aa3391c1668ea4889f113c2a88ba487f3459c1fc926c88cf119c5be41ad810e06b23c6c4712a6109361f1824c8f132edc5dd477f9bda2c02288c51115262a7c2908a988efb3eec46d4299853232023bbc215179a06ba3b8c2511ded1d7e3a487471545095675b8d8504aa3bda3adc8f90dd6176c18f438987122f1a3abc0b3178d1d2e9f58e728bfb09ac07a437d8e8e0df2297d2910a5d084e215821280ff040403f429d8bfa0a72396c22d18b51c7628f84888e270c8c45e4053807e014a2abc22918dd0d6e2ab835a84730b4411c4701843e44da377c73d11c50df6236837c8d83383491e4625885a37ba311c6230c4a1e5a350c8490341093e1278a9c87170e2c26a4381968a0e044d84471841e0854238469381822a0a345c3590469)) (q (ReplayFast.packedGroup 6 0x25a0e6d57f039916be090821a8b13164c2e79185209114ae02093bd0ced148e15387068a2724f400c8021259a2472286c5ff259a0b1a26dc8610eb1135e83b8f3903ed11fe02181ae88f30ccc0e843f78d22316217dc52317f10a9602182a501210afe10881c30a250a960d5873e83fb0b248488aee8397048c35241c18d4e23f20c6c80f1c65061616d90f2823b159453f40cb80d6001a05ac565155900b601683cf17420a9c2f6951b0b3e24e2016c055005a04742b2818d0196481405a8f9d1d7502d605a80cb0d7e1ba4016818d057e048405a811d030a3adc2f08565054e1a543538bc70f9d0616042802d031a0afc04580cb024202d429580310bb61afc09182cb030a077c16c8ca10bfa02ec343916b052a072c9a04185816a1214065c02d031a0afc05a8565023a01548038121024607f416582fb030a3e74045808507ee38c4636945f0062070415d88a901960a921fbc56500aa3e742ed81df05b253cc59a418583fa0b2c016818d057e02d42b2812100aa0a9ca9881850f42083c23c859f0d2a2f1c1fb93c50fbe13fc33f43f7816a1af4016818d057e24a416c83f688f324e405a42fb823a3aea0fec02d031a15945bd802d031a0afc05a8565023a048409182fb08f253cc02a82a7054207f419989391ae111e6153839581ae3ada17dc95108bd02d602a90070246420408e8ebb023a00b40918565166a53cc15385ed010a1bfc0458055005a15949518495006248145768bf705420474090825d016a086c0b98bf916b22e6c31494e6823b00b402a900702460a9c0c682fb023a17b438c826707420a843f881590aca04345768b35093235bc1af87e510160e542248478872b015415384da823b0bec016818d057e015480381210aca23f4692839512723e7404580850bc238c4018847f0eb63cf408e447f816a04721cac2fb1a4a20fc2b28055200e048415083950d7a1afc23f850b1c62517a1cac6e905f70a842cf802d031a0afc090812300aa0a9c17d85ed13161c642f3944d01162f1c2b285b109ae4a8c2709433072a083c20080f90175136e5fc831510e1135e2b280f908ff00b409182a729de035c77944099ade2cd21fbc123011624a4650878c85f715940c6802d02460a9c17d81fd00aa0a9c5768b350d4e35bc3e7830f10e107f637182d903f90bee2cf802d031a0afc0908695178d0b9ea2782fb0cde163a0c6c12300aa401c840411d9a4a23f449c864918d902de90c868a805b01548038123088200b436384d7010a136c08e8055200e048409182a705ce02dc38c8d290812086c013818d054e1c644c58261102a167c89082dd21e2183205bc2e7005a1b1c26d84d7023a015480381210bb611fc01383f7016e077c63685791abe353a23fc02d0d8e135c04284db0116015480381211f321b9401882e91c610b9e01686c709ae021426d808b08fe0b9a26dc5890052102226bc055054e1e6223fc5e10bb63b72173d205005a1b1c2d7811d02420a9c38c8d29043611fc25284d7054e1c64205932f08120154803879b0542540c0ac85ed126602741d08123021a08d4286831906660c9410c94f3162634645a08ec10b06396c17385f70bca321a23fc2a70e321bfc08e8055200e136c23f859f09791b1e29985af80aa401c45742e78e963742137cd252899047602a85af0246401c22384a722a20b6c17082a122d60b2c205826f0fba2e4c1738f0b1dfa04747548ecd155a160c18a87ba85cf1b1c1738dcb1cde39ec73a924311591b1e74f86c71d963b4c4fc8ec485cf0b9c753895b1e050b9e3f58ea11dc60b9c36c87ba8fd725643fa87ef10321f8c62b88ad1b9d1f763ee8b931d763acc6e88e711d72227445647dd9e9a3cb478d8f451e962bcc1d7426f80aa048c80382a104de01542d78123200e111c25382e105420b2c3e6840b088205642b883a509320d7c3f488490a861f7411947cd888215c4a794799a78a3f5c204474b807a2f5c8cf4731a9e6387c75d45af80aa401c090812320f108ee2598446805b0484153845f26ee16bc31a823b01160214398859f289a1594016892d006100b601681de8e630484045808500aa401c1538fcd0dfe38da384ce551cc637243a68e5c8477048422f82a7047617b2383c099000d1b1e3a58eb08d570b449c546838032008404a464f80b2042a072cb0501c90abe02a82ae8c3b012c2db418b83162caa001c149000516de2d0837689a30154153889a826304c476f418b83162cd2237cced09a208d2073c5b701cd062e2378b44810730f40c58083043518063958bff0c222ff20ffcb0f16622c540ff8b208b07015450643b38766414a2bdc8dd035d1536190860882af05ec0ab453d85f21b1c87f45139a760a7a284cf070c8e3c221fdc83b07390f2ea6e8ec8865b1fdc576408f816e023c4bd431d814655820e3c5f7038d0b26a7988a304a222aa122d0a9087105666979086813708a40348030811f144c2034089804a12641e088a2810702d419692f521a501561228123054e026c498854b048a417c047805504561a0a02ac09b02c62c9c498854b0a9a06bc0bf817b048a417c0908083011226340478055031e0a9c19a833d0542182454681590bda1dcc7eb8fb30e1215740ef415999921e8c4698159094a330c66584d50fbe19fc7648e6922463f620acc6ed02b21f345b84245a312) (q (ReplayFast.packedGroup 6 0x43b402a893d010e02346e086e90d721b1c15441fd811a17a20f8cb010a422bb209ac93d09fe23b205cc459053a116a045c2511ce9021672c8eb08107083c285407d800e00460418ec100aa07f45e0807d026a020c0918121010a022c01683a11d3a37440088eb7021a3acc05c8ebf0c8e096410940b99ce2043475f8ebb1d12080411580b9006204f40f88eb8802310ac2198f751ee23d547b984af1ef200442518f6e84b3217c408848083fb020c0918dd1010600b40fe82039d823afc3238eb683fb00b40418eb1074213b40868e2b1d6d01f6041805502460484042808b005a04341d0822d00fa2f040fe820329e6096404e903c84b337d46648eb71ba2325c75841fd80aa048c03e8bc1010637d4116813502420214045802d088204fc018828504d611743c7827d07fa159466592a31ee20964a0b81fc84d708b4090813f0062048c135839f041e15f405d8321054209ca142c08b045a021402a812100fa2f04091813527ea0e1c135847106420484082860905b62022135c22d04363014135427d80aa01f45e081230882020c6fa802d021a11241c3878f0aca332c9518df71f0a3d9481a8f4c84d709ac9fa87a705fd09ae08292830afe19cc26f839e80fb020c0918121010a022c03e82031b5e01f4041808501160e840168ebf1d6e04841018123021a0802101c22d017240f203ec0830246080c760807d1d6d080e04182031d6d09763238ec084b30b547c142038106048ca79802d1d821adc1538b370c8e3afa0ebcdf5166904d6042935503ae08a4041805502460484042808b054e0a842b2916720fe0f8c2b9857f0b7a0e2467694f3026a0cfc19988df08c648141fa8e1f01ae3dc209ac05501160a848b3857307c60a9c09082290afe0e242b281230106096409a820284b333b4a7991710729080e150916702460214a6d85bd0ae60484114857f07120f8c676808b0afa0964135827d05e2020ca7985650406047412e834284fb0984799902c84bb020c09194f322ce08a42be907f010a022c18c82bd06d21c2458981490b0509661978d50840708a41a08335123a141c23142019d8237447598eb50c8e11ea0ebc085005a1a92098c275059102965d58b1b174e2d4c0c18b908107029401680830aca2f4440b81310e3e00b4041805517a21594515813180aa020c0168817014a159487e40a5805a020c2b2805517a2205c194408380aa048c1508121010a022c016806b054e080c052833f0682280c10c8135066e0b9437b808313d627f44f689dd13e206dc12f81310f622f3c8d0822f13ee418461b852913ea031c6e641318f521f5418d82ab059a19fc13e86471c99020e1508055054e020c1888a11145a287c2e3825f02622f3c3d9879f04b104c611793f51dee3a5c2b88c37091e04c4512408380aa0a9c5368a1b1716279452281b704be075c11782511dee3a5c2b88c3714ba04c4041848e83af097c5e787b30f621e7c3d487d504b209f418d86470b59029610180550542021404582a70a5a02945368a1b141e29c40c18a4503ae0ccc10c41d780aa048400d82a714da0a8450d8123141e29c40c18a45180a086c0b9862906921d1c308802d066622ec41a833513ca04d4100825d04a219343d68de11c9a21bc14281d703aa083212ec55104ba09f443182868aa3454c05d83f514ba0f74532913b0f0a4572100c055141e29c41538a6d0c224f4c52b41838e8e1bfa052c055040602942b28a6a814b14b41888055040602941998565145502962968203054200b42aa833d014a15942c140a58616015400d812305420484042808b054e029450c89e3148628e412f9251125e060c3ec8a5b0f5614a42a88a54814b01542e380a50aca2902052c02d014a015415082010aca285a2aac31100aa0a9c5018a11145a287c2e380a5040114b61018055041315944fd42018c221d2431486f30dca1b44100420384120c5429682030666159456f452d854e0824101833f0aca0a842aa852d0d670c3418a8ad28aab0c545808315155a0c5457e83150c222ae457b86290aaa1acc37242038aca082418a820284131d7c39f8715043a0a84153833f0f1a2c0c5588b070412454457f478d867e1e342b28c248f1b0a9c04580850242048c15087150e7e0cfc00d83090f1a1e642b28b468f330c2400d821d04121e648a88ba88f33082418c81830f310826308874703a61eec1049177018e2d6a3ddc51f0ac648423ccc3190a521e64497915116c91e668a88c0a8f1b0c645a58b67184e2eb4928825f03061f643d587b50aa246845fe8529181d1cfe39f875f803a1d662b28afe8e7f0ccc2b28bbc8a5330dc39f41838a52060c5f684628e7f00c429c83f104d61f1a38ac7150e7e0074199833d15111cfe570833514f51c5615082a70e2a2c0c55d8ab114f60d0458387470412147c2b18afe8e2b007438a833d02391c5600e833f05420cf438a42098c521844104471580aa0a9c5508a8113ce1d7c37fc25f0de61844100825104fa218c5e746e58de61d2493588651112193436b87148d8f163c468807e8d4b42e466590008d43085423f44bb896e417425d4269804e005c13489828d231a843f4468b84d6414c17f460d859a04b441845ff85a610fa2fec02d079e548a2f2d3390b9f02a432142af80ba4c820aac05502aa4d6a067c1ef055e033a04ac09500aa) (ReplayFast.packedGroup 6 0x37641dc850b1d1d14ee06c82a9026202040a583351156119e13882051c5e178c139414b867a052c7f94431864243ca098c0912101020604880810b5a0214218842d03ea200a040c131066a0cf4040904d04e20b240a5cb1106060c4458b849f1671020604080d9040a42441d0809d012204c419e808519920cd482f81d3029609cc23385830f0205fc5bd830306222e72139c27308021d742be858502fe35820a5c08101b2052c1024467817a0b243a5418b811a021c46e8c508263024406c8e2f02620cd419e904d04e20b247f94131a09a10c2040c0d9055101be0378315010101be0378a568123159409892812a2a174402280d92afe062c0488e2f08ce46e41544467927a3414978943325c205ba0c5c1312502174406c957f0206341497892e122da1234188830b067a2dec23389b68207040c86c82a882630364abf9281221e0bb482f857500b2132c7fe85d108b6137a06cc2a700aa001c016812300224f14150905f01b214ec359910f0ba215d4098818a8d670a8482f853b0246417c02a8011278a00b419a908104e20b2459a453b80aa00449e2812300ba2fd411c92e9008a137c840840881b30a84003801100aa03645fa80450a750366003905f0542015400893c52a1a0484091802d0036174404b91c90592152c06c88330e7a083c17f86eb028514ee02a8011278a048c8b382390afa14ea22acc751d610e761ce845520291a3ea8e87268af71b6ca7941ad802a007c0d64103927a085402c81030af510c621880848d0f1ae4374447f8302318423f86f88cf709940fd464d83721c0231bcdc704f638ea314ceb51d7213dc75e45f38ba23ada2f4c5831ba102160428ece8ba31dc473c443198f2160c21885ad9e22094474145839bc209446e545559c9a00fc7674551852a53f2296c96f22560044a86452980862fd400890ee8a431bec2ae450780be4c821c1c22b07050f5e1d3875486472b944d5847515f901de28386bf06460f5c03b925906850f5e0bf91010e7214848dd4077893e19241f1829522ce0f5c03b432382fe127c880832319ba086c1f180608a4333cc1b7450782fe49ba271c737199d137e3ef82a71141136e1c68dc089a33ec493f867e891f05fc3b24463808a118a240c585129e2ee205cd2250ae202e2039c631244a01ca23dc437191511a61468ced010601da023c04b008e111a110c3f70441001622f80048773166c13d84db25950bbe15380070bc6026212ec1231d623adc6e882ef0772165c086825d1c550bbe0168ebe847341fc807420d85b64fca0eac2cf24e105468d183691a09027e01f834d0cc604b42188469112a10fc0a8870f0e1a1f8c3f4821d03aa423c42489210d5649c40ba91970d6a1f5c3ed87d50f96083442382ef013e17cc11c42538782094c632447780aa1594450447189d22582235c011012111a62cc868f222a2252231c05f079a025201bce47006e361222cc7af15bd10765038a15148e29444ef892f147d1006a3080f887fb34f430887472261096e184823104b50fd62bf943d04950eee02282aa873f16a41d885d0833f10ec9d540d781ae0a9c0cf439b85ba4cb21cac7a10e510b5616a84111ded0b567e584111dd500a601486c681070844041402380460b52030c06111990a660308298871700b404c407f8c6e01fa1a7c7050e250c064738300861b513c343426d8b3609b216ac01507150a1608683ba81b303645f2883f1782111a0eec58f07e635020c4c1dd023a19ec4d040a5880e1d5c2004097814a0a1404b801100aa00b409182d5278a0a9c3ef844703121af437693c7073615f47d742d582460a1404b80a5054e00443ef85af0d7a00b40088055278a0b5427193e3073615f470c42d5888e12943764285814a0044142802f24090a1600882a72946025c02a9011005a048c15082d508d20c3414242d58fbe2cac57283150f99025e00880a5008a015404b80a505aa01545e084e085ab004405286c5271e0a9c35e94a30e7a0154808810d05aa0c545da42d58022029415386bd008a00b402a82a1024604849e295090f86142c75f94f3023d060e19e8478812f062404b40a585aa004443b82a700aa4044016810d014a272c1878313176a332ca5140a58542004415380552022060c16a8877005a043405294a30d660c543d18bb5008a1cf4a7e90ce814b0cfc1508055054e40441998395069e0c2405243958d4e235a0c1c01100aa0a9c80882d5072a0c3c4e582a1067e2cac5f0833317ba2ecc0c18b56872b0044572434fa9a62bf216ac2a700220b544e5802d00aa3aec5e8923c85ab0d3c15380110fbe036419a8055278a0a8443b802d072a0b54595439584e253ca1c4d23d1d750d3e165801100aa1344090890b1c7d0cbe35185e10dd9037601980dd1fd90c6e5c5830b16d90b5675f83ad1d65078e17181e325050af640584768557017404a429d854609d20e6c02d03990a1e0208c8a850b3ac475f83b91d6d09f64dd846b16f909ae8b0823d083a0d3a12cd0cb000d061e0c382f883ff07fc59742138426280456c830d160d084e109903914e1084e18a830b1479054601f81512146412a100c2012376015449e81af0366332c37690b9011a1f2415486eb07c21aec03f81de8403015449e8201035e06cc04687c90bb646ec9f485e105521a543634201836635242ed85e12376))))) (q (q (q (ReplayFast.packedGroup 6 0x4a8c17f806f1d75144e682957f0a010d3e3808bd1069d134601294f3033214521a7c6ff069e175c3768ccb096a19640038011079a0114257893d0ac6341420787b109aa352452984d1060a205c5cd44d1895e12d471f81490a261c7a1a7c7010bae001c00883cd0dd61bb46658817095e1ae435d92f10b4612d449e858f21aa0aa42f98029244a2b04268834f0cfd175e38086ed0b461e12266d57f000d1206022846a88f334140a8843c882b0b4c727415581aa31440f2815502690e0e87986c31a050c7e34a838282c30b3c6e741418e6e337417e82db06dd03c62ec8f34819300b404c8141040a1a0c0e685dd0bae24f403b87f90aca058462280c9082a4a2407885bf08821f2c6b7867f162503c649e88fd03f21a1c07840c9805a026403b85dd0ff21a0c0b08c450aca05040e685d7127a032433881f91a3e180c7f78e170f960b6633f8b7a82c324f4240816084fb1d0c1714161805a026403b81410d061a9ca034141805a02640d5926f02c21a1c01681410132010c04a9523035654c426582050d0607340b1856504fa225c19b81d084fb4f3c2664161808602540168099099617742eb86e302c2161416c8ca11a82058c48741618bae24f432b814a8283058401680990086025426585f90aca017424f9523035654c40e685dd0bae24f418f83ef0c06050423c8d6f074a53bc3aa94f3019a09f41818233098a2e5223ccaad16be2c4c75b830317262c520b0c02d0d06081404c8043012a132c2fc893d02c2253c1f984788bf3073422045d58d76175c2e0445388a63b220b2c26502c90ee60d583b886ef24f43c9846b0f3a1752000c6891cb61f347f6837707a21bb41e685f907421b34254800086ef396c3e680330f9e1bb42d183770faa332c3ec85f922a20f0c323865917b91f3e72d87cd039a3fb2000c0010faa1f5c3ec87cf098a164c32385a923aa0e123eec83f012d1f6e2d1866f0d891f666f1803b1c9d1f5e724803b1bb51f56726803b1bc11f3e6ea803b1c851f366e9803b1c811ba6295800689f7459427d4675a4be30ba338c2352172032437443db89be015433880551a0a137c33a83db010e345a33ac0551a0a137c1e984a925e6088424643db89be0f6c25581b28ce31c0400383cf0ce2128401087cc8ce3341433886750ab60f4a3e6c0070032009c3b890d68f9706a46b288a08f9318cc31894128f87005409193bd09951eee02989608f6b110459a47b3842215b442b47b188b6405c22f47ad854e11ea186d05306190ce666583388f530fbc85d446180be11823d3c0550366089c33b479fa832305a0fdc18103f613822b6c9451a91037e02a80de851315b43da828888d711ac04a479d84ca236a3ccc17f27291e468dd8d4916ed1e3e043808d18091e3649e894518bd04c606181308f0b443c00347818aa219623bcc425192d1dc649e82b88ecb15948d1475f8716001a0f3c1e7043510562c684148c6f04bc3bc45158c6e393a103c51526ba081a0f8c1f115f511ee3189526864b08d41928740856b0ad45724049809211ea3abd35b0c3e260a12dc8870f3a096a1efcea51d923bec1ef8e46805700ac3ab894a87cf0f9c96547578daa0b547f5471ba0921c6c9be474b8642336a39fd385000d1ab61908c3f015a161437290d28a5f14bc8274247848e33846a28eda8b7f1b8c650814a8aaf198c16894c080d316fc03485568d3724f434d86ad11851b4615385df0e0d194e19e82a30ca645ac003465385de0a8c10c83410cae34b4153893d27ea1b44906865305f2083c00381cd1c5e13fc7d946d1866a0a9c368874087271a7c1c987268e53087418994048e3f159454947158616429a2c6c1811652163462545cf8086033c0919339277a173a128c2511d091c4e5838ad9060e2b1a0fdc055127a060437c90b5035e017c10281fa88c3016423046b7a7320ee44b2920e87530ea45e1444f8b0a113a216c42d08463bd2271c93d09c63222336c4430ae235ba334c99d0cda275a17bc2f7043509f613e8b748b5f074433b42f58cd619a42ad42df8d6e1d0401386e5027d08b6056921e8277001c01682a8814f0b74053813b0a5e0bd433782dd27e60b7c2d78006827719bc16e8721045a0cdc39e82c7004204ec1f182fe845b08b4472470f9fe21b0216fc66f05ba0cdc163813b05be06bc33782dd066e0b1c00c93f30e1b215c003470987a2001a380c1cd000d1bfe94080068def167c69f43e387c6400a372c28f04e11b4686b80068d8f0bcc2de824b00421d0a362c93d11851ade14894608d6706ac003409f906a027a2f7c8352219160e41a85ee8aeb20d48d6456d906a1e4229dc835108914be390823488cf26c4595847516890ee602d920e837705fc630414b8b3e1b7c2c7407580ea2cd2098c0c50239040e091852e812316740dd90b10fca15b44264081807a166c96a40638aca052c04080d90552178c031833d19f204c4133406381b224f40a580810316009c1e781030552177c2f186570682024419a833d08ce1d0469690f302ba018c06f81f528d5018e040814b01b20aa42f18d6f29de018c246414b8102036404c814b0bfa2e84021898c82970ee426593210102036415486570a7604c404c86830122052c19a833d08ce1d041d290f316a90ee606c80810122074c1078211055207a432086570262117c4508ec91df2) (ReplayFast.packedGroup 6 0xba21fdc701088d0e762bf85850aee31a45dc42eb855a0bac90443978c4e0ff217fc5031db2324c8bf42c580be0fea004c009073909fe23494ee84df4a248568ce4845b0c4c75d41c1824601049018fe88377048c11640f78aca03dc0209281005a4e6c07180e108a24b344aa8c6305520d0471782a5030200a44c5833d22523eca07bd281210200b407b81c104de167c0dd846b00b6017413f80f5127a1c641cb427f838206ec0168e2f04de167c2fe893d04fe1c6459e92a31de509fe0e081bb08d6016402d802d21ae09bc353869516f60b1413f867e837709bc0dd82ff083216c42cf90f122d90bfe13781bb0b3e262c0e085fd127a0adc13781bb0cfa170c5cd8aed17ee2fe418587490d6a1b74440886b0ff906ee13781c10d4e2dec0dd849d15d906ee34a869f0d4e1b8c2cf893d250244040bf82ff200a16d402e916b052640040ef81bb0e0a24142a79490893b2e6c16cc3031d6d0ade2b68bc684df0b64137816904de0b640e0846b0a520b6c0c3834f15da44445cd426f805a070420482d90bfa4a04171813f04de46ec90282b70a0a215a137c33305c6501c3a1857704dd10261088d4910ad0b665bd8fb10b9e069c16c822b08110b66043805d00b600843b985ed01ea0b140da8b7a83833adc02181c10ace2dec24e808d0bda070447e8d2500861dcc00c8649280d070624e808d0bda1bdc0e0849d011a167c4b68b5d0ee6010c00c82c505b112761a780431d6e3bcc0ce8e4681ef06a41e780f6875b0eb440e44878aca2bf200ac015003e09044794483855e17ca23dc48909de385a1d6c2c1075a1822230d07f00e511664ca847514cd00a6003808d08c2001c043808d00ee24f487680291a4a1162014c5db000e01dc49e80290eee424c34b40298bc608042f085db000e01dc876893d08f6009c03f80291f821a743358331068511ee0038087011a1dc2230c00700ee021c1f3893d199611664c1802705710f9e87686a48403058c10043e38a7a49b20d3c04308d615ac0d340938126483c2b5896e8767387c9fa8142865b15c4a38846085fb016402d801f0246121a15ac32308f60332142c6ed0eb109fe0f381a684bf149c49241f78aca2d120f8c5490a7e2dea0dad3c31d6d05de66d850d09f905ae39583e6818f23e437540c381860d0428f8563018605dc063840b0a3e07c4a2381c5036a058c0b541b5867a2b0c205833503ee2ab4142861504be0a8c0da425f893a19fa10ec3130eb106d65568adf157249e412f8e9882d705ac38641778186417c58040c7a2b62c048ad80c3155a102c153807d065a0a9c57e82a1066a116455c40c38186456c3bf40c38a3e1b0c2b08e6d0186102c06380e3112e12a438e40c38816031c4d580c302ee27ec1f186fb11ea441c976925b0a32083c4918aad01c61c0c44b8d550d5253cc06882fd05f21a6c8ec83b321ba2b9415a8af71c262bd20bbc3e31586063c0bb89230eb20c4c8838aad01c61c0ca79417787c605dc56140c780aa27ec1f18ac30292031c0bbc92313f6124457b81770eb2120ca8288230f061ca2063c2a715fa2ab430980c700aa27ec10e86fb24b6146456f81b503b61e2c3d5827f04be0a8455c4483890612442678af68d87158453c469b836206bc043879c8d1f435c717804500ba00c21bbc04306ed14ce1b4853322d10e4e2a483928d130154107837b215d1a1e2f18eec86cf15f41b346698db61d62319c41b2ac106b649e81ac859f05842a182cf126d183e905916c87070e0c17f411b8b0a046a0aac1550a26001a2b7d01525a5094e312856f0ea500e601c8252811f328404746018246432a2fcce5b0f9903262f180c8816302c437245dd814e38a2011c02100450eb615387c883bb24f40ee42bd875a0af22ebc6f50f71148e29185ec8b5b16b476042a5927a0a9229ec17f0a790cbe197875a8a27048c67c4325824614aa115c22b0ef90ace15982f885e7311417983248a1b0b3c1698e3c84a33b0c1288f1289fb394475782cd19b51336334835508ea52e2114c2290afe092c2c2866f1a9505866e881611bc90cc649e878f011a1ef4198446f826226cc063899e87cf180459c43e38df614d498b435b899611aa1a7c56514a50d1e138875d002e007c23594a8850b340c28641078dfe19640838657050a095414281070cae18cc31791670be50a160838657069e2bc430c84b50d361f6c33f8ac0820f1bfc14283e306b6041a142c565050a0a9c1a7834706b606cca1284fc850b0a9c4d4856506b60a1457143e38962158a1adc35b054e1c041edc34707b1041e26f863106b6117c08382a705da001a1adc2a709990d1e0228347035211ec26f4347aafe011449e834709b2095c3d990d8868f55fc022893d069e144c97885d7010e480c2ee85f9091a2fbc343846f1c7e0f8c0bd817f17360d1c1ed835b095e0f9c2628f7b0daa3dfa1f3cf5b0daa3d7a1adcbe72a3a30ac5f983e70e3e135c0dc8bfb0a221d14378835b1eb1135e609865887cf135c75984c508963d8a1edd51d0c82011425484a307b63fac347860f19622fec388861b07223e3c6ff8f29107a200401d81d907cd11bea8e84b5095612c40b1860f18561a3c28843e3aa3a4bc402282a301ae11bc1f18c6305911a1e246831106162dec9178b9a8bf315b486c45dd8f021c5a2ebc93d1c5e11aca19805b00ba)) (q (ReplayFast.packedGroup 6 0x3b24006870104aa012c2f9805d012a14a40b1801b042201841498ce10afe16f40e4922f1a0612ac25a84b10dda0da492d86190ac6053200dc70104aa012c2f9805d012a14a40b1801b0c860aec2b284b509621bb41b48619029b0bec77a400d9d9207ac12c82491c8e118c76b81cd1dee16a4022805d08d6063c04a83a11de63adc36d800d1de201542798e47105a1dec0a681d309460da40718766801b13148608825105a1fbc3bd800d07090926764824903d509660e685f3008a01742358fb105961e4433f41eb83d63b22124c1cd0be5085623485f283e7095400a8efa83d71c0412a41c98be60f8c02e846a83470d6432c409f85a2027a0bcc179085610a47c441799bfa109c6fc415f9ea203dc11241458b023b0209dc043012a017402a82050d06058c49e8337027614d437d82a90e4e12b44728703130504ee3418677040a074205fc60302bd007e1fe8914802f007c00b846a80cf07240578df4802b019c00a81450b3e51342f3871921e2001c380813b0b6600b471780f7244a3ebc12c8041057e215a050c2cb1405019e00a81450b3e19041538657127a1b7c0d183a101e217c438080071c5e0f3c0bc840b22a207ac30182a300ce0854329921f088e07cc252824904b6387c08e8ef31d9a3c247498ddd04da166c05080bf0ef1096e00a86570e0205e415381450346001c71782150ca6487c0f983cf0dbe45442cf893d01e21ea40f586030742102c1518067088e1294124833329de25344a482e1093a067428a42498596130c9fa87a502861774170803329de12643aa851506c220c430687e3025e1fbc82a8f18842b24f432b86df034603c40a28701000e05e400a915103d6180c75d822b042a387a115c51329e508560a282a703461c04003806b0cae0f3c0bc86df22a2167c49e80f10f520a8c03393f518a6170c20341f3a36a34b20f5c2a71c5e10f4220815300b601640f5921e82f308ac38082151c2e195c36f893d0b3e068c00383cf2176051400a85c302f215940f9806f06d907ce576834f054e01ac75b8b9b138e2f9c12d81f282f308ac38082151c2e068c00383cf002a0514902817904923aec2b292a284930a9c717826700f70a8c03d417984561c0410a86570dbe0a9c49e859f0346001c1e790bb002a051412482a30aca019c0bc42158346001c2ec897104290926a798248842b0a9c49e86570dbe068c0788603194208ac3808007079e051400a859f042a09a4a798df50507159459a426982860864a7782e10a2a0674840834e842b08542ee82f884933aec6fa8b32842b1b2410a856508be1cc40bcc24929de33dc0bc4249876605bc6b7422b800e0514153906c83470a9c0a28706802b00540a282ee80fb0094a7781a329e5005609d81450ebe01f43718015049208ac07b8006849305140a9800684570da42ed84410506131c371859f0b7e328414a82e680fb167c003951b028a489407b81cd045601f486b8e2f0dc6144c7dc844708820ba465093c7052e3864636422b8ebe05160a2822b03fb0c9400341458b3e092411585b30bd607f40d986e3127a077c34a84ad19425594180814483fb16cc2fe80c903f90926003822b00aa167c0e687f9040a0a4412480c905d23ee407b42498456167c3fc829100aa08140e68249127a55442f6851d0aca09a2148c0552a4e1a8422f42698b3e17ac2d8855b2aa23ee42028e1707523bca124c0550b3e001c0e687f9040a09246a4845f04d217ac2f685b10aca156c7dc84de8493015410286830b3e1fe40e6893d0086025426a867700b209a4aa885eb052216c429082491c3240b2134c05501921d92124c6b108b611da115c269049224f42cf8291000e1acc39080870d361a642ae822b1a821062148c59f02d2448417a86ae84d3176c2f186e300aa0aa401482910ce109260d98087049209a403b83e684d309242f185db1a92015449e831f03be057c1544249836602341e783d1010e0e8413485d90cae015449e814b0dbe089c6a4859f054646ec41090151b821b2c08d85dd04e6357405d8c3509724eac20582491d1638241d78e6f0c1a38e21d7c3af1d4a3a8c7508bf11d0d0ebe3068e49075e390a134c1b3011a0f440438d4900aa24f42cf90f101ee51340d78dc1119e0aa43ab829f04d24e3224ec9e1148229ac50b892f141911ee22184af0881101e5568b0b16762c6c12d8a0c87fb137418a9226864f015419f826683e70a8c63e40a59b0a3b5c9568e4680e702942da82a7074207cc0308073135e1c1a0f9c0a50742001c15780c880e707cc05283a121ee16848da821b014a0e8487b85a10cae101c19380730aca0ff2203c0a5074243dc2d086572aa234ec039856107f901ce230807308ba10e48b086c9011d0ff61d0955908f60e9459a43fb854e14aa052c0a503e70a9c1d086e8814b02940c6c0c9000d02961d08657014a168436891b503e60a9c00382052aa20ff449e839d112e12dc25e840719be1e3446d8169031a01647778d5c83e7029436883a10cae0a9c49e839d07fa001c3418897094207cc39b81fa83e712840c08727094e06ba052c3a118821c8c1fd83a10bd616cc62087230df61bf4aa8865707fa24f41ce80a5074217ac2d982a70ac61f2c24e81070c3a07340f981b3299e532a24ec2a7000e130429182050d06010c0b185ae87fb167c3df893d0f6e) (q (ReplayFast.packedGroup 6 0x2b92045c08501160e9c2d48d6280f70fec0a5800902ea01ec1648e1b0eb101ee0e782a7040a01ea0e7c2a7040a029415181cf04e609d419b8cfa839f06140ba83fb029600242b282c901a1044e0c283fb029600240ba82a700860ee4170867704220754151850b0592073c08941d5854e12cc0219523096a0fec0a580090aca24f405685d503be111430182c915ca073e1fd94ef0786004a0d1c2a304e5066619082de830b052c0048f1f0149052e3c0800987f607340a58441030a18c415395270086029411382910b6600220c2c1cd0192554415382051f5d052e2b2810f0c620fec0649551014a0a442b2810f0c620a9ca938043040a0734052893d0b66052c2b6897718bd05d61fd94f302ea0a9c10281a282eb0a9c0649551040a0a74a794139a1b2043a095c565021e18c409580410a0e073a095c0c90159044602184da821f137c00940ad8aca004c84884de814b0a9c04c40a389c23aeca7984ea8103228ca7783b10ea9014624c83bd1145013e17f854e802707540098ef7009e3adc00380151df60c9477985e30db21d62027c051010235bc15380070082028c9de85e500a2020475b804f002a3bec6b7800d06ba001c77986d9064a178c1d080a30cae0a147d88e4707be151c5c58559024e0bba040c93d000e020402080a304b602b462840a38a260202028c04f1d6e1594556800d06ba0a8c5858657002a0a9c02894cd1df208bc230916505722cec589828b067a0f7420b932b0f6901462b28aad054602048b583fb0bc62d1c18a830b0622283458d8b13030a46ea027c0131ded00e606f803783ca072a00dc01b0d6d00d649e84d68037058c1dc873b243d004e01b80811b0a0c7c01c81c91c8e003476480371bb202046c280350546006c32080130576426409c84a310963bc41a9812f0ae23a3c1f28051009e0292009c0390392391c00680371bb202046c2803505463be400d86410272212c42a884f203a216c8248e8f08d215c473c8ee50446013c3b0823f190608dc1a880a30bea0fa40098111021e05d4315812b051100e601b80811b0a376477c86410f820f0401c88ff1cf211a47474139a56e122c052ced720fe39e201bc007060200dc7238eb70b9e072416582e105b609e477d8db307fd00de05282a7006e067c7644037806e170c75b80a50602006c3208139081631fc3f2874f06b504e615393aa806f170c75b825502723b2401b840b05ae0f2a09cc0a5054e067a01bcd850c820c040a380370036066411b8e7918d604e476b40a5828e0c0400d86411dea094c33e83551d9200fc1b287ed0fca1d8c3a78eb706b20d840f9813901490d8632085c300360c041aa8ec9007e0d943f2874f1d6e0d6e3c083598b8639e42e8848a86ab3bd412984a90b863bd477c82a700923b9420d85f506ba0034180801b0c823bc41aa884b256e122c76b8d091cf10d5627b901d250e0fac747809d0345094e1808ef900360a9c3208efb04a63b2402483551dc9094e77d8147007e189412985f7059650243568e8e86ab1c442fa841b0c4a185c00688590e9e174c1a4c6d51de50c061808d85063f0f2477943019c220e84283427986ba3be415383cb06ae10b210ac4691add07560038081842a073404081d5008617f45c941d586020754153821501020e8404c818f0192554410281cd08a63b2400a82a3063e391c3208ef91df610fc161812d1d1e3a941908278863f085400a8fb0860308540648081074255441538205054609d46b741d5842a07348114081842a07347648015210a0a8c3208dd91df23bec84080810fd21f9c424885b20923a3c7798eb7054e1b640ea8ea50cae0c840418271016238bc5ed8492842b085418083a103923b241538045127a08146288098860308541ae87a30742347210acdd9042a1f0410a830108164bc4375800d1d920a9c6ec846303121d644b58619039230b2180d0991bb10bee36d872e842b0a8c3208dd905f63bdc2b8821508d239e411185ab18ce3b240838ef91dca164c1a885f50916212c3cb865b25e20a9c07c81a30d8a0dac10242fb854619046ec82fb007a0c0217dc2fb060300347478ef71df216242d385ab22ce39e217dd4e306c61f9c42d8e8f20923be217cc163034d0a261a4828885eb18f43e342efa376501a174c8cf035d0b9e006875885730b2c7d881b5026e0bca052c0a51d6d06b66a4847e82fb37c42258df280ff1164525404b98922f82010c42329c210848408f0f06ae393a002c2e72202015449e8005049206b40d98d49008a0f446e086ed0b4624f406382a907ce01fa002c005009601140d9400585a2158c17485b70042450c0be898d044e06cc6a481e10009008649e802700420ae2174c6ed096a1e9a173c2e7026e0b442b184b509561bb469285a105d212ec0bec04b06ba015449e81c9039a05440d8817d0a710ba617384b50e121bb2173c2e70cde06bc353879885cf06bc0d98d490dda34940c08ba100090b4664f84b1039a06ca15fc04506b50aee6ec8ef908663bd214bc4571de50a161ae90850b36165c00a8fe484db41fc2f94269955a1844580419b833629aa133c5c50b921d6212dc12326c9092625a824884b3351c6b742498e021bb20f7c51106d20d520e4c00d1d923bcc0e4900d0daa12d4380828483d7017c39641c98e023bda0a6c1ef0e7d006e2c98ef8801b) (ReplayFast.packedGroup 6 0x26c20c6c0111381061600889d482b300444e941438022271a091c0111391048600889aa821b00444ca40ff8022276a07dc011137d038600889d8814700444eb4099802226e2039c6351949000e0018098805700ac00a92f100561c84392893d014500ae07d802b00e602b42b2833f01fe03845018b2b0e0209840eb40ff868203ec01582a3066e195c03980ad0e160a9c00381cd002e435c138874129e6150ca7784990db244ac2a1851502ee445a07dc02b0cae0a8c19b80ad067e0d04070827301fe03eca79854302421454169810c824302b42a1836f059e04365c586d929dd03fe2da88970a4903ee070833f0aca00ac009865700e60cdc056870b054e24f43208007039a056407d88050e4e03fc1b790f302ba37d40f881611d62329c3f3885b0ad23b0207fc56523760eb40bb8b1281f724f41ce8b5f161e1a0ca9382c7008605da070c02b015a0632015c02b067e15941518337015a24f400386ed034603841fc80fb0dda08845a340fba9e653bc16486691145038601586ed066e0cfc8dd83ad02ee08845c5402b867e038407d84c1066e02b415380070e0e1bb486b8e2f212203fc0bb8b8b112e1e6c0f88403005503fe8488741075a18bc2a893f525a503ee44b8337054e0d0400390d71c5e074415f40e1867e069c00340ad815a0a9c9d440d98c02001a056c1fd127a1f1439380150069028e6098234812f05fc23484310eb9015635e81fa805f15945ee402d86d23eba008c0070007000c01780111a3e00b437540038146048c840802f005a332c0168565005e1f74376802d01461e8c02a8ec9050a0d7c3f687690246376403580e1012e00bc008810d0d4e12cc0568e47140e000c58740ad824600b410a85f2812f00b401786ed005a028c3d1805502420044a8481230aca00bc15386a30d3e1a545e38097088e234c77c40a380aa0484008950902461594017802d06ba30ec2318c9f01461a8c34a8ccb0672443c2c787dd088602fc006866d1559028e017802d0dd900be2b280d9005e00440168055054e028c09180ff090e099c150833f066e280c1a388a2814700bc0518011005a03fc3d180fb015903fe02a833f141502b6091802d0ba217a40428425236a0c9a017c02d00aa00bc04b80ff0246005c1508239239202b49fa80d902860b2402a868081b3028c12e40ad805e004402a8389247a025c02a801701fe0a848e48239024600b4a8a83aa805f00bc05180d9054202b4008802d00d60154136875929ea52c407040d9805a01ac3d1922501c208e42f9402f805e02b401682a124da03641338ef681b300b403585f301c100be00880ad014600b40358055005e1e8c0708bdf0b8e3dd406c831514160a84199841c82eb118c91240a38aca0a840ba835d002200b402a80a3015a003413394f51fb9028e02a804508d6016c231801702ea048c051802d012e1f7419682f50102050a0bac0a3008a0d74008802d00d601540ba80171876118c235805b0aca025c3ee873d05ea3efc38b83c48147048c1ae802d00d6159405180ad1eea099c0ba40a388c6028c912809682eb003407040a380aa0114235805b08c6005c00880970fba0cb439e80a281c303846c28011015a2aa41508333067e2adc56d87af15d5038600380550022048c0d38abf2a1a2aa47d8867f0eea35ba056c2a7090e07dc1058d6f08d217cc01694ce80f7191c5f440678086048c00d896908d6058c0d5837a80c70cd4031807b0816019c2b282a7054602b4043868704e6004c27d808b2502424412b80d70b5a53cc21393ab100502b619e806706820a8c03d840b0aca0a9c00486830256043c31887410a7a07fc0d2801280c701ec20580630d0e04aa031c33500ce058c19e806305460f8c44281ae80c70a8c1a0807b0816019c0b1833d0aca018c8dd8f9e80f7019c19e893d00f605d40c280e105460d0419a83e3015a018c56e40e18d0e03820c2c335075905d68de806681c30384033832512610386004807b01c205d4033833d02ba0a8c29e4175866a0a9c3418067067a0b04163817f06761562070c54b0255029600982a7001215945af407b80f6019c0b1893d05d101ee083806702c638fc153893d014a010422880e1259a0a1c1d0807b013a3ac49d587e11d7a1f8c70e901d1d823ad427a86328297035c00940a58546041c03386410506002475894f30742021c234833504e6100436685e30a8232ac0c24067854e052c0ba82a3066a38bc289827129e602942b280130d0e035c3988b35070e1db403384a302f1061675f8cf51c4105d6329814b0aca0a9c00982a32122196412b855100c5052e052851322e102b60b182e88117102c033407b82c6021c0d64067854e019c9c98df48013022c004807b07f6228c84882a707720a8c089408b854e1a0c03d80091c9a0fec451814b015a102c68e8175014a1bb4783808b0eea3b3c3d1860d1d55052e0c280a5001201ec1538683040a0fec49e82a31146020c27f8d49029501ee052807b03ca0a9c10281d5030a077a0f2c2a7008619dc151808283bf3524113814b854609cc13a90150d9501ee0ea81750012052c1fd807b0dae0b243ac407b80f60fec2a141d580f600243764113871a193c285407b814a0a9c089807b01170bb411384ca80f7044c03d8009015a102c1fd80011a3a1b340a581750c82022c3d181cf8aca)))) (q (q (ReplayFast.packedGroup 6 0x1b54a77410385aa104c6f040db8aca052a026c0db02a900f601e8dd08097190476093031d6900e60eb836104e20f3c9124035851e0442005ceb1000e3b0475b800b006a00e40258565008a10dc1b48095151607fa025c035007210ec21b84630d9a3aec0e685652a3a4bc403180ad02de070475e804b0a36081c25582268097093c0f74039806a1b3475d81cd0072013408381cd006a3aec366803908c61594025404d884e10447b384af0249012e0d4839d08223ad201cc045020602bc031803904560f040a9800300b6080411b4035839a054401a810702f210ac2578192806b1b3409182a902a20da421a8463039a4bc490180630aca3aec02283bb040a0ad42e08803006a0dc43d684e500960fcc388804d04a212d411341518d9a048c154856508c607340a8838d244a117ca7e82a1086a0da41b883ed12620c8c15b880322ea0ec2150c1a905420e7421585e885533aec001848100b601640b78565046f0dac32a815082df005c0018463008a07342b292f100460aec11b840b02dd048e6d7812305520af423181cd095e110c1ce81a8857b11ec08341239d7607341fb400b9d82001c0058eb5008a048c15e80230f590af60e692f10dd615941d4836905d10aee2318045002e08dc36041238576048c00183690aca0afa091c2bd086a0b441a38122857b158c0a842bb88c60dba005cebb039a17d420882031d7e164c23183c307ba334475985a9057a17343fd884b07d21fbc005886c8247041c5fe8607024507de1b481f700460ba2154c4af0ac5076620f831c8077076401d866483f70b2c1a14187830e06c68dd8352830f0d4c0c386c903f5061e0c38565021e18c41a981b10671061e2b28187041b1afc37580150909061e15490650086081404a8253055623cc0c3867304190aa62f681a903920d7491e8fdd1fbe2f14399907b04e63ea20d8c17f069606c202ac58d00a909be13785b30b761baa144c0e31bb101d609882ff00e9098e0bf860e8457058c14442298e7a1b1a04fc599013d08662bb822882831ce40a04201a0be4dfa0c6c7890319077614a82f28373017c66041a3887207fa0c9c193076a339a09dc13b000504761d3871f1672030409140f19da60b4c72040d78d0e080202bc01500ad022e3d0857880af07347648eb729f23ec400980f708163bec7238ef3033a17fc04586d9024e42c402b865b09862052045c08b0cfa0d745c989391741022e1d080130bd901be83382d6802300442ef85d9114e008c0098701000e15941538017079e018c32b8015270a48141b680f101160864a0380430576129c223848900de095a045c00700c6005c9c285650026022c08e80d70e3e2f9c0a194f30182186c0be411d80c6005c9c285651f7211047f781dd07ba08ac5a4811d0346098c5068b4316362cec0dc851722b900460c085df00460a8c37c81af0022021c1e78e3324060dec15440238722008c1bb8d4921b20f3c848439180460ddc0d9404faade4e12011d09100460ddc38080150981008e38083770c62008c00382a7002e15941e7806302a600546b28d2b20560e44015804e82f305e408343778c620ddc00343d1808611aa1c8c5df0a8203c41c883ef093611021e5c4410cea38620f6c3cb07a24fc40f6893087a30f2c8b8800287970d04031905f248109ee743827b1b9d0f2668083ca834b069459a4073927a01ca089c93d0c710046008811280430044010407f802201fa025c0110095044649e8110878b00449f0401f8022007a1e0c0110811070649e81c0818f24f406341f9927a07e21dcc93d0c150ade49e82b6872724f41c940938022024a1dbc01108b10ec600884cc856b004415a43af927a1a6a0aac93d02a90eb6008893d0d1d0eae0088478861b24f418643a98022488a0b2c93d02c90e9e008846e81e324f4078439d80220f6a1c8c93d0f510e3649e856c809300440244389927a1e721c2c93d0f1d081e00882068703004438d437f80221d5a1bdc93d0cf50dbe008850086db24f4227401b8022006a1b5c0110e1d01d60088074831724f40c54189802206221b1c93d091d0d86008846682a300440a8419f8022067a06ec01101b90d6e008904486b324f4345435780221a0a152c01105490d56008864e86a7004438342638022098a1a8c0110bad056e49e815a865f24f4197429980220a620b7c01102dd0d1e0088464867700442a241a9802206a219cc93d0b210cb6008840e864f004426e432380220c8a036c93d00d9069600881a4864300449ad431f80220dea180c0111aad0bfe00883b685eb24f41bf42ef80222552066c01101990bb60088c7c85d3004424642578022095a16bc01126550b1e0088fc6857f004468242bb927a1e9215cc01120110aa649e86ee854f004486b42a180221362102c0110409013649e804c853b24f46e0428b80222452144c93d18a10a1e0088b5e850b004463b4279927a20ca139c01106ad09c6008838084db00444c7425d927a0e4212dc93d1209095649e890084a7004433b423f8022548a11cc0112a4d08de49e9432845f00449de422380224f9210ac0111f59082e49e88e483ff00448d141fd8022477a0fbc01123c107ce008922683e324f427f41e58022187a0efc93d1175038e00880e283af0044154410b8022042a0eac011137500c649e8030835b00444d241a38022) (q (ReplayFast.packedGroup 6 0xec2528eb92246027474e92750cce13a4172840d1d6e01ec738409d85ba4cb43ba803d86321d34744403b86ba115471f803f1d82166c1b287ed0ed23af401d842f1d1204b43ba8e9c806f13d40ec8eb4806b3aec00583a1008600d4760859b0a5211ac02f80371ce23acc1af87e30fde256404e8eb9095a3b0c17e803d034e0b6c2538e9d0e6a3af204ec2cb034d00d6760800b0742166c01b835f0fc640740438035036a06ac0218771075e12cc256809d1d6a3af43148632806f002c1ae80371be900d60d58301020600d4a7941b5836a002c1d0859b06be1f9c42d808725160e2475a41b580160e842cd835f0fd221247618ebb036a06e437683f7171649c416d8e9c837306ac043800b06ba03dc1808389088106d6761800b0742166c1af87e91056063c75d81a18d0a13ca0cfc3d3081a41d20c5c067061203b2059c063018202ca085c4c30af1037e19a90c88123420c7684049815e062c8c4403786ba00da00dc0911d92012400d80571dee3bec0488ec91de61b547238ef9001a16547728325079a3b5c1cf884b10a2204c42492971d4a067c77a87111862068477882cb0729024600d805706ba0a5c048801b1df6015c1a48ef68123006c7238efb12561fa442494f906ba015c77b8ef91f6202440d087111dea07d430084830be646ec206401b81be006c0a94037879209cc216401b83920d7406f810b00363bc47798efb0b3a017402f80371cf23b5ca33895908161b82085c3a103722e4a06fc01b1de23bcc0e4835d0082063c0d580df0e76102c0858b930bfa0a5a085cefb1d6e1b64330859d06be1fa4424882b0d1a43040da81eb1dad006e01b810b006e3fe42538eb705963bcc0e48efb0db2006c77a83a11df210b4388869118b900de0b18036848f0b4c95e86d72b09091611b8611005d08fe34981d4846f15945f04231866a0912115c3a11c7e002c40f90e9081603dc276418588ea061201cc267042900260048038831b00240c641a38012068a017c009005d01fe004807e800b0024002413b801204ea0afc00902bd007e004801e81ef002407b42158012121a0b5c00902d5081e00483b6840300241d541ff8012341a0f9c0090a1d07be004836083bf0024a5c40e58012039208fc009023d075e004833a81cf002407341d180122fda0e0c009065906a60048326834b0024191419380120b1a0bec0090ee505e60048fd682df002415f415980120ae20aac00913150546004828a8297002438c414380120a6a09cc009291104ae0048214824b00240ff411b801207ca087c0090bd9041e004863e820700240eb40ff80123022076c00914d903ae0048a9a81c3002460d40db8012299a066c00902b103260048b88816b002451c40b380120382056c0091775025e0048a8480eb0024610406780122eb2031c009154100ae0048bfc804f0024611402380122e1a009cb4d0f2a03fa008c0ed01d64dea004c00700ce00241b480670012004432c862d0046009c009820f0795004e00880670012009c32c862d0046004c0338009004e110400886590c5e0a8c0118087016615ba009c01700590046004806706d2019c00480270882004c01182611f4e004415180150cae001c1d78351035634da009c067004e1c0415184411f4e001c0338009004e098400885e30bb2004c0118017054e459c00a802d06aa258c08d8d37008607c448581df05660742009c0670012009c8b840098056018c00986570aca019c013800706a608141ab8009039a0a1c22083ed0522060c0b4898d03c1018e03185650026547415190911db60a1c06680091b19018e015800700060a8c29e82db0361012e20a8f148057012c01582a3000e0aac12380430361012e03a856500ce102c0138641012e001c1028063001202d42d68717182e4fd40ae800b007a012c962838f0be21c2c1a18a972259029640d8e88812f0d4c04b800700ea55442b2820500120a8c32b827500260a1c55682390066010c4c68ba1014a2c4c1888b46814b004c0e680670816190475883a31e4a0b0c7ae40978aca025c10b912f00122caa04bc0751772025c89482a3000e0024aab8aa9162a2c24118815d1e41025e3808067004e46d203ac007004e032484880a480cf02b4013801300ce008c2b28075108636ac06d82e90e020bec081407580ce008c009856504ae0a8c056807501b60ba418a830b069e2e6c04b800702fe009c04680870f8e13ec32c85df06b101d600380670046004c2b280ad004e018c08393a5028601d40be8be6820f041c08780670046196431792d2821f004c2b2806700460a8c17682570056229c00882e9000e196472b93f50e2a2e6a06dc68700cd02b600980db004602b42b281a51655036e05680da80cf019c00340ad800e004c01380670046186c05680c9002a53bc2a194f30aca1b6417440ad80ce008c30d80670046004c013856504ae1e041644067804e019c02280ad1bea1594087863102560024033804306ae061c0ae83330e860b8c00a8658815b0024141405180a253ba033c09500b208fc2b28138804f001c1fd8687000e018c3008125015a001c00885d90bbe018c0208657002a4e140f280270156019c8dd84e304fa0d0a092c00700c61804011938501c602ac0548659202a18bc1b492d2821706ac18f40b38166042a091c29912e60bdc12641118a86) (ReplayFast.packedGroup 6 0x31608e816b1bc502f686a82b1031203946f1408fa9e6002c17982ce80df03dc003401992fe53cc2a1851505a6002c17180190b6a040c0308333052a04fc3a18229011e134a00cc97f0a861454a7982d3001601bc01082ab0006017400c83f5030e501a037c97f114653cc01284d129de1bb40d9806f1fed02ae1498102814b01bc1a7409f813e033c0b186b3063d027e0b6816901b1027630880cc81270a7c081407f80fe070c055873e80ff001c03f8335066618041e283250f86038c0dd80a90436190c5ed90150206024c00a809986d2067a049c00b02ee00840aa879881230a3c081407f866a001c16b80d903764c84014c029020501ee7e08c0280d30ccc005400d80de0d3c2a5915100d206a4042805b141a27ec52c800d0c4e0d7421e83dd19d21ffc4328d3d00f501a6037834f245601fc06a8103244a042422e806901be08f203fc06f069e45442a59171066a06fc223807f06ba072419e800b1f620e6c33f406f80de02162b280da80f311cc3a3852704be21bc448914c80df016c239806f00f201ec309805b018a159414087ab111e24340298a6280f715941a08a6a80f3417c506406f881604c4144405b8aca0432029c1c50a6e001c0e582a7002e09e2005c565001500d685c801511f9002e005805b006a2b0c18d801d237a28aa01ac05b162603240298b8d0c221d1c005803503aa2a0c11f821f032a46641be8b8516a22df49e781091586086c18d801d02fe28aa02dcb130192014c5c6803503aa01bc5b78335047e032c02d406f9626032401a8053171a1ebc5a88ac306320d0c379800b00de08343a8406f83aa032401a8b1300a62e34065805b017a01dc49882310a3e0e5c5be405b822e1844872876a80a72c4c064803503aa0d04541823f043e22940db80530d3e001c47e872700d6147c89c4053914a2c4c56181d500160d04541821f047e032401a831b003a28ac0298119022e03a40358bdb0d123762029c1b70ed61e1c0ed81472375002e003800f00160d74037805b00a6024a037c00f17163aec48f8c4f131a003c5ba8043012a3aec005835d001e017c087951880b73aec003800f00162dd41de8ebf000e032401a805680a701245ba80551d7609bca8c815f044a005402185cf1a4a094c0bc820506723862024c00f000d00fe0078002806b01242b2815900a600d45c581d703820e4c1b48533171a10f45c2854b007e2a0a029c035171615940ac81c107de0cbc0eb40498aca075201ac56503aa15940e081d702b214cc2b2815903ae0704024838726ee0da4a80849507aa044c01a8a2a809315940eb81c106d2014c02d854b22e2012421e405b8aca075c5c281c106d22a0c5898195171a14c48da8549015e07f41908e1c80a715945c08a2b1f4a2b0a01fc195162500f614a8106807708f40814039a1e645b405390ea806f172c01c4035801e159401a8751158500d60078305001e28dc1878ad2805710f412e84468043003c3768221004600dc01082cb01e205dc02580350c8e108c01584bd126615e482d950102350086011803707a60de411086ed001e0e845c582e300423b347208091033a03b43ac8085081a0bc40d74021807600f47288e4f0042191c7e783fe807b00ec403803f06ca1fa4415803d1e163c540ce8647084613c4085802a807b00fc1b287e50e9e1fa441588491a421a34123865d0cbe142432386450c96151c0ce8cb30a7604a41cc84f080773c1c7678f111c9a1554211819d01e500de0118221001e0e847648e471df23bcc00d803f033a3534079402384421bb41ae802305cd00d672682d31e25008e11086ed0aca07da008c40d23764d7a007ceb700163b042118011006a003c6a48227010e02341ae801504060f4c08191bb0aca0a7480a8367033e07441118cae802300d4007818f1c7e002c1ae83a11d86258474e80110596008c1e7808b01ed008e1d080351c7e002c007818f007e3b042cd83650fd220ac0118eba8023003c0c7800b006a38fc01f83a11d82166c1b287e910563aec008802387ee13ca008c3a1006a38fc005800f031e3b0c4b08e9d1d82166c8918eb90cf208ac0938087007e0d943f187ef06ba0f3c07b8eb3102a130c03c80fc801f00d40078dd10082054c1e0805b00dd003e00580351c7e3b041d08ebb002e0a9c0078011002a0b2c05e81ed0aca080c0ff401186ba115405e8e3f007e3b042cd83650fd220ac76180111d1253cc4a181c702920682008c17705961d2c97b400f80160d7422a803507423b0401d800b002e0a9c04e8ebb1c7e166c01f83650fc6204c3f488491d8601ec75c87e710b6407480c87ed191e00dc248800f0f763a7400883811d1211a49fa81e2801f3aec71f859b007e0d943f187e710b6407480c81d91d6a008c171800f1451008e2cd8381014900461ae8a5f007a5232007ce3f0322065c761803f0b360d943f6877b001e1fa442487e3211e4064647834d05c63a7448d80230132155c33186ab1082027ca6b862301821b4c36786f3002217ba01bceb91d86323c71f835d006e202424b82e31d3a2dfc0298a26813b3aec71f859b007e0d943f188130fd22124761807b1d7240741ae84c3006e196c40494c108e23a7201bd02b006e128203dd1231a4213a4950403b80160d7422a82a7006a38fc01f83a11d82166c1b287e31026423c75d80151d7e))) (q (ReplayFast.packedGroup 6 0x136296804d22e1016600a8d25006a03dc2f0870100b21104026804103ca18140fc4059802a03dc3808059003a161c2bc405980b2021c0b240598bc2005429483d100b207e405f8102808b08540c58315061602d201dc383240d00662b2800380ba0e840228003007600640878dbb008a0e84012826c80bb0e8401281ee808b0e84022803b0032043c01281ef1ee90116003803b074208141ab804503e2011c108805d02d2085c068405d821e009418895150f3e002a022c3a10076009402291bb06162c6a028c33d001501161d0803d804a2ab201dc3a1004a2d1a01bc5430a2a0b4ca7940338c22040c09080c100f206541be8aed15f63eac57a4025804a040a018c0012a6d00be2bd88a2804b1594006802500321b3408780071e0e00bc09581751c1500be006802500321b340878ef6804b00940178565034900be00686cd021e3bdc2b281f2804b00bc00685c70d9a043c00085ad1d7e09141888023867e002a00cc6cd006d004e04e80a2801b00c4011809f002600640198499001a00ec49c94ef074a0efc5d0802480770064011809f006200cc006849900261b9c04488a31a3e0f5a019c031002600640198015006a1bac00387a30d7a0b12019c01300661b9c35c86bb006216948718019281a54eca9287a2806700c4011809f000e03dc0218fef1a8e094a018c0230492004a011c0070026008c00280028047001c0118015002600640818003040a0c9402a8031016e09ac04040319a3e1e8a011c013004600040198031093e4fd41c581e1276e0062018c1bd006100ce00e801300620ccc0118001041e084407a817d020900c600581770332000400c8565007604ac7d84023802600645f1953b0dce235c35c801d10fa3b543d14013803200040878759002600c42f94013a0be008c2b08013000d008e00c80230063061403a402380461d62009c759021e000410285ad270a17a405986110025008e08780010be500662b28bdf00320d04122833d00160cd4003800306ae0be403b82c1028900665ef8019067e0cdc003869f00060d5c09d80770582007200cc001048a00645728023000608141ab93850b5a015c0bc8259008604d2011cae5048a008a00cc245020604940d292250032008e0008d7880330004001805f00aa49dc2d6401180963b02006c01500a100062b28469002253cc00094ef0db61b640184001800e00040068019095207340114019802200f400c8440801b0064008803d02060a4c09e800d00060eec0d89051088a22d41f040318a8600544514001815600442348019000202ec0068007044e005a000c01108d2003402e833d007a00041198031006603742fc8369055500c60088469001a145402e82cb007a006409780310fda1dec030814e8063040c14a801108d2003428a805d066600f420580650482090c022801d0a8604fc11484d3207600c411a818309320dd412d4045802211a4006851500ba00f42058019002a0b7445182b1089a12642d18045061901960818295002211a4006851500ba0ccc01e840b0032124c00e8443002a228c22684af093100060088469001a1454a79805d0596000403283170fa218dc1194065802200f400c806180c21102000c00d002200043ac4061801a11a4008818f075a134202ec00b001a11a400894f329de14540ce82cd05a6150c02e801511461b6c030866f0f224fcc4b9824b102e29a2030c27b028901762b9857d0b6a16e42de80c70a5d00360068043000d003601e80110032034c00c801108d20174a79800b018a0b3c2a8813700fa0ee4006817080bb0b6c170800700ba13241e8403d807a11f400c8060807b006401e806180c2139c0b74061802235ba01ec28d017233b40418143024603e2008c03d00c2027c008800680c30abc003403d80ca038c01e82ef0b4601bc1a0806104320014357406180c24d7c42e80a480cb001c1b482ae80c312d401ec10308d2027c03f8295052600741148235027e07743a182f109a607a439d803d06b612fc0c1403d865608ba00ec2e302ee002a00cc019003a02bc003805d270a01049af810305ea0954149821a803b001c4bf94f3003a145400c840b02060a4c6b794ef0aca067401e8003075a06a40428207093217e491283cf13f603cc2e388a2807b159402e81af23760604aa580990345007600c897f003a0fc404f803d002a16d4081843900c20a54120813300da023a01ec01d00320fc4055803d03ce01940ad403d803200741f880ab0266011c1f6803d0666059c036404780ba010c1e88113012900f6055897f0aca007404f8047052a00f2023c97f003a00641f8809f0266117c047809b0966011a01ec03d114600941e3844901ce01cc1b983d917be12d408840bda44a040a00ec01912fe007401e9151024900f66b780af0299007600e803d003225fc04f8d6f018a454405e40c5813e53cc005808f026e0b3a01ec5fb0b7200f205ec97f013e05a4294807d0351007600c83690032027c11d4019817a040c1498295003200544bf80070dbe0174ac1827f29e6228c36d80c9018a0cfc390801d07c202941c491ba8193040c19a833d054a002c86981ed028902f600c8015000e0174352401d8016007410e40198032560c003406f867a038a00cc97f00de00642a194f311461b5c0818295052604cc047833d067e031446b910b0179) (q (ReplayFast.packedGroup 6 0xc4402d81ad000e46ec8798065011a021c008400d80160124002800b00120004001800f001a001c3ac808d010e0c0c07d91bb21e60194008c0430e59003e004800300b60c3c00e40098aca001401080090016000400180110d9a001c007830706220074043801306820cdc53991bb02fe01d2009c01d00de01b453e4011800a0084004800b0002000c0088007001e021c00687590606004c1a08337150e00dc03890f280272a8c0368bae801b0014003808d0006003406b80290b1601e40fd4011800a0084004800b0006001c00e800f06060c3c0088a7106822792008c009000a003440b858b147900262b2800b00060044009800700120852009c011000a00840058003002a001c10a800f010e0c0c00980d700da019a009c00500c6003400940158022002c0018085000e0074187800e8027018c40b809680231c2c002800b000618440088007010e3c2400b80150d0a004a00bc00302c646a419a806d028a05ec020401580160014003808d0042000c0fd807900522a72008c0050c2200040018017003a16b400a80590021005e0028611001600040018007003a003c02985ad002a012a009cf151d82005403f400b804a00162b2800480130c440074005801200140018007001e2d1c1888aac801300140048003009a001c2c58817001e2acc1818b1e800b0024001800b00060d4c03b8055000a001c137832506ae004c03d86ed006205da009c0150d3e1e8c11b4009802600243858003000e003c050804f010e46ec0bf806d0066050403981fa80270024001800b8032009c087811f165e0c4475f40098e16000c004800b00ee035c01a81fb000e00a4039809100bd002e004804d0006205c00390fb001d002600181ef06a601dc01a800700fa073c16c8b14800715940018025000e0024030808700261c0400a803901ee002c8dd806a8017027c0054013800200940038023001e00ac00b87170b5a014400980210101005e10a8759002e1b6c1348f10802f00ec10a400980060094003800f002e002400a800d01ee052c017801f003600b2004c01d004a001c00780010e2e16b4015803d0c22008c004403d82724fd4022400984264fd40cd400380061c0400a800701ee002401e8061007e043c089805700360994220403f80ba001c00a804d006a1214692806902f208141f08277012500f60038009071600fc00b82a7009a015c02383b31de5000e0038aad010600ac0018b4716560884007830b163600f48dd4083955a001c506803f06120c5458d8817168d0036366804d001902060758a9f153a184403fc6db1e21002e005844080fb01541628005172500ce08182cb006500de165803680f70b2c03d40798f7a040a03ac2cb0705002e0b2800a80e70cc4081407185960b7a037c2cb0e2501b61b1810280d7501c00540658596085a030c1570015017e165854c80bb040c3bb800a80a70b2c296404f85960572021c1010205010616582c0807b0b84005403b8a123bca01cc155009a05f2019c1ab010e173c021813703ba00ec3968199075e154c1c280ba80630d5c102804303e2081407b8015021e05e470c8d25047100ae5e8800a803b15940188a790056085400e826900661d1c01c803d067a014c026800b15f6205c90a8ad311121f4c9048040807b00e42b2803114f200f4020c33515bd00f63ac8565155a040c0158001042a0074134803114f20484019874704120c6427c805d111e5414435865115ea0e1c03840398aca040c0158215003a09a40188a79024200cc3a38209066a2b7c69a834500721d6402e95052a66054457a86270ca2160c43386cf265100e62b2803114f2030c576833515be00ac1b48103042a007413483a104121b3419e8053009a002c57d88170c762b4c194881d055a0bac7a1855f1e7500ce2b2801d160100c62b2812100422ab2015c5650079009e00c81ce803b0d042b0812114f200745564021800e009c01080c11bb200ac010806b003a030410f81d300fe01049c28285015200c45df8c0d068a06dc077857502e6086a018c0c1022e1dbc437800103a634f4081862106fd00ae03580c10042045c3b58787003a000410f81d301fe03bc02f8dd901c601fc0209385015a4514081851f06fe1ce48fb4021803a009406080270056063403f8021004e00ac0c6807f003a064c06086111bc500ae00e8027032605bc0608001043e0544015846d0c221d1c0ca8c0722ee16b428f8701002a0804223809f216d00ae0db801d004e05bc03580250182087c0e980ff01de04543b58787228a076c28f81df028e0da4809844705ae00aa013c027063200c40814027804a00bc00e80c10002087c0e98027020618f402785e900662c02017c3cf0179009e056807f00430ccc01380010016008403a8685042a17a400a8de4804301342f48214803b00bc01280c103a6001c19b833f00720074010906f214100e619f800b013e010c0b08199240e00dc67f402f804a000400a8007001e030403085e90e4a1a7c19b833f005e432405891c300ca00e4068406583a6242c64a80a4805f0054a77802f0eb1018600381d300020104081820b06fd017e06081d303be1934070403780160004879817f04c60e0c0538321006d017619e822d001501660b682f9000d013600380150e020f3c07b8059009a022c00e404d809a021c1c485cf0881) (ReplayFast.packedGroup 0 0xb001a0124002800b001200040018313060e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36636 : (runProg 6 (evenMask 217) (s36636,get4 s36636 0) p36636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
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
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h82 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3683,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z4936 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,(R Z5824 u48 48),Z1918,Z1918⟩,⟨(R u113 Z2744 113),Z6992,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z167,Z3862,Z167,Z167⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),Z5100,(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R Z2056 u48 48),(R Z6164 u118 118),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2969,(R (R Z7185 u18 18) u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z340 79),(R Z4292 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1393 u95 95),(R (R Z5309 u48 48) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2326,Z6547,Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4714 u48 48),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1787,(R Z5573 u48 48),Z1787,Z1787⟩,⟨(R u113 Z2532 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R (R Z7678 u92 92) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4969,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1935,(R Z5869 u48 48),Z1935,Z1935⟩,⟨Z2806,Z7015,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3980,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5190,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2135,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2135,Z2135⟩,⟨Z3004,(R (R Z7218 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u88 Z385 88),(R Z4408 u48 48),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1478 94),(R Z5353 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2356,(R Z6596 u118 118),Z2356,Z2356⟩,⟨(R u94 Z3210 94),(R Z7342 u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z584,(R (R Z4768 u84 84) u86 86),Z584,Z584⟩,⟨Z1818,(R Z5639 u48 48),Z1818,Z1818⟩,⟨(R u113 Z2570 113),(R Z6825 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3512,(R Z7743 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,(R Z4998 u48 48),Z960,Z960⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6004 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2859,(R (R Z7043 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z261,(R Z4054 u84 84),Z261,Z261⟩,⟨Z1282,(R Z5226 u84 84),Z1282,Z1282⟩,⟨(R (R u106 Z2188 106) u108 108),Z6255,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3056 127),(R (R (R (R Z7236 u18 18) u82 82) u92 92) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4502,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5406 u86 86),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u106 Z2387 106),(R (R Z6648 u104 104) u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3260 127),Z7622,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4845 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,Z5753,Z1834,Z1834⟩,⟨Z2645,(R (R Z6876 u108 108) u118 118),Z2645,Z2645⟩,⟨Z3563,(R (R Z7777 u104 104) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,Z5045,Z1031,Z1031⟩,⟨Z2029,(R Z6096 u118 118),Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z7115 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u86 86),Z4140,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 Z1333 94),(R Z5256 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2240 u108 108),Z6428,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3096,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3096,Z3096⟩⟩,⟨⟨Z497,Z4620,Z497,Z497⟩,⟨(R Z1734 u42 42),(R Z5499 u48 48),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z6695 u118 118),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3357,(R (R Z7660 u92 92) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z696 u30 30),(R Z4917 u48 48),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1885,(R Z5785 u48 48),Z1885,Z1885⟩,⟨Z2687,(R (R Z6914 u18 18) u82 82),Z2687,Z2687⟩,⟨Z3620,(R (R Z7826 u104 104) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z738 15),(R Z4943 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1923,(R Z5832 u48 48),Z1923,Z1923⟩,⟨Z2757,(R Z6996 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z178,Z3873,Z178,Z178⟩,⟨(R Z1153 u24 24),Z5136,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z6176 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2986 u42 42),(R (R (R Z7190 u18 18) u82 82) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4312 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1402,(R Z5317 u86 86),Z1402,Z1402⟩,⟨Z2330,Z6555,Z2330,Z2330⟩,⟨Z3175,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),(R Z4719 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1797,(R Z5581 u48 48),Z1797,Z1797⟩,⟨(R u113 Z2536 113),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,(R (R Z7683 u92 92) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4974,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1939,Z5878,Z1939,Z1939⟩,⟨(R u63 Z2815 63),(R Z7021 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5198 u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2170 106),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3008 106),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4420,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1482 94),(R Z5377 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6611 u108 108),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u63 Z3234 63),(R Z7433 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z590,(R Z4775 u84 84),Z590,Z590⟩,⟨Z1822,(R Z5648 u48 48),Z1822,Z1822⟩,⟨(R u49 Z2597 49),Z6839,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,(R (R Z7749 u104 104) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z5015,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z6012 u108 108),Z1977,Z1977⟩,⟨Z2873,(R (R Z7047 u18 18) u82 82),Z2873,Z2873⟩⟩,⟨⟨Z270,Z4074,Z270,Z270⟩,⟨Z1287,(R Z5235 u84 84),Z1287,Z1287⟩,⟨Z2193,Z6283,Z2193,Z2193⟩,⟨(R u127 Z3063 127),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,Z4510,Z471,Z471⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5414 u48 48) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u106 Z2391 106),Z6659,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3269 63),(R (R Z7645 u92 92) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4874,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1838,Z5760,Z1838,Z1838⟩,⟨Z2666,(R Z6889 u92 92),Z2666,Z2666⟩,⟨Z3574,(R (R Z7798 u104 104) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,(R Z5052 u48 48),Z1063,Z1063⟩,⟨Z2036,Z6108,Z2036,Z2036⟩,⟨(R u113 Z2940 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4184,Z300,Z300⟩,⟨Z1355,(R Z5275 u84 84),Z1355,Z1355⟩,⟨Z2252,(R Z6455 u92 92),Z2252,Z2252⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z7267 u18 18) u82 82) u108 108),(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u106 Z501 106),Z4648,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u106 Z1749 106),Z5511,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2510 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R Z7664 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4921 u84 84) u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1894,Z5793,Z1894,Z1894⟩,⟨(R Z2696 u84 84),Z6929,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3637,(R (R Z7832 u104 104) u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z748 79),Z4952,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1927,(R Z5853 u48 48),Z1927,Z1927⟩,⟨Z2768,Z7001,Z2768,Z2768⟩⟩,⟨⟨(R Z188 u84 84),Z3878,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1159 88),Z5160,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),(R (R (R Z6188 u18 18) u82 82) u92 92),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2991 u42 42),(R (R Z7196 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z364,Z4370,Z364,Z364⟩,⟨Z1409,(R Z5331 u86 86),Z1409,Z1409⟩,⟨Z2340,(R Z6564 u118 118),Z2340,Z2340⟩,⟨Z3194,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z569,Z4737,Z569,Z569⟩,⟨Z1808,(R Z5594 u48 48),Z1808,Z1808⟩,⟨Z2541,(R (R Z6763 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3460,(R (R Z7687 u92 92) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,Z4981,Z922,Z922⟩,⟨Z1943,(R (R Z5963 u18 18) u82 82),Z1943,Z1943⟩,⟨(R u127 Z2840 127),(R Z7030 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,(R (R Z5206 u84 84) u86 86),Z1260,Z1260⟩,⟨(R u106 Z2180 106),(R (R Z6224 u18 18) u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3018,(R (R (R Z7228 u18 18) u82 82) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R Z4454 u48 48),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1499 u95 95),(R Z5381 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2377,(R Z6623 u118 118),Z2377,Z2377⟩,⟨(R u63 Z3240 63),(R (R Z7576 u92 92) u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4795 u48 48) u86 86),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1826,Z5663,Z1826,Z1826⟩,⟨(R u113 Z2622 113),(R Z6846 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3538,(R Z7753 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z5020,Z979,Z979⟩,⟨Z2002,Z6052,Z2002,Z2002⟩,⟨(R Z2883 u24 24),(R (R Z7052 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z275,Z4098,Z275,Z275⟩,⟨Z1298,(R Z5241 u84 84),Z1298,Z1298⟩,⟨Z2214,Z6300,Z2214,Z2214⟩,⟨Z3080,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R Z484 u42 42),(R Z4576 u48 48),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5427 u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2401,(R Z6668 u118 118),Z2401,Z2401⟩,⟨Z3321,(R Z7649 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z669,(R Z4894 u48 48),Z669,Z669⟩,⟨Z1860,Z5765,Z1860,Z1860⟩,⟨Z2671,(R (R (R Z6905 u18 18) u82 82) u92 92),Z2671,Z2671⟩,⟨Z3586,(R (R Z7810 u108 108) u118 118),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z155,Z3832,Z155,Z155⟩,⟨(R Z1070 u86 86),Z5056,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2043,Z6140,Z2043,Z2043⟩,⟨(R u113 Z2952 113),(R (R (R Z7176 u18 18) u82 82) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4216 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1381,(R Z5283 u84 84),Z1381,Z1381⟩,⟨(R Z2266 u42 42),(R (R Z6468 u92 92) u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3127 63),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z506,Z4684,Z506,Z506⟩,⟨(R u106 Z1755 106),Z5542,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2524 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R (R (R Z7668 u92 92) u104 104) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z715,(R Z4925 u84 84),Z715,Z715⟩,⟨Z1901,Z5805,Z1901,Z1901⟩,⟨Z2700,(R Z6973 u92 92),Z2700,Z2700⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z4963,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1931,(R Z5859 u48 48),Z1931,Z1931⟩,⟨Z2776,Z7010,Z2776,Z2776⟩⟩,⟨⟨(R Z192 u84 84),Z3882,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1167,(R Z5183 u48 48),Z1167,Z1167⟩,⟨(R u106 Z2116 106),(R (R Z6200 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2997 106),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z377 u24 24),Z4400,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1447,(R Z5346 u86 86),Z1447,Z1447⟩,⟨Z2344,(R Z6583 u108 108),Z2344,Z2344⟩,⟨(R Z3201 u30 30),Z7326,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z579,Z4750,Z579,Z579⟩,⟨Z1813,Z5615,Z1813,Z1813⟩,⟨(R u49 Z2546 49),(R Z6820 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,Z7738,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z937,Z4988,Z937,Z937⟩,⟨Z1959,Z5995,Z1959,Z1959⟩,⟨(R u127 Z2849 127),(R (R Z7037 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4036 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1268,(R (R Z5218 u48 48) u84 84),Z1268,Z1268⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6231 u18 18) u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3045 127),(R (R (R Z7232 u18 18) u82 82) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4466,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1533 94),(R Z5388 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2382,(R (R Z6635 u104 104) u108 108),Z2382,Z2382⟩,⟨(R u127 Z3254 127),Z7591,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4821,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1830,(R Z5694 u48 48),Z1830,Z1830⟩,⟨(R u113 Z2633 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R Z7764 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z5032 u48 48),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),(R Z6083 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),Z7098,(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z288,Z4116,Z288,Z288⟩,⟨(R Z1311 u30 30),(R Z5246 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2235,Z6412,Z2235,Z2235⟩,⟨Z3087,(R (R Z7259 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z489 106),(R Z4606 u48 48),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5477 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6679 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3347,(R Z7656 u92 92),Z3347,Z3347⟩⟩,⟨⟨Z689,Z4901,Z689,Z689⟩,⟨(R (R Z1869 u104 104) u108 108),Z5778,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2679,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2679,Z2679⟩,⟨Z3594,(R (R Z7821 u104 104) u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1075,(R (R Z5069 u48 48) u84 84),Z1075,Z1075⟩,⟨(R Z2052 u48 48),(R Z6151 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u113 Z2958 113),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4258 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5301 u84 84),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2317,(R (R Z6488 u92 92) u118 118),Z2317,Z2317⟩,⟨(R u127 Z3152 127),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4696 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z5550,Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R (R Z7672 u92 92) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z726 15),(R Z4931 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R Z5812 u48 48),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z6978 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z734 15),(R Z4938 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1919,Z5825,Z1919,Z1919⟩,⟨(R u113 Z2745 113),Z6993,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z172,Z3863,Z172,Z172⟩,⟨Z1129,(R Z5111 u48 48),Z1129,Z1129⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨Z2976,(R (R (R Z7186 u18 18) u82 82) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4298 u48 48) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1396,(R Z5310 u84 84),Z1396,Z1396⟩,⟨Z2327,Z6548,Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4716 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1788,Z5576,Z1788,Z1788⟩,⟨(R u113 Z2533 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3439,(R (R Z7679 u92 92) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4970,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1936,(R Z5870 u48 48),Z1936,Z1936⟩,⟨(R u63 Z2808 63),(R (R Z7017 u104 104) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3988 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5192,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2167 106),(R (R Z6211 u18 18) u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3005 106),(R (R Z7219 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4410,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1479 94),(R (R Z5359 u48 48) u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2357,Z6600,Z2357,Z2357⟩,⟨(R u94 Z3213 94),(R Z7375 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z585,(R Z4770 u84 84),Z585,Z585⟩,⟨Z1819,Z5640,Z1819,Z1819⟩,⟨(R u113 Z2575 113),(R Z6826 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,Z7744,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,Z4999,Z961,Z961⟩,⟨(R (R Z1974 u104 104) u118 118),Z6007,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2862,(R (R Z7044 u18 18) u82 82),Z2862,Z2862⟩⟩,⟨⟨Z262,Z4066,Z262,Z262⟩,⟨Z1283,(R (R Z5231 u48 48) u84 84),Z1283,Z1283⟩,⟨Z2189,Z6256,Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R (R (R Z7237 u18 18) u82 82) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4504,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5408 u48 48) u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2388,(R Z6652 u104 104),Z2388,Z2388⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7630 u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4864 u48 48),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1835,(R Z5757 u48 48),Z1835,Z1835⟩,⟨Z2647,Z6880,Z2647,Z2647⟩,⟨Z3564,(R Z7779 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1046,(R Z5047 u48 48),Z1046,Z1046⟩,⟨Z2031,Z6100,Z2031,Z2031⟩,⟨(R u49 Z2921 49),(R (R Z7116 u92 92) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u86 86),Z4156,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5268 u84 84),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2241,(R Z6432 u108 108),Z2241,Z2241⟩,⟨Z3099,(R (R Z7264 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z498 106),(R Z4634 u48 48),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1735,(R Z5503 u48 48),Z1735,Z1735⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6696 u118 118),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3359,(R Z7661 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z697 u30 30),Z4918,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1886,Z5787,Z1886,Z1886⟩,⟨Z2690,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2690,Z2690⟩,⟨Z3632,(R (R Z7828 u104 104) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z739 15),(R Z4946 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1924,(R Z5833 u48 48),Z1924,Z1924⟩,⟨Z2764,Z6997,Z2764,Z2764⟩⟩,⟨⟨Z180,Z3874,Z180,Z180⟩,⟨(R Z1154 u24 24),Z5151,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z6183 u18 18) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2988 u42 42),(R (R Z7192 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z349,Z4316,Z349,Z349⟩,⟨Z1403,(R (R Z5323 u48 48) u86 86),Z1403,Z1403⟩,⟨Z2331,Z6556,Z2331,Z2331⟩,⟨Z3177,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),(R Z4720 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1798,(R Z5582 u48 48),Z1798,Z1798⟩,⟨(R u113 Z2537 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R Z7684 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4975 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1940,Z5918,Z1940,Z1940⟩,⟨(R u63 Z2826 63),(R Z7025 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4002,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z5199 u84 84) u86 86),Z1235,Z1235⟩,⟨(R u106 Z2171 106),(R (R Z6219 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3010 106),(R (R Z7224 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4422,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1483 94),(R (R Z5378 u48 48) u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6612 u108 108),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u63 Z3235 63),Z7444,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z593,(R (R Z4780 u48 48) u84 84),Z593,Z593⟩,⟨Z1823,(R Z5649 u48 48),Z1823,Z1823⟩,⟨(R u49 Z2598 49),(R Z6841 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,(R Z7750 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R Z5017 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1978,Z6019,Z1978,Z1978⟩,⟨Z2876,(R (R (R Z7048 u18 18) u82 82) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z271,Z4081,Z271,Z271⟩,⟨Z1288,(R Z5237 u84 84),Z1288,Z1288⟩,⟨Z2197,(R Z6287 u118 118),Z2197,Z2197⟩,⟨Z3068,(R (R Z7251 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R Z481 u42 42),Z4512,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1659,(R Z5415 u86 86),Z1659,Z1659⟩,⟨(R u106 Z2392 106),Z6660,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3317,(R Z7646 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R Z4879 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1847,Z5762,Z1847,Z1847⟩,⟨Z2667,(R (R Z6901 u18 18) u82 82),Z2667,Z2667⟩,⟨Z3575,(R Z7800 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z1064,(R Z5053 u48 48),Z1064,Z1064⟩,⟨Z2037,(R Z6124 u92 92),Z2037,Z2037⟩,⟨(R u113 Z2943 113),(R (R Z7165 u108 108) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4190 u84 84) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1362,(R Z5276 u84 84),Z1362,Z1362⟩,⟨Z2262,(R Z6460 u92 92),Z2262,Z2262⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R Z7269 u18 18) u82 82),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u106 Z503 106),Z4676,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1750,Z5515,Z1750,Z1750⟩,⟨(R u49 Z2511 49),Z6715,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3393,(R (R Z7665 u92 92) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z706,(R Z4922 u84 84),Z706,Z706⟩,⟨Z1896,Z5794,Z1896,Z1896⟩,⟨(R Z2697 u84 84),(R Z6959 u92 92),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3639,(R Z7852 u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4953,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1928,Z5855,Z1928,Z1928⟩,⟨Z2769,(R Z7002 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z189,Z3879,Z189,Z189⟩,⟨(R u88 Z1161 88),(R Z5161 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2112 106),(R (R Z6195 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2992,(R (R (R Z7197 u18 18) u82 82) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z366,Z4374,Z366,Z366⟩,⟨Z1410,(R (R Z5336 u48 48) u86 86),Z1410,Z1410⟩,⟨Z2341,(R Z6576 u104 104),Z2341,Z2341⟩,⟨Z3198,(R (R Z7291 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z574,Z4741,Z574,Z574⟩,⟨Z1809,Z5608,Z1809,Z1809⟩,⟨(R u49 Z2542 49),(R Z6781 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,Z7733,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨Z924,Z4982,Z924,Z924⟩,⟨Z1944,(R (R Z5964 u18 18) u82 82),Z1944,Z1944⟩,⟨(R u127 Z2841 127),(R Z7032 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4033 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,(R (R Z5207 u84 84) u86 86),Z1262,Z1262⟩,⟨(R u106 Z2181 106),(R (R (R Z6225 u18 18) u82 82) u118 118),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3024 63),(R (R (R Z7229 u18 18) u82 82) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4456 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5384 u86 86),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u106 Z2379 106),(R Z6624 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3242 63),(R Z7577 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4797 u86 86),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1827,(R Z5668 u48 48),Z1827,Z1827⟩,⟨(R u113 Z2623 113),(R Z6849 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3539,(R Z7757 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R Z5025 u48 48),Z980,Z980⟩,⟨Z2015,Z6063,Z2015,Z2015⟩,⟨(R Z2884 u24 24),(R Z7056 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z277,Z4100,Z277,Z277⟩,⟨Z1304,(R (R Z5243 u48 48) u84 84),Z1304,Z1304⟩,⟨Z2215,Z6328,Z2215,Z2215⟩,⟨Z3083,(R (R Z7256 u18 18) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R Z485 u42 42),Z4592,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5439 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6672,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R (R Z7650 u92 92) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4898 u48 48),Z671,Z671⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5775 u48 48),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2672,(R (R Z6907 u18 18) u82 82),Z2672,Z2672⟩,⟨Z3589,(R Z7813 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3842,Z158,Z158⟩,⟨(R Z1071 u86 86),(R Z5060 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2046,(R Z6144 u104 104),Z2046,Z2046⟩,⟨(R u113 Z2953 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4232 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1382,(R Z5284 u84 84),Z1382,Z1382⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6472 u92 92),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u63 Z3128 63),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4688,Z512,Z512⟩,⟨(R u106 Z1756 106),Z5545,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2525 113),Z6744,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R (R Z7669 u92 92) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u94 Z716 94),(R Z4927 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1905,(R Z5807 u48 48),Z1905,Z1905⟩,⟨(R u49 Z2701 49),(R Z6974 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4964,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1932,(R Z5863 u48 48),Z1932,Z1932⟩,⟨Z2777,(R Z7011 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R Z193 u84 84),Z3885,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1168,(R Z5187 u48 48),Z1168,Z1168⟩,⟨(R u106 Z2119 106),(R (R Z6203 u18 18) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3001 106),(R (R Z7201 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z378 u24 24),Z4401,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1468 u30 30),(R (R Z5348 u48 48) u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2345,(R Z6584 u108 108),Z2345,Z2345⟩,⟨(R Z3202 u30 30),(R Z7333 u92 92),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z580,(R Z4751 u84 84),Z580,Z580⟩,⟨Z1814,(R Z5621 u48 48),Z1814,Z1814⟩,⟨(R u49 Z2547 49),(R Z6821 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7739 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3743,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,Z4989,Z938,Z938⟩,⟨Z1968,Z5996,Z1968,Z1968⟩,⟨(R u127 Z2850 127),(R (R Z7038 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z4040,Z244,Z244⟩,⟨Z1271,(R Z5220 u84 84),Z1271,Z1271⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6232 u18 18) u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3049 127),(R (R (R (R Z7233 u18 18) u82 82) u92 92) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4484,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1536 94),(R (R Z5393 u48 48) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2383,(R (R Z6636 u104 104) u108 108),Z2383,Z2383⟩,⟨(R u127 Z3255 127),(R Z7595 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4822 u48 48),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1831,(R Z5702 u48 48),Z1831,Z1831⟩,⟨(R u113 Z2634 113),(R Z6866 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z7768 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z995 u24 24),Z5033,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2025 u104 104),(R Z6084 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z7101,Z2912,Z2912⟩⟩,⟨⟨Z291,Z4134,Z291,Z291⟩,⟨(R u94 Z1320 94),(R Z5248 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2236 u108 108),Z6416,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3091,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z492 106),(R Z4607 u48 48),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5479,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6680 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R Z7657 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z692 u30 30),Z4903,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5779 u48 48),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2681,(R (R Z6911 u18 18) u82 82),Z2681,Z2681⟩,⟨Z3595,(R (R Z7823 u104 104) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,⟨Z1086,(R Z5071 u84 84),Z1086,Z1086⟩,⟨Z2053,(R Z6152 u108 108),Z2053,Z2053⟩,⟨Z2961,(R (R Z7182 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),(R Z4266 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5303 u48 48) u84 84),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2318,Z6535,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4700,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1770,(R Z5555 u48 48),Z1770,Z1770⟩,⟨(R u113 Z2529 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R Z7675 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4933 u48 48) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,(R Z5813 u48 48),Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R Z6979 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R Z4939 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,Z5826,Z1920,Z1920⟩,⟨(R Z2750 u118 118),(R Z6994 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z174,Z3866,Z174,Z174⟩,⟨Z1141,Z5124,Z1141,Z1141⟩,⟨Z2096,(R (R Z6172 u18 18) u82 82),Z2096,Z2096⟩,⟨Z2978,(R (R Z7187 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4300 u48 48) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1397,(R Z5311 u84 84),Z1397,Z1397⟩,⟨Z2328,(R Z6551 u108 108),Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4717 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1789,(R Z5577 u48 48),Z1789,Z1789⟩,⟨(R u113 Z2534 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R (R (R Z7680 u92 92) u108 108) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4971,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1937,(R Z5871 u48 48),Z1937,Z1937⟩,⟨(R u63 Z2811 63),(R Z7018 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3994,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1218 88),(R (R Z5194 u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2168 106),(R (R Z6212 u18 18) u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3006,(R (R (R Z7220 u18 18) u82 82) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4412,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u94 Z1480 94),(R Z5373 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2358,(R Z6604 u104 104),Z2358,Z2358⟩,⟨(R u94 Z3222 94),(R Z7425 u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z586,(R Z4771 u84 84),Z586,Z586⟩,⟨Z1820,(R Z5643 u48 48),Z1820,Z1820⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6827 u92 92) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3521,(R Z7746 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),Z5000,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1975 u118 118),Z6008,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2865,(R (R Z7045 u18 18) u82 82),Z2865,Z2865⟩⟩,⟨⟨Z263,Z4068,Z263,Z263⟩,⟨Z1285,(R Z5232 u84 84),Z1285,Z1285⟩,⟨Z2191,Z6264,Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,Z4506,Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5412 u48 48) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2389,(R Z6655 u108 108),Z2389,Z2389⟩,⟨(R u63 Z3265 63),(R Z7643 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4867,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1836,Z5758,Z1836,Z1836⟩,⟨Z2664,(R Z6883 u118 118),Z2664,Z2664⟩,⟨Z3566,(R Z7785 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1048,Z5049,Z1048,Z1048⟩,⟨Z2033,(R (R Z6103 u18 18) u82 82),Z2033,Z2033⟩,⟨(R u49 Z2930 49),(R Z7150 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z298 u86 86),Z4168,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1341,(R (R Z5273 u48 48) u84 84),Z1341,Z1341⟩,⟨Z2250,(R Z6444 u118 118),Z2250,Z2250⟩,⟨(R (R Z3118 u108 108) u128 128),(R (R (R Z7265 u18 18) u82 82) u104 104),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z499,(R Z4636 u48 48),Z499,Z499⟩,⟨(R Z1736 u42 42),(R Z5504 u48 48),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R Z6703 u118 118),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3372,(R (R Z7662 u92 92) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z702,Z4919,Z702,Z702⟩,⟨Z1892,Z5791,Z1892,Z1892⟩,⟨Z2694,(R (R Z6916 u18 18) u82 82),Z2694,Z2694⟩,⟨Z3633,(R (R Z7830 u104 104) u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R (R Z4948 u48 48) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1925,(R Z5834 u48 48),Z1925,Z1925⟩,⟨Z2766,(R Z6999 u118 118),Z2766,Z2766⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨(R u88 Z1156 88),(R Z5153 u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),(R (R Z6184 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2989 u42 42),(R (R Z7193 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z353,(R Z4354 u48 48),Z353,Z353⟩,⟨Z1404,(R Z5327 u86 86),Z1404,Z1404⟩,⟨Z2338,Z6559,Z2338,Z2338⟩,⟨Z3182,(R (R Z7287 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z562,Z4732,Z562,Z562⟩,⟨Z1799,(R Z5583 u48 48),Z1799,Z1799⟩,⟨(R u113 Z2539 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3456,(R (R Z7685 u92 92) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4976,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,Z5959,Z1941,Z1941⟩,⟨(R u127 Z2834 127),(R Z7028 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4016,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1236,Z1236⟩,⟨(R u106 Z2172 106),(R (R Z6220 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3011 106),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4448,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R Z5379 u86 86),Z1490,Z1490⟩,⟨(R Z2372 u48 48),Z6615,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3238 63),(R Z7568 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4782 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1824,Z5650,Z1824,Z1824⟩,⟨(R u49 Z2610 49),(R Z6843 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3534,(R Z7751 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z969,Z5018,Z969,Z969⟩,⟨Z1983,(R (R Z6035 u18 18) u82 82),Z1983,Z1983⟩,⟨(R Z2881 u24 24),(R (R Z7050 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z272,Z4086,Z272,Z272⟩,⟨Z1291,(R Z5238 u84 84),Z1291,Z1291⟩,⟨Z2198,(R Z6288 u118 118),Z2198,Z2198⟩,⟨Z3071,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z482 u42 42),Z4560,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u106 Z2393 106),Z6663,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3318,(R (R Z7647 u92 92) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),Z4881,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1848,Z5763,Z1848,Z1848⟩,⟨Z2668,(R (R Z6902 u18 18) u82 82),Z2668,Z2668⟩,⟨Z3577,(R (R Z7801 u104 104) u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z147,Z3830,Z147,Z147⟩,⟨Z1065,Z5054,Z1065,Z1065⟩,⟨Z2040,Z6132,Z2040,Z2040⟩,⟨(R u113 Z2946 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4202 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R (R Z5281 u48 48) u84 84),Z1364,Z1364⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6464 u92 92),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z7270 u18 18) u82 82) u118 118),(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4678 u48 48),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u106 Z1752 106),(R Z5517 u48 48),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2515 49),(R Z6719 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z7666 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u94 Z707 94),(R Z4923 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1899,Z5802,Z1899,Z1899⟩,⟨(R Z2698 u84 84),Z6962,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4956,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1929,(R Z5857 u48 48),Z1929,Z1929⟩,⟨Z2773,(R Z7007 u118 118),Z2773,Z2773⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1162 88),(R Z5168 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),(R (R Z6196 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2994 106),(R (R Z7198 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z374 u24 24),Z4384,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1414,(R Z5342 u86 86),Z1414,Z1414⟩,⟨Z2342,Z6579,Z2342,Z2342⟩,⟨(R Z3199 u30 30),(R (R (R Z7292 u18 18) u82 82) u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z575,(R Z4747 u48 48),Z575,Z575⟩,⟨Z1810,Z5611,Z1810,Z1810⟩,⟨(R u49 Z2543 49),(R Z6816 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,(R Z7734 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z925,Z4985,Z925,Z925⟩,⟨Z1955,Z5968,Z1955,Z1955⟩,⟨(R u127 Z2846 127),Z7035,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4034 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,(R Z5209 u84 84),Z1264,Z1264⟩,⟨(R u106 Z2182 106),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3025 63),(R (R (R Z7230 u18 18) u82 82) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4458,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z5386 u48 48) u86 86),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u106 Z2380 106),Z6628,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),Z7588,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,(R Z4809 u48 48),Z618,Z618⟩,⟨Z1828,(R Z5676 u48 48),Z1828,Z1828⟩,⟨(R u113 Z2624 113),(R Z6851 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,(R Z7760 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,Z5026,Z990,Z990⟩,⟨Z2016,(R Z6076 u104 104),Z2016,Z2016⟩,⟨(R Z2885 u24 24),(R Z7070 u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z282,(R Z4106 u48 48),Z282,Z282⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z5244 u84 84),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2229,(R Z6332 u108 108),Z2229,Z2229⟩,⟨Z3085,(R (R Z7257 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z486,Z4600,Z486,Z486⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5464,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6675 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R (R Z7653 u92 92) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z676,(R Z4899 u48 48),Z676,Z676⟩,⟨(R (R Z1866 u104 104) u108 108),Z5776,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2673,(R (R Z6908 u18 18) u82 82),Z2673,Z2673⟩,⟨Z3591,(R Z7815 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨(R Z1072 u86 86),(R Z5063 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2049,Z6147,Z2049,Z2049⟩,⟨(R u113 Z2955 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4238 u48 48) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1383,(R (R Z5288 u48 48) u84 84),Z1383,Z1383⟩,⟨Z2295,(R (R Z6476 u92 92) u108 108),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4692,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u106 Z1758 106),(R Z5547 u48 48),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2526 113),(R Z6746 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3413,(R (R Z7670 u92 92) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u94 Z717 94),(R Z4928 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1906,Z5809,Z1906,Z1906⟩,⟨(R u49 Z2706 49),(R (R Z6975 u92 92) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4966,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1933,(R Z5864 u48 48),Z1933,Z1933⟩,⟨Z2778,Z7012,Z2778,Z2778⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1171,(R Z5188 u48 48),Z1171,Z1171⟩,⟨Z2121,(R (R Z6204 u18 18) u82 82),Z2121,Z2121⟩,⟨Z3002,(R (R (R Z7215 u18 18) u82 82) u92 92),Z3002,Z3002⟩⟩,⟨⟨(R Z379 u24 24),Z4404,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1470 u30 30),(R Z5350 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2347,Z6587,Z2347,Z2347⟩,⟨(R Z3203 u30 30),(R Z7334 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z581,(R Z4764 u48 48),Z581,Z581⟩,⟨Z1815,Z5623,Z1815,Z1815⟩,⟨(R u49 Z2549 49),(R (R Z6822 u92 92) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3508,(R Z7741 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z4990,Z940,Z940⟩,⟨(R (R Z1971 u104 104) u118 118),Z5999,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R (R Z7040 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z4048,Z247,Z247⟩,⟨Z1273,(R Z5222 u84 84),Z1273,Z1273⟩,⟨(R (R u106 Z2186 106) u108 108),Z6236,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3050 127),(R (R (R Z7234 u18 18) u82 82) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4498 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z5403 u86 86),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u106 Z2385 106),(R Z6640 u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3257 127),Z7597,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4834 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1832,(R Z5703 u48 48),Z1832,Z1832⟩,⟨(R u113 Z2635 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,(R Z7774 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5034,Z1023,Z1023⟩,⟨(R Z2027 u104 104),Z6087,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2914 49),(R Z7108 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4136,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1321 94),(R Z5249 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2237 u108 108),Z6420,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3093,(R (R Z7261 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z495 106),(R Z4608 u48 48),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1712,(R Z5484 u48 48),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6684 u108 108) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R (R Z7658 u92 92) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z694 u30 30),(R Z4904 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1871,(R Z5783 u48 48),Z1871,Z1871⟩,⟨Z2684,(R (R (R Z6912 u18 18) u82 82) u108 108),Z2684,Z2684⟩,⟨Z3596,(R (R Z7824 u104 104) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R Z5072 u84 84),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨(R Z2054 u48 48),Z6156,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2965,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),(R Z4280 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5307 u48 48) u84 84),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2319,Z6539,Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4710 u48 48),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1783,(R Z5562 u48 48),Z1783,Z1783⟩,⟨(R u113 Z2530 113),(R (R (R Z6752 u18 18) u82 82) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,(R (R Z7676 u92 92) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z730 15),(R Z4934 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1913,Z5814,Z1913,Z1913⟩,⟨(R u113 Z2739 113),(R (R Z6980 u92 92) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3688,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z737 15),(R Z4942 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1922,(R Z5828 u48 48),Z1922,Z1922⟩,⟨Z2755,Z6995,Z2755,Z2755⟩⟩,⟨⟨Z176,Z3868,Z176,Z176⟩,⟨(R Z1151 u24 24),Z5125,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2102,(R (R Z6175 u18 18) u82 82),Z2102,Z2102⟩,⟨Z2980,(R (R Z7189 u18 18) u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z344 79),(R Z4304 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1398,(R Z5312 u84 84),Z1398,Z1398⟩,⟨Z2329,(R Z6552 u108 108),Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4718 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1796,Z5578,Z1796,Z1796⟩,⟨(R u113 Z2535 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z7682 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4973,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1938,Z5872,Z1938,Z1938⟩,⟨(R u63 Z2814 63),(R (R Z7020 u104 104) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3996,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5195 u84 84) u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2169 106),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3007 106),(R (R Z7221 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z406,Z4418,Z406,Z406⟩,⟨(R u94 Z1481 94),(R Z5376 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2368,Z6608,Z2368,Z2368⟩,⟨(R (R Z3224 u118 118) u128 128),(R (R Z7432 u92 92) u118 118),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨Z588,(R Z4774 u84 84),Z588,Z588⟩,⟨Z1821,(R Z5647 u48 48),Z1821,Z1821⟩,⟨Z2594,(R Z6828 u92 92),Z2594,Z2594⟩,⟨Z3524,Z7747,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z965 u84 84),Z5013,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6011 u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2871,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z267,Z4070,Z267,Z267⟩,⟨Z1286,(R Z5234 u84 84),Z1286,Z1286⟩,⟨Z2192,(R Z6276 u108 108),Z2192,Z2192⟩,⟨(R u127 Z3062 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4508,Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5413 u48 48) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2390,(R Z6656 u108 108),Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R Z7644 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4872 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1837,Z5759,Z1837,Z1837⟩,⟨Z2665,(R (R Z6884 u18 18) u82 82),Z2665,Z2665⟩,⟨Z3572,(R Z7788 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1049,(R Z5051 u48 48),Z1049,Z1049⟩,⟨Z2034,(R (R Z6104 u18 18) u82 82),Z2034,Z2034⟩,⟨(R u49 Z2932 49),(R (R Z7153 u104 104) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4176 u48 48),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1343,(R Z5274 u84 84),Z1343,Z1343⟩,⟨Z2251,Z6448,Z2251,Z2251⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z7266 u18 18) u82 82),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u106 Z500 106),Z4640,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1737 u42 42),Z5506,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2509 49),(R Z6712 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z7663 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u94 Z703 94),Z4920,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1893,(R Z5792 u48 48),Z1893,Z1893⟩,⟨(R Z2695 u84 84),(R Z6920 u92 92),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3635,(R Z7831 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R Z4950 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1926,Z5835,Z1926,Z1926⟩,⟨Z2767,Z7000,Z2767,Z2767⟩⟩,⟨⟨Z185,Z3877,Z185,Z185⟩,⟨(R u88 Z1158 88),Z5157,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R (R (R Z6185 u18 18) u82 82) u92 92),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),(R (R (R Z7195 u18 18) u82 82) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z354,(R Z4356 u48 48),Z354,Z354⟩,⟨Z1408,(R Z5330 u86 86),Z1408,Z1408⟩,⟨Z2339,(R Z6563 u118 118),Z2339,Z2339⟩,⟨Z3188,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3188,Z3188⟩⟩,⟨⟨Z565,(R Z4735 u86 86),Z565,Z565⟩,⟨Z1800,Z5593,Z1800,Z1800⟩,⟨(R u113 Z2540 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7686 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z4978,Z917,Z917⟩,⟨Z1942,Z5960,Z1942,Z1942⟩,⟨(R u127 Z2837 127),(R (R Z7029 u108 108) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4020,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R (R Z5205 u84 84) u86 86),Z1259,Z1259⟩,⟨(R u106 Z2179 106),(R (R Z6223 u18 18) u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3013,(R (R Z7226 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z415 1),Z4450,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,(R Z5380 u86 86),Z1492,Z1492⟩,⟨(R u106 Z2375 106),Z6619,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3239 63),(R Z7570 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4789 u86 86),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1825,Z5652,Z1825,Z1825⟩,⟨(R u113 Z2621 113),Z6845,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,(R (R Z7752 u104 104) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,Z5019,Z978,Z978⟩,⟨Z2001,(R (R Z6036 u18 18) u82 82),Z2001,Z2001⟩,⟨(R Z2882 u24 24),(R (R (R Z7051 u18 18) u82 82) u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z273,Z4088,Z273,Z273⟩,⟨Z1292,(R Z5239 u84 84),Z1292,Z1292⟩,⟨Z2212,Z6292,Z2212,Z2212⟩,⟨Z3074,(R (R Z7254 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨(R Z483 u42 42),(R Z4574 u48 48),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5421,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2398,(R Z6667 u118 118),Z2398,Z2398⟩,⟨Z3320,(R Z7648 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R Z4890 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1854,(R Z5764 u48 48),Z1854,Z1854⟩,⟨Z2670,(R (R Z6904 u18 18) u82 82),Z2670,Z2670⟩,⟨Z3579,(R Z7806 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z153,Z3831,Z153,Z153⟩,⟨Z1069,Z5055,Z1069,Z1069⟩,⟨Z2042,Z6136,Z2042,Z2042⟩,⟨(R u113 Z2947 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4214 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R Z5282 u84 84),Z1366,Z1366⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z6467 u92 92) u104 104),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3124,(R (R Z7271 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z505 106),(R Z4680 u48 48),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u106 Z1753 106),(R Z5528 u48 48),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2518 49),Z6728,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R (R Z7667 u92 92) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u94 Z714 94),(R Z4924 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1900,(R Z5803 u48 48),Z1900,Z1900⟩,⟨(R Z2699 u84 84),(R Z6972 u92 92),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4962 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1930,(R Z5858 u48 48),Z1930,Z1930⟩,⟨Z2774,(R Z7009 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z191 u84 84),Z3881,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1165 88),(R Z5179 u48 48),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2115 106),(R (R Z6199 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2995,(R (R Z7199 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R Z376 u24 24),Z4392,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1420 u32 32),(R Z5343 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2343,Z6580,Z2343,Z2343⟩,⟨(R Z3200 u30 30),(R Z7320 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z578,Z4749,Z578,Z578⟩,⟨Z1812,(R Z5613 u48 48),Z1812,Z1812⟩,⟨(R u49 Z2544 49),(R Z6819 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z7736 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z4987 u48 48),Z926,Z926⟩,⟨Z1957,Z5991,Z1957,Z1957⟩,⟨(R u127 Z2847 127),(R Z7036 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4035 u48 48),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1265,(R Z5212 u84 84),Z1265,Z1265⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R (R Z6228 u18 18) u82 82) u118 118),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R (R (R Z7231 u18 18) u82 82) u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4462,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5387 u86 86),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u106 Z2381 106),(R Z6632 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3253 127),Z7589,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4813,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1829,(R Z5683 u48 48),Z1829,Z1829⟩,⟨(R u113 Z2632 113),Z6853,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R (R Z7761 u108 108) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z113,Z3810,Z113,Z113⟩,⟨(R (R Z992 u18 18) u24 24),Z5027,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2019,Z6080,Z2019,Z2019⟩,⟨(R u88 Z2892 88),(R Z7095 u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z286,(R Z4108 u48 48),Z286,Z286⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5245 u84 84),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2231,Z6348,Z2231,Z2231⟩,⟨Z3086,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z488,(R Z4605 u48 48),Z488,Z488⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5469 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6676 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,(R (R Z7655 u92 92) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z682,(R Z4900 u48 48),Z682,Z682⟩,⟨(R Z1868 u108 108),Z5777,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2678,(R (R Z6909 u18 18) u82 82),Z2678,Z2678⟩,⟨Z3593,(R Z7817 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z160,Z3848,Z160,Z160⟩,⟨(R Z1074 u86 86),(R Z5064 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2051 u48 48),Z6148,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u113 Z2956 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4240 u48 48) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1387,(R (R Z5299 u48 48) u84 84),Z1387,Z1387⟩,⟨Z2300,(R (R Z6487 u92 92) u118 118),Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4694 u48 48),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1761,Z5548,Z1761,Z1761⟩,⟨(R u113 Z2527 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R (R (R Z7671 u92 92) u104 104) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z719 u80 80),(R Z4929 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1907,(R Z5811 u48 48),Z1907,Z1907⟩,⟨(R u49 Z2707 49),(R (R Z6977 u92 92) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4967,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1934,(R Z5865 u48 48),Z1934,Z1934⟩,⟨Z2779,(R Z7014 u118 118),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z195 1),Z3918,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1181 u95 95),(R Z5189 u48 48),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2122,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2122,Z2122⟩,⟨(R u106 Z3003 106),(R (R Z7217 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4406 u48 48),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1471 u30 30),(R Z5351 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,Z6591,Z2348,Z2348⟩,⟨Z3209,(R Z7339 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z583,Z4766,Z583,Z583⟩,⟨Z1817,(R Z5628 u48 48),Z1817,Z1817⟩,⟨(R u113 Z2569 113),(R (R Z6824 u92 92) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3510,Z7742,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,Z4992,Z941,Z941⟩,⟨(R Z1972 u104 104),Z6000,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2855,(R (R (R Z7041 u18 18) u82 82) u92 92),Z2855,Z2855⟩⟩,⟨⟨Z258,Z4052,Z258,Z258⟩,⟨Z1274,(R Z5225 u84 84),Z1274,Z1274⟩,⟨(R u106 Z2187 106),Z6244,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3051 127),(R (R (R Z7235 u18 18) u82 82) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4500 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z5404 u48 48) u86 86),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u106 Z2386 106),(R Z6643 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3258 127),Z7604,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4836,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1833,(R Z5704 u48 48),Z1833,Z1833⟩,⟨(R u113 Z2636 113),(R Z6875 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,(R Z7776 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R Z5043 u48 48),Z1025,Z1025⟩,⟨(R Z2028 u104 104),(R Z6095 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2917 49),(R (R Z7111 u92 92) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z295,Z4138,Z295,Z295⟩,⟨Z1324,(R (R Z5254 u48 48) u84 84),Z1324,Z1324⟩,⟨(R Z2238 u108 108),(R Z6424 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3094,(R (R Z7262 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z496,Z4612,Z496,Z496⟩,⟨(R Z1733 u42 42),(R Z5495 u48 48),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6688 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,(R Z7659 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z695 u30 30),Z4911,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1873,(R Z5784 u48 48),Z1873,Z1873⟩,⟨Z2685,(R (R Z6913 u18 18) u82 82),Z2685,Z2685⟩,⟨Z3613,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z165,Z3861,Z165,Z165⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5084 u48 48) u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2055 u48 48),Z6159,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2966,(R (R Z7184 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),(R Z4284 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5308 u48 48) u84 84),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2321,Z6540,Z2321,Z2321⟩,⟨(R u127 Z3162 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4712 u48 48),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1786,Z5572,Z1786,Z1786⟩,⟨(R u113 Z2531 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R Z7677 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),(R Z4935 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1917,Z5816,Z1917,Z1917⟩,⟨(R u113 Z2743 113),(R Z6981 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36636 ok36636)

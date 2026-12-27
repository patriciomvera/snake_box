import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s18318 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116976278525034520) (lf 90117) (lf 90117)) (node (lf 8929061901273685835922) (lf 122609506762822) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16040911047) (lf 114360618745898) (lf 16040911047) (lf 16040911047)) (lf 3457393)) (node (node (lf 2885787659) (lf 1135007169977434158) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 801715505965973512) (lf 1531963) (lf 1531963)) (node (lf 13724936101522781798452) (lf 129756331606084) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878300893584719896)) (node (node (lf 12282175639) (lf 1117004865827602504) (lf 12282175639) (lf 12282175639)) (node (lf 8043708269824413548682) (lf 936859782563315724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023647) (lf 98966986162228)) (node (node (lf 6509830161) (lf 14965768212) (lf 6509830161) (lf 6509830161)) (node (lf 1794253) (lf 765702100633337892) (lf 1794253) (lf 1794253)) (lf 3359023) (lf 810731499300257808))) (node (node (node (lf 1597587) (lf 1116976278525247512) (lf 1597587) (lf 1597587)) (node (lf 64325255864357) (lf 15571083346) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040960235) (lf 127557308923954) (lf 16040960235) (lf 16040960235)) (lf 3391869)) (node (node (lf 81000833945388945089052676) (lf 1117010363385823278) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33539064504349) (lf 74774575874056) (lf 33539064504349) (lf 33539064504349)) (node (lf 1693423836756623476) (lf 129757943038060) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 1116999920173121560)) (node (node (lf 12416393353) (lf 9150593986731289870426) (lf 12416393353) (lf 12416393353)) (node (lf 1695823) (lf 90167738400788) (lf 1695823) (lf 1695823)) (lf 3260675) (lf 1135007172595253302)) (node (node (lf 12148056197) (lf 909817291058266148) (lf 12148056197) (lf 12148056197)) (node (lf 778327) (lf 127554355167268) (lf 778327) (lf 778327)) (lf 3440955) (lf 1116978477548142608))) (node (node (node (lf 1006706695) (lf 963856087935991836) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 630578722407284744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980484331) (lf 114361557991480) (lf 16980484331) (lf 16980484331)) (lf 89620398407696)) (node (node (lf 18143082815497) (lf 1116991671688036404) (lf 18143082815497) (lf 18143082815497)) (node (lf 680003) (lf 76969840640012) (lf 680003) (lf 680003)) (lf 16980598971) (lf 1116999920441557020)) (node (node (lf 18143888187405) (lf 122604673794056) (lf 18143888187405) (lf 18143888187405)) (node (lf 123159329751244) (lf 101159633616916) (lf 123159329751244) (lf 123159329751244)) (lf 3178773) (lf 7516782659)) (node (node (lf 162731479318536) (lf 1062942977796333610) (lf 162731479318536) (lf 162731479318536)) (node (lf 1892581) (lf 765703200144965670) (lf 1892581) (lf 1892581)) (lf 3293515) (lf 1008906378532012048))) (node (node (node (lf 13745036271623) (lf 1008892085954936860) (lf 13745036271623) (lf 13745036271623)) (node (lf 8120639543) (lf 738665113464373256) (lf 8120639543) (lf 8120639543)) (node (lf 131407344877774) (lf 111058459639868) (lf 131407344877774) (lf 131407344877774)) (lf 117660831105040)) (node (node (lf 15944596496389) (lf 1135007169977581622) (lf 15944596496389) (lf 15944596496389)) (node (lf 1035945575395639430) (lf 1044932979480477708) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1056887) (lf 13087146030)) (node (node (lf 1319067) (lf 747674510333100044) (lf 1319067) (lf 1319067)) (node (lf 1761433) (lf 129749620391956) (lf 1761433) (lf 1761433)) (lf 3408159) (lf 1117010368419266646)) (node (node (lf 129753781928076) (lf 15571083324) (lf 129753781928076) (lf 129753781928076)) (node (lf 7315693637) (lf 1062940778772856870) (lf 7315693637) (lf 7315693637)) (lf 3440993) (lf 1117015860944044048)))) (node (node (node (node (lf 1106053) (lf 8264952076524132401176) (lf 1106053) (lf 1106053)) (node (lf 31339638579221) (lf 1062958370959122502) (lf 31339638579221) (lf 31339638579221)) (node (lf 15503777959) (lf 828760192534904882) (lf 15503777959) (lf 15503777959)) (lf 3178869)) (node (node (lf 5033517067) (lf 112155286896686) (lf 5033517067) (lf 5033517067)) (node (lf 67623924949035) (lf 828737102790721544) (lf 67623924949035) (lf 67623924949035)) (node (lf 8121147447) (lf 15570206788) (lf 8121147447) (lf 8121147447)) (lf 89620398800920)) (node (node (lf 1253401) (lf 123152819290184) (lf 1253401) (lf 1253401)) (node (lf 1679437) (lf 127557308612620) (lf 1679437) (lf 1679437)) (lf 8658067553) (lf 837769597188259894)) (node (node (lf 1843361) (lf 122608834625556) (lf 1843361) (lf 1843361)) (node (lf 2072801) (lf 801730897652367396) (lf 2072801) (lf 2072801)) (lf 3522863) (lf 981868287690473488))) (node (node (node (lf 2483101701) (lf 918817894384107544) (lf 2483101701) (lf 2483101701)) (node (lf 64325524299797) (lf 129757943160940) (lf 64325524299797) (lf 64325524299797)) (node (lf 16846250187) (lf 1062977067354521650) (lf 16846250187) (lf 16846250187)) (lf 3359103)) (node (node (lf 10537246853) (lf 1117015860944044078) (lf 10537246853) (lf 10537246853)) (node (lf 1423171021246464028) (lf 114358336765960) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 1693423836756623416) (lf 878300893853155356)) (node (node (lf 3959660571) (lf 1135043453861691504) (lf 3959660571) (lf 3959660571)) (node (lf 114912858300615) (lf 828755793682972692) (lf 114912858300615) (lf 114912858300615)) (lf 3326211) (lf 981891933633462330)) (node (node (lf 3691372583) (lf 127558315442212) (lf 3691372583) (lf 3691372583)) (node (lf 1827031) (lf 1062939679261229092) (lf 1827031) (lf 1827031)) (lf 3350935) (lf 112155286683664))) (node (node (node (lf 4765048839) (lf 1134992876326207516) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669491) (lf 74770817384456) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980484301) (lf 1062977067757174840) (lf 16980484301) (lf 16980484301)) (lf 10939121680)) (node (node (lf 1224996691971784716) (lf 918833287546896436) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11953832472922519257092) (lf 1062926485121302540) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2072701) (lf 107214597963822)) (node (node (lf 10478020867438799962132) (lf 122609506254856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12470512453668972421186) (lf 127555697311764) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3375385) (lf 138549404860488)) (node (node (lf 58827831894059) (lf 1004411580903374904) (lf 58827831894059) (lf 58827831894059)) (node (lf 1876131) (lf 801731997700866086) (lf 1876131) (lf 1876131)) (lf 3195219) (lf 1008908577555300368))) (node (node (node (lf 1677860873) (lf 98960878764078) (lf 1677860873) (lf 1677860873)) (node (lf 66524279119897) (lf 936839991085285384) (lf 66524279119897) (lf 66524279119897)) (node (lf 202318730371182) (lf 15569928252) (lf 202318730371182) (lf 202318730371182)) (lf 123158389325840)) (node (node (lf 10182836931263069331474) (lf 963870383332311094) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 180324806459400) (lf 1044936278015410188) (lf 180324806459400) (lf 180324806459400)) (lf 1007727) (lf 819754099167117364)) (node (node (lf 1269911) (lf 891789698409218060) (lf 1269911) (lf 1269911)) (node (lf 136354475983000) (lf 127556905418772) (lf 136354475983000) (lf 136354475983000)) (lf 3522847) (lf 123156241973344)) (node (node (lf 11142328850567594819598) (lf 14966227004) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6778560549) (lf 114360350310438) (lf 6778560549) (lf 6778560549)) (lf 3539297) (lf 1135043453861691408)))) (node (node (node (node (lf 1597573) (lf 7527091320773662916632) (lf 1597573) (lf 1597573)) (node (lf 64325524299827) (lf 111057050419274) (lf 64325524299827) (lf 64325524299827)) (node (lf 136355080093924) (lf 1062947375842558002) (lf 136355080093924) (lf 136355080093924)) (lf 3375481)) (node (node (lf 13624369291) (lf 136347495497774) (lf 13624369291) (lf 13624369291)) (node (lf 138001260109995) (lf 114358336585736) (lf 138001260109995) (lf 138001260109995)) (node (lf 16712130791) (lf 127556637327430) (lf 16712130791) (lf 16712130791)) (lf 927848735823216664)) (node (node (lf 84626873552489231146975240) (lf 138546787516488) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 59928551661581) (lf 127552745013260) (lf 59928551661581) (lf 59928551661581)) (lf 17249050873) (lf 927848737836482614)) (node (node (lf 352291) (lf 14965948436) (lf 352291) (lf 352291)) (node (lf 16980385949) (lf 801730901410463780) (lf 16980385949) (lf 16980385949)) (lf 3309875) (lf 1134990677302771728))) (node (node (node (lf 4630618117) (lf 963853890657894424) (lf 4630618117) (lf 4630618117)) (node (lf 101167217918116) (lf 6051162634893771505672) (lf 101167217918116) (lf 101167217918116)) (node (lf 1941613) (lf 127555697344568) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 1140973575) (lf 1135043453861691438) (lf 1140973575) (lf 1140973575)) (node (lf 516143) (lf 1062924286098554888) (lf 516143) (lf 516143)) (lf 17249018089) (lf 963859940924637212)) (node (node (lf 12550643867) (lf 74773166194696) (lf 12550643867) (lf 12550643867)) (node (lf 114912858267791) (lf 828760191729549332) (lf 114912858267791) (lf 114912858267791)) (lf 3260685) (lf 107214866874426)) (node (node (lf 126455045701766) (lf 801731999512805414) (lf 126455045701766) (lf 126455045701766)) (node (lf 193520556818464) (lf 1044946175230820388) (lf 193520556818464) (lf 193520556818464)) (lf 3260741) (lf 138546786975760))) (node (node (node (lf 13355786375) (lf 9150395794262824747036) (lf 13355786375) (lf 13355786375)) (node (lf 1107986675685277862) (lf 74774575480840) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7584211047) (lf 13959200828) (lf 7584211047) (lf 7584211047)) (lf 100066497314832)) (node (node (lf 3422724115) (lf 981883682330198068) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 747674507984289804) (lf 1630279) (lf 1630279)) (lf 68727329366077) (lf 112163272884270)) (node (node (lf 87971467575436) (lf 127558315212808) (lf 87971467575436) (lf 87971467575436)) (node (lf 1761367) (lf 108856349261844) (lf 1761367) (lf 1761367)) (lf 3522841) (lf 112163273179212)) (node (node (lf 1053944578863022218) (lf 6375899196) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1892515) (lf 1044936279760240678) (lf 1892515) (lf 1892515)) (lf 3342675) (lf 123151745351696))) (node (node (node (lf 79791760533807327459983364) (lf 98963563118638) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 136901614297269) (lf 765686708007419912) (lf 136901614297269) (lf 136901614297269)) (node (lf 7986896979) (lf 1062958370958917700) (lf 7986896979) (lf 7986896979)) (lf 136352529055760)) (node (node (lf 1237015) (lf 1135007169977909302) (lf 1237015) (lf 1237015)) (node (lf 99739700883462732043010058) (lf 127552744554508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2105595) (lf 107214463893556)) (node (node (lf 1826967) (lf 122604942409740) (lf 1826967) (lf 1826967)) (node (lf 12765696389844703002650) (lf 13959594004) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309861) (lf 1135030262339436640)) (node (node (lf 63225878470707) (lf 14966980676) (lf 63225878470707) (lf 63225878470707)) (node (lf 1892455) (lf 801734199945347114) (lf 1892455) (lf 1892455)) (lf 3539303) (lf 8264843990133075312664)))) (node (node (node (node (lf 1597575) (lf 9297978751853001097240) (lf 1597575) (lf 1597575)) (node (lf 33538930286629) (lf 13959422034) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449976939) (lf 127555294756914) (lf 7449976939) (lf 7449976939)) (lf 3506553)) (node (node (lf 15944059559947) (lf 963883575726948398) (lf 15944059559947) (lf 15944059559947)) (node (lf 137451504287914) (lf 909801896486141960) (lf 137451504287914) (lf 137451504287914)) (node (lf 9150697582724241866934) (lf 1062977068965134410) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1008895936929988632)) (node (node (lf 10330428900450345598984) (lf 8265105228598277226574) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15906480331) (lf 90163980304404) (lf 15906480331) (lf 15906480331)) (lf 3162371) (lf 1008913531129298998)) (node (node (lf 1400995) (lf 14966226964) (lf 1400995) (lf 1400995)) (node (lf 1135030266031079580) (lf 1044936279626022948) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3506487) (lf 85766739034128))) (node (node (node (lf 9463472261) (lf 1134990677303492632) (lf 9463472261) (lf 9463472261)) (node (lf 12349513892) (lf 7453115184498247565320) (lf 12349513892) (lf 12349513892)) (node (lf 68727060930637) (lf 127555697410104) (lf 68727060930637) (lf 68727060930637)) (lf 107214597963811)) (node (node (lf 5301985295) (lf 9150404814656219037748) (lf 5301985295) (lf 5301985295)) (node (lf 1597507) (lf 1062924286635638792) (lf 1597507) (lf 1597507)) (lf 8389615675) (lf 1008913529384468508)) (node (node (lf 1286173) (lf 747672311309844488) (lf 1286173) (lf 1286173)) (node (lf 8781650092566125265038) (lf 97862038208532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3440913) (lf 119859854393416)) (node (node (lf 3825524745) (lf 91267250511910) (lf 3825524745) (lf 3825524745)) (node (lf 1843409) (lf 1062977066414997540) (lf 1843409) (lf 1843409)) (lf 3211591) (lf 1008905279020367888))) (node (node (node (lf 13355901063) (lf 1008892084880998428) (lf 13355901063) (lf 13355901063)) (node (lf 1515577) (lf 738665110243147784) (lf 1515577) (lf 1515577)) (node (lf 7449927727) (lf 127556636950588) (lf 7449927727) (lf 7449927727)) (lf 13086818320)) (node (node (lf 12013723795) (lf 1116991671688364084) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821735768159698950) (lf 801717703512834060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980599021) (lf 119859854393390)) (node (node (lf 221207) (lf 122604674252808) (lf 221207) (lf 221207)) (node (lf 12618104422856248573974) (lf 7785119764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3473693) (lf 1008923975214694486)) (node (node (lf 11476967565) (lf 111057050353724) (lf 11476967565) (lf 11476967565)) (node (lf 1990851) (lf 1062940778772791334) (lf 1990851) (lf 1990851)) (lf 3440987) (lf 1008923970718318608))) (node (node (node (lf 83572078723204) (lf 100060390408238) (lf 83572078723204) (lf 83572078723204)) (node (lf 12416622745) (lf 765686711228645384) (lf 12416622745) (lf 12416622745)) (node (lf 68727597867123) (lf 1062960569982206020) (lf 68727597867123) (lf 68727597867123)) (lf 878287699444989976)) (node (node (lf 5838675991) (lf 1116994970223247418) (lf 5838675991) (lf 5838675991)) (node (lf 120410416455883) (lf 1062926485121695756) (lf 120410416455883) (lf 120410416455883)) (lf 2056439) (lf 963877534721294388)) (node (node (lf 2214830097) (lf 122604942688268) (lf 2214830097) (lf 2214830097)) (node (lf 138003407790235) (lf 747687702123823140) (lf 138003407790235) (lf 138003407790235)) (lf 3506473) (lf 138549404860528)) (node (node (lf 6863008549520194945170) (lf 129749620613188) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040927463) (lf 127554757820458) (lf 16040927463) (lf 16040927463)) (lf 3285391) (lf 83567715926040))))) (node (node (node (node (node (lf 155653) (lf 1134990677302951960) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 108858027163718) (lf 1482805) (lf 1482805)) (node (lf 16040911015) (lf 1062977066817650730) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 5033271307) (lf 102259413696558) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 1044932979212042248) (lf 33539064487979) (lf 33539064487979)) (node (lf 13724936103172250566708) (lf 13959594052) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 819744752580083736)) (node (node (lf 12282159251) (lf 1008923970718318664) (lf 12282159251) (lf 12282159251)) (node (lf 8634004080183119200394) (lf 1044946173620207628) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1153058960071049438) (lf 107214464221236)) (node (node (lf 10805813401) (lf 6375899156) (lf 10805813401) (lf 10805813401)) (node (lf 2072795) (lf 936842191987621924) (lf 2072795) (lf 2072795)) (lf 3440943) (lf 819738698689216528))) (node (node (node (lf 7158066364012550996100) (lf 1134990677303164952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864341) (lf 129749620613202) (lf 64325255864341) (lf 64325255864341)) (node (lf 16846266603) (lf 1062963873214988338) (lf 16846266603) (lf 16846266603)) (lf 3416479)) (node (node (lf 9887797105876965343236) (lf 1135024762163740718) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723570860085) (lf 1044946173351772168) (lf 68723570860085) (lf 68723570860085)) (node (lf 13872528070710259515448) (lf 15570960500) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1135014318682636312)) (node (node (lf 828750302635278472) (lf 1117015860944175200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 61028197556295) (lf 91263491948564) (lf 61028197556295) (lf 61028197556295)) (lf 3285391) (lf 1135014320695902262)) (node (node (lf 15369412773) (lf 114360215920676) (lf 15369412773) (lf 15369412773)) (node (lf 778319) (lf 90167738597412) (lf 778319) (lf 778319)) (lf 3506491) (lf 1134992876326060048))) (node (node (node (lf 1543577607) (lf 1008892084880785436) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407757334) (lf 738665108095533064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906726093) (lf 127557308973112) (lf 15906726093) (lf 15906726093)) (lf 107212584452112)) (node (node (lf 10035172900632860393480) (lf 1135006070465953844) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1630403) (lf 76970377510924) (lf 1630403) (lf 1630403)) (lf 16846250171) (lf 98966985670702)) (node (node (lf 33537319477261) (lf 122604673859592) (lf 33537319477261) (lf 33537319477261)) (node (lf 15034097870) (lf 891813885987192852) (lf 15034097870) (lf 15034097870)) (lf 3277077) (lf 13087146056)) (node (node (lf 162731479302152) (lf 122606955954218) (lf 162731479302152) (lf 162731479302152)) (node (lf 1925349) (lf 936842192121839654) (lf 1925349) (lf 1925349)) (lf 3342667) (lf 100063074762768))) (node (node (node (lf 1140924423) (lf 9150593952646429409308) (lf 1140924423) (lf 1140924423)) (node (lf 66524279136281) (lf 6272640657369000624136) (lf 66524279136281) (lf 66524279136281)) (node (lf 1657395039200723052) (lf 15570960444) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 119857706909712)) (node (node (lf 29139004497941) (lf 8265060179407863906358) (lf 29139004497941) (lf 29139004497941)) (node (lf 8486466157489704943750) (lf 8707664920497642422284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1056879) (lf 136350381572142)) (node (node (lf 1319063) (lf 122604942229516) (lf 1319063) (lf 1319063)) (node (lf 2040033) (lf 7785185300) (lf 2040033) (lf 2040033)) (lf 3440927) (lf 1135024766928781398)) (node (node (lf 25841409253391) (lf 129749620351036) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315693605) (lf 114360350031910) (lf 7315693605) (lf 7315693605)) (lf 3473761) (lf 1135030259721961488)))) (node (node (node (node (lf 1138821) (lf 810731503327019032) (lf 1138821) (lf 1138821)) (node (lf 64325255864371) (lf 108859436556358) (lf 64325255864371) (lf 64325255864371)) (node (lf 136355080093924) (lf 828760195756130354) (lf 136355080093924) (lf 136355080093924)) (lf 3277173)) (node (node (lf 13624254603) (lf 117653516124206) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550665754) (lf 936849886690082824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986798647) (lf 129750157590596) (lf 7986798647) (lf 7986798647)) (lf 107212584845336)) (node (node (lf 13745439023113) (lf 1117015860944044104) (lf 13745439023113) (lf 13745439023113)) (node (lf 59928551710789) (lf 1062963870664851468) (lf 59928551710789) (lf 59928551710789)) (lf 8658034801) (lf 878304194132918326)) (node (node (lf 1335331) (lf 111057050353684) (lf 1335331) (lf 1335331)) (node (lf 1843357) (lf 801730898189238308) (lf 1843357) (lf 1843357)) (lf 3162419) (lf 1008889885857349648))) (node (node (node (lf 4630585349) (lf 9150503878454858579992) (lf 4630585349) (lf 4630585349)) (node (lf 64324987297813) (lf 15570206815) (lf 64324987297813) (lf 64324987297813)) (node (lf 16846250155) (lf 127555295150130) (lf 16846250155) (lf 16846250155)) (lf 3383707)) (node (node (lf 13758603405) (lf 1135030259721961518) (lf 13758603405) (lf 13758603405)) (node (lf 1423205656064065564) (lf 127557308579848) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 1693423836756607032) (lf 819744752848519196)) (node (node (lf 6107144219) (lf 15571083327) (lf 6107144219) (lf 6107144219)) (node (lf 131405666967755) (lf 93462515236884) (lf 131405666967755) (lf 131405666967755)) (lf 3326217) (lf 1008908582051905594)) (node (node (lf 56628540137479) (lf 1062939679261450276) (lf 56628540137479) (lf 56628540137479)) (node (lf 1827023) (lf 90167738662948) (lf 1827023) (lf 1827023)) (lf 3547567) (lf 123151745138704))) (node (node (node (lf 9597689991) (lf 810733699665920028) (lf 9597689991) (lf 9597689991)) (node (lf 101717107859607) (lf 74771354255368) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135037413930598604) (lf 127555697803320) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 13086605328)) (node (node (lf 1224996691971784712) (lf 9150503893848021368884) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 97926681079912863791333380) (lf 76973598736396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727732084845) (lf 102265520603182)) (node (node (lf 10478020867438799962124) (lf 74773166702600) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12470404365078690807826) (lf 1062950674377408532) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3424537) (lf 981896882039767116)) (node (node (lf 10994736874783047434250) (lf 122607895199800) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1925351) (lf 801732000922091558) (lf 1925351) (lf 1925351)) (lf 3227987) (lf 102262098051088))) (node (node (node (lf 40133852274697) (lf 918833285130780718) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639513) (lf 1044926382142177288) (lf 8120639513) (lf 8120639513)) (node (lf 202318730371180) (lf 129749620506684) (lf 202318730371180) (lf 202318730371180)) (lf 10939662352)) (node (node (lf 10182836929063844724740) (lf 9298122883533751631926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1663051) (lf 76970377838604) (lf 1663051) (lf 1663051)) (lf 974959) (lf 878301994975412276)) (node (node (lf 1269903) (lf 909804096918732812) (lf 1269903) (lf 1269903)) (node (lf 1794139) (lf 1062960569982205972) (lf 1794139) (lf 1794139)) (lf 3178789) (lf 123158389456992)) (node (node (lf 1466419) (lf 122608834625604) (lf 1466419) (lf 1466419)) (node (lf 15906709733) (lf 1062977066549215270) (lf 15906709733) (lf 15906709733)) (lf 3162467) (lf 702645107840745496)))) (node (node (node (node (lf 1138823) (lf 8264961083723387158552) (lf 1138823) (lf 1138823)) (node (lf 29140480991253) (lf 127558315753546) (lf 29140480991253) (lf 29140480991253)) (node (lf 16644907238) (lf 97864319991858) (lf 16644907238) (lf 16644907238)) (lf 3424633)) (node (node (lf 13624500363) (lf 138546787188782) (lf 13624500363) (lf 13624500363)) (node (lf 138001260109979) (lf 127552476119048) (lf 138001260109979) (lf 138001260109979)) (node (lf 16712130775) (lf 127557309120586) (lf 16712130775) (lf 16712130775)) (lf 963859940656201752)) (node (node (lf 10330320810210796666888) (lf 1135043453861691464) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14027432139) (lf 1062926485658894348) (lf 14027432139) (lf 14027432139)) (lf 2105597) (lf 963877534855512118)) (node (node (lf 417827) (lf 15571083284) (lf 417827) (lf 417827)) (node (lf 2072781) (lf 828752495416639524) (lf 2072781) (lf 2072781)) (lf 3326259) (lf 85764994203664))) (node (node (node (lf 2483200005) (lf 9150593950447406153752) (lf 2483200005) (lf 2483200005)) (node (lf 12349513906) (lf 6272523563778688778248) (lf 12349513906) (lf 12349513906)) (node (lf 68727060930667) (lf 101162854875192) (lf 68727060930667) (lf 68727060930667)) (lf 3506559)) (node (node (lf 3154255887) (lf 819754093060210740) (lf 3154255887) (lf 3154255887)) (node (lf 1515681) (lf 74774575988744) (lf 1515681) (lf 1515681)) (lf 16712016057) (lf 963877533110681628)) (node (node (lf 14698127515) (lf 122604673466376) (lf 14698127515) (lf 14698127515)) (node (lf 131405666967695) (lf 97860561813524) (lf 131405666967695) (lf 131405666967695)) (lf 3293453) (lf 1116999922454822970)) (node (node (lf 1035927981061849222) (lf 122606687125542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1585337444088922144) (lf 127557308809252) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293509) (lf 98960878764048))) (node (node (node (lf 11208351879) (lf 819740898920677404) (lf 11208351879) (lf 11208351879)) (node (lf 1107986675685277846) (lf 6272631650169745866760) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7584211023) (lf 15569813564) (lf 7584211023) (lf 7584211023)) (lf 107214597963792)) (node (node (lf 5570207763) (lf 1008905280094470196) (lf 5570207763) (lf 5570207763)) (node (lf 47834058006599) (lf 936839991353720844) (lf 47834058006599) (lf 47834058006599)) (lf 14020102025499227619436) (lf 113262784528430)) (node (node (lf 270359) (lf 1062972116733624328) (lf 270359) (lf 270359)) (node (lf 65426781003847) (lf 13959135252) (lf 65426781003847) (lf 65426781003847)) (lf 3375389) (lf 1117004870861127756)) (node (node (lf 1400997) (lf 14965833788) (lf 1400997) (lf 1400997)) (node (lf 1990891) (lf 91264028999718) (lf 1990891) (lf 1990891)) (lf 3424599) (lf 7516782608))) (node (node (node (lf 83572078723204) (lf 1116991671687872558) (lf 83572078723204) (lf 83572078723204)) (node (lf 12416639129) (lf 936842190108573704) (lf 12416639129) (lf 12416639129)) (node (lf 7718199347) (lf 108859436351556) (lf 7718199347) (lf 7718199347)) (lf 138549404860432)) (node (node (lf 1677910035) (lf 9298276005921082507318) (lf 1677910035) (lf 1677910035)) (node (lf 99740291179273090748661770) (lf 1062926485121630220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2105591) (lf 918841538447507508)) (node (node (lf 999887088542466190) (lf 127558315245580) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12765696389844702937114) (lf 129757942218772) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326245) (lf 1135030264486920288)) (node (node (lf 92487031301390908245950482) (lf 6376013892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7449927719) (lf 936849888971784234) (lf 7449927719) (lf 7449927719)) (lf 3178861) (lf 702645112269930520)))) (node (node (node (node (lf 1204363) (lf 918817891968155672) (lf 1204363) (lf 1204363)) (node (lf 33538930286613) (lf 15571083472) (lf 33538930286613) (lf 33538930286613)) (node (lf 7315742795) (lf 1062947375842623538) (lf 7315742795) (lf 7315742795)) (lf 3539321)) (node (node (lf 42333143932939) (lf 1117005965339246638) (lf 42333143932939) (lf 42333143932939)) (node (lf 137451504287898) (lf 114358336651272) (lf 137451504287898) (lf 137451504287898)) (node (lf 2039929) (lf 127556905762890) (lf 2039929) (lf 2039929)) (lf 1008913529116033048)) (node (node (lf 10330428900450345582600) (lf 963883577471844430) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 13758980237) (lf 90164517175316) (lf 13758980237) (lf 13758980237)) (lf 3187075) (lf 100066497790006)) (node (node (lf 1466531) (lf 122606552842276) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 828752499174735908) (lf 1826911) (lf 1826911)) (lf 3522871) (lf 963856087935844368))) (node (node (node (lf 11074084997) (lf 810733698323693596) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 936825697433911304) (lf 1499191) (lf 1499191)) (node (lf 13429788193594314408036) (lf 101162854940728) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 112163272884259)) (node (node (lf 13892706443) (lf 963869282075738164) (lf 13892706443) (lf 13892706443)) (node (lf 565315) (lf 765688905285664780) (lf 565315) (lf 565315)) (lf 16980599027) (lf 89620667564060)) (node (node (lf 15944730714125) (lf 1004403881100640264) (lf 15944730714125) (lf 15944730714125)) (node (lf 8781650092016033906830) (lf 127555294609428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3457297) (lf 123151745351715)) (node (node (lf 3825508361) (lf 122606687518758) (lf 3825508361) (lf 3825508361)) (node (lf 942181) (lf 127554355626020) (lf 942181) (lf 942181)) (lf 3424585) (lf 98963563118608))) (node (node (node (lf 13356032135) (lf 85769423749148) (lf 13356032135) (lf 13356032135)) (node (lf 3825655861) (lf 936838891573641224) (lf 3825655861) (lf 3825655861)) (node (lf 7449731119) (lf 1062958370958917692) (lf 7449731119) (lf 7449731119)) (lf 112161125400592)) (node (node (lf 12013756563) (lf 1135006070466281524) (lf 12013756563) (lf 12013756563)) (node (lf 1035945575865442498) (lf 801717704049704972) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 17249050861) (lf 123156241842222)) (node (node (lf 221199) (lf 76972189450252) (lf 221199) (lf 221199)) (node (lf 1108007568553853078) (lf 111055641018388) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490077) (lf 1008923977362178134)) (node (node (lf 1351821) (lf 13959422012) (lf 1351821) (lf 1351821)) (node (lf 8929278100447367282850) (lf 91267250225190) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163) (lf 117655261069328))) (node (node (node (lf 10201669766) (lf 1008906378532012078) (lf 10201669766) (lf 10201669766)) (node (lf 16711622837) (lf 801715504489578504) (lf 16711622837) (lf 16711622837)) (node (lf 68727597867061) (lf 111058459639876) (lf 68727597867061) (lf 68727597867061)) (lf 89620398587928)) (node (node (lf 5838921751) (lf 963882476215304264) (lf 5838921751) (lf 5838921751)) (node (lf 129206509478091) (lf 76973599129612) (lf 129206509478091) (lf 129206509478091)) (lf 2056431) (lf 981891933230809140)) (node (node (lf 6509830173) (lf 122606552645652) (lf 6509830173) (lf 6509830173)) (node (lf 1126021967331803290) (lf 747687702660694052) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162411) (lf 1135043458626453624)) (node (node (lf 8929061901273753084066) (lf 129757338239044) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577798375) (lf 93466273546282) (lf 16577798375) (lf 16577798375)) (lf 3375473) (lf 918817891967942680))))) (node (node (node (node (node (lf 155659) (lf 810731500642664472) (lf 155659) (lf 155659)) (node (lf 33538930286643) (lf 122608834723910) (lf 33538930286643) (lf 33538930286643)) (node (lf 16577781959) (lf 1062942978333311018) (lf 16577781959) (lf 16577781959)) (lf 3506545)) (node (node (lf 2885804043) (lf 1008908577555300398) (lf 2885804043) (lf 2885804043)) (node (lf 33539064422427) (lf 801715508247674888) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023543) (lf 15569928260) (lf 2023543) (lf 2023543)) (lf 878301993096364056)) (node (node (lf 12282159239) (lf 117655261069384) (lf 12282159239) (lf 12282159239)) (node (lf 8634058123378647646346) (lf 909804098328018956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8658067577) (lf 1135006073083625524)) (node (node (lf 1319069) (lf 14965833748) (lf 1319069) (lf 1319069)) (node (lf 1794205) (lf 1044928583044513828) (lf 1794205) (lf 1794205)) (lf 3457327) (lf 918817891967762448))) (node (node (node (lf 872488965) (lf 7896125281440327368728) (lf 872488965) (lf 872488965)) (node (lf 33538661720085) (lf 7785406546) (lf 33538661720085) (lf 33538661720085)) (node (lf 15906726091) (lf 114361155616818) (lf 15906726091) (lf 15906726091)) (lf 3506557)) (node (node (lf 9887797112474035109892) (lf 1117012562409111598) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 68723570860061) (lf 8707773004689676255240) (lf 68723570860061) (lf 68723570860061)) (node (lf 13872528070710259515448) (lf 129756331671660) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 89620667023388)) (node (node (lf 1269787) (lf 1135030259722092640) (lf 1269787) (lf 1269787)) (node (lf 43435743043599) (lf 114360349671444) (lf 43435743043599) (lf 43435743043599)) (lf 3293443) (lf 918841538850160698)) (node (node (lf 1026919682161262724) (lf 122609506484260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1843423) (lf 114360215699492) (lf 1843423) (lf 1843423)) (lf 3277117) (lf 98959536537616))) (node (node (node (lf 2617319431) (lf 85769423536156) (lf 2617319431) (lf 2617319431)) (node (lf 101717107957927) (lf 801715503818244104) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980484325) (lf 1062963873617641528) (lf 16980484325) (lf 16980484325)) (lf 89620666875920)) (node (node (lf 10035172900632860393480) (lf 7896125296833490157620) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1663171) (lf 909804095509004300) (lf 1663171) (lf 1663171)) (lf 16846119099) (lf 107214463729710)) (node (node (lf 33537050976269) (lf 1004411577682149384) (lf 33537050976269) (lf 33537050976269)) (node (lf 15034097868) (lf 909828284765110292) (lf 15034097868) (lf 15034097868)) (lf 3293461) (lf 136347495497763)) (node (node (lf 1400875) (lf 122607492825138) (lf 1400875) (lf 1400875)) (node (lf 1990885) (lf 1044928583178731558) (lf 1990885) (lf 1990885)) (lf 3359055) (lf 1116992771199516688))) (node (node (node (lf 40133852209159) (lf 1116978477548830748) (lf 40133852209159) (lf 40133852209159)) (node (lf 3825639449) (lf 747672308961034248) (lf 3825639449) (lf 3825639449)) (node (lf 202317723713644) (lf 129756331606076) (lf 202317723713644) (lf 202317723713644)) (lf 119859854393360)) (node (node (lf 83417800140907063963435012) (lf 9150503894947532996662) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 40136939708425) (lf 801717707270930444) (lf 40136939708425) (lf 40136939708425)) (lf 1056863) (lf 136352529055790)) (node (node (lf 1319055) (lf 76972189843468) (lf 1319055) (lf 1319055)) (node (lf 1843353) (lf 108859436351508) (lf 1843353) (lf 1843353)) (lf 3473695) (lf 1008926176385433690)) (node (node (lf 11142112669538808283150) (lf 129749620613180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852564549) (lf 127557308825638) (lf 7852564549) (lf 7852564549)) (lf 3490145) (lf 136347495825424)))) (node (node (node (node (lf 1204357) (lf 9150395792063801491480) (lf 1204357) (lf 1204357)) (node (lf 33538661834789) (lf 122608835002438) (lf 33538661834789) (lf 33538661834789)) (node (lf 136355080093924) (lf 114361155158066) (lf 136355080093924) (lf 136355080093924)) (lf 3309941)) (node (node (lf 11476787339) (lf 123151745351726) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550600218) (lf 1044936277746974728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986667575) (lf 127557309087814) (lf 7986667575) (lf 7986667575)) (lf 918823944382414872)) (node (node (lf 31337759301653) (lf 1135030259721961544) (lf 31337759301653) (lf 31337759301653)) (node (lf 42336231399437) (lf 114358605479948) (lf 42336231399437) (lf 42336231399437)) (lf 8658034785) (lf 107214598111286)) (node (node (lf 303139) (lf 122609103093780) (lf 303139) (lf 303139)) (node (lf 16980385997) (lf 936846590034198564) (lf 16980385997) (lf 16980385997)) (lf 3227955) (lf 83570400100368))) (node (node (node (lf 1409392645) (lf 7896134288639582126104) (lf 1409392645) (lf 1409392645)) (node (lf 101716973740197) (lf 15571083380) (lf 101716973740197) (lf 101716973740197)) (node (lf 15772246187) (lf 1062947376379822130) (lf 15772246187) (lf 15772246187)) (lf 3408255)) (node (node (lf 918820095354028164) (lf 136347495825454) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516155) (lf 1062963870396416008) (lf 516155) (lf 516155)) (lf 16712130793) (lf 878301993364799516)) (node (node (lf 6107389979) (lf 630578720997998600) (lf 6107389979) (lf 6107389979)) (node (lf 114912858300559) (lf 114360618139668) (lf 114912858300559) (lf 114912858300559)) (lf 3178765) (lf 1008913531397734458)) (node (node (lf 100066766635142) (lf 90167738884132) (lf 100066766635142) (lf 100066766635142)) (node (lf 1843297) (lf 1044943976207532068) (lf 1843297) (lf 1843297)) (lf 3178821) (lf 7516569616))) (node (node (node (lf 10134560903) (lf 8264952078723155656732) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669479) (lf 114358336258056) (lf 135802102669479) (lf 135802102669479)) (node (lf 1957999) (lf 108856349327420) (lf 1957999) (lf 1957999)) (lf 98966985670672)) (node (node (lf 1224996691971768328) (lf 8265105214304626065460) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11953940559313576148996) (lf 936838891842076684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 68727732019261) (lf 107214866432046)) (node (node (lf 10537361549) (lf 122604673974280) (lf 10537361549) (lf 10537361549)) (node (lf 12470512451469747699730) (lf 101162854842388) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3473689) (lf 1008918477656555596)) (node (node (lf 10994736881380117200906) (lf 127558315606072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1990887) (lf 828753595465138214) (lf 1990887) (lf 1990887)) (lf 3277139) (lf 112155286896656))) (node (node (node (lf 4899086345) (lf 963869282075574318) (lf 4899086345) (lf 4899086345)) (node (lf 12416639157) (lf 6789167505832317108232) (lf 12416639157) (lf 12416639157)) (node (lf 7852679251) (lf 129757942218812) (lf 7852679251) (lf 7852679251)) (lf 13087146000)) (node (node (lf 10182836931262867980292) (lf 1008906379606097974) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 50033081294923) (lf 909804095509331980) (lf 50033081294923) (lf 50033081294923)) (lf 909375) (lf 878304193998700596)) (node (node (lf 1826971) (lf 114358605307916) (lf 1826971) (lf 1826971)) (node (lf 67626072694859) (lf 15570960404) (lf 67626072694859) (lf 67626072694859)) (lf 3227941) (lf 1117015863829921888)) (node (node (lf 32439284441139) (lf 122609103093828) (lf 32439284441139) (lf 32439284441139)) (node (lf 15638241445) (lf 127554489843750) (lf 15638241445) (lf 15638241445)) (lf 3260771) (lf 6641530511643681980440)))) (node (node (node (node (lf 1204359) (lf 819738702581776408) (lf 1204359) (lf 1204359)) (node (lf 64324987412517) (lf 1062960569982378058) (lf 64324987412517) (lf 64324987412517)) (node (lf 16644907236) (lf 909824986230325298) (lf 16644907236) (lf 16644907236)) (lf 3449251)) (node (node (lf 7453250302387237781643) (lf 1008918473160097838) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138001260044443) (lf 1062924286098374664) (lf 138001260044443) (lf 138001260044443)) (node (lf 16712130743) (lf 1062963874825601098) (lf 16712130743) (lf 16712130743)) (lf 963877532842246168)) (node (node (lf 10330428900450345598996) (lf 8265105227498765598796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 130306155323595) (lf 801730896981164052) (lf 130306155323595) (lf 130306155323595)) (lf 2105593) (lf 981891933365026870)) (node (node (lf 1351843) (lf 129749620613140) (lf 1351843) (lf 1351843)) (node (lf 1679517) (lf 828752495953510436) (lf 1679517) (lf 1679517)) (lf 3359031) (lf 810733698323546128))) (node (node (node (lf 4630683653) (lf 9298167903037351002136) (lf 4630683653) (lf 4630683653)) (node (lf 101167217918116) (lf 630578718649188360) (lf 101167217918116) (lf 101167217918116)) (node (lf 68726792478797) (lf 114361557876792) (lf 68726792478797) (lf 68726792478797)) (lf 13086515216)) (node (node (lf 5301739535) (lf 7527091336166825705524) (lf 5301739535) (lf 5301739535)) (node (lf 2105529) (lf 1062977064535949320) (lf 2105529) (lf 2105529)) (lf 1153058410315186360) (lf 981891931620196380)) (node (node (lf 14698373275) (lf 738665112055087112) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092566125297862) (lf 97861098684436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326221) (lf 112163272884296)) (node (node (lf 3825524773) (lf 122609506500646) (lf 3825524773) (lf 3825524773)) (node (lf 1585337444088922144) (lf 1062963872275464228) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3342661) (lf 918833285130780688))) (node (node (node (lf 13355835527) (lf 8264961085922410414108) (lf 13355835527) (lf 13355835527)) (node (lf 1107986675685179542) (lf 6567779555349635563528) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7584210991) (lf 129749620391996) (lf 7584210991) (lf 7584210991)) (lf 102265520603152)) (node (node (lf 5570224147) (lf 9150593965840568942644) (lf 5570224147) (lf 5570224147)) (node (lf 98530627489893313900199942) (lf 1044926382410612748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 14020102025499227619388) (lf 117658683621422)) (node (node (lf 270351) (lf 74774575833096) (lf 270351) (lf 270351)) (node (lf 47834326425623) (lf 15569747988) (lf 47834326425623) (lf 47834326425623)) (lf 3391773) (lf 1135019269370642508)) (node (node (lf 1400973) (lf 108858027065404) (lf 1400973) (lf 1400973)) (node (lf 1925315) (lf 114360349851686) (lf 1925315) (lf 1925315)) (lf 3359067) (lf 138546787188752))) (node (node (node (lf 83572078723204) (lf 1135006070465789998) (lf 83572078723204) (lf 83572078723204)) (node (lf 16711622839) (lf 1044928581165465608) (lf 16711622839) (lf 16711622839)) (node (lf 16577880243) (lf 114362765885508) (lf 16577880243) (lf 16577880243)) (lf 138551552344080)) (node (node (lf 1677910023) (lf 918836583665827898) (lf 1677910023) (lf 1677910023)) (node (lf 99740291233316286277107722) (lf 114358605086732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2105583) (lf 927848737702264884)) (node (node (lf 1318945) (lf 1062926485121916940) (lf 1318945) (lf 1318945)) (node (lf 16846119115) (lf 15570206740) (lf 16846119115) (lf 16846119115)) (lf 3375401) (lf 136350381572208)) (node (node (lf 92487031319405306755432466) (lf 14965948484) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6912794663) (lf 93463052255274) (lf 6912794663) (lf 6912794663)) (lf 3244397) (lf 810731499300438040)))) (node (node (node (node (lf 1335435) (lf 1008889885857742872) (lf 1335435) (lf 1335435)) (node (lf 64325524332597) (lf 129756331606111) (lf 64325524332597) (lf 64325524332597)) (node (lf 7315742763) (lf 97864320057394) (lf 7315742763) (lf 7315742763)) (lf 3187075)) (node (node (lf 15944059559941) (lf 1008923970718318638) (lf 15944059559941) (lf 15944059559941)) (node (lf 137451504222362) (lf 127552476184584) (lf 137451504222362) (lf 137451504222362)) (node (lf 66528440393785) (lf 1062960570519355466) (lf 66528440393785) (lf 66528440393785)) (lf 89620399128600)) (node (node (lf 10268893321) (lf 9150593984532266614870) (lf 10268893321) (lf 10268893321)) (node (lf 15906513101) (lf 114360215437332) (lf 15906513101) (lf 15906513101)) (lf 3219847) (lf 107214598438966)) (node (node (lf 1351717) (lf 122606552907812) (lf 1351717) (lf 1351717)) (node (lf 794719) (lf 90164517371940) (lf 794719) (lf 794719)) (lf 3359035) (lf 1008892084880637968))) (node (node (node (lf 11074117765) (lf 819740897712652316) (lf 11074117765) (lf 11074117765)) (node (lf 65424633258007) (lf 1044912088490803208) (lf 65424633258007) (lf 65424633258007)) (node (lf 13429734148749317144652) (lf 936857586492817464) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 119859854393379)) (node (node (lf 113259295359110) (lf 1008905279020531764) (lf 113259295359110) (lf 113259295359110)) (node (lf 581699) (lf 801717702841499660) (lf 581699) (lf 581699)) (lf 16980599019) (lf 107212853608476)) (node (node (lf 33537051025429) (lf 74771019038728) (lf 33537051025429) (lf 33537051025429)) (node (lf 123709085573325) (lf 97864319909908) (lf 123709085573325) (lf 123709085573325)) (lf 3490065) (lf 123158389325896)) (node (node (lf 162731479318564) (lf 93464864194602) (lf 162731479318564) (lf 162731479318564)) (node (lf 942187) (lf 1062939679798427684) (lf 942187) (lf 942187)) (lf 3162443) (lf 1116991671687872528))) (node (node (node (lf 7305658333200028598407) (lf 1116978477548503068) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772813337) (lf 1044925282630533128) (lf 31339772813337) (lf 31339772813337)) (node (lf 16040943823) (lf 127556905418812) (lf 16040943823) (lf 16040943823)) (lf 112163272884240)) (node (node (lf 15944596496403) (lf 9298276004821570879540) (lf 15944596496403) (lf 15944596496403)) (node (lf 963883583311200390) (lf 936846588423585804) (lf 963883583311200390) (lf 963883583311200390)) (lf 140754468946156) (lf 123158389325870)) (node (node (lf 188431) (lf 122604941901836) (lf 188431) (lf 188431)) (node (lf 1843415) (lf 13959200788) (lf 1843415) (lf 1843415)) (lf 3522845) (lf 117658683834454)) (node (node (lf 1941669) (lf 6376013884) (lf 1941669) (lf 1941669)) (node (lf 1876069) (lf 114360349917222) (lf 1876069) (lf 1876069)) (lf 3375457) (lf 1135024762163740688))) (node (node (node (lf 10201669764) (lf 100063074762798) (lf 10201669764) (lf 10201669764)) (node (lf 16711622809) (lf 801715505026449416) (lf 16711622809) (lf 16711622809)) (node (lf 13724936103172250681396) (lf 13959315524) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 107212584632344)) (node (node (lf 10268893331) (lf 1008918473160097864) (lf 10268893331) (lf 10268893331)) (node (lf 113813212455051) (lf 936857583540027404) (lf 113813212455051) (lf 113813212455051)) (lf 2056415) (lf 1008905283517022260)) (node (node (lf 2214797329) (lf 122606955347988) (lf 2214797329) (lf 2214797329)) (node (lf 1843419) (lf 936839992964333604) (lf 1843419) (lf 1843419)) (lf 3244331) (lf 702645106632753168)) (node (node (lf 8929043885775664726162) (lf 7785406532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15638257863) (lf 909820591002435626) (lf 15638257863) (lf 15638257863)) (lf 3408241) (lf 1008889885857529880))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527082313574408159256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638579237) (lf 127558315720774) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577781927) (lf 828760191998033970) (lf 16577781927) (lf 16577781927)) (lf 3539313)) (node (node (lf 5033287691) (lf 102262098051118) (lf 5033287691) (lf 5033287691)) (node (lf 32439015923739) (lf 828737102253850632) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121147479) (lf 129757942218820) (lf 8121147479) (lf 8121147479)) (lf 878304192119652376)) (node (node (lf 14429905047) (lf 119854284357704) (lf 14429905047) (lf 14429905047)) (node (lf 8634058124478159274122) (lf 114358605201420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8658067569) (lf 1135014320561684532)) (node (node (lf 1319065) (lf 108858027065364) (lf 1319065) (lf 1319065)) (node (lf 1843405) (lf 6789203550022498926628) (lf 1843405) (lf 1843405)) (lf 3506479) (lf 963853888912556048))) (node (node (node (lf 1409359877) (lf 8265060162915189489688) (lf 1409359877) (lf 1409359877)) (node (lf 64325524299813) (lf 14966227026) (lf 64325524299813) (lf 64325524299813)) (node (lf 16040943819) (lf 127555294871602) (lf 16040943819) (lf 16040943819)) (lf 3539325)) (node (node (lf 10537246859) (lf 123152819290158) (lf 10537246859) (lf 10537246859)) (node (lf 68723570810909) (lf 909801899304763400) (lf 68723570810909) (lf 68723570810909)) (node (lf 1693419988264583224) (lf 129757942284396) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 107212853067804)) (node (node (lf 1946378259) (lf 9298276029010826690656) (lf 1946378259) (lf 1946378259)) (node (lf 12322920488879339945998) (lf 127554489204756) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3318163) (lf 963877535123947578)) (node (node (lf 1368103) (lf 122606553022500) (lf 1368103) (lf 1368103)) (node (lf 1827035) (lf 127554355232804) (lf 1827035) (lf 1827035)) (lf 3309885) (lf 4832215056))) (node (node (node (lf 4764803079) (lf 1116978477548290076) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957911) (lf 828737101985120264) (lf 101717107957911) (lf 101717107957911)) (node (lf 15906676941) (lf 114361558270008) (lf 15906676941) (lf 15906676941)) (lf 107212852920336)) (node (node (lf 1224988445433233416) (lf 8265060178308352278580) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11953940561512800755778) (lf 114358604693516) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 9298289549712696230074) (lf 100066497314862)) (node (node (lf 10477894764999764770828) (lf 1004413776705437704) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 50033618214931) (lf 114361557778452) (lf 50033618214931) (lf 50033618214931)) (lf 3326229) (lf 136352529055816)) (node (node (lf 32438747488267) (lf 122607895085112) (lf 32438747488267) (lf 32438747488267)) (node (lf 1876163) (lf 801731997163995174) (lf 1876163) (lf 1876163)) (lf 3162451) (lf 1135007169977434128))) (node (node (node (lf 1140924421) (lf 819754091852234798) (lf 1140924421) (lf 1140924421)) (node (lf 8120639541) (lf 747672309497905160) (lf 8120639541) (lf 8120639541)) (node (lf 1657395039200723052) (lf 13959594044) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 123156241842192)) (node (node (lf 10182728842672787832836) (lf 8265105215404137693238) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 180324806475784) (lf 936849886958518284) (lf 180324806475784) (lf 180324806475784)) (lf 1007735) (lf 138549404860462)) (node (node (lf 1826977) (lf 122604942295052) (lf 1826977) (lf 1826977)) (node (lf 2039961) (lf 114362765885460) (lf 2039961) (lf 2039961)) (lf 3490079) (lf 1117012567442522202)) (node (node (lf 11142328850567594852366) (lf 7785406524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852564517) (lf 1062963872409681958) (lf 7852564517) (lf 7852564517)) (lf 3514795) (lf 138546787516432)))) (node (node (node (node (lf 1335429) (lf 9297969744653746339864) (lf 1335429) (lf 1335429)) (node (lf 33538661834773) (lf 122609506795594) (lf 33538661834773) (lf 33538661834773)) (node (lf 15638249700) (lf 127555294691378) (lf 15638249700) (lf 15638249700)) (lf 3252619)) (node (node (lf 11476885643) (lf 7516782638) (lf 11476885643) (lf 11476885643)) (node (lf 102816351084699) (lf 74771354583048) (lf 102816351084699) (lf 102816351084699)) (node (lf 16712130803) (lf 1062977068696698950) (lf 16712130803) (lf 16712130803)) (lf 918841536568459288)) (node (node (lf 31337759285257) (lf 136347495825480) (lf 31337759285257) (lf 31337759285257)) (node (lf 59928551710733) (lf 1062977064804384780) (lf 59928551710733) (lf 59928551710733)) (lf 8657969249) (lf 918841538581725238)) (node (node (lf 319523) (lf 6376013844) (lf 319523) (lf 319523)) (node (lf 15101173917) (lf 1044932981091090468) (lf 15101173917) (lf 15101173917)) (lf 3277107) (lf 1116976278524854288))) (node (node (node (lf 2483134469) (lf 8265105198911463276568) (lf 2483134469) (lf 2483134469)) (node (lf 101167217918116) (lf 129750157590623) (lf 101167217918116) (lf 101167217918116)) (node (lf 9224444023324234301610) (lf 114361557811256) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023)) (node (node (lf 1171471) (lf 138546787516462) (lf 1171471) (lf 1171471)) (node (lf 516151) (lf 114358337044488) (lf 516151) (lf 516151)) (lf 16712130745) (lf 107212853280796)) (node (node (lf 10537361547) (lf 1004379691844468744) (lf 10537361547) (lf 10537361547)) (node (lf 131405666967751) (lf 93466273333268) (lf 131405666967751) (lf 131405666967751)) (lf 3244301) (lf 102265521045562)) (node (node (lf 126456052375714) (lf 122606553301028) (lf 126456052375714) (lf 126456052375714)) (node (lf 193522637217886) (lf 936859784173928484) (lf 193522637217886) (lf 193522637217886)) (lf 3227973) (lf 136347495284752))) (node (node (node (lf 11208302727) (lf 810733702350274588) (lf 11208302727) (lf 11208302727)) (node (lf 828762948696850582) (lf 127552475791368) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7584211051) (lf 111055641018428) (lf 7584211051) (lf 7584211051)) (lf 107214463729680)) (node (node (lf 1812111379) (lf 963869283820683316) (lf 1812111379) (lf 1812111379)) (node (lf 11953940561512599404548) (lf 1044925282898968588) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 70926889558125) (lf 13086818350)) (node (node (lf 10805813389) (lf 127552476405768) (lf 10805813389) (lf 10805813389)) (node (lf 12470512453668770955282) (lf 4563894292) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3490073) (lf 1008918479804039244)) (node (node (lf 15772115115) (lf 122607895478328) (lf 15772115115) (lf 15772115115)) (node (lf 1892547) (lf 936849888703348774) (lf 1892547) (lf 1892547)) (lf 3293523) (lf 113254932742160))) (node (node (node (lf 4899151881) (lf 1008905279020367918) (lf 4899151881) (lf 4899151881)) (node (lf 101717107974297) (lf 765686707470549000) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852679219) (lf 15570206780) (lf 7852679219) (lf 7852679219)) (lf 136350381572112)) (node (node (lf 10182836931263069331460) (lf 1116992771199991862) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 99740291233317385855918146) (lf 114358605021196) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 115457138689183988937637950) (lf 98966985834548)) (node (node (lf 1237135) (lf 76972189958156) (lf 1237135) (lf 1237135)) (node (lf 50033349713947) (lf 129756331606036) (lf 50033349713947) (lf 50033349713947)) (lf 3260709) (lf 1117015865977405536)) (node (node (lf 32439284424723) (lf 13959422020) (lf 32439284424723) (lf 32439284424723)) (node (lf 129757943210148) (lf 1044932981493743658) (lf 129757943210148) (lf 129757943210148)) (lf 3309923) (lf 702645109585575960)))) (node (node (node (node (lf 1335431) (lf 9150404799263056248856) (lf 1335431) (lf 1335431)) (node (lf 64324987412501) (lf 122609103437898) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925227) (lf 97862038356018) (lf 1925227) (lf 1925227)) (lf 3473785)) (node (node (lf 1155085) (lf 1117004865827602478) (lf 1155085) (lf 1155085)) (node (lf 102816283967642) (lf 74774575808520) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577650871) (lf 127556905484362) (lf 16577650871) (lf 16577650871)) (lf 981891931351760920)) (node (node (lf 10330428896601853558792) (lf 9150593979034708475980) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 114912724082829) (lf 828752495148040212) (lf 114912724082829) (lf 114912724082829)) (lf 2105569) (lf 1008906383028650038)) (node (node (lf 1368227) (lf 129757338238996) (lf 1368227) (lf 1368227)) (node (lf 2072733) (lf 936849888569131044) (lf 2072733) (lf 2072733)) (lf 3424567) (lf 819740897712504848))) (node (node (node (lf 4630814725) (lf 1116976278525575192) (lf 4630814725) (lf 4630814725)) (node (lf 12148162724) (lf 630578719186059272) (lf 12148162724) (lf 12148162724)) (node (lf 62129722662989) (lf 101160573239352) (lf 62129722662989) (lf 62129722662989)) (lf 13086605347)) (node (node (lf 3154239495) (lf 8264961099116549947444) (lf 3154239495) (lf 3154239495)) (node (lf 17181376672) (lf 127552476577800) (lf 17181376672) (lf 17181376672)) (lf 8389615707) (lf 1008895937198424092)) (node (node (lf 8043618171440365453450) (lf 1004392885984198664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8191291231262545068174) (lf 114361155076116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3375377) (lf 117660831105096)) (node (node (lf 2617548809) (lf 127558315458598) (lf 2617548809) (lf 2617548809)) (node (lf 1585337444088922144) (lf 114360216092708) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3162439) (lf 963869282075574288))) (node (node (node (lf 11208417415) (lf 963856087936204828) (lf 11208417415) (lf 11208417415)) (node (lf 1107986125593821334) (lf 738665109706276872) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7449960495) (lf 7785185340) (lf 7449960495) (lf 7449960495)) (lf 10939334672)) (node (node (lf 5570453523) (lf 9298167918430513791028) (lf 5570453523) (lf 5570453523)) (node (lf 98531217785703672605851654) (lf 765688910251900940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 14020102025499227553852) (lf 117660831105070)) (node (node (lf 516129) (lf 74774576095240) (lf 516129) (lf 516129)) (node (lf 12618104422856248672278) (lf 129749620326420) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3440925) (lf 981902379597906006)) (node (node (lf 1941675) (lf 122608834625596) (lf 1941675) (lf 1941675)) (node (lf 1925283) (lf 127554489384998) (lf 1925283) (lf 1925283)) (lf 3391835) (lf 1117004865827602448))) (node (node (node (lf 9195012228) (lf 837769590141796398) (lf 9195012228) (lf 9195012228)) (node (lf 136901614297241) (lf 8707628889501600137224) (lf 136901614297241) (lf 136901614297241)) (node (lf 16846315699) (lf 127556905418820) (lf 16846315699) (lf 16846315699)) (lf 734172511369134104)) (node (node (lf 3691192343) (lf 102262098165818) (lf 3691192343) (lf 3691192343)) (node (lf 99740291233317385788735498) (lf 127552744620044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105567) (lf 963869287243235380)) (node (node (lf 2214830105) (lf 76973599350796) (lf 2214830105) (lf 2214830105)) (node (lf 14698504347) (lf 129750157590548) (lf 14698504347) (lf 14698504347)) (lf 3424553) (lf 136352529055856)) (node (node (lf 102816619602099) (lf 15571083332) (lf 102816619602099) (lf 102816619602099)) (node (lf 13208400242012120989734) (lf 114360618287146) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342701) (lf 837753097467314200)))) (node (node (node (node (lf 1597579) (lf 83570400493592) (lf 1597579) (lf 1597579)) (node (lf 31339638464533) (lf 129757339058284) (lf 31339638464533) (lf 31339638464533)) (node (lf 7181262891) (lf 891810590539431986) (lf 7181262891) (lf 7181262891)) (lf 3375485)) (node (node (lf 42333143965709) (lf 117655261069358) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126002723126591642) (lf 1062924286098440200) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 70926621122617) (lf 15570960466) (lf 70926621122617) (lf 70926621122617)) (lf 107212585173016)) (node (node (lf 10805780617) (lf 1117010363386036310) (lf 10805780617) (lf 10805780617)) (node (lf 14027432077) (lf 127554354970644) (lf 14027432077) (lf 14027432077)) (lf 3227907) (lf 1116999922186387510)) (node (node (lf 10773348927598900822020) (lf 1004411579561197604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 778331) (lf 114360215633956) (lf 778331) (lf 778331)) (lf 3391803) (lf 85769423388688))) (node (node (node (lf 1105927) (lf 85766739181596) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855654) (lf 8707493781512778776584) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 13429788191944845590604) (lf 1044943977549709368) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 123156241842243)) (node (node (lf 9346855575561) (lf 98963563282484) (lf 9346855575561) (lf 9346855575561)) (node (lf 614467) (lf 828739301008375820) (lf 614467) (lf 614467)) (lf 16980599003) (lf 1116982328255512604)) (node (node (lf 33537051025421) (lf 74773166522376) (lf 33537051025421) (lf 33537051025421)) (node (lf 123159329751244) (lf 101159096746004) (lf 123159329751244) (lf 123159329751244)) (lf 3522833) (lf 7516782627)) (node (node (lf 162730271342600) (lf 122606955495466) (lf 162730271342600) (lf 162730271342600)) (node (lf 106994141370981130044981282) (lf 6567806593440074252326) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244363) (lf 1135006070465789968))) (node (node (node (lf 1122313) (lf 1134992876326420508) (lf 1122313) (lf 1122313)) (node (lf 3825655833) (lf 8707601867903835865096) (lf 3825655833) (lf 3825655833)) (node (lf 16040911055) (lf 1062960569982206012) (lf 16040911055) (lf 16040911055)) (lf 113262784528400)) (node (node (lf 29139004465171) (lf 100063074910262) (lf 29139004465171) (lf 29139004465171)) (node (lf 1035941177349128326) (lf 801717704989229068) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1056891) (lf 10939662382)) (node (node (lf 86441664369572614215221262) (lf 738667311078342668) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 2040023) (lf 15569813524) (lf 2040023) (lf 2040023)) (lf 3359007) (lf 117660831318102)) (node (node (lf 1941645) (lf 14965948476) (lf 1941645) (lf 1941645)) (node (lf 7852630117) (lf 127554489450534) (lf 7852630117) (lf 7852630117)) (lf 3408225) (lf 123152819290128))) (node (node (node (lf 1006739467) (lf 1116992771199516718) (lf 1006739467) (lf 1006739467)) (node (lf 1116994424628740248) (lf 936846588155150344) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 13724918087124272316468) (lf 15570960452) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 810737553325326360)) (node (node (lf 10268893319) (lf 112157702848584) (lf 10268893319) (lf 10268893319)) (node (lf 8634058124478226456770) (lf 1044943974596919308) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2023663) (lf 1008913530995081268)) (node (node (lf 6509830169) (lf 122607894986772) (lf 6509830169) (lf 6509830169)) (node (lf 16980386011) (lf 1044926384021225508) (lf 16980386011) (lf 16980386011)) (lf 3309867) (lf 83565970915344)) (node (node (lf 8929061900174174208146) (lf 14966227012) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15638257831) (lf 127557308858410) (lf 15638257831) (lf 15638257831)) (lf 3441009) (lf 83570400280600))))))
set_option maxRecDepth 524288 in
private def p18318 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c629f86068c5f0f9469d462d896e179a315c509076d18a626a83df09ad0ece1ce83b28c4705ec674462184c232aa30ec3e7198d01f6131807c8c2b0c4468145278112149a307c2b11a11182e0c68cfe859f0aec1674603857633ba2f3c39f19c9176e0198cbe8b570f9c66845a9806a33620f3c2b103cd07360c881cc839706440e542f7857e0bda121c2af048507a615881e883cb0ac40f242f3857e0bca11fc2af047d067e0c6819e83eb064c0fa42cb85760b2a1a6c2c106990b5615e82d485af0af416b42d9857a0b621a4c2c106910d2e160834a86e70e7c1b9432787460c9a2afc5ab0abd166e2d5859a8b1316ac2c445518b56154229fc5ab0a7d057e2f3815e8ab7179c2ad453d8bce14f22a7c5e70a9d001e2d480068ae716a42b945358b5214d2295c5a90a55164e2d485928a4b176c29245338bb614ca2e7c5db0b9d180630186008b0b180c2c245d38c2a174a2ddc6150b7517e631186208baf188c2eb459f8c46167a2b4c62b0ad114a631585288bab18ac2ea45c58c5617122cec62b0b39165631585948be317e430545a58bf216922dfc60f0b7d14be307852e8acf18742b345198c3a14622e3c61d0b8d13be31884ee8bdf18b427745ed8c6613ba2f5c62f09dd15a631484ee87ef17c41fb43bf8bda0efa2b3c5eb077d15962f783be82bf159c0af45638aca057a2afc56902bd15562b1815e8a53157c0af40078a52001a292c525000d148629080068a3f147c00345198a32001a1dac17b073a0ed42ef86230aaa04a40a48621097213542ee862b0b3a085c145c2ad05150a36156828c86e30e7c1b8435787420d5a1acc3a106b10bc615f82f085eb0afc17a42ef857e0bba1a7c2c1069d0ebe1ce83ae87630e741d84d4f84f234326a6c18119e9340620f8d0099db0b146764cc38576330a669c3e319a50c0e1628302834b06540d2433b87560cea183c2c5060d0c06162830085ff0b1417f433787560cda19ac3ab06690ce61d583388367065c0d941af832e06ba654c199195107e60cd81f883fb066c0fe41ad832e06b2170c2c305c10d6e1d4835a8403066c10041fb833607ea0ffc19b03fd07460cc81d085c70b0c17142df85860b7a16dc2c305b50b7616182dc860b0b14182437b874e0dea697c2c31a5d352e06881f3179a03b26a4c5e10a9718542a545618ac2057a6a3c035059935160768d4399f60b326a0c0d31a3515de30a85768b2f18542cb4d3f8262054269ec1ad035e00241e081a49a7711fc1668d398b66183269bc0d11a3534d667585749a6715143064d31880e0ffc25a4d2f80b610241714d2d8336130425d8200859b0aec1664d2b879e00640d84d2982520522693c3eb082115762d5855c9a4b130414c43b7873a0eda691c101049d34862f086138c2a184a68fc3ff0819347618583111609346e15d803501d633ec166412f825e029c0a84d1982c205a4091417182ce05c40914d17880e100c28141f3832607ca68ac1830245344e260829a9a23144c15b4d0f832e0ffc0d74d0d830e0ada685c0b3055e11542878cdf0b9b11a42c0c5cd0b01342605981e89a0f141423d84d49a0b064404081cc8a4f0afc20f85271a01340e01882ce9a03064404481cc859f0f8416745b38bb616ca67fc0d3006608ac65f8cb901d515162ed854499fb09ac23f4cfb8b6a151e2d48546898f0f2c1e684c6992b102464a4cf98a2e062415b4cf788aa0ac405981e68bfb119c31086230bf933d61ce850f076933ce0ed8aea99ab0f7c66a4bcd8b1615025d5c2c307560ea4171458b8c3a162a5bdcbab037606e45bd4bab979a06dc5ca4ba997520f9c1f18c8a97532ea41ef8baa99e333c464083e5194933c61ef83e119050906157824099df00ac1654ced81160c02675c62b0b0133a61ce83b5028e338e2ef8cdb8c461552655c48919b506c60cb81b08607022c1814c95832e32aa63acc951902338c63a4c95992a0c341858b0a992b32541888b0099cf056c0644ce582560dca671c30f06162bd2670c45508d1337e22a81a903d1337654d8aad062228ea2f2c5e70bc9336e15781a908aa07a40ae824299b3085c06880ec99af17d42b642c785760b1a66ac4d1087d334e0c6802f033d33460c68227033d333e15d82ce999b107421e4ccb887e33262d785f58c1e17d2663c227198b134424045238a46182c24045bd8b7a18742d64cc387ca00d41674cc181a603b265fc3e70456067a1d9c17b02be0ecc2af862b0bb932f6160846d01a60d3a65dc0ed197315bc2a1c5f90a8532de2de861d0a5932d607c8487023212a4258c54f0bce186203ec2af01ee122412184a90b2a18ac308407b80fa002403d44ad895a12c42814cb3858a10b4049830284df04041378122996313bc23486290b9b18ac2fd45b78c3a16f228dc51b0b6d15ee30e857a8b73148c2e6458f8a46163a28ec51d0b71149e17985270afd170628384688a4f149c2e04caf8b1a15f6307857c995b05fc1ce8069076a14ee06681058bc6040e301853a81ff0414081802281fb03fc07e80229957016c0d9461f8b3a18ac30f4ca9811a0742103c2c5040e317c627c311189d081e187830d18a908161028ca9195a2e8c1038c12840b32ac10e820504322e42656c20b04422e22654cca9195732ac1088227170d32ae5cd820d181532a65c98c07042a30ca164c2bb0591) (ReplayFast.packedGroup 6 0x20b425b85b7006a0aec0b3892b07520e6c1d58a1b063e0c744b98a290282020c2678e050646281c69789b705ba063c01f851886470d541a98325064618ca419c99313ee288451680351986034c22d482f874e0e9441684c9073204e41d4899313ee2884516803507ca034c23680e70a8a18344f083690452379a416c993145a27841148a2d13ee288401a83e501a611b43db47d983be28a23dbc0eb082f34cc240433f906a202423d883282cf059c4e689f7132600d45108a2d08da034c1118e0106990bfe1d383ab19da0bfc1808e1b12e6105c1e5801314522eac50382bd07c20cfc66586148ebb05ec2c1c7b7076d116e67d80e6867f0e9c1d58ced1c3625cc1888a2882cf059c11fc3a507560cfc50d4167905a0ea40b3875d0756246c12c827904e609f446788e9123e278444f87db091206a4059845b136e07a469e85831352165c106823e82cf24ac1d283a9075609cc13e882f02ce2464473891d113a1f6405a8cdf1083142c2e641678726059a417c3a90756115422988988fbb143c6a687b79aa211a20b3c9e104e609e40b3816d0f6e02ac0a847b78752210441787b70fba0a9c3cd4841908221b415388a2905f060428783a91a1635fc31588ea905b0ea441883a9074a20bc28783ab105a114c23486050bca35343c34e1b874e0eac70cc42505fd385e2628135053910f620d83e10879385669083b69acb016c6b24bcd979a07d252ac4b3082129165228215042e290a522ca450456295265dccbb19a5384e11481451981384621683049c1f0ee419f4e0d81060c3c0514e058106106c7024e0b845233140a2860d0a8a3302704c2450365381e26084dc9c0b0c3c1794e03848a07f2700c5d11bff151c0754dfd86220b2a6fdc4f909e613726d6c4971b5937e60178029146d37de0fa85a9054a12026fac3e9006e067a6f9c6130aad37c6185841b087d37be00281f49bdb14642a04dd78072375a00dc00d003602b221ecccf199210f2662c46d198937ae00d82009bd3020c1794dd1850637426e5cdcb0afe14cc6e64de7893611fa6f2c57b0399378e2cb85549bc30f2c2254ddf8102028a6eec3b90689376e20f82f29ac736bc6b185989bb3034c236834c8b9f173c2b84dd780ea375600980ac9b87333c6e185b499670ca46594dd3810602926e8c0010006073465781f499fb33f40754dcf81d634cc23f4dcd810202926e5c2831b9310746824dc78a5e15b206bc47301ae0d326e2c46f08fd370e2b9819e9b83013c0d64dbf88aa119a156c2ad097215a223ac47708e9135e25c84d69b7b2d1c623822b172d128624384a09b7704542a58db98bc20eda655c509195536de09484b9051536d60c083b681f7123407d82429b6707ac11b4627854a189a6d8c5e10bc6184c30084a909d6118a2cdc59b0bd1156630085589b4f098c6d34daf84c603dc244824299cf184409482a50972339a6d6c10706b536ae0bf81189b53121c2524da781ee36962868d4982fe35226d1c27902453656098829c9a2701ac6ca446b817611aa46ac0fb11a9339e2ce828c882b04c4689441388260f0420a455b82f214f42ad8ce69b43027c0bc8d9f8c56367608280c88ac7158c0644d9b830235726cbc06b023136360ac828c99b305ec3154cd1896e135a655c3b719a2135246ec50919b123660ae80ca91ab1234120487390e60462465c1ff04a522e62ae814a8c4f04a425c8627029521ce2a585548a4b028c261c5350b69049e292857e81bf037c09341cf8986073c14e4851995601ca406cd7f076d175e2eb85de8f7b09cc67c438f90e6236442887bd071e23741c88d8b11a90e3e46c887308aa1ef405982b110a2363428388d519f20e3c46584391b2e119c45c860504e614f44068d3b82fa230603480ca90a32364439885111ba23041c488d49183362c3de48518f7a21440bc8d3b118136666ba82cc8b1f0fb420840f381ea03cc0f9858f0a4135f60948d7c9b2f115466f858108cd35f61528d7c9b2b03dc08c4d9380da119431880cc9b23025c0a845638206158a67fc06d19fd35de6bb80ca9b1f14d42fb4d8d91b21ef44398d8b8a1e36266bf8d4c864f0bb422d832688eb11d42814d87806202926c2c5190ad6067a6c1c5e10b760b9a314c2a50c51360608185e3076135fe2f1860119c135f625c828c9af701ac0654d539aa6119a6bcc18100d635261db8d49023135de2a585389aeb15cc2da4d7399d614da6b8c16f024503fe07f825486f713141bd4127824e05221acc0fb06b118a625c8129055a14240bd839d0bba177c2ce8cdb0bf20a3414581490296135c26a86290102107423780d1013e10f42f9857b0b16159c0e581f3091611642b4462789ae15762ae86269adf040412a4d6d809e06c2673cce7029535ae1ff81b09ad3048403d4d6781f204626b2c40905c1335e1f18cd319ae10fa6b1c5e5076d11ae17e809488cb11ac27184649ac305ec1db4d5f89ae13a42334d5d9aae032a671c14b19c60eda6adc5190b59356601d8cbe9aaf040c2f183b69aab32ac03b4d53876e35462f286049a7701b443988d90166141c6708d098c62032a681c45b03d133fe065863108d133be2dc85b099d30c345d24ce581da00140524cd9876e135c668c5f90bbd331e6a68105019532fe1f681a49957012c02681728acb14942b2453b8a763532319c15f0bd9)) (q (ReplayFast.packedGroup 6 0x395e1f6840e9bb72ad40dc8bea9b332fac5dc81b7156932461728c909aeb02246ed4565959e06dc56a40498092159268dcdf507d200dc6cc4bd187ca346a4b9cdf51aea25ca5bfcb7f14ba2a340da8a6a96ff2f440dc81bb16fd2f465cc81b717a12a06236846f1501395623684809ca72a4c5d081b717ad2f3e1fc8b9787d6103a5bec50f0b05296e52d8b9694d3310c0dc8be494b72df45348a5a96fb06e40dd8b7c972f2f3c5cb81b7151539467288aaa94d306d45344b85970a06dc5e24e51976606dc5f24e4f806a18ba525c033149539361f08ba89aa335442324aff85ca2bfa725c4b702560dc2724c50d1c2a20ca04ac16902de025407e4ce38302027c6714e478a0a0eda30fc61f1af9391601c80ac8abb0a9c2ae4e43844a2dc2720c487064938ae0fb8e2b0535387e0248e1e9c7f00e403a4e3d83020d1a71dc00f003a02b26eac0091ba938e621c8d5296c30c345b04e3788020b6a71ac20f1815301e6198b3f042e301a05ec009001602f2719cd511c4938ae0b482528c3f187c26b455d896e04ac2ae4db799be129a683c3b918c9332e07b84891b6d03ee0d480fa98bf06a45354461879a0f4c230455d8292157468341598a12038c0ac445f8a0a05ec22f4bad832e066c128445f854e117a0acc177076e17842ef854b19b6056408a445f88f638ac1db445d88be1172270cc5f19963152255cbad05ca2e9a253c4ab09c2129a718c487095138be28483ae9c5b09846764e2b8bc2177c30985f9094a139c683491d81ee24722b0c59f0ac1388e6d683689a9303dc2848d4884af14341db4107820e095a6e1c2750969239e4738e231c562eea475c8eb176e2c7410b8b8c948b29146e14e2b842e08ac5c744b181ee098c2588cec9c5303dc6a44e2781ee24aa6b1c17f1ac5389628783ae9c47239c58f4e218912098c2544d538a1e354a258c4b10231387e1fa82d89c3b0c2c1674303862e0c0a70dc11909621292709c10704a9382e285807c818b14340624c8f956a321c1728c8e818b06041db8105018930f661a8a8b05ca30f2700c595048537fe2f283ae9bf312cc2094a45833a291452882131509046e27d84f509b9045e08d8153022d05660ac81489be308ac44c43b58a120ed26f6c35b06d1379e02d81b09b87291453048e981f203dc4744dbb82fe122407b850d076e17846dbc54b0b2e184c4958115042e12926d1c50508f61292319c48901ee18ca6a7c50d02fe0eda69ec30b0c0534ce29a8e0c9a5f009c52c4d1386c60d0a676c489095110b621684a899bf184c2ff4aed95da0c2c5754ccb861a2bca662cded01d90cae6458c9d061a2c4a181c32b060532ee07c8d48991b11bc06881f4975703440f94a2d878a0f041228e09002a0802514c02f197528861148cc494370f7c705443d861610f2509c17d1a250ed615183b492330fe448c489f8302227a298c0310a61281e0168e1293ef0f846f849e1830e368a193c0b9064d27360ca8d3c936f0ac466f49a98a1a01f24b9c3e912e5264e01b8df8931b0a946db4615857618522edc18d0bb525f62898d4e92e700dc165489987d222620e5c081083a072a4a8c3f907f6140a495c48904812476037825f1b55102e1e783c70815246e02c82dc923310841f583da80ab01540b9469595561a5463f48eb91d6084c1158c2491d72dc410a8b3691cf239c615822b1675239e10a821316e91a561728c8c8d271a4c34a83da914722a405987e088bb11741ed489f816636746a6489d81220ddc1824899806e370a436c185056d20ce2868da883e711bc0f9482f874a0eac1a1482d890204e426483988fb300e403b4745848a07f400a8e0886a726341a9897c8a77060429d473b88da11fa2f5c203034917662ec8cce8987130c16545d98b6a14d405245218632386a22dcdcd09860b3a216c6130bd50c6e18d8cec85af01241fa82d6847f11b420b8cc080030004184823e800300044fb436f8b721482000c5d9145a0f9466785b10be228842368993000210b423f435582fe0d1e2868325876e0c8e69084a880030e941d4800102120bfe24d836885eb03e40bf85091b750b4e1358cb482cf16f416740019326059c00280010fb216d42a380eb085a28b20b3c7d90b6a151c4fb8993006a059c17f8a1308b6106c18585ad0b6e0bd4510834701ce0dbc17982bf064624ac1d28a2d06ce20b44a8882f140e0d541698047064a001c39d87450a1a0eca417c3a9075634bc16e89b7007e063c00347d988b627dc17f8a1306160b3c2ecc0351325116e22d87d912e5148e29185b08a630c34667445b8bb2264c516853108b520b6191812114422734069822301d5176617f8a13061a27da298c14513c1116e01682ff1426020c05285310a8603bc216c22913c10bfe17f8a20873737fc2da42ff87560e9c17f897319da0c5c50d42ff85fe264a1a9c3a70756024c216830685ff0bfc5148e1b062a286a17fc2ff13ee0cfe01680d30582116c30a42ff82720d4c19f82ff13ed0d4e1d283a709920e6419fc31314350c8e0b383a5105a132441783091066264c4fb8a21145a034c01a846d198616b42da85c70a8e0d3c07584b70406088c10b89cd0646284c2f38319063617642ea8a2912e6165c2ee84cf028223541db881304ea0cfa191c82f061220cc5108a2d08da264c06989f7198616b42e3834f0256) (q (ReplayFast.packedGroup 6 0x11e60bd83b70d92051e6bf871c817f1424095817b076e177c66d84b708f2051c2f0854b058608ec6d684a501f2044c05f83b3056213b43ee86e0894b1d7c6bf8e6288f319b428483b70bca0e74161864b0562115474d435b9d9a03c4284817b076e19f46bf869e81e33b3428480210032007c00880f10cf20e541c280230d2e12dc1ad8691075e17742e283270cf90d6e33e82b10d420eb41ce82c3058a0da46d683af0d0a17742f18489020615a4226833b015e05ac0b286430302364406440f19d9a1424161817f01e20edc2f0854b06b61d846d6871f123a1d1a1adc3ad06a20da2078c0f10a9617846a740f19d9a0b0c0788dad1d9503c6135817f0a120b0c1db85e10c2611e424b811901e203e4389835b090a12a223cc5091c423b42238c47108f21292768c70d00d6194a767ce210e293b36351817f0ef614341db85e10c260b0c7658dad1c421c8a765c3ad06d1398e16186c91b5a1b5a35ac6c10d4e1ad435e86b3056212dc73146b38586121c24486b29d930a5c14c816109e20ada743c7571b5a1c52655ce87195605fc33c4d11830e1b9407d8d110e3d03ee12d80fa9d8f007c0088387071602b2762c4b9096e1ca2761c2b10db93b063b2837b0e593afe22a86dc9d7b02cc368422f84f208ba6b9c0691ae53aee13c8cf89bcb07cc372441f81060c3401783e9083e333c6f285ac9d730ac43624eb782da140a375c6eb1b5a1be275ac49504a132be14181f5195e3402298c5b70b5a14c2759c131052d3ac61f485309b0b063401780831b0934f61f08d3c9cbb0f1c0088e5d03493abe6d687609d5b0b9457e4eab855e0ac43644ea982d605940a84d9d830236741db4ea786f60e62752c21504253a8e0c38d1184e63442343c69706f61a1a750c2c301ee03e474fc7191d3b36b43ad44678862119a74dc5ed0912121c330c6531b5a198274ace950ede143c3bb4e958a1614343b54e89830a3442359c6ad1b5a1aca232c46500da3422732c53d0195397613d8cf89c8f142c169462999b20ed43144e13854a135a703c09f0a75331e0c08cc69bdf0f94744459b82fe391c2cd8e26962b2c541138212962b37bc5908211162937be1078229172136ae26d84d90a05187e152861e9a4709cc69141538912054a6c1c2731c25350e28884b4884310842118502892f03dc1318daa8927124c24b827e982f144c703413d9d2a2c22067c13d019e03b21acc2831bde07321abc2eb091a0d641ab82d106da0cec22685689793360c67a4b8b8a1e203212bc18104ad134e2fe84d28007350c0014107892e041a59ac1871cc929f6009800b00ed246e194891a869f0c441878c150612306459a8a7d17920ffc20783c307da30745c585db0ad6171c74d830506d639741a78c169d37004c0d8437588520dd41824c098652016a53ec31118323a6453e8df90372302274cc07b1bc707cc2094215842a089c1158b328427378c10982251825378e5ac820d167909de24a82769b9f03dc6f18e26866f04a4152814a83e7145419b41ab8b16063c23780d10ace14640d581f28bd70fb42f545d7878a112a066c46d01a6373a063c0c702aa0332273c2af01ee157a1b9c3b70bae0dca145c4e705153a5e0dc84a89d0b35446a64e018a2a3a126c6cd8d048535ce0d480b308aa183c6b980ca8d1f3a5c586468d84ca09ac1c740238d1e1a340114ce986123a347004baf99d22eba74bcc830622329274acc7f06223282212c42506093a4e1f083e5194d3a461e883c908193a3e1eb83c908953a361ea83c70895094e24a82529c030ee463a43258a6a17dc66a41538a1a09840d48ced064a18440a98e009d17107421f41918322020428c4049831e0122292c5250c053a262988d391ca90d3e236834e9d0f05ec65545638166158a73fc3fd05b522e601c8e7e89ab22e426a4e8584ea21b2741c26d19f10a6e09a84c505350cde13e8d0c866b0cd419b84ff02de0d6a1bdc13506f5173e2e7819e99df0f9467745ab87fa104217bc02f0b5502261d1839f0112107c17b42f187460e7c1784cef859a33bc1a4c46d073e0e841a44e818ba215cc2ed4e7f8116008a73ec39f074211b41678cef069139ee0ed89ac85df0e8c1cf841b05dd28be0ee8a2e85e3020c178434b873e0e84069834a9cf3076c4bb4e118076013c03b42df892a140a169c17d00d20b4a049c0931c21016e02d82de9cef124c25a44ab89562972204c80500d21eca16fc40905bd39d6037806d0f0139ce23a81fa9ce301a43f74e6f903601a43e64d038172340a248c1a90c1d123e23484eb09510f6e248848f07b539b628a827b10d9337e66f846884ef09dc6b74cb79c1a32dc7024d9782fa365a2c0c50b016633842c089b69cd70f942d4846f082d116e188845a9cd311540598cfe9c6f0b6c71b8405880a140a733c3c1034936de6db84689cc311542344dc79b8e3732250c4551cc21282420c455108207a2234c50b08d139960808122997332e40724e6388aa15a2730ccdf08d1397e02880768b0709e443640ef8a16160a074c1871a21000e077800301d11d76287875c9cbb034c0688c1694430f7c5104a1b805a286a726c4311c99389e1318e269c27125c7094de78812379a181c427060503ce07b80f29cb73114573831118692f965f281b51765382e0d48e0a9cb300d401b8b1c8807100c0d743f987f2) (ReplayFast.packedGroup 6 0x82078c6b91d8619a409580dd0a5103861c48020818b0d4405cc02107120da2058c50b0941008e0bb817d0c8d008601180210ee60e1c05c875480430084011877b01621c1c3518ecb04d20b0c6d6835d0e4636ec3b940b18042008c383877b04ce0d843b1848706ca1dcc286816f0951008e0118361016212140708761091a031438f40e1890a0d8424384890e2603161398d2b1add02c607a815700460d841b280b101c2031430c85e51c5d038607a815700460d841b280b11c5e178c300850901e502c6158876f0eb6043428283a101e202c430880c584ce368a058c2c50ad20ab425b8ec08047055c15880f500420f641e383d5079e008c05886a1010e14146d1861101c21a6c1ae8693074204542b482ad0189045622a869e81c3021c6d186190bca14141d740b1804203d4011815702b20384058817f08f6141416183b70bc2184c6658833094a36b40a340b181ea055c0ac80e10a0a008401181150d661ae46d1835d06fa184405886b4822b03d40ab815901c211ec08a80190022102c3a180750cda01ac55b4115870a14141c58395021a04543b240e18d8203843bb81f707161dba0fbc17f1019056601080f500460a9c0ac81f701c60a9c23d8b5883ef00641e383cf00220b0c3b783b90e8e104403c8694818b12dc062415781ea055c0fb867d04d21b920fbc6e502ae03d433e847b0a0a1b3c0fb86dd06ba1b5c07c8da90c32153c6cb864a83ef19f41d6836906a236ec731415781ea0d841b281570dca141423d86d70dba36a40b7cdff0c31055e13386e481eb00841c781f70d8a0d9437f80f50a0a055c1918e2e82af0d8437c83a106ca1bfc0ab80f50a0a3ae412c816f0d5205ec1db85dd0ad21154381416f86c21be41d081571d72006400882c3058a060c1c286fb072a1bcc71785dd0b8a15a4193844d0dea0cec0b78077024507de010838f0a0a1b1434081f70de102e676380b883ef193c381817d1cd1055e16284b9096e1bb41bd86fa81eb0b0c24384890dd5021e1ec83c707aa0f3c161848709121a4c6d6868480471a3435082670d010086011836500421dec01183610ec6121c04381870032004433a80771c7a09bc13087228043021c010802302ae142407a8e330eed055e1c28509073a008c1b083c7079e055c20881f704b20984695858309e635bc755871d0d921c4c15c871483ef006400882c304f230e461f82e500ee2a320abc385004614241ce8361040e07dc0ab87370e721b3c3a182b9890e12dc22a8cb0840f09641308d2b0b0613cc6b7870c83ef008c1b087370a123902010c087004607dc36086b30a12081c2ff86130952098435680bf0041081e3538ce10d7907de043850900460d840bd83b70bc2178c30986011a56061c13c82b709e635bc07a81f70dae1b241308e3083ef3384716871c81eb3794079cce10eed00861ec80211a56061c13c82b7046613cc6b78200810f021c3b9873d0d721dbc282876b0cd23afc0bc80dd19fd021e3b78773070a1d940868505072a1d3c07a876a8047021c01180f30d7207dc1c2876483ef021c079876b010e03cc3b7810d00461ae43b98505072a045607a874e821b0b0c24384891d3d03d625b839f08723afc76185690bf636fc36e40f38046006400882c3081601d41c586af07721a52070c5070a0a1dda058c3a1073e1d5a011c0870272008c3b9838701621d5205cc2c519d1008e04380b900461a6c3b7874f0cd2037407080f19d7e1daa070c0e107021d92070c50502ee3a8476182c3073e12dc095815f0c6617b438c84871d39037605986dc804702e41c380210032007c008875300461cd428281770da2197473487508173021c05c40c5858a1a1a05cc13901620b14184839906f61cb415280b906121dac7468439040e2bca05cc3090272007c00880ac81630c2400f8011058a02b46744087858a0eb40788139010e0c24753808706b63b34078850902f60edc2ef85f919b61784309859707b2008416180b10e6602e411982011b5a1c9c1358e3081731b34136870b035236ba058c2a5066e384c2188206810f0d6c76680f10a1205ec1db85df19b617742ce8139073a080c15c82c5010e02e431d86d10e960ac41bd8725054a12e419b898d1afa04a40588cab005a11bc0e380f30a523af432e40b98a1205ec1db85dd0b3a04e41ce820305720e043b3863d0db20ac405c80e1018a3b1439482a5131a35f40948cab08de071c079852901661992062c50902f60edc2f086131d9e02fe13681f7046502e6284817b076e17842a582c304d6045417a80f71d0d02c61528d28810f02fc07080dd096e14240bd83b70bba175409583710c5a17842e9839d057211e405c80f51d560314057815d010e02cc05a80b10c6e1b2436980070b360d5c2e880d681eb14240bd83b70bba1674136823303d607dc4c687311afe1b32062c17b0a120edc2f4839d09ce038406e85e10c260ae47558639076603e407a810d021611c41a685d1018a020c00340b98c96038406e850902f60edc2f4839d056202e41d984e701f20b0c33040b9817202dc04380af05720b0c16286350cbe147c19d85bf0cda113417984331aa511e637282b108f202cc338447982f60edc2f4839d05860ecc27380f91d5e1c7a05fc50902f60edc05f86e51afe1dda05fc50902f60edc2f0854b017e11e407b82630229)))) (q (q (ReplayFast.packedGroup 6 0x1a640348771046a097437e81590eda199c00b800f0ed2141c12780730d3205f4748825084bb066c0cc82a3054e1cac75986b684a306540cb8b7f04b203c40cd8cb514d61d640d481070e2d093e0cd819504262c5437e42358cce005c0cb800f049e08bc532807303e63a445eb422f8cce093c078819b002e06540cb800f035208bc38b823514ad093e1e483d100be01a410a8699048307cc206422f81e2066c00b8197001e06a40da81b70e2e08bc11acd2300e508be1e483d1042a2a1c13a840c842b06540cb8e528427066c0ca822e840f12cc748420580da01bc32041b394ba226454e416f8aca28f20abc017001e01da0a3c017032a065c007814707920f441b1840c828f01dc72941158336066475940f1840a03c43638157022a051c365819b182607b43618159036503c6102819701e209d40ab8017032a0f240b740f18336065c128824f09e603c2102c19b032e081469186c6840b07cc10286e302ae09847488c30840b09e436181470d9607b40ab819b1d22303a0abc1470d96066c0ca8157040a1b0c103867b03e609cc74886c703da2e3c1128b3a840f1b7c324815704b204540cd819702fa01a410386c7020e09d436a86e3090e03e42858e1a840f051c36582050d86005c007810900e619240348115033607b4542420582ae09e433d827b028e1b2c0cd80170332003c32480731d2201a40fbca7505062a0a0abc19b032a055c0a386cb05420a8c3528e890dcd055e11886c2822b066c0ca8115046e1b0a088c17d00d2044208ac1150293066c0ca8b14822b051c365819b002e003c0ab86c3022a1b9c23d86e30c92052413a827d0d8e19ec03981ed00d229ea0a4c1570d86066c0ca8204822b04543528e8902ae1b0c0cd82150c92051c365819b002e06540078b8903da1b1c139867b00e601a452b4115829204540d9c017032a0f240cb816f87a2003c039840d1ca5045608a86e701d20454373897d0d86051c365819b04e61b1c0f68215033606545c44149833606540ac86c3029208ac10b80e304462e1c13e867a82930d8c36d817b02b2051c365812902920d9c2a9859d0aae165c36181470d9604a433d81b304b209d436380f703da0a2c1204159833606540fb411582b205bc08a867a83ef09ec11841158272051c36581b304f604520d9c19b032a065c75a82350d8e1b0c12e81ed01c62cc20b7c36702b31b8c23d86c302af066c0ca8236828f066c0ca82370336066475986a50d86349414b82990dce058427882a7056e04540cd819504262e8a09acbdb174606dc54b41158d4a1b0c153819b032a11ec371827d0cf6038c079c2151631008e09a802281bb165c6d98e2680f32a045428473156501261fa804880eb19cc03687488047066c0cc84c5053d007e1f5844a8033314c1728a928023004400f801904f607cc67c80dc8033004408a8079003d0046011801f00320f1c1e78011081e01dc03a827b03e603cc5464075822a01d43278d8b0d8904b61f282cc822b007c1b1801f022a0d9c06ec69b1d421cf4011866901ba01ac0be8d771b2d045608a80750a1e19646a68d7f0d9d0456101801f00320f1c1e78011081e06946958077022a04b43258b7f14d609d40d48652825b34ac1e383cf00ea103c2878023003e35340c085e3020604b406580b30cfa09f45bf412d830201ac46c8d7880eb01d438e8011003201dc00f812d0966045400c8075079e06cc53581a90dc104b608a8011003201dc1e78023078e103c5464115803e0d9c079c0f3022a1a2a03ac01f04ea01d203cc3630dfd01d603a869f004600641e383cf00221d0c03c840f00de2a3208ac06d0c8503ce03780690cb103c60b182b681c30cec1a1402384b2007c00c83c7079e0044695840f00ea01e45bf8e5d004501d61b3801e8047008c34d86430d3e35342878d7f0cf9008e69580190022042403a8259003e0f1c1e78515081e097c5bf8e5d10da0adc0118163010e1b2438c8b8b0e39031628a886c810f125412a40218656347463d830f15f5007e0108383003e1d9c1cf80870d4219c40be86e5056202cc062876f06ba1d1c3b0806b01f2032c29c85370a9614a408c812b04b23a2436040c5875a3a5400f80870d4219c40be83b7003e19c401085e3020603cc3a980c5013e0e5c36040c5803e19c437280b3010e1a840be80c8810f007c338801f0dca02cc01083650ede06044be838f0e8e0d843b08d1100da39942cc401f810e0084751801f01c2031404383610e26054c36b40b984c238f2043c2c3017236b407080c500420b142058115066a14341d7850d073a0e0c16182c50bc217742a5812d0d2a017c07886970d0a021c34f8691055e114c64f8c9306da15a2078c383058a125c38a871101e20e4c387412d8bc2184c286868b0e1a12246b18e971b4d0456070810d004103c61768c92818b007c010875b06c21a6c1618dad0e32098c07b83830eca19a40be80c50a92284c39e40c58cd203741cf8ec30b2a14a4078892b025a07ac20a872c803f007c01080c506ca04361c98344803f00840628365003e1dac75f8e951d860e0c3b2848707420b142058c93193e0db4658401f821a008406283650992007c00880f3072e02b416182c508160d1434a8ca316da04846218b090446324c63f8def193d043632c82570a1a1b3c6bf874281eb11543ae40f38726) (ReplayFast.packedGroup 6 0x25644ff82bd008e0c1c06981450322285c29680dc84c727a4117c00104060fb40d28009046200f46ac823504c608a44ef894113a6258c4eb822f0582034c1f28047059a16b40c881d3137d098e10183ed034a0024118803d1ab208d44c08933130a25744c483e505ca0b342d785f504c607744cb426387ca134418889f71d160d4a12ec25d0422083c4cc425d9302085c4f4425192b227fc1728a0c849f085c69b423d939e08f44cc424182120da211ec10f12b108d611a8035005624ca11ac985004e250a118c3a907560ff4171422f92820b944eb421593e20b944a4421387520eac73f420d88da269a103c481077a3352102c2171cd507de6618035073507c623689f483df14246bc41ed807221420e4c46f07be134420e84810c1215ec2c58358819b088c08780cc80b302cc663405580b201520e3c50f1ac1070604f855a8337060c68c815083332e8c10b8b88832f04ac0bd8372831713fc27a84b482b305f40358d0908d1055e1ff840e829310042024011802222e20a3c01107b503fe00880fe812b004404a411580221172083c011123103f600880fc81e70c6470c40f1844617c42a18cfc818700c416440b9891202e203ac50b1c6101ce1398b3480470abc319400f80460e5c007401d81f221ca00bc0690185003e00783890045003e0cd81990046349407882b1032e03cc0078017003a1cac35b8667050a0a0c0bc82a1035202cc37e89b102b225f43b68dcf0d31007600e81c1073a005c00780f3033606640118d2501e20ac439786bb0cd60a1414182a101661c040ac897d0eea373c34e401d833203c40ca8455003a078404b889f0eba191200ec0f108aa07042188d52802f005c007819b0332008c692872b0d6e1c5c15080730df9005e007819b0332008c6928017003a1cbc38d82a10e0201ce1368114803b005c07a80f0802f066c0cb86ab0d76051c03a81070a1e19dc35f864505a61ac2007c15700e6003c07886511b161c6a007c073033606640118d2501e2003c32a8d0b0e5d003e078819b032e071c5e381ed003a11540118017001e1c040ac897d029100760cd8197038e2f1c0f680f305120a1c07881c900e607041ce82b1003a07a40c585870b0a057c11e84ee803b01cc0e080f1016600742188d530cd500760cb819516f2008c2648bd907c6007421f85f70ae637d45e9401d832a06640f0801d001e0c2405641c7835203c20e0c18102f619120c5c50d0a1e1dd40ac870080e7055c38b80f301e2066c0cc80231a4a1cac0e386b7038207dc0e4863f0992005c0ca8197001e077c0d48bc716f22f640f881ef03da1bf40c58a6512fa01ca0c5c3e301e206a40c58029033e15ac2b685190ace17d405b804708b2122c21d89b70b120fda0fbc0f1032e06a456841c1804606540cc809703c211243a6809f0ccd055e00b800f028e01d40a4c0731d22085208ac19b032a08c2079c19b0332008c6928017001e03cc39586b702920a8437e897d02b201cc08a8e9114e905260cb8199045e2f02079c19b0332008c69280f102921cbc32a84550a1e33dc67580f30bf6119c0ab4149804603c40cd8017032e0664007814900e607cc4be81471d2207040fb81a903da2efa0fbc199040a2fe20a4c0f1032a0f240cb83d10332052408a8a6314a629bc0d481b503ee29b4206827502b2081208ac0f1033606541e4819707a2066408a8b85081a056403a820503522efc0f6864d00d219fa102c6ab05421ba20abc1950332078418f8e3a8293008c0ca8197033207cc4be81471d2207045c282150542093a079c017032a0f240cb83d10332003c5c18bc3036e29cc5ff824100e5037618680311b9901d60cd81970291008e0788075046a008c3398d8b0ef1008e0ab8075046a008c335818107920f4406e840d03e6056434e80690e02066c0ca8a4481bb14240cd8195032e066410a8b7f01ba1c0415182a70e5e3acc35d40dd832a0564109826d0eea1a7438d80dd1b71008e0ab8075046a03c40ca8197040a008c33180f3042a2dfc128826d02b2084c328866f0c8206a44d440f3896e03c422a8509033606541e483d1033210340f981590c820944326817f1c72196c103843103c2025c05586450256038c07984d4840f17f4668402380ea08d40ab81950332008c0f083811d1d008e10280230caa06540cb82071d2208540ef82a51b32191421c80ab0cb5081e078845503e619040bf8e390702196a102c0f10a1236220e0c64d01e21c041c785810dd1052613a8eb4828f066c0cb8d22822b06540cb8199178206dc5c04075822a33e4078819b032a065c0ab8207042a01d45358a5d150606a410687211d061c1208ac147022a052410982050cae01a43444149822a094403681490ddd045667c825901e2066c0ca81150f7a084c12880b3162a03c438086e9035226dc69a81c0822b0d8c08a42518336066432682a3054e19547598644822b005c007807301e2066c0ca81971d22094408a8a5d14d62a0c0d4820d0ca23a0c326425181e2066c0ca819714ba29ac54181a9041a1a0c741867e822b3a4400b800f00e633e40cd8195032e045413f8107162a1c041c7850705a61bda08ace83022a0e1c0ca83c907ae06642258e3b03c1093e078819718be1aaa08ac115049e07de0cd819903ed093e078819718be1c2211ac7710cce08d412e86fd0426)) (q (ReplayFast.packedGroup 6 0x35ca239c89d08e511866808c9288530fac21d4333844a089c5b1431588ee3652149c003052610a20fdc1f9048207ec06c833308c1038618a80e088ff1304120439b835e0d5c1cd817288fb0ac42b14479813e031a23acb1f04522eea20fc8070f6a2314464817d0a1632d220ac31d06890ab65968ac716ce107c5ae42a9828a0aa214bc8b3117e22f43d98d0b10d109761568415176e08a458e422f861a0c4464c420b835e05cc26081af035a0d5c0b98013002a0a5a104c329045d052655b8c91191100060a48013002a00020cdc19b0446082c599419b96b2082460940a7833602a405380fd1a290236046825c88e70cb4001447194ea06e45e24469842208a459840ff8152029c07f43ef83460fba1e3c03d197d0b361f083c70599119e0ed8238850b0054142445d84c2204222dcae9147a06e456a445984be2392142c013026e0a12100c0d90401000609b80008777120c1dd847c888b1a344108267100910ee1fe840e85c70b8c5c9442981b207fa213c515056d0aa616285a70551105e0a28416884331445fb8c6507b62bba20bc02d1b9505260a482e0882b089c72142ad855a2e7a0cccb1503310dee1bd8d1b18fd0f9e0188cb68293131c0a4434d82d20f9a19ac2251be9036e01a8d4481b3036406d432b866a0d34187831116b50c16195830482db144c0b6432b884e0caa08bc0e3022d100663f8401192510461e08de08817111419144058786007a200c30d16110f0e1e583c3081d0c060988300858b051416243fb822a0ce21fbc4fb06710fa61e985d687cf058c0a841c984220722131c03504c50f6e018845a86e3142c1b8439b88ee0e6a1ecc50709a50f5e015852487ab142c6d843cf844a089c5a642c3858636f21adc17706b503fe5d680fe878f332421d40db81b6000a0f8c1f103490ece1d98a39061628fa1d9c311061a2a92180c08f03a102460488300875f1344557416d897e05b21d5c1bb15250ea653381b514b10e9e5bd8a88874b05cc0d7439b8526036c100437b975e2b32066c0270199012615e804885db0bb4576422f85ea39dc11742ed861e313a161c2ed058608845b843798a1612a21b8c50d0a0a24921b6c3e507d239345de435b81c61572128c51504a10d6600082e086af0a140d6435395ee2bfc51e434d96c22daa19acac315920c2c562432b885205b2193c41701d90c8e0a384b48033006462c431b860e13e46a1431989820c1e28884dc85ff0d7c6b242f589f213c425a414f829e053400142ed85862c72171cc3304562cfa156c2ad18cd07c600681f085bf047408f80028593088c5d142c5805a15142998ce48587087c1118bb68573080c0fe42ad84562d4a0f8c1f103f909de6b7827707f6104214fc37908520c1a14cc36700f50a5614a81d0852f12fc09b428b82ca35c20cccea503322c62142c05700a6000a137c3e51a8d09a610b8baa84c716a467d812c84bb023c0014251892a370a05ac0b508a633fa127c1851a7d01561158d1a8003000402a41ed800207b20a4c001029109060008e72847b00042104235800236aa118c001095908be0008e36842b00046aa421380020b7a106c00112a107c6000847482e7000468b416d8002140a001c1730003000c209800080070d9c03d800281e70f341e2840e80170fd42b34003847a000c0dd80f28007000c49b821502da126c005899d0002084c4cf89af05ca0834727416d800625ea079c00301e626740b681f1000603cc49b80010426267c172897b00160e941d489af134e0f941208d4081e705b411880f303e208bc1d283a905ca0da4000810904260944502860b131107c6259800081e726141188235000607c44b389ff13ea0f9c069800107560e9c07989ed057e002c10989eb008e36120f8c1f112ce27ec0058cd30ae214cc2a283e3005227d416080d3049e27b46c28e0d00c203aa127c31313e107c600583a5074e259c4fd89ff175227d466981f101a615bc51485f1105908c64a18235125e002c1188eb10c2a251c2908952846b08d411ec82f129108d611a816d0006000411e824f134908f611e882f13e108f6109823d05ca20bc500424f874a0eac127423d874a0eac11e824f863e0d0211ec00b036e12cc4da83ff1a4e287c1188d3c846b08d44178a0e846b0e9c1d5831a846316d42b98df4845f002c68d417187ca093a001c231000605b60b8893b139e002c27b83a5075214041b489cb12fe126c25a846d138e084c72782e51391000e11884f70a0205b411a822f042a12d41f682130372000c11e89ba8007126c0058003130a26444c4846d05ca18ba001c1b90a0213dc25a83ed0936000c4d9823d9a62103a001c00b07ca033450281db05ca25c4001814513bd08be11a816d02e208c400583a50752043c11e8001130a2644109846d13120b9417f862e82db08c427b850102da12d410ac171074a0ea41b4416d92b22534236894307ca084c4a2823502e2002c1d283a90756076c4978369093605b423f82150c1a383c18e85b3045d05c60b882319bf20002117c61512a505b600589430c5e256206ec5b30259002e06e800b135e27a4112899881bb002c06e899b0456260206ec00b044e08a44bd400b845e09744e2822f040613f40b683a70756098c0e9829d000235641f681a5046a0024005800d007a08c40ff8a0d07a6266451389791386) (q (ReplayFast.packedGroup 6 0x148426885230a4a14b4297c3df090234e430a452d83b612fc290822d157a07240e98aba8a4b37e45af4523897e08b4237846d1671002e15e800a8a4337e45aa424b84960d5a28fcceb0b2a1882218c3e30b9d0c3e218830b191210c4185830f16be147c2368c848a3f176c2b785f10c3a314a281c0d108de1eda187c431061e0c2c2818ba68a2310c4185830f0a07076c57b4449845203442378cae8863140c58184310891140e63b8c5d16d2076c5d88c9b066a15bc2f88a21192d13fe7408cbc88c7061c2314477862613da239c31308e50a4e23b829289f7088c5e844f98a16141c489444f889e2e9a27bc3291c1d12fe25f84ff09f112fe27f8b2109ee29445b184fb16ee0f845978b7507da076c2078acb07fa2d9417284bf16b114061f6815689ff13dc52881bb169a37e45ba44fd863e377227dc1dd09ee294459081bb00022d3227cc1d316410046045800f0072004402680fd029d13de74c8b74897f12fc165c3110595013671f8dd7009601340a744ef99f20d12276c28314f1138601885d889bb00d40768cfb199d13561f28480849b31145738c2f188e2d1c50d8c4082e713e427981730499134e3098e20898b14340368d5c865f330c111832f0b610d3e11181f6835f06bc5e5834f172206d46058df91855013e02787d8835f30ac6b5805707fe06bc6fc825308250d3e1a781db15c90b2e16584c50b5d0d3e269834f150a3564615434f89aa0d3c26e44d583a6135226ec1dd185913565f88025182607746168c1d07c213142d782cb18560fb426a44db87da10ea26ac2e5081e0ff460f44d3846607746b48a8509aa30ac60e82e509a5135660981db167a30b4572834f028a30741f0840b0102074c5f844d3983e131e1f683fd14a91316040857d0a5e17d46e480a5054a3a2a261c41d08362ff225fc03500622b2a25cc345188511a62348e35169912b65268a3b155e286c556433387c2102a115c333045512966e68d8f1d1512860bc809f1b251266229845511350f061e283c10e89125e01d8e5e88ff142421581ee864f11bc0688326885705746cd4159816611540ac41cd883a0732205c0310986361a202c21719190f26006801500ed0f0e13c807a849b09340d743b388aa36da1a3c4eb068d0de6288811b08fe0c1a115c22b173908d620983c307920fac5e78405028e08d2195c02105da08a419542dd8766102a14acd2106f1023e0478eb708560a5216dc2dd05b6002473343d1883a11421e4c3d10792103a1b6c36d17510bce00385c305e5121610b8c6e88c709cc6b784f3056d11867498c8907be321a147c28f01b111461ef843f1992330a227c1b517bd112e6518bff194230840e48c6286ef089444c409186ee0242224c22f061e31da176c2ed09c111061f28522884b1f140d487ae883f05f423e441596162dbc0a28c6488172a7c54c830f146d10062848cac87ef048411c43dd98862aac0dd8bb2879f110426d840a8023375400843cd8a1e33821ddc05303590dee1d684a086b3143c6bf41ab842e06aa198c44f08a2159a197c5f107750b8e27a82b685930b8c110832f05922c62197c21d04362c82171c2e3079e2e6c1148b168443087c10c822116b1066e0cd8c0685a7142c23140d981b207e2017c02f005a00cc566402f963a00bc563429f801a380c1e68e08853b0ee420a4297828a2c22115cb4f0456315a008c00f00360042142c2850361092602d8018847b09f4209401380262d4c63382171819052622a886e817700ac01a8a428027004c59b82291849004e107821116e1000614b8387002609b415a82b303be0a5c1c5820306ba0d8c0eb8d69089237e405d81dd08220fa424c823d08960f741dc869517662ffc1ac899306fa22740cf80010ad615ec140846080270a5c1c3829706ca0d8c13f835d1ad211246fc80bb03ba077c12c841107d20a740a4838f083e0ee41be869505c2004c21284008293052416d824904b90a7600c8de71ca5092615a82b302920cc419788e7048e09241498eb7000502ee14f829706ca0d741b1844903ae07740ef82b3056a0e1c1be841107d2125c14e820304da08dc24c837b047a109405d8dea853b097416940bb913a109470c829d06b202ec1fb42d3871e230c40287b31176141416942ff956e06dc5f642ad92260a9c42e429f87720a5e14b84b3052e35a420a81dd05fe35a414b841503e609d413d82b50566077c22481d703ba394464a8357073606bc0d6840302d610440b9801306720a7c63184850702131c14082ad171a083c58e42ad844a0ab217fce5105fe1a52246c3eb02ad101e6f381ad0806014c19d42979ad2105424682970826077413c8e51192a06bc0d6840700ae37b2246c41309490a5e2568413094a0c2420a8d6903ba0acc15a82970d2a379c5d9825d1132123214bc2971ca20e6c47544a5882a35a40ee84a4895b11242088d27082a35a40ee84ad094b09cc25244ad835e3942250c3710a12143c494444989420d8c6b484490942077425684b31ca112b625084d90a2205cc13a81ae8957340456b44a187120ad41598d69094207746fc84ab072e082c72844ab84e637e46b484a103ba12967118de71ca1107e73a841e89430ee42244497920223fc3e6881b1c8e23ea224c4490689123654e81b717bd05260a48227095512164348805117e1ecc459848382fa) (ReplayFast.packedGroup 6 0x339a020c023003a039400381dd0a42080c62a808504c631b41728040810b025c62a8c650576278c4f2843f08de03440c981390282021404d82ed014211dc2648c5b05ca01e2050c0271a0e11dc1cc8c5b18d60dac023836f1979021615d846f004e034466181f70b5a16c4085858b0be210146e280a30901008e0ee802303b62bca020c4c718b5008e6fc802307be0394290801d1ad2080c12c804119e6318c03fc0a108ee1442020c01918a600f6013803d19de277201ec46f004e11041378e4f099e132c02085ac8047008c20e81c519e60f7c072846f0a420074068819303ba08b410182bb0b52098c26e85410a8a0b942b3860d07e2371424d858f061e316423b844a80470f7c072846f0a42007401380d1000e080c12c803d04c6352c26e82e5055e0c2c01189db137a276465989d4807b2bac0ec8bf480470f7c237802701a2064c15d82050b52352c26e84cf099615042a18545086a162c1df860d080a122c6e2842d09520fcc30885950b3a363200ec52101ca35a40ee820304b200f400e8a97127e24f421f8a8f0046071403f81d9146901fe01a82bb08de0344188852f0c2a07dc26e84cf099616b42d881770276162c2f88269080a371407b8d7d091216842d1859f0b2e057c2f7824300fe10640d540239ad20074547803d152e148401a820301ca11bc15d81dd087e24f449f80d103260964537841d010a330c0fb84dd0b5a16c42d781770af6162c2b385f10bea09a420284811b8a03dc1448287099e02940a58191199a072c05b83310045029624585570aa6165c2b483f30485021601e801d1ad22a3c18880a4803b007401ec00701ca35a40ee852115722a5454f803d14ee02142d485410a86171c2d88cc303b20b74049836b197a2ac201ec1dd1ad22ae42908007153e039454a820305060b142028a3f0b2200f42a285a902721124552808b015902160a281d9147d01e601a8440805b0c4426e401d8a4203940688d69045a080c03c823f15660074520802d028a03b42a185b10c2a2a8200ecd6912aa255c29080e501a2080c12c817103ea164c2e880d7051a03440fa858d0afa16442a2841d1ba2073407580ed019e02140bb801c82e303946b48170851b076453c423f81ca148410183df09a2081c0ed80e5039235a40e98a32840f00b40a2832682e3076427640e59bf208b40ee8c29045a06bc07284d1000e35a4290820315063064013817115c20c441de4171983206bc26883df007a07645f783d10a22022c0568139047e309a072c22d181d0106131817102ee162c202812904d203440c980350576039414684510082021428c40e589a61682051c5050252135c313861f0c4a0644020815e80b72c346e58c00800f0c246b4805b0146001c07281db148103960ee8d6915722a5c290822d035e00b46e581d314f1001e290822d014606bc02d8007061207740138c67194a076c5868dcb03a63002052c1db1469028e02d8df91ad20774290822d0406028c6148c6d156a034401380ed0a82162c202828303a6300a051cdf91ad208b40518a83152607240e98a748147148401383df0146016c6fc822d0406306419384d118a5028e003822d0a42028c02d8309198616d42a385a903ba308c052852101460c2466185af0bea16c42f88203040d029629080a300b60c2466185b50a8e16a4003822d1819028e6fc80071945028666185b10be216b42c580d108de09a42028dc503ee1354282817719da37cc19b405b8a4237e400381db052e318a003cdf91ad2148400380a100b6028c0a28c528147001c6fc831f15ed0286016831f0985016e116852103ba35a400380a10406028c54f8c1b063e0c4c0c980d115f231e415f8083198a139c022804704762f84638840700b5028e6fc800718a60c4c18f822d0a4207746b4800701420c240518adb182a020c20d83250149028e116852103ba35a46fc80070142080c23084d10a65028618481af18ae322c550831f004e153c57d400783b614840ee8df9014614946538313162207746fc8461061235a40038aa701061382003c521045a06bc0688193006a0c240038c611b96105a003c0350576080c04180070b6a0b3a003c5470a6a03940038061014114960ed8c6f028a2c42051c31f0612148466185b50a8e00d41168203014616a46608adf0a420c2466185b50a8e080c01a80ed000a14d46c340a38612148466185b10be216d42a385ad0b1607746fc822d0406028c2ad852518d9156e608814515c5028e101822d0a4235a46fc83130612330c2d785f50b6217c4051855b040e2b622adc5211bf208b40a28c0e8147330c2d885f10b6a151c2d6858b006a064c068846f04d2101429281f709aa0abc07b8af102ee14d415d80a30ab62a4a051c1290146377c706807f1afa27642b0455b81320184003454f9b96074c5fd4533840a0c9c0138a9f0392074c538452d80d22072273c46f1a95130e0138035146d12ae0c2815088a3139c30d8e20887f0f7c1f28c54882f074c5fe420789a20f7c10343bd8a5e0ef422842c5828a00b4068846f05062f34076402181a20084162843f17f6105c57d443f898600d41f082cf0b5a16d42d7857b0a8e17d4076843f028a0a942558b04858b30145898c9d05060b142bf8d008a4b0f94068846f1bed1106220812c8a4739c43cc452183ba37e45b984bf0406))))) (q (q (q (ReplayFast.packedGroup 6 0x77452d41e9801e0f3c26c8bcf0461076610e821b097d02ee01b80ba806700d40198d2e820b060446d88bf10e2202c31580b3020a02920e8c8bd0f7221bc46b88d3101202cc2e08631014907360fc831503f906ee1128227097d06ae4058439101d064e72d8ae717e6311461a8081066500b65a08b47005a2d2c5a4831d046900b65a3802d09fa2afa016c1bb168e00b45a2819305ca11dc5a141938622064c0d5402d8622064c59f841b162e12fc164802c8327064c0ddca471d322d220c9c03116920fb420783fd16860b940c941ab962e2d041648972832707740ed81d316962cfc55f8b2907c20b2a0bbc1a90c1e13ac121417180d238a20afc2df00f505460c081790fe1041e25a82f5092a0e92045c04b067500a60148a4a804b1434034826b0856369200ec02500390226012841e810b009423e407d804a32c2026c0250aa9011e0128528808300942af403f801e041a008c317002100ae02780d6804b00ac4c1803f13f200941cf89f3197a171c3048a2113a100ae020815100fa011c042802b011611dc1ba804d12620b944c3404d80fa0c0c012839f009a0b944a7894b046232f427f85c9126a14741f681771a3e24e2026c07d08ee00fc012839f1412280c65e85c70c1228844ea402b82a201040428025073e0134015898b142213fc0ed89a0805700ac0af404d807e265450a803f004a0e7c5118cbd0ba2172c2b985bf0bb602244d581d91381011e03e83b907420e74023804d06c2240a023c07d077200fc012839d005633bc0b88a0308ee23f4023830b144505c6012802b19de263c13785ad0a3605c44a5402b805600d44984011809a00441b2832d06810106020896512b6010401f8975006a00940af896b00fa0e7c23b896912de32f467785c909fe0b9428e895f125a05dc708896082bf057c2de8e1c82a301f4020803f004a0c2418f831312ea25944b5815f0b6e16b4661895a80fb27bc012803f143a01f44d18a19006e0d24218822713b501f602081db12d901060208025007e287450c89ef0062064a020c02509ca0e841ce815107be06ac01883111cfa333c02085ad0a36284418983b908ee24545018dad06be0d840bb88e3122e01f441341ab804a27cc1a485d10a8e260c50389d083270c4473e417787460e8470f4151807e27e4018802507ca00fc51183490b7216c40728cce808f33bc5084041861a14c4178403f83ba077c01f829d12d900fe01f829d13b500fe012803f05ee15ac2e38349053a286201fc29d134500960a889ad145e00940a889ad09b628aa012c151135a39e45058025007e255c17289fc807f282c0a889ad07460e8401d807713fa384401f89b907ea0b6428d8040804b05444d6802512ae064c28d85ad13fa011c4bb803102ed064e01d83a307420b5401f8076808f054473d402582a226b473c83a30742011c16a851b0b5a00944fe817787c237f20b8c3a30742011c17282d482bf0c2c177415193fa279c25f8a25066a15ac2e3834a829f012411c8271040103fe07f841304b2031207fc259030a031415b84f301ae053c07f815104d611720a7c2590272053c0ed81d309de2ffc5848ca107b631fa0a7c18504b20adc2798d6f04b213bc0a740ff84aa03fc1a6415188b220aa0a7c25917ca37041ee414b83aa0c040a8414196da32845d983e3006632e40cf40398072053410a40b7816e03b2093c06b02fa17842f1854b020604640ae80a48217038c01e40ef9ad213bc6b48c4303ba2f9206bcd6901ae077406d829d01ad03b62278c3881af035c0ed80e5027902460b58091113a0f4c1fd40e58612377206bc0d7089e035c6b48c3881b72f9462140cf819e2ee206bcd69016e0c24042c03900f6021453e811d02d6053c72240cf836a2faa05bc0cf016e2b3c1888bb8819f31241888ae8816f06d456a831117d502b60f58048811b02340e840a582fa35ea051c0a1035e08a459d40a1841e084425f409b868e03ba042c11f042901fe09b807985f20cea032c229062213441de405b800e0f040d24049846e001c119403d969e00f45248e9916a901062d68614807b016c58c8041007a2d5c1f0806515820c4430185af0bea16d429a85ad0af6016c58c802b0092074c59581cb199a377c74580b308aa141c2e681e880932d540dc804880cb016c0ed8b1880b72d540dd80499bf22cfa020c2e516aa136c5a8403d96aa0fac00081dd167e2c640ab81b5164500b62688cd68047043c27d40219cde01b40378784803b0abc244842c800f37e40ed80e5003a008c29080071ad2077410184610042321c587814501a2036c26e82c5191e04f41178cb318050086011801d09a2077423080e51ad214841018259040e13442378af700f208141a9807f1611007600e81dd1bf2329a00ec1db0042074c0118521003a03940ee8203007a37e42308b1108ee009c0688145005a064c5fd8c73050610740408d05057a011c093403d83ba1a3c01181d30a42007401380e5161a051402d402183a607740ed80230a42039410180208047008c6fc8c6e8047080c29080e5003a008c0ee843f008200f462984c704061484072801d0046077421f8041007a313462983ed08de009c06884b303a62fd420e80810092347c5e9403d88de009c06883110c2a14bc0fb84dd0b5a16c4267858b0be209a42028dc5007a0aec0328e210322) (ReplayFast.packedGroup 6 0x242038c0e30e760e1c24383550f7100260698c53015230c40038cc30b5a171c6ec83510b6a14ac2a3802700be0b040fb80e701b200245eb818f008a146405e807118c6006416d805701060ca462e40bd8132015a054c10f069d02460e98bf8811f15642e0408589ee0062040c05700aa2e8202cc0110031015e0ed8af0800b03841848d691d32001424b82c311322eca002cd691d32016c1c3800500b2310a002c07b1ad20c24070802f19e23a6402d8039058e16d42a385ad0af6047c084820308ce02a411c800b070200ec018800500ae102c14084151b92020202cc05f16da328c1118869117e22f402c87b281032cb4600806517ed0016002808101d62cb2005cb0d00162b340428b070c162b1a005cb091bf2002c1ff8d6d14762c340478b0680172c345738ac715a60fb40ca80bd147600ec24b8aef001611b4583400b95fa088c07083e5005e01ec08f8b0b042a134426a86090c1a002c2d9841b19862c041848090817b06e4573408f95ce2b1c11180e107ca02140668d41093607d47564085958e023c042849b0212038408a8a3b021e2b9c003827f161a04b456e8009048e2b4c5848cbf098e2bf4172826f0b5a146c16b8321017a0acc15a8293040d04b60708b0d010a126c0848a3b021e2b9c047800704fe08ec01a821704d216442d98e750259023e042808f04d62b9a047cd69011d02160428115821201ea042c085011f2c345668a3b01c22b1c0378054810b2c240428007161a12cc563838f04522bba042ca3b15ce043c563404d8fa601344888391071a216c47f8cf9013e0964447808f0722216c0bc8069029614e42a58d6701090136483804d0716216a042c35d1209013648787d302f2021408a88bf1d763a0c40f88df111e0abc07b81a91b5e02cc026411586b6023e1b2881e800705a40478002810b04ac4838085027e04ec01e4085822a021409488f71c2e33e40ea8df915e104560c4851719f20dfc48882a7054a22fc47b827b1c2e0f0c003829b0826075408a816e810b1f4c0bc835d06ca241440f80f9010a223a0a4c41307b901fe03f815e809b165c02640ef9a362e7c5da8b83176e13440774137955a0ebc548410594d22aaa07fc24505660ad41cd40e181c232040008c35010e2e940da8bdd091a31fa070cc8316ba021c5d285db0ade17c463e8a2118a101f624e849f00f9021e0ed81dd15ea32046288b5d1906286c63e40578792085453e8136802b12cc28a82b702c6038404383ff036200546f3825303e601ec0b28175018a33e407981570a022e5c02b8239059207fc10e80ff02d60d0c1a28149020a2df4226821301b60a440f0414991a605240e8416b95222abc5268aad09a2051446d88d70a761efa070c51509660adc0b28cf9001e03cc0b58343068a060c1f5842901c1060e2598cf902d60d141a18515056e05940c181930471060e259816b19f20d141a18515056e05940c1819387da0fe421d83130675060e0f984b300f6343c0b58cf9068a0c240c9818303c1064e05481d503a60b2410e819307520e9a0c9c2c9113207320b5cd0f096607cc03d819302d6074c52d41939a1e07aa0b5c4b303e601ec28a80c50936072411c84671cae0ff40c9802d187a05aa0c9c4b31a1e126c28a81f3018a01ec0e484670325072607981c9059200dc1f683f903e1072610e8a8b15362a445578a4d155a29cc26881c9065e29fc1848cdd003607f20cfc029033d073652b8a5f14c229645188065148506be45a886b11921ed468588c6835706ac10d419b895a2aa20c9c1f3032606e403d8aad15222abc5268a3b14362aa20c9cbd515a62f9c5928be314362fa20c1c3c709fa296a0b6c4391d0905ae0c98ae7028a30ba0a6c50d1c2a128a019c0331635052e0be801680af0fb402b823900ae052c516804880af0fac6fd811b02960f141ff839702da35ac6878285002a015c15988ca82970fac26083070825050605988c0802f02cc00b4115848a0e6a07fc83b109e1e546c5884c81c3045407083fa81b70ce418b833a80b7016c34a807b005e32845b68c6318fe04245848145067e327a02dc1db0d2a35a402780da8013001c02d8009053d03be20e82cc806f00dc0cd40d185fe2eea055c25919f102a60e982388073060c054800f014e05ac055803906ca0e541a280ff049902ae0278e111ada07841e5814a815305ac0c183650272042413c8273047a02ac1ca83450152004c5b68c2101a205040e9844a81530f240e681f901de093c054821481570e5405540d981b2303c11481ae81b3083c24240ab830609e40558ea904e634fc06c823d02d607cc1b2834500260d941a2813d045902ae0a68365030602ac1a2823d04e6076c1ab8e5082d70004007802f014d05a60b4824a8017063c005403783b211a2014c037005103be0b58161051d00be03d8121023e03a42138413005e10446b680ee805f077403d8121023e0c24213829d0826077c0eb802f1612318c5d98ca316da2ffc17b81451b8d08be0c084c4845b0e3c3da88c910d6160445a421d9cea102210dc21b104e1e144148d8b0ff5086e4148cf904b20d8c1ae882b104a01d430b86011cc21fea108cd2703c1041608287ba841b0bec1a2420787da08342064127824e36d2045ce2f08720f52028c051011508161a1834505fa0cea100c2ad071d07d61f685aa83d7)) (q (ReplayFast.packedGroup 6 0x1e5204ac0a7012a00c407a87a48153025405387a508aa0e5c3df80311c720e543da40a7814e02a4018887500260e3c05c80250fe902e6054887500260e3c0188181012a018e074825900c502a60188095014e02a41c780250fea00e40c3883b19b23a142f084390b7615dc05c886704e60adc2798d6f034e21a403682e9113206fa05cc0b9006102a61b380950062029c054883b19b2178c08185e10a9606043fa80691a7614ec0ae8113028a005400440a9814e00c404a850f0072031470087f504b205c443340a78062362c04a4099813e367204ac031012a0e3c3dd8871016608bc00540958f7602540598870812b00c400988db03e6202c3dd81811182040c2f1862a806300c412c88d30f72025405380e90131029e40480950062234c3dc868d0026026646b850710de39a445e40958f7205e40be884d00722022018c095006201ec46987b904fa09cc04c886e8063029c46987b9003e00644378009156a2aac22a80b3068a0c2405480bb033a074c0e18a9d14ea15e42bb83e1006214f42ff80cb0b82050c25240bb812e02cc22a8ab503c229740e28cd319ee15bc2c38ceb0b4a14f42fd80cb0b82050c15540a995560d1418f8a3c814f22f403687b8813322dc2c0838e80eb337c03a40958f720254038806d1179025614c838f012a22f446987b90036202204ac38f11a60d8446680750c2e1804730886e812708741538522812300141fb404d91de097c41b404b809a243402583651045012e026890d0156012c0488093009a0e2c48640938096024c46187d510be045c2a68103112602cc69d4093801609ec27c87d502fa09ec136891309622382048c11500e10136048804d0faa002c66380b3112502461b387d50016244c12b850f1afe224a047cc170a2609cc12040878f2220e441a8d8b1005020e0418d98810b14b43e8408389a20342040c06f00da1e3a03fc07b00e10146038807b01020c5c03f80710fb20d0c02884f51a1902061a2807f80e20d9403d4077986e01c403b807b005a2e54084860b187501de002807180322a32035c5390a6e165c675817680c71f7467a84eb0529006e285801b0c0e186c247401b8a7e1544052815d1b2d004e00981e9002a0c6a009c001060e12f425d80130632001c138839707260acc024814f1a5a32a400d81e080270054035806304a20de41b3807b00260874555406b87120432031c00103d1018610b850280b301ac23f404399462db41148c62805f061c68c812308d600ea00fc01f005e104c00081dd053a0f7200fc00106c6007c22184470083010c00a8515096900fe0208122803f00bc0ee8345003e00040f48148803f0774000834503be075c00f802f07b9007e1f48411003e084401f84230461015e311815b1b390136411804b80d21f52019c26d035900a605d80290065003e00780a6808b003c1914043801e051a020c00f012900ee00780fc800b01ec020803b034a0f141e48e1100ee012c23181fd007204841b28a7d092e3a6408f80d703a60adc01b8ec909ea06bc002807f068501061018497005e3a6408483650082016c0438cf116da350464f4041823e00ec03b812106860d14171811d023e014417d8472806b003c1e583d305c20fec106833a804f246c10240238012006600a8412800700040f0817304da0acc15a83bb0806000a005c019120e002c48884b70046242428487d30302009c01a88ff073201041b9888f0166367c18680e08083061401189090302056c0928d911b3d00d600589110fa6009c184839510b60064483812b004624240c0873f0e8218ac2ee85e30bd217540818e4b111e038415880b300820324065804301aa026404e8d5b0185009e01189090fa6060400c89070016244425b85090e7e1d041a283430c560c241ca83210bba178c2f4885b19d61754081812b032e18a47258527111e0ac405981e50082032406581e7008a035404c809d08ae0bca005c02307260d141c988ff072e216c3e9809f01c2002c0ef81db03aa097472c80ee80470d8c026801986fa00641c1891080331f4c484838510b6223c0598da1070223fa008c81d04d6242a004c035004e2a4c0048ba1031a008c04b8011186200046368c53062200c415d8c630032018c30a8899018216b42da85af0b6e14d42fa805718ba020c21e8e051ba627dc28c8453011e037a02bc00106260784049837d068900d601380091ca500660118011186200046368c530062006401a8c5d1a66170a01ac0271526008c0088c31000231b4629831107c2006462e80831c0a0f5c19082488033009c0088c31000231b40118c530622318c18980190f99009e0088d691861008e578802318c600f4629847700b20204637402398a6076c5d0801118620004636830f007a37c463740118022002601e8c6f001231a2008c03d1742087c008889918a500460118c5318c60c441878af103b62e8400883aa804731b4631831d1bba318a00ccc090031002601180091526318c6b48c3101ca008c6298cc30b6200d4069846d01e1008e1f28c528013015c0308009004e314c02f80d306220c346318c6d18ba00046188085004501860138c530212043c618800100ae31b41888020804f314c01380d305820c2466185ad0152002402b807100c2064404840719862000463680070612330c2d685c71bb216c42f8807107b6) (q (ReplayFast.packedGroup 6 0x204229807b0f4e2aac1748313063e2a8c1f38a3c80cf1eb401287af06c6019c3d5406d804a1ebc00987b106c61eac3d6843900cf354467a406180de1fe2012c02500c201bc04180690ff1018e03787a680c3024403c806d010605b40c0802500ce142c084805f0072018c424809f01323a146a6805702ba10dc2f0859700e62204130892b00c202e2031c06d00f2020c0c080628107126c041406d893601b4041c0170f4d01b60368365010501b60488079004a01b405580b101123aec05740b18712224a057c01b0712009403682a7112502ae012806d111901e601287ad00da002a012c02500f2024424d80170072002c3d3888d1c0e20fa012c0790936005c012407980f2029e24d8017001501e61b28079093601ec209801f156a10e41c3808080f30e2403c804a804b1fe444887a7004a223204dcb1f164e06dc5274091812209e413e801704e600e404083650726026c00d409791560a9c42140919bc6025c0488367003603a401c801706ca026e43c8891111a224c41f825b08bd0246048809b03e6005c01c801f16fe076c0e9845b014e00b46188145107d029e0548471001210740e5857b0be6335455b81b917d9026e0c380971b8234641ab408d800a35b41e5808d009e078204bc073000a022a043c18102fe00c2041c0391085020604088950f52020c10d8025112e00543d48083043601a4040834500f62aaa041c1f3002e2222040c88900f30d8c00b404d809a09ac130881480d7020c729405b818a1112017c2a70011005e017836500de00bc67c807b0826000455a807904da001c0178081002e0e2403587e9084a10e453587d71bce000c18f805a80d701ec011841300022ad403c826d000e00bc040801704060e24555806b147a02ec40088b102fa141c21c80b5112e0cf444d406b95562ad404b80bd0a6e33ac04380b3136e01ac40b4087916210e418f889680d705f473484830a0e23ca00bc7e5106e05f467c8e83115a096400388ef01ee06a40358a6b002e025c0014081882601ec040807100022ad455b8079005e0e24136802309a2029c043809b02fa1f9c70587b0814f00c440c88390b02200a04dc08701ee12c408c84e30a16152445787e719d61242043c8f10f8e05644404081815600ba03cc07b0826006c037807880ef11ec55b402f803a00bc00d807b082601dc03cc009149e08a455b402f8102104c00e807b00ee0e4c004802f003e2ad404384d1156d00be03c801d00ee00bc209807b04d62a32040c01d00f6104c1a2806f155500be101801d00f6104c0038077155600bc1a24077803a01ba017c30900f6104c0d9401d805e104c00e805f000a00246b484b900ee2e641848377005901d60dd8474803b007400d802f010201e400f84130012029c286807508be0a840bd809b015e17846b040af8aee184c2538227038601b43f38c170f9501d603a884501621e7a03ac09b02aa06043c9845502a6210403a8797034e360c3cd40a7882601e4004801d003600bc04080a700da01c413980af10aa21842c08842815f00bc040801d0036104c00480a700da01c413982b5030e0a9c05788ed124a082c62f88a6815f01e4040801d0036104c00480a702f20a9c036850b1cd22aac08688aa814f007c3ce82a705421f8c60b87c8803b00bc0408079003e104c4be827906e23124546806d001202bc05387df0f561f8c22a84cd054a00743e480bf0f8102be3d187930f3e13441d940a782f6026c3f384d1189500be03c82670036029c12c8187082601cc68c835716fe04140ed81d303420d140178342814f001412c808a810300e4040406f80da01bc018408180f6104c040806f014d0206018806d082601ec05340798186020406480c301961d740bd83b109d2113422a84990bba178c3d785d5020601b40608479198e0b4444b80af067601e417585e71149032e0618413114622a43f0845500da05e467f80cb08ca137c28385390a6e249c2dd8ceb0baa0ba41738cf707c20b4402d834506860c241908e8b0be616dc6ba85e707062482064c7a1108e362c4314081882600e403d8081014f029c55540c3924622b43f280b300da06046c080ca818301b45e440bd80da031a044c5070872022205cc7dd09d60532058c0b3045d02b600f8aac8153033c0028dda812b0bd42178044806f00dc04a40a7872a0d1204ac0490035022e1648239003502260e086050c4a357a018c78d0efe1154018878b06c633e43c7825906ba01d43c3403180621e34287877f0efa0d646b0407d99b217742ce83b5131a02b400d403180fa18142f280310f1a38943c5407d80621e2c3c683cd0efd00c6018801b07121e441b1878f08f61e341ae878701621dfa018c39500620e5c3c840319cda1e3c10d878d08720224018877f0562115403e83d8811312dc1c28788806339b43c7821b0f1a00c4045878a8063086c3c683890f2210e43c68e6d1d061e3c3c1877f08aa147c2fd82d2803700c41c5801b006202541c4838706ca06ac10d88050fda1284405401b80620d8c1c780950036213c42581591075006e018809506ba0e1c1be801b119e232446880f9013e04ac0448870803700c41b1838f012a1a34723801b117502560188cf900021eec1c487bf003202543da84390772328204ac387006302a405380950f2a00c40bf80390f0102a605380950152) (ReplayFast.packedGroup 5 0x370413c8187056e13cc2788e2b0202007c046401d80f6006c13c801f003a06740f980171d3203b40ce80b712e5007600e8d690099007674c804f0012086403d8259033a07cc67c802b003a25cc076404d80be014474c8c42808f0184012804704b20174009827b04ea006c026800b11d2021c03781190a9233ac2ca805901f605dc3ed404780c2015c012808700c61f9441b891f00d203e4023807e80c7018c03f806f0015018e062801300f6005400480630036099441c82a70fe5018e28a8035020e2dfa026c013107220c413a881501f616642f280870c55011e346804d017e23e40238865072e0dec6ab8140808f02cc15880870252011c29b814080b31f0c02c88f080c30d7c02ec057075a030c0054057814e01060438b8b004900d60d1801f19f2074c0028515056e05940b1804106be041c0c58057020a0824689805d0069015e0c58094808b05440184025804a0114048805700c2018c456816d0f5d018602281f3008a00941b288a880af0094030805700c622c41c488a880c707cc0224061804a1ebc00987b080af0114012806112fa03a400d825904fa09cc43f80570072211a02bc025115a143c02280910132027c0e3815b00ae17846718597041e23541b088a080c3011401281f3116101160368013008a018c401806100260d8c45588af0a1e049c025406180da004c022880304be0224440404580da0d8c00c806300f2020403380450ffe1ff42198d4d0bc601f40818061018e01ec555839506261fac5518a9d013a059c6f44061808a018203ec06d008a0d8c3fe808700c61ffc28380b50ff10116036806300d2011403f827b00f20204009836306be01f428480591976222a03ec3950036025c421404580da0d8c00f85150032096412f8265018a006c15b8161011220f443d807d10ee073c1f78044811301b400c825080cf01b400c825100ce018c055806900da004c1b1808910f6210c12f807f04f6006c04bc0970215022603180ab011221f407b825f03de002a044c06700c602ac0be806900f201b400f85150032022466c807d1aa614ec66385e109d205742a588dd054e0aa400d811104f6041c0544089907a097c6a4406780da0d8c00f8019018a39b413a801b011231b41518887110a141c03340ab80c61ffc03683631d0a1ff203cc06d06c6018c03c87ff02da1ff2044c18502620d5c0418d9903da093a041c1db049d01e60318069061201b41b1807b068a0384056843906221004453406d804a005c448406780c61fdc4418265024d018e01287af002a00943d783630f56021c3d68b7d004a1ebc1b187ab010e018c03387ad0a1e0edc2f085bb00da)))) (q (q (ReplayFast.packedGroup 4 0x4e41ca8345060a108463a82a311e900860038003040600b401c804b03b60ad4159838b06d204bc1ca838509260d1409b830506560082016c007005a00cc0ed8389072600241a2819b027a0082019c003005a002410183890726046c0508345011e3082016c00304b2012c016827d06c609d4004800b0a0e080c153809310a6216471487ee805b012c001802d0012080c100809300ed00b6001836504b200ae025836100560022003c007000500ae1018201054e11ec3cc885910ae06047244007833203fc0034029924a0a9c430401f906a0a9c3f8400780ea394a001cd69000604e400d827b002e001c00f801d00522e9c729806b01a20aac06e85a6803f006c07f80488007006c6b480070006007c27e8e50803f00ac6cc400384f6005c005802508aa09b40038259034e325400180330806007c0298dd50aea036c6758d030c1e1f3a015c01d159e2c7c5dd800900ca2e9a00fc1bd003b0074024801b1d4a007601580ff005a006c00e819d009a00540dd801f002e00f402a8134809b00ac07f802d003600740ce804d044a026a026c01d033a394a016c02b0002080c13d801701fe006400e819d06da067c2b785f100d6034468d8e55190900ae0ce808a803f0674115401d80f6048400e801f005a0894011401f8442007600e807b0036) (ReplayFast.packedGroup 3 0xbc0254011800233e400d801500220104005401b8002005c0098023003609940628363004a00a4018801f008a143c734401b802e00560018001002a006a001c08b000300046fc8002803700d400d402d8406016a010c203088900764f0801a800f068400d40039ad2001c01080170046007415a82b30006020c13a8203008607ec051401d804200740098016803b007401080030406096400b827d06c609d40378023005229740e189cd0af215dc535853d0bfe007452e81d3004a29d40d483cd03c61f0405288128053011c0144021805a0e5c001802d000e012c0ed82b50566074c0108363010612bc255812f0266)) (q (ReplayFast.packedGroup 2 0x260018005000200440078013001a07cc00b80e90012099c156400d87da03cc28085eb04ee00dc00682b88027000c00280010022074c0ed80070026104c00accf9030e0adc27a8015030e0d8400e8d19051600fc01d802706ae041200ac00500e5004e1b380118002006c0088265004200b400980190fde) (q (ReplayFast.packedGroup 1 0x3c0068413002e001c0748cf90055001e006800308260014000800b03a6076c0038014801b0d9c005c00300020024002807100de002c67c80410109) (ReplayFast.packedGroup 0 0x2000c00280090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18318 : (runProg 6 (evenMask 217) (s18318,get4 s18318 0) p18318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h52 h84 h86 h88 h94 h96 h100 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s18318 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4964 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1287,(R Z6576 u40 40),Z1287,Z1287⟩,⟨(R u113 Z2632 113),(R (R Z7473 u40 40) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3829⟩,⟨⟨(R u1 Z200 1),(R Z5442 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,(R Z6812 u105 105),Z1447,Z1447⟩,⟨(R Z2990 u42 42),(R (R Z7752 u40 40) u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4068⟩,⟨⟨(R u79 Z544 79),(R Z5759 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1919,(R Z7009 u40 40),Z1919,Z1919⟩,(R u127 Z3258 127),(R Z4410 u120 120)⟩,⟨⟨(R u15 Z767 15),(R (R Z6128 u74 74) u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z7191 u94 94),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,Z3536,(R Z4737 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5019 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1303,(R (R Z6664 u52 52) u105 105),Z1303,Z1303⟩,⟨(R u113 Z2727 113),(R (R Z7615 u40 40) u52 52),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3874⟩,⟨⟨Z269,(R Z5497 u87 87),Z269,Z269⟩,⟨Z1506,(R (R Z6847 u98 98) u122 122),Z1506,Z1506⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z7830 u40 40) u52 52),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,Z4116⟩,⟨⟨(R u108 Z611 108),Z5864,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1977,(R (R Z7052 u74 74) u122 122),Z1977,Z1977⟩,Z3323,Z4466⟩,⟨⟨(R u86 Z907 86),Z6203,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7245 u52 52) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3593,(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5096 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1364,(R Z6730 u122 122),Z1364,Z1364⟩,⟨(R u86 Z2788 86),(R (R Z7667 u40 40) u105 105),(R u86 Z2788 86),(R u86 Z2788 86)⟩,(R Z3974 u72 72)⟩,⟨⟨Z364,(R Z5549 u100 100),Z364,Z364⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6890 u74 74) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3154 127),Z4184⟩,⟨⟨Z682,(R Z5988 u94 94),Z682,Z682⟩,⟨(R (R Z2078 u72 72) u100 100),(R (R Z7108 u74 74) u98 98),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,Z3412,(R (R Z4579 u100 100) u120 120)⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z6343,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R u113 Z2525 113),(R Z7296 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3668,(R Z4834 u72 72)⟩⟩,⟨⟨⟨Z146,(R Z5187 u120 120),Z146,Z146⟩,⟨(R u20 Z1403 20),(R Z6763 u122 122),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7711 u94 94) u122 122),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,(R Z4028 u72 72)⟩,⟨⟨Z470,(R Z5616 u100 100),Z470,Z470⟩,⟨(R Z1815 u100 100),(R Z6968 u52 52),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z3233 63),(R (R Z4360 u87 87) u120 120)⟩,⟨⟨(R u79 Z742 79),Z6039,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z7135 u74 74) u98 98),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3462,Z4688⟩,⟨⟨(R (R u86 Z1127 86) u94 94),(R (R Z6524 u52 52) u94 94),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u49 Z2547 49),(R Z7360 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3760,(R Z4899 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4975,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1291,Z6595,Z1291,Z1291⟩,⟨(R u113 Z2636 113),(R Z7568 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3842⟩,⟨⟨(R u1 Z213 1),(R (R Z5464 u87 87) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1465,(R Z6819 u98 98),Z1465,Z1465⟩,⟨(R u63 Z3025 63),(R (R (R Z7767 u52 52) u98 98) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4082 u100 100)⟩,⟨⟨Z565,(R (R Z5783 u100 100) u120 120),Z565,Z565⟩,⟨Z1924,(R (R Z7019 u40 40) u52 52),Z1924,Z1924⟩,(R u63 Z3267 63),Z4422⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z6136 u74 74),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z7216 u94 94),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,Z3543,(R Z4746 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5026 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R Z6704 u52 52),Z1307,Z1307⟩,⟨(R u113 Z2743 113),(R Z7630 u52 52),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3880⟩,⟨⟨(R u86 Z290 86),(R Z5504 u87 87),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z6863 u40 40) u105 105),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,(R (R Z3096 u44 44) u52 52),Z4136⟩,⟨⟨(R u15 Z621 15),(R Z5872 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2004,(R Z7070 u74 74),Z2004,Z2004⟩,Z3327,Z4496⟩,⟨⟨(R u20 Z922 20),(R Z6224 u52 52),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7255 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3613,(R (R Z4804 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5101 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R (R Z6737 u74 74) u94 94),Z1371,Z1371⟩,⟨(R u86 Z2799 86),(R Z7685 u52 52),(R u86 Z2799 86),(R u86 Z2799 86)⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5556 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1734 u42 42),(R Z6899 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z3177,(R Z4320 u87 87)⟩,⟨⟨(R Z694 u46 46),(R Z6004 u40 40),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z2104 u42 42),(R (R Z7115 u52 52) u74 74),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3432,(R Z4586 u100 100)⟩,⟨⟨Z1038,Z6460,Z1038,Z1038⟩,⟨(R u113 Z2529 113),(R Z7322 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3699,(R Z4845 u72 72)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5421 u87 87) u100 100),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1410,(R Z6772 u40 40),Z1410,Z1410⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z7720 u52 52) u94 94) u105 105),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,(R Z4036 u72 72)⟩,⟨⟨(R Z482 u42 42),(R Z5640 u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6979 u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,(R u63 Z3238 63),Z4370⟩,⟨⟨(R u79 Z747 79),Z6067,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z7149 u52 52) u74 74),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3467,(R Z4710 u120 120)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6532 u94 94) u122 122),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2551 49),(R (R Z7382 u40 40) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3764,(R Z4903 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4982,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1295,(R Z6607 u105 105),Z1295,Z1295⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7586 u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3858⟩,⟨⟨(R u65 Z238 65),(R (R Z5471 u87 87) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1491,(R (R Z6832 u40 40) u94 94),Z1491,Z1491⟩,⟨(R u127 Z3049 127),(R (R Z7795 u52 52) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4092⟩,⟨⟨Z586,(R (R Z5787 u100 100) u120 120),Z586,Z586⟩,⟨Z1943,(R (R Z7035 u52 52) u122 122),Z1943,Z1943⟩,(R u127 Z3291 127),Z4440⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6148 u74 74) u105 105),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 Z2390 110),(R Z7226 u122 122),(R u110 Z2390 110),(R u110 Z2390 110)⟩,Z3560,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5044 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6714,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2753,(R (R Z7640 u52 52) u94 94),Z2753,Z2753⟩,Z3884⟩,⟨⟨(R u15 Z305 15),(R Z5508 u87 87),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6872 u105 105),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u108 Z3114 108),Z4166⟩,⟨⟨(R u79 Z647 79),(R Z5959 u74 74),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2010,(R Z7095 u74 74),Z2010,Z2010⟩,Z3376,(R Z4504 u120 120)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6243,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z7269 u52 52),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,Z3637,(R (R Z4812 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5113,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1389 u95 95),(R (R Z6747 u74 74) u122 122),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 Z2811 63),(R (R (R Z7690 u40 40) u94 94) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u1 Z414 1),(R Z5578 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1765,(R Z6921 u94 94),Z1765,Z1765⟩,Z3195,(R Z4336 u87 87)⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z6020 u52 52),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z2189,(R (R Z7119 u74 74) u94 94),Z2189,Z2189⟩,Z3439,(R Z4612 u120 120)⟩,⟨⟨(R Z1075 u87 87),(R (R Z6495 u94 94) u98 98),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u113 Z2533 113),(R Z7340 u52 52),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3706,(R (R Z4864 u72 72) u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z5428 u87 87) u120 120),Z163,Z163⟩,⟨Z1424,(R Z6783 u98 98),Z1424,Z1424⟩,⟨(R u49 Z2926 49),(R Z7739 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4044 u72 72)⟩,⟨⟨Z512,(R Z5651 u120 120),Z512,Z512⟩,⟨Z1893,(R (R Z6989 u52 52) u94 94),Z1893,Z1893⟩,(R u127 Z3248 127),(R Z4384 u100 100)⟩,⟨⟨(R u79 Z753 79),(R Z6080 u105 105),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2318 u46 46),(R (R (R Z7157 u40 40) u74 74) u122 122),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3495,Z4718⟩,⟨⟨Z1248,(R (R Z6544 u40 40) u98 98),Z1248,Z1248⟩,⟨Z2594,(R Z7422 u122 122),Z2594,Z2594⟩,Z3792,Z4917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4990,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1299,(R (R Z6631 u40 40) u105 105),Z1299,Z1299⟩,⟨(R u49 Z2701 49),(R (R Z7594 u52 52) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3863⟩,⟨⟨Z249,(R Z5482 u87 87),Z249,Z249⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z6840 u98 98),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z3068,(R Z7815 u52 52),Z3068,Z3068⟩,Z4106⟩,⟨⟨(R Z590 u44 44),Z5824,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u110 Z1958 110),(R (R Z7042 u74 74) u94 94),(R u110 Z1958 110),(R u110 Z1958 110)⟩,Z3317,Z4456⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6168 u74 74) u122 122),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 Z2398 110),(R Z7235 u52 52),(R u110 Z2398 110),(R u110 Z2398 110)⟩,Z3578,(R (R Z4758 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5055 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z6723,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2767,(R (R Z7649 u52 52) u98 98),Z2767,Z2767⟩,Z3922⟩,⟨⟨(R u15 Z320 15),Z5519,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1659,(R Z6883 u122 122),Z1659,Z1659⟩,(R u63 Z3128 63),Z4176⟩,⟨⟨Z671,Z5967,Z671,Z671⟩,⟨Z2028,(R (R Z7101 u74 74) u105 105),Z2028,Z2028⟩,Z3394,(R Z4572 u100 100)⟩,⟨⟨(R u20 Z978 20),(R Z6291 u122 122),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u110 (R u108 Z2491 108) 110),(R Z7290 u52 52),(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,Z3644,(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5153 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,(R Z6754 u98 98),Z1394,Z1394⟩,⟨(R u63 Z2824 63),(R (R Z7702 u52 52) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u65 Z446 65),(R Z5584 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1791,(R Z6960 u94 94),Z1791,Z1791⟩,(R u110 Z3211 110),(R Z4352 u87 87)⟩,⟨⟨(R u15 Z731 15),(R Z6028 u122 122),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2214 u44 44),(R (R (R Z7127 u74 74) u94 94) u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3455,Z4678⟩,⟨⟨(R u86 Z1108 86),(R Z6503 u94 94),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u113 Z2537 113),(R Z7351 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3737,(R Z4890 u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5433 u87 87) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u96 Z1432 96),(R Z6792 u122 122),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2966,(R Z7746 u98 98),Z2966,Z2966⟩,Z4052⟩,⟨⟨(R u15 Z519 15),(R Z5705 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1899,(R Z6999 u98 98),Z1899,Z1899⟩,(R u127 Z3253 127),Z4400⟩,⟨⟨(R u15 Z760 15),(R Z6100 u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2341,(R Z7177 u94 94),Z2341,Z2341⟩,Z3514,(R Z4726 u120 120)⟩,⟨⟨Z1282,(R Z6563 u98 98),Z1282,Z1282⟩,⟨(R u113 Z2621 113),(R (R Z7441 u52 52) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3823,(R (R Z4956 u87 87) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4965 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1288,(R Z6579 u105 105),Z1288,Z1288⟩,⟨(R u113 Z2633 113),(R Z7486 u52 52),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3830⟩,⟨⟨(R u1 Z201 1),(R (R Z5444 u87 87) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,(R Z6815 u52 52),Z1452,Z1452⟩,⟨(R Z2991 u42 42),(R (R (R Z7753 u40 40) u98 98) u122 122),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4070⟩,⟨⟨(R u79 Z550 79),(R Z5775 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1920,(R Z7013 u52 52),Z1920,Z1920⟩,(R u127 (R Z3263 u95 95) 127),(R Z4412 u120 120)⟩,⟨⟨(R u79 Z785 79),(R (R Z6131 u74 74) u98 98),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z7195 u40 40),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,Z3539,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5020 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1304,(R Z6667 u105 105),Z1304,Z1304⟩,⟨(R u113 Z2731 113),(R Z7616 u40 40),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3875⟩,⟨⟨(R Z270 u22 22),(R Z5498 u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1507,(R Z6860 u52 52),Z1507,Z1507⟩,⟨(R Z3093 u52 52),(R (R (R Z7831 u40 40) u52 52) u122 122),(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4120⟩,⟨⟨(R Z612 u74 74),(R Z5869 u120 120),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1989,(R (R Z7057 u74 74) u94 94),Z1989,Z1989⟩,Z3324,Z4468⟩,⟨⟨(R u86 Z908 86),(R Z6207 u40 40),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7247 u94 94) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3595,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5098 u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1366,(R Z6731 u74 74),Z1366,Z1366⟩,⟨(R u86 Z2789 86),(R (R Z7670 u40 40) u52 52),(R u86 Z2789 86),(R u86 Z2789 86)⟩,(R Z3976 u72 72)⟩,⟨⟨(R Z374 u24 24),(R Z5550 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6891 u74 74) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3165 127),(R Z4314 u87 87)⟩,⟨⟨Z685,(R Z5992 u98 98),Z685,Z685⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R Z7109 u74 74),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,Z3417,(R (R Z4580 u100 100) u120 120)⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u52 52),(R Z6348 u122 122),(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨(R u113 Z2526 113),(R Z7300 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3670,(R (R Z4835 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z5188,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1404,Z6764,Z1404,Z1404⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R (R Z7715 u40 40) u52 52) u94 94),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,(R Z4030 u72 72)⟩,⟨⟨Z471,Z5621,Z471,Z471⟩,⟨Z1817,Z6969,Z1817,Z1817⟩,(R u63 Z3234 63),(R Z4362 u87 87)⟩,⟨⟨(R u79 Z743 79),(R Z6060 u94 94),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3463,Z4692⟩,⟨⟨Z1141,(R Z6525 u94 94),Z1141,Z1141⟩,⟨(R u49 Z2548 49),(R (R Z7377 u40 40) u105 105),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3761,(R Z4900 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4976 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1292,(R Z6599 u122 122),Z1292,Z1292⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7577 u122 122),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3847⟩,⟨⟨(R u65 Z227 65),(R (R Z5467 u87 87) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1470,(R Z6822 u40 40),Z1470,Z1470⟩,⟨(R u63 Z3036 63),(R (R Z7768 u98 98) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4084 u100 100)⟩,⟨⟨Z567,(R Z5784 u100 100),Z567,Z567⟩,⟨Z1930,(R Z7020 u40 40),Z1930,Z1930⟩,(R u63 Z3269 63),Z4424⟩,⟨⟨Z811,(R Z6139 u74 74),Z811,Z811⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z7217 u98 98),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,Z3553,(R Z4747 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5027,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1308,(R (R Z6707 u52 52) u122 122),Z1308,Z1308⟩,⟨(R u113 Z2744 113),(R (R Z7631 u52 52) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3881⟩,⟨⟨(R u86 Z293 86),(R Z5505 u87 87),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z6866 u40 40) u52 52),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,(R (R Z3097 u44 44) u52 52),Z4138⟩,⟨⟨(R u15 Z622 15),(R Z5942 u52 52),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2006,(R (R Z7071 u74 74) u94 94),Z2006,Z2006⟩,Z3359,Z4498⟩,⟨⟨Z937,Z6227,Z937,Z937⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7256 u98 98) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3620,(R (R Z4809 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5105 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1375,(R (R Z6738 u74 74) u98 98),Z1375,Z1375⟩,⟨(R Z2800 u120 120),(R (R Z7686 u52 52) u122 122),(R Z2800 u120 120),(R Z2800 u120 120)⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5557,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1735,(R (R Z6900 u74 74) u122 122),Z1735,Z1735⟩,Z3182,(R Z4322 u87 87)⟩,⟨⟨(R Z695 u46 46),(R Z6007 u105 105),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z2105 u42 42),(R Z7116 u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3434,Z4604⟩,⟨⟨(R Z1046 u22 22),(R Z6472 u105 105),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u113 Z2530 113),(R Z7331 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3701,(R (R Z4846 u72 72) u120 120)⟩⟩,⟨⟨⟨Z159,(R Z5422 u87 87),Z159,Z159⟩,⟨(R u20 Z1414 20),(R Z6776 u52 52),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R Z7721 u94 94) u105 105),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R Z483 u42 42),Z5642,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1871,(R (R Z6982 u94 94) u98 98),Z1871,Z1871⟩,(R u63 Z3241 63),Z4372⟩,⟨⟨(R u79 Z748 79),Z6071,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2295,(R Z7150 u74 74),Z2295,Z2295⟩,Z3488,(R Z4712 u120 120)⟩,⟨⟨Z1235,(R Z6536 u98 98),Z1235,Z1235⟩,⟨(R u113 Z2568 113),(R Z7395 u52 52),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3765,(R Z4906 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4987,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1296,(R Z6620 u52 52),Z1296,Z1296⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R Z7587 u94 94) u122 122),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,Z3860⟩,⟨⟨(R u65 Z239 65),(R (R Z5472 u87 87) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1492,(R (R Z6836 u52 52) u94 94),Z1492,Z1492⟩,⟨(R u127 Z3050 127),(R (R Z7800 u40 40) u52 52),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4098⟩,⟨⟨(R Z587 u44 44),(R Z5788 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u110 Z1952 110),(R Z7036 u122 122),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u127 (R u96 Z3294 96) 127),Z4448⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6160 u52 52) u74 74),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z7227 u94 94),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,Z3561,(R (R Z4753 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5052,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z6716,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2755,(R (R Z7642 u94 94) u122 122),Z2755,Z2755⟩,Z3885⟩,⟨⟨(R u15 Z308 15),(R Z5511 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z6873 u105 105) u122 122),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u108 Z3117 108),Z4168⟩,⟨⟨(R u79 Z648 79),(R Z5960 u74 74),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2013,(R (R Z7096 u74 74) u94 94),Z2013,Z2013⟩,Z3378,Z4508⟩,⟨⟨(R Z967 u84 84),(R Z6256 u98 98),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z7275 u40 40) u52 52),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3639,(R (R Z4816 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5117 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1390 u95 95),Z6749,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 Z2814 63),(R (R (R Z7694 u52 52) u94 94) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u1 Z415 1),(R Z5581 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1770,(R Z6925 u40 40),Z1770,Z1770⟩,(R Z3198 u46 46),(R Z4340 u87 87)⟩,⟨⟨(R u15 Z727 15),Z6024,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2203,(R (R (R Z7121 u40 40) u74 74) u94 94),Z2203,Z2203⟩,Z3451,Z4616⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),(R (R Z6496 u94 94) u98 98),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u113 Z2534 113),(R (R Z7343 u94 94) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3719,(R (R (R Z4865 u72 72) u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z5429 u87 87),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u96 Z1426 96),(R Z6786 u40 40),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2932 49),(R (R Z7740 u98 98) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u15 Z513 15),Z5652,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1894,(R Z6990 u94 94),Z1894,Z1894⟩,(R u127 Z3249 127),Z4388⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z6092 u52 52),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2319 u46 46),(R (R Z7170 u52 52) u74 74),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3496,Z4720⟩,⟨⟨Z1259,(R (R Z6547 u98 98) u105 105),Z1259,Z1259⟩,⟨(R u49 Z2607 49),(R Z7427 u40 40),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3810,(R Z4918 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5012 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1300,(R (R Z6644 u40 40) u52 52),Z1300,Z1300⟩,⟨(R u49 Z2706 49),(R Z7595 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3864⟩,⟨⟨Z256,(R Z5486 u87 87),Z256,Z256⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z6841 u40 40) u98 98),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z3071,(R (R Z7816 u52 52) u122 122),Z3071,Z3071⟩,Z4108⟩,⟨⟨(R Z591 u44 44),(R Z5825 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u110 Z1959 110),(R (R Z7043 u74 74) u98 98),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3318,(R Z4458 u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6192 u94 94),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2401,(R Z7237 u122 122),Z2401,Z2401⟩,Z3579,(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5088 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1341,(R Z6724 u40 40),Z1341,Z1341⟩,⟨(R Z2775 u22 22),(R (R Z7651 u98 98) u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3938⟩,⟨⟨(R u79 Z341 79),(R Z5545 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6886 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3151 127),(R Z4178 u120 120)⟩,⟨⟨Z676,Z5984,Z676,Z676⟩,⟨Z2029,(R (R Z7104 u52 52) u74 74),Z2029,Z2029⟩,Z3395,(R Z4573 u100 100)⟩,⟨⟨(R u20 Z984 20),(R Z6292 u122 122),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u49 Z2511 49),(R (R Z7291 u52 52) u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3654,(R (R Z4823 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5154 u100 100) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1396 20),(R Z6757 u40 40),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 Z2826 63),(R Z7703 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4014 u72 72)⟩,⟨⟨(R u65 Z449 65),(R Z5585 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1812 u100 100),(R Z6961 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u110 Z3217 110),(R Z4354 u87 87)⟩,⟨⟨(R u15 Z732 15),(R Z6031 u74 74),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2241 u105 105),(R (R Z7129 u74 74) u98 98),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3456,Z4680⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),(R (R Z6507 u40 40) u94 94),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u113 Z2540 113),(R (R Z7352 u94 94) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3756,(R (R Z4891 u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R Z5439 u87 87),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R u96 Z1433 96),(R Z6807 u94 94),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2978,(R (R Z7747 u98 98) u122 122),Z2978,Z2978⟩,(R Z4062 u87 87)⟩,⟨⟨(R u15 Z531 15),(R Z5755 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1900,(R (R Z7000 u98 98) u122 122),Z1900,Z1900⟩,(R u127 Z3254 127),Z4404⟩,⟨⟨(R u15 Z762 15),(R Z6104 u74 74),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2347 u105 105),(R Z7178 u98 98),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3517,Z4732⟩,⟨⟨Z1283,(R Z6564 u98 98),Z1283,Z1283⟩,⟨(R u113 Z2622 113),(R (R Z7452 u98 98) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3826,(R Z4957 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4969 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1289,(R Z6580 u105 105),Z1289,Z1289⟩,⟨(R u113 Z2634 113),(R Z7488 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3831⟩,⟨⟨(R u1 Z206 1),(R Z5450 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1455,(R Z6817 u122 122),Z1455,Z1455⟩,⟨Z3018,(R (R (R Z7756 u52 52) u98 98) u105 105),Z3018,Z3018⟩,Z4072⟩,⟨⟨(R u79 Z555 79),(R (R Z5776 u100 100) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1922,(R Z7015 u122 122),Z1922,Z1922⟩,(R u63 Z3265 63),Z4418⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z6132 u74 74) u98 98),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z7199 u52 52),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,Z3540,(R Z4742 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5023,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1305,(R (R Z6671 u105 105) u122 122),Z1305,Z1305⟩,⟨(R u113 Z2732 113),(R (R Z7617 u40 40) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3878⟩,⟨⟨(R Z272 u22 22),(R Z5501 u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1510,Z6861,Z1510,Z1510⟩,⟨(R Z3094 u44 44),(R (R Z7832 u40 40) u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4130 u87 87)⟩,⟨⟨Z618,(R Z5870 u120 120),Z618,Z618⟩,⟨Z1990,(R (R Z7061 u40 40) u74 74),Z1990,Z1990⟩,Z3325,Z4480⟩,⟨⟨(R Z914 u84 84),(R Z6208 u40 40),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7250 u40 40) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3602,(R (R Z4799 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5099 u87 87) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1369,(R Z6735 u74 74),Z1369,Z1369⟩,⟨(R u86 Z2797 86),(R Z7671 u40 40),(R u86 Z2797 86),(R u86 Z2797 86)⟩,(R Z3978 u72 72)⟩,⟨⟨(R Z375 u40 40),Z5553,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6893 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3166 127),(R Z4316 u87 87)⟩,⟨⟨Z688,Z5996,Z688,Z688⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R Z7110 u74 74),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,Z3418,(R Z4581 u100 100)⟩,⟨⟨Z1023,(R Z6448 u122 122),Z1023,Z1023⟩,⟨(R u113 Z2527 113),(R Z7304 u52 52),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3680,(R Z4836 u72 72)⟩⟩,⟨⟨⟨Z150,(R Z5190 u120 120),Z150,Z150⟩,⟨(R u20 Z1408 20),(R Z6768 u94 94),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z7716 u40 40) u94 94),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,(R Z4032 u72 72)⟩,⟨⟨Z480,Z5623,Z480,Z480⟩,⟨Z1822,(R Z6970 u122 122),Z1822,Z1822⟩,(R u63 Z3235 63),(R Z4364 u87 87)⟩,⟨⟨(R u79 Z744 79),(R Z6063 u98 98),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z7144 u74 74) u122 122),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3464,Z4696⟩,⟨⟨(R Z1150 u24 24),(R Z6527 u94 94),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z7380 u40 40) u52 52),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3762,(R (R Z4901 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4977,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1293,(R Z6600 u122 122),Z1293,Z1293⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z7581 u40 40) u94 94),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3848⟩,⟨⟨(R u65 Z232 65),(R (R Z5469 u87 87) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1471,(R Z6826 u52 52),Z1471,Z1471⟩,⟨(R u63 Z3037 63),(R (R Z7779 u40 40) u52 52),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4086⟩,⟨⟨Z568,(R Z5785 u100 100),Z568,Z568⟩,⟨Z1931,(R (R Z7021 u40 40) u122 122),Z1931,Z1931⟩,(R u63 Z3270 63),(R Z4432 u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6140 u74 74),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 Z2388 110),(R Z7220 u40 40),(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3557,(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5030,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1316,(R (R Z6708 u52 52) u122 122),Z1316,Z1316⟩,⟨(R u113 Z2745 113),(R Z7632 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3882⟩,⟨⟨(R Z295 u72 72),(R (R Z5506 u87 87) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6867 u40 40),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u108 Z3105 108),Z4140⟩,⟨⟨(R u15 Z634 15),Z5955,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2007,(R (R Z7075 u40 40) u74 74),Z2007,Z2007⟩,Z3372,Z4500⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6231 u122 122),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2454,(R Z7262 u52 52),Z2454,Z2454⟩,Z3632,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5111,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1376,(R (R Z6741 u40 40) u74 74),Z1376,Z1376⟩,⟨Z2806,(R (R Z7688 u94 94) u98 98),Z2806,Z2806⟩,(R Z3994 u72 72)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5573,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1736 u42 42),(R Z6910 u40 40),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z3186,(R Z4324 u87 87)⟩,⟨⟨(R u110 Z706 110),(R Z6008 u105 105),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z2107 u42 42),(R (R Z7117 u74 74) u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3436,Z4606⟩,⟨⟨(R Z1048 u22 22),(R Z6484 u52 52),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2531 113),(R Z7333 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3703,(R (R Z4859 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5425 u87 87),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u96 Z1421 96),Z6781,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2920 49),(R (R Z7730 u52 52) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R Z484 u42 42),(R Z5647 u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1873,(R Z6984 u94 94),Z1873,Z1873⟩,(R u63 Z3245 63),Z4376⟩,⟨⟨(R u79 Z750 79),(R Z6075 u40 40),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2312,(R (R (R Z7155 u40 40) u52 52) u74 74),Z2312,Z2312⟩,Z3491,Z4714⟩,⟨⟨Z1236,(R Z6540 u98 98),Z1236,Z1236⟩,⟨(R u113 Z2571 113),(R (R Z7396 u52 52) u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3771,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4988 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1297,Z6623,Z1297,Z1297⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),(R Z7589 u98 98),(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,Z3861⟩,⟨⟨Z244,(R Z5477 u87 87),Z244,Z244⟩,⟨Z1493,(R Z6837 u94 94),Z1493,Z1493⟩,⟨(R u127 Z3051 127),(R Z7801 u40 40),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4100⟩,⟨⟨(R Z588 u44 44),Z5803,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1953,(R Z7040 u74 74),Z1953,Z1953⟩,(R u127 (R u96 Z3297 96) 127),Z4452⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6163 u74 74),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z7228 u98 98),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,Z3572,(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5053,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z6720 u94 94),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2761,(R (R Z7645 u40 40) u98 98),Z2761,Z2761⟩,(R Z3894 u72 72)⟩,⟨⟨(R u15 Z309 15),Z5512,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6881 u52 52),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R Z3119 u122 122),Z4172⟩,⟨⟨(R u79 Z660 79),Z5963,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2024,(R (R Z7097 u74 74) u98 98),Z2024,Z2024⟩,Z3380,(R Z4556 u100 100)⟩,⟨⟨(R u20 Z972 20),(R Z6268 u40 40),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z7276 u40 40),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3641,(R Z4817 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5123,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1392 u95 95),Z6751,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 Z2815 63),(R (R Z7695 u94 94) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u1 Z421 1),Z5582,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1787,(R Z6929 u52 52),Z1787,Z1787⟩,(R Z3200 u46 46),(R Z4346 u87 87)⟩,⟨⟨(R u15 Z728 15),(R Z6025 u122 122),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2204,(R (R (R Z7125 u52 52) u74 74) u94 94),Z2204,Z2204⟩,Z3452,Z4620⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6499 u94 94),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u113 Z2535 113),(R (R Z7346 u40 40) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3733,(R (R Z4867 u72 72) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z5430 u87 87),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u96 Z1427 96),(R Z6790 u52 52),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2953 113),(R (R Z7741 u40 40) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4048 u72 72)⟩,⟨⟨(R u15 Z517 15),(R Z5663 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1896,(R (R Z6994 u40 40) u98 98),Z1896,Z1896⟩,(R u127 Z3250 127),Z4392⟩,⟨⟨Z758,Z6095,Z758,Z758⟩,⟨(R u110 Z2329 110),(R (R (R Z7171 u52 52) u74 74) u122 122),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3508,(R Z4722 u120 120)⟩,⟨⟨Z1260,(R (R Z6548 u98 98) u105 105),Z1260,Z1260⟩,⟨(R u49 Z2610 49),(R (R Z7434 u94 94) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3813,(R Z4952 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5017 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1301,(R Z6647 u40 40),Z1301,Z1301⟩,⟨(R u49 Z2707 49),(R (R Z7596 u98 98) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3866⟩,⟨⟨Z258,(R Z5495 u87 87),Z258,Z258⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z6845 u52 52) u98 98),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z3075,(R Z7817 u122 122),Z3075,Z3075⟩,(R Z4110 u120 120)⟩,⟨⟨(R u108 Z600 108),Z5858,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u110 Z1964 110),(R (R Z7046 u40 40) u74 74),(R u110 Z1964 110),(R u110 Z1964 110)⟩,Z3320,(R Z4460 u120 120)⟩,⟨⟨Z864,(R Z6196 u98 98),Z864,Z864⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7238 u94 94) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3589,(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5089 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,(R Z6728 u52 52),Z1357,Z1357⟩,⟨(R Z2776 u22 22),(R Z7653 u40 40),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3954⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5547 u100 100),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6888 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3152 127),(R Z4180 u120 120)⟩,⟨⟨Z677,(R Z5985 u94 94),Z677,Z677⟩,⟨Z2058,(R (R Z7106 u74 74) u122 122),Z2058,Z2058⟩,Z3397,(R Z4576 u100 100)⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R Z6307 u94 94),(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R u49 Z2518 49),(R Z7292 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3661,(R Z4824 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z5155 u100 100),Z139,Z139⟩,⟨Z1397,(R Z6761 u52 52),Z1397,Z1397⟩,⟨(R u127 Z2846 127),(R (R Z7709 u52 52) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4016 u72 72)⟩,⟨⟨Z460,Z5586,Z460,Z460⟩,⟨(R Z1813 u100 100),(R Z6964 u40 40),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z3225 u94 94) u122 122),(R Z4356 u87 87)⟩,⟨⟨(R u15 Z735 15),(R Z6032 u74 74),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R (R Z7130 u40 40) u74 74) u98 98),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3458,(R Z4682 u120 120)⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),(R (R Z6511 u94 94) u105 105),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2541,(R (R Z7355 u40 40) u98 98),Z2541,Z2541⟩,Z3758,(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z5440 u87 87) u120 120),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R u96 Z1439 96),(R Z6808 u98 98),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2988 u42 42),(R (R (R Z7748 u40 40) u98 98) u105 105),(R Z2988 u42 42),(R Z2988 u42 42)⟩,(R Z4064 u87 87)⟩,⟨⟨(R u79 Z539 79),(R Z5757 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1901,(R Z7002 u40 40),Z1901,Z1901⟩,(R u127 Z3255 127),Z4406⟩,⟨⟨(R u15 Z763 15),(R Z6112 u74 74),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z7181 u40 40),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,Z3521,(R Z4733 u72 72)⟩,⟨⟨Z1285,(R (R Z6567 u98 98) u122 122),Z1285,Z1285⟩,⟨(R u113 Z2623 113),(R Z7467 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3827,(R Z4962 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4970,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1290,(R Z6592 u52 52),Z1290,Z1290⟩,⟨(R u113 Z2635 113),(R Z7567 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3832⟩,⟨⟨(R u1 Z207 1),(R (R Z5451 u87 87) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1464,(R Z6818 u94 94),Z1464,Z1464⟩,⟨(R u63 Z3024 63),(R (R Z7766 u52 52) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4076⟩,⟨⟨(R u79 Z557 79),(R (R Z5780 u100 100) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1923,(R (R Z7016 u40 40) u105 105),Z1923,Z1923⟩,(R u63 Z3266 63),Z4420⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z6135 u74 74),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u110 (R u106 Z2385 106) 110),Z7215,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,Z3542,(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5025,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1306,(R (R Z6672 u105 105) u122 122),Z1306,Z1306⟩,⟨(R u113 Z2738 113),(R (R Z7620 u52 52) u105 105),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3879⟩,⟨⟨(R u86 Z281 86),(R (R Z5503 u87 87) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1519,(R Z6862 u122 122),Z1519,Z1519⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z7852 u52 52) u122 122),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,(R Z4132 u87 87)⟩,⟨⟨(R u15 Z619 15),Z5871,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z2001 u40 40),(R (R Z7065 u52 52) u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3326,Z4492⟩,⟨⟨Z917,(R Z6212 u105 105),Z917,Z917⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7254 u52 52) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3603,(R (R (R Z4803 u72 72) u87 87) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5100 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1370,(R Z6736 u74 74),Z1370,Z1370⟩,⟨(R u86 Z2798 86),(R (R Z7672 u40 40) u122 122),(R u86 Z2798 86),(R u86 Z2798 86)⟩,(R Z3980 u72 72)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5555,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1733 u42 42),(R (R Z6894 u40 40) u74 74),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z3175,(R Z4318 u87 87)⟩,⟨⟨(R Z693 u46 46),Z6000,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z2096,(R (R Z7111 u40 40) u74 74),Z2096,Z2096⟩,Z3420,(R Z4584 u100 100)⟩,⟨⟨Z1037,(R Z6456 u98 98),Z1037,Z1037⟩,⟨(R u113 Z2528 113),(R Z7321 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3697,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z5418 u87 87),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z1409 20),(R Z6769 u98 98),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7717 u40 40) u94 94) u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,(R Z4034 u72 72)⟩,⟨⟨(R Z481 u42 42),Z5639,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z6975 u40 40),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R u63 Z3237 63),(R Z4366 u87 87)⟩,⟨⟨(R u79 Z746 79),(R Z6064 u98 98),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z7145 u40 40) u74 74),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3465,Z4704⟩,⟨⟨(R Z1153 u24 24),(R (R Z6531 u94 94) u122 122),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2550 49),(R Z7381 u40 40),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3763,(R (R Z4902 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4978,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1294,(R Z6604 u40 40),Z1294,Z1294⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R Z7585 u52 52) u94 94),(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,Z3854⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5470 u87 87) u100 100) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1490,(R (R Z6829 u94 94) u98 98),Z1490,Z1490⟩,⟨(R u127 Z3045 127),(R Z7794 u52 52),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4088⟩,⟨⟨Z579,(R (R Z5786 u100 100) u120 120),Z579,Z579⟩,⟨Z1934,(R Z7034 u52 52),Z1934,Z1934⟩,(R u63 Z3272 63),Z4436⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6147 u74 74) u105 105),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 Z2389 110),(R Z7224 u52 52),(R u110 Z2389 110),(R u110 Z2389 110)⟩,Z3559,(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5043,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z6711 u122 122),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2750,(R (R Z7636 u40 40) u94 94),Z2750,Z2750⟩,Z3883⟩,⟨⟨Z300,(R (R Z5507 u87 87) u120 120),Z300,Z300⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6868 u40 40) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u108 Z3107 108),(R Z4152 u100 100)⟩,⟨⟨(R u79 Z646 79),Z5956,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2009,(R (R Z7081 u74 74) u122 122),Z2009,Z2009⟩,Z3375,(R Z4502 u120 120)⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z6232 u122 122),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z7265 u40 40),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3635,(R (R Z4811 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5112 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1388 u95 95),(R (R Z6745 u52 52) u74 74),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 Z2808 63),(R (R Z7689 u94 94) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,(R Z3996 u72 72)⟩,⟨⟨(R u1 Z411 1),(R Z5574 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1737 u42 42),(R Z6914 u52 52),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z3188,(R (R Z4332 u87 87) u100 100)⟩,⟨⟨(R u110 Z712 110),(R Z6019 u52 52),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z2108 u42 42),(R (R (R Z7118 u74 74) u94 94) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3437,Z4608⟩,⟨⟨(R u86 Z1058 86),(R Z6492 u122 122),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u113 Z2532 113),(R Z7336 u40 40),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3704,(R (R Z4860 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5427 u87 87),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1423,(R Z6782 u94 94),Z1423,Z1423⟩,⟨(R u49 Z2921 49),(R (R (R Z7731 u52 52) u94 94) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4042 u72 72)⟩,⟨⟨(R Z485 u42 42),(R Z5650 u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1892,(R (R Z6985 u40 40) u94 94),Z1892,Z1892⟩,(R u63 Z3247 63),(R Z4382 u100 100)⟩,⟨⟨(R u79 Z751 79),(R Z6079 u105 105),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2313,(R (R Z7156 u40 40) u74 74),Z2313,Z2313⟩,Z3493,Z4716⟩,⟨⟨Z1247,(R (R Z6543 u40 40) u98 98),Z1247,Z1247⟩,⟨(R (R Z2593 u98 98) u122 122),(R Z7420 u52 52),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,Z3773,(R Z4911 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4989,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1298,(R Z6628 u122 122),Z1298,Z1298⟩,⟨Z2700,(R (R Z7591 u98 98) u105 105),Z2700,Z2700⟩,Z3862⟩,⟨⟨Z247,(R Z5479 u87 87),Z247,Z247⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z6838 u94 94) u122 122),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u127 Z3063 127),(R (R Z7805 u52 52) u105 105),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4104⟩,⟨⟨(R Z589 u44 44),Z5812,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1954,(R Z7041 u74 74),Z1954,Z1954⟩,(R u127 (R u96 Z3300 96) 127),Z4454⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6164 u74 74),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z7231 u40 40),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,Z3575,(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5054 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z6721 u98 98),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2765,(R (R Z7646 u98 98) u105 105),Z2765,Z2765⟩,(R Z3914 u87 87)⟩,⟨⟨(R u15 Z317 15),Z5517,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z6882 u52 52) u122 122),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,(R u63 Z3127 63),Z4174⟩,⟨⟨Z669,Z5964,Z669,Z669⟩,⟨Z2025,(R (R Z7100 u40 40) u74 74),Z2025,Z2025⟩,Z3392,(R Z4568 u100 100)⟩,⟨⟨(R u20 Z973 20),(R Z6284 u52 52),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7277 u40 40) u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3642,(R Z4820 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5151 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1393 u95 95),(R Z6753 u94 94),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 Z2821 63),(R (R (R Z7696 u94 94) u98 98) u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,(R (R Z4010 u72 72) u100 100)⟩,⟨⟨(R u1 Z426 1),Z5583,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1788,(R Z6945 u122 122),Z1788,Z1788⟩,(R Z3201 u46 46),(R Z4348 u87 87)⟩,⟨⟨(R u15 Z729 15),(R Z6027 u122 122),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z2212 u44 44),(R (R Z7126 u74 74) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3454,Z4676⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z6500 u94 94),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u113 Z2536 113),(R (R Z7350 u52 52) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3735,(R Z4874 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5431 u87 87),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1430,Z6791,Z1430,Z1430⟩,⟨(R u113 Z2956 113),(R (R Z7745 u52 52) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4050⟩,⟨⟨(R u15 Z518 15),(R (R Z5669 u100 100) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1897,(R (R Z6998 u52 52) u98 98),Z1897,Z1897⟩,(R u127 Z3251 127),Z4398⟩,⟨⟨(R u15 Z759 15),(R Z6099 u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 Z2330 110),(R (R Z7172 u74 74) u122 122),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3510,(R Z4724 u120 120)⟩,⟨⟨Z1262,(R (R Z6560 u52 52) u98 98),Z1262,Z1262⟩,⟨(R Z2619 u52 52),(R (R Z7437 u40 40) u94 94),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3817,(R Z4954 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5018 u100 100) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1302,(R Z6648 u40 40),Z1302,Z1302⟩,⟨(R u49 Z2719 49),(R Z7604 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3873⟩,⟨⟨Z262,(R (R Z5496 u87 87) u120 120),Z262,Z262⟩,⟨(R Z1499 u95 95),(R Z6846 u98 98),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z3084,(R (R (R Z7820 u40 40) u52 52) u105 105),Z3084,Z3084⟩,(R Z4112 u120 120)⟩,⟨⟨(R u108 Z609 108),(R Z5860 u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u110 Z1965 110),(R (R Z7050 u52 52) u74 74),(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z3321,Z4464⟩,⟨⟨(R Z889 u22 22),Z6200,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7241 u40 40) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3591,(R (R Z4765 u72 72) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5092 u87 87) u100 100),Z88,Z88⟩,⟨Z1363,Z6729,Z1363,Z1363⟩,⟨(R Z2778 u22 22),(R Z7657 u52 52),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3959⟩,⟨⟨Z354,(R (R Z5548 u100 100) u120 120),Z354,Z354⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6889 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3153 127),Z4182⟩,⟨⟨Z679,(R Z5987 u94 94),Z679,Z679⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z7107 u74 74) u94 94),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3399,(R (R Z4577 u100 100) u120 120)⟩,⟨⟨(R (R (R u20 Z993 20) u24 24) u52 52),(R Z6308 u94 94),(R (R (R u20 Z993 20) u24 24) u52 52),(R (R (R u20 Z993 20) u24 24) u52 52)⟩,⟨(R u49 Z2524 49),Z7294,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3665,(R Z4825 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5156 u100 100),Z141,Z141⟩,⟨(R u20 Z1402 20),Z6762,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 Z2849 127),(R Z7710 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4020 u72 72)⟩,⟨⟨Z465,(R (R Z5614 u100 100) u120 120),Z465,Z465⟩,⟨(R Z1814 u100 100),(R Z6965 u105 105),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3232 63),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R u15 Z741 15),Z6035,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R (R Z7134 u52 52) u74 74) u98 98),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3460,(R Z4684 u120 120)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R Z6512 u94 94) u105 105),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u49 Z2546 49),(R (R Z7359 u52 52) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3759,(R (R Z4898 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5441 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1444 u84 84),(R Z6811 u40 40),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2989 u42 42),(R (R (R Z7751 u40 40) u52 52) u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4066⟩,⟨⟨(R u79 Z543 79),(R (R Z5758 u100 100) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1918,(R Z7006 u52 52),Z1918,Z1918⟩,(R u127 Z3257 127),Z4408⟩,⟨⟨(R u15 Z765 15),(R Z6124 u74 74),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 Z2377 110),(R Z7185 u52 52),(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3524,(R (R Z4736 u72 72) u87 87)⟩,⟨⟨Z1286,(R (R Z6568 u98 98) u122 122),Z1286,Z1286⟩,⟨(R u113 Z2624 113),(R (R Z7471 u40 40) u52 52),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3828,(R (R Z4963 u87 87) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18318 ok18318)

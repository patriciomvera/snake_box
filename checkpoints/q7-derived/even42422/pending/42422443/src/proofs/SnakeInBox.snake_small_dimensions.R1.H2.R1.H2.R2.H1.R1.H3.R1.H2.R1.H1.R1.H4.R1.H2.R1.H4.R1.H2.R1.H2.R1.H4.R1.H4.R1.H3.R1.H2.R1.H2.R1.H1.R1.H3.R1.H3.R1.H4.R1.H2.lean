import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s35350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293453) (lf 7453376399873705295892) (lf 90117)) (node (lf 6510092321) (lf 878307492130979886) (lf 945864779305205830) (lf 6510092321)) (node (lf 139100905906333) (lf 8855419032465845207080) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241477) (lf 1004411579963850794) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885787659) (lf 3522881) (lf 111056580591652) (lf 2885787659)) (node (lf 1044936279962468488) (lf 1008911880586788928) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1477237858288304136) (lf 8265105211006091182126) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 139104396091565) (lf 990899676335603775) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 3539313) (lf 111062620389426) (lf 1204243)) (node (lf 32439150206995) (lf 1080943082922737680) (lf 32439150206995) (lf 32439150206995)) (node (lf 14698569875) (lf 9298122889031309770816) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 108860778528776) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627475) (lf 774708756574732316) (lf 9002857882564526833714) (lf 12550627475)) (node (lf 1405154423445291048) (lf 7600896313666168111132) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 123709890977949) (lf 1062972117002059788) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224522429) (lf 7453313345080875483148) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3359007) (lf 945849385739436068) (lf 1335443)) (node (lf 1400995) (lf 105557613084724) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568160) (lf 1008900880973856812) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 14966882372) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3260747) (lf 6936741474914936373286) (lf 24740957921293)) (node (lf 129205167055019) (lf 1008923975214694486) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810635) (lf 1008908577555300404) (lf 1810635) (lf 1810635)) (node (lf 16175194319) (lf 945866978798223434) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004465157) (lf 3506557) (lf 134152767569976) (lf 29139004465157)) (node (lf 31339638579237) (lf 8855446040869469945872) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184259220) (lf 9298140915524447191126) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880279) (lf 7305757404690416893960) (lf 16577880279) (lf 16577880279))) (node (node (lf 86322065875085) (lf 1008895937198424092) (lf 9002857885863061717048) (lf 86322065875085)) (node (lf 94905178124558541550665770) (lf 8855401011470265925660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 945837291984273428) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 1062926485121859596) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 846774590507466788) (lf 13221568645)) (node (lf 127005338443943) (lf 837769597188259894) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 8855401020266358947884) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 15571083368) (lf 7315742795) (lf 7315742795))) (node (node (lf 6346382602072256233604) (lf 3473751) (lf 8560136018197622521894) (lf 6346382602072256233604)) (node (lf 59927477723173) (lf 6420169578360718196752) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062970471896088716) (lf 1135026961187029044) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194349) (lf 129749620613208) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237139) (lf 131952334995523) (lf 111063962566726) (lf 1237139)) (node (lf 64325524299813) (lf 7084324429206577840156) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116066455) (lf 1004411577682149384) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999036600) (lf 7748299120674179547148) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 8117414155484147122316) (lf 927833893154439208) (lf 1098979471933505592) (lf 8117414155484147122316)) (node (lf 9224227824150619963546) (lf 8855211866882985787432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 122607492284452) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 97866467393556) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 882808885621522468) (lf 13355901063)) (node (lf 57727112241161) (lf 963872585778118714) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 8264961095818015064110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930661) (lf 1062954527366152242) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706439) (lf 3539297) (lf 134151828045866) (lf 13892706439)) (node (lf 11142112669538808283150) (lf 7084324422609508073488) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1974497) (lf 8043645209526441345082) (lf 1974497) (lf 1974497)) (node (lf 16443662547) (lf 666607517547266056) (lf 16443662547) (lf 16443662547))) (node (node (lf 828750302433935496) (lf 864770297789153296) (lf 129757136912476) (lf 828750302433935496)) (node (lf 101717107957911) (lf 819740897712701468) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 9396019212) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 765688908372852748) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 864785697394393132) (lf 9003074060844199149628) (lf 1269911)) (node (lf 35738221912093) (lf 7084369471799921393704) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 12819152934) (lf 1990851) (lf 1990851)) (node (lf 2105569) (lf 8560090972305744085012) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1098959680724205588) (lf 1106053)) (node (lf 15100813469) (lf 981880387217866798) (lf 9002956974950468698186) (lf 15100813469)) (node (lf 9298023808194401632412) (lf 9298239969427482083368) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008067021611204) (lf 1062942977796333610) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 10403029131) (lf 3260741) (lf 1098993765584617508) (lf 10403029131)) (node (lf 32438747504683) (lf 1080969471201927232) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 9298140893534214635566) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 1062972120760156228) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 3309941) (lf 127555295051826) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 7084387473004291375120) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832787653) (lf 8855446067257749012544) (lf 14832787653) (lf 14832787653)) (node (lf 2072821) (lf 127552476479496) (lf 2072821) (lf 2072821))) (node (node (lf 14698373275) (lf 89620667072540) (lf 8707746006181656166450) (lf 14698373275)) (node (lf 12416639145) (lf 9297996768450533867548) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 860280997248581652) (lf 16980353243) (lf 16980353243)) (node (lf 139104127525053) (lf 8707691942095406694412) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 872488965) (lf 3178789) (lf 12348489764) (lf 872488965)) (node (lf 55528894341157) (lf 117660831105076) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664705568800) (lf 7084369473998944649260) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129454227497) (lf 13557555274) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887652997286160605188) (lf 3408207) (lf 103365233573926) (lf 9887652997286160605188)) (node (lf 8633913991695816810658) (lf 1008926174237950042) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13624713357) (lf 963875879145439284) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 990902975072010314) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931262867980292) (lf 3408255) (lf 115461338054716) (lf 10182836931262867980292)) (node (lf 33538661834773) (lf 756690502795198492) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587207) (lf 9298167939321234718810) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 882780299661443080) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230797) (lf 1134996726765027356) (lf 8560172056890246201400) (lf 121506572230797)) (node (lf 103916399648923) (lf 8855446047466539712540) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 1044940126843371540) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 801722100888141844) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 882786900221427845) (lf 3359023) (lf 97862440861732) (lf 882786900221427845)) (node (lf 127005875364007) (lf 878307492667850806) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 8855446056262632734764) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 16376127604) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 3490139) (lf 8707745999584586399782) (lf 3154255887)) (node (lf 130304812884139) (lf 8264843985735028801552) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339913230) (lf 7084387493895012302902) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952557) (lf 1062977062656868447) (lf 17248952557) (lf 17248952557))) (node (node (lf 12282159251) (lf 756694357259911184) (lf 134153707094086) (lf 12282159251)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1004418174752014344) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 801717702841630732) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 981877088682983464) (lf 7305793462074738245692) (lf 778273)) (node (lf 35738222026797) (lf 7084333443002902364200) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 108858027065380) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 108861583835156) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1140924423) (lf 3359035) (lf 1044938474622779428) (lf 1140924423)) (node (lf 57728185999369) (lf 1008913531397734458) (lf 57728185999369) (lf 57728185999369)) (node (lf 4765294601) (lf 7896044228741662457902) (lf 4765294601) (lf 4765294601)) (node (lf 13429734148749317144620) (lf 1062950674377728056) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9346855575561) (lf 3342691) (lf 8117414162626811232298) (lf 9346855575561)) (node (lf 96218744414351) (lf 6862972500923845558288) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429406352) (lf 8043708259921224646714) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315731) (lf 882780298319003656) (lf 16846315731) (lf 16846315731))) (node (node (lf 101165808402568) (lf 963859940119330832) (lf 134156257230956) (lf 101165808402568)) (node (lf 100617327796375) (lf 963856087936040988) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 882782499154460684) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 107761535320076) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237135) (lf 963864889196724268) (lf 8117477227315245695044) (lf 1237135)) (node (lf 68723570810925) (lf 8043618178033072422952) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 8117396136133673811988) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 11140382756) (lf 1597573)) (node (lf 12953329809) (lf 1135002774548742190) (lf 8707908153360427843666) (lf 12953329809)) (node (lf 516155) (lf 8264925065921484406828) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 14966734898) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3227975) (lf 134148203937828) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 963883580894396494) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698537163) (lf 837769590141796404) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 1004413780866187334) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013723795) (lf 3449251) (lf 107764488110136) (lf 12013723795)) (node (lf 133602945163411) (lf 8265006115321614434320) (lf 133602945163411) (lf 133602945163411)) (node (lf 14161584277) (lf 8265105228598277226574) (lf 14161584277) (lf 14161584277)) (node (lf 7986896951) (lf 801715506368626696) (lf 7986896951) (lf 7986896951))) (node (node (lf 33537050976269) (lf 837759151358033948) (lf 9002902918560800620594) (lf 33537050976269)) (node (lf 1581241) (lf 8265006121918684200988) (lf 1581241) (lf 1581241)) (node (lf 16980386013) (lf 860285395295158292) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 8560172032700990390284) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 13556596772) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 131948911951907) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 8855274919476792344620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404841) (lf 1564760) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10537246859) (lf 3539279) (lf 120957419880486) (lf 10537246859)) (node (lf 1417261) (lf 1135026965952036954) (lf 1417261) (lf 1417261)) (node (lf 1941701) (lf 1135012667535654964) (lf 1941701) (lf 1941701)) (node (lf 1974385) (lf 1099000918181838922) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 89619861889040) (lf 129754989428796) (lf 10537312403)) (node (lf 64324987412501) (lf 8043537106642709839900) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 105012487553032) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985321) (lf 8117459179931387346952) (lf 17248985321) (lf 17248985321))) (node (node (lf 103914654638221) (lf 92369915904040) (lf 8117477220718175928376) (lf 103914654638221)) (node (lf 138001394393243) (lf 774711498374479912) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 1062972117538930708) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 81369766330388) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 846777889042399268) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 1008906383028650038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613957) (lf 837765192095268910) (lf 1613957) (lf 1613957)) (node (lf 16040943787) (lf 860290894866645042) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3342685) (lf 101166478721066) (lf 5301723143)) (node (lf 129754989961386) (lf 6420223621556246741008) (lf 129754989961386) (lf 129754989961386)) (node (lf 13893165199) (lf 9298023804341949300790) (lf 13893165199) (lf 13893165199)) (node (lf 7986913395) (lf 76974940848136) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905047) (lf 878297594512916496) (lf 134153975529546) (lf 14429905047)) (node (lf 65424767508503) (lf 6862972507520915324956) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398278219) (lf 1062972116733624328) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 76971719819276) (lf 16980599003) (lf 16980599003))) (node (node (lf 188431) (lf 1134999476013858856) (lf 7453376421863937851452) (lf 188431)) (node (lf 33539064504349) (lf 9297942731852075089960) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 122609640030244) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 127553281785876) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9740061023700435124228) (lf 3506491) (lf 945863679390810148) (lf 9740061023700435124228)) (node (lf 10920940896786378424328) (lf 927847087293972544) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7047159877) (lf 9297996778346138517550) (lf 7047159877) (lf 7047159877)) (node (lf 139104396091627) (lf 1062952873400983612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1224996691971784712) (lf 3309933) (lf 8560199070791429079082) (lf 1224996691971784712)) (node (lf 855780147877691534) (lf 8264925050528321617936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512453668972421186) (lf 7896134310629814681664) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007157) (lf 1098953083654012936) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 1008895936393117712) (lf 7748461271151486107698) (lf 3959660571)) (node (lf 9076653869361651925142) (lf 1134992876326256668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 1004413776973873164) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 120955675049996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826959) (lf 1080958479508570156) (lf 9002956971651933814852) (lf 1826959)) (node (lf 106115557187741) (lf 7896071247040891846696) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 1062940778773078054) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 8560136008302017871892) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 1062940778772611108) (lf 1597575)) (node (lf 319523) (lf 102265520603188) (lf 319523) (lf 319523)) (node (lf 1564859) (lf 864785690750517292) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 12819333180) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3539273) (lf 1062977062656868388) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 1080977171206242382) (lf 102815948431499) (lf 102815948431499)) (node (lf 14698504331) (lf 1135007169977434164) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 990900776048754758) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161436819) (lf 3391869) (lf 12348751928) (lf 14161436819)) (node (lf 1089971177395601554) (lf 8043744265628499492880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443482261) (lf 8855419053356566134862) (lf 16443482261) (lf 16443482261)) (node (lf 2023667) (lf 7748461248061741924360) (lf 2023667) (lf 2023667))) (node (node (lf 85835946946058649289785356) (lf 927848736091652124) (lf 9003056040948131495986) (lf 85835946946058649289785356)) (node (lf 33539064422427) (lf 8043708243428550230044) (lf 33539064422427) (lf 33539064422427)) (node (lf 2072797) (lf 882786897200971796) (lf 2072797) (lf 2072797)) (node (lf 1056879) (lf 9002920912068589207564) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 15570108452) (lf 4630683653)) (node (lf 56628540203047) (lf 138546787024931) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 8855301941074556616748) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 14764728412) (lf 15638241449) (lf 15638241449))) (node (node (lf 11611021453) (lf 3293523) (lf 6936777503711955402790) (lf 11611021453)) (node (lf 33538124898317) (lf 1135030264486920288) (lf 33538124898317) (lf 33538124898317)) (node (lf 1941645) (lf 1008923970718318644) (lf 1941645) (lf 1941645)) (node (lf 1657395039200723052) (lf 1099000918718709842) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537312389) (lf 105564055560256) (lf 120959433146436) (lf 10537312389)) (node (lf 31339638464533) (lf 6420241642551826022428) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 14966390792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999134952) (lf 666609713080860684) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 6936696433977169445004) (lf 878304193193394216) (lf 8707809059874974351416) (lf 6936696433977169445004)) (node (lf 138001260044443) (lf 7600833269868454576168) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695200) (lf 122606955348004) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 6936723450620822208532) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 990893079265738788) (lf 13355786375)) (node (lf 22542605918217) (lf 1135014320695902262) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023109831) (lf 1008901980485484590) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 1004413779524010034) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3440993) (lf 11409227818) (lf 11745239183)) (node (lf 129754989961356) (lf 8264898028930557345808) (lf 129754989961356) (lf 129754989961356)) (node (lf 1974479) (lf 9298122883533751631926) (lf 1974479) (lf 1974479)) (node (lf 8255332403) (lf 9002641686692668473352) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805747849) (lf 837759150552727568) (lf 15570108504) (lf 10805747849)) (node (lf 65424633159703) (lf 8043564128240474112028) (lf 65424633159703) (lf 65424633159703)) (node (lf 104575551798932480008470554) (lf 122604942032908) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 6272640659568023879692) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 94568939159596) (lf 7748542341442337062972) (lf 1319063)) (node (lf 68723570860061) (lf 981877083783725096) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 127550328922148) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 7231925398996240449556) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11342520453) (lf 3408193) (lf 1098986069003108388) (lf 11342520453)) (node (lf 128105521160329) (lf 981890277923356707) (lf 128105521160329) (lf 128105521160329)) (node (lf 1477237858288320580) (lf 9298023799943902789678) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 15906726061) (lf 1004413780731969604) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520417976457) (lf 3408241) (lf 8707854088174666743850) (lf 88520417976457)) (node (lf 8781505959233624260750) (lf 864770297587728400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 9298086860234290741312) (lf 14698602707) (lf 14698602707)) (node (lf 1675407238955417652) (lf 97865662087176) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 10537361555) (lf 1134996725959720976) (lf 7231970451485188653106) (lf 10537361555)) (node (lf 35737953558581) (lf 8264961085922410414108) (lf 35737953558581) (lf 35737953558581)) (node (lf 1567305453124927516) (lf 990896930777956364) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067049149) (lf 7305712370893166362636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4362346525) (lf 819750800632234030) (lf 9003074065242245660740) (lf 4362346525)) (node (lf 139100906021021) (lf 9298023796645367906344) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 860285396771553322) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 7748515297854340235284) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 891794095985967124) (lf 155653)) (node (lf 1319069) (lf 927837191689322542) (lf 1044943972181147718) (lf 1319069)) (node (lf 864795044787617948) (lf 9298140890235679752232) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443613413) (lf 909820589593149482) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033271307) (lf 3547567) (lf 1044946171204288548) (lf 5033271307)) (node (lf 1044936279962468488) (lf 1008913531800387648) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 9298122879135705120814) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 990899676537126980) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422724115) (lf 3178869) (lf 115460666966066) (lf 3422724115)) (node (lf 63225878454323) (lf 1134986279256490000) (lf 63225878454323) (lf 63225878454323)) (node (lf 16309182611) (lf 8265123235300205346880) (lf 16309182611) (lf 16309182611)) (node (lf 2007283) (lf 111059801817096) (lf 2007283) (lf 2007283))) (node (node (lf 14698111123) (lf 878296495806578716) (lf 7305793456577180106802) (lf 14698111123)) (node (lf 12953526455) (lf 7896044218846057807900) (lf 12953526455) (lf 12953526455)) (node (lf 1810651) (lf 1098983321835044876) (lf 1810651) (lf 1810651)) (node (lf 139104664527069) (lf 7748461250260765179916) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3473695) (lf 93464394285092) (lf 1597587)) (node (lf 1466531) (lf 107215269134388) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705601592) (lf 1080958476085526572) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 13289119814) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 3293515) (lf 8707628905994274553894) (lf 9887652990688889487364)) (node (lf 129204361715851) (lf 1008923977362178134) (lf 129204361715851) (lf 129204361715851)) (node (lf 1941707) (lf 1080966172666970164) (lf 1941707) (lf 1941707)) (node (lf 16175194287) (lf 1004418179181199434) (lf 16175194287) (lf 16175194287))) (node (node (lf 1243008891726479364) (lf 3539325) (lf 107764756545596) (lf 1243008891726479364)) (node (lf 31339638579221) (lf 9298167898639304491024) (lf 31339638579221) (lf 31339638579221)) (node (lf 134154513055892) (lf 8855446079352376918102) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880247) (lf 846751502642413576) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386186389) (lf 1008913529384468508) (lf 7305793459875714990136) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 9298122869240100470812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1004418175557320724) (lf 778331) (lf 778331)) (node (lf 1007679) (lf 8707908114877520871436) (lf 1007679) (lf 1007679)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 882803388063301668) (lf 10000375941)) (node (lf 100616656707719) (lf 878304194132918326) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 8265123224305089069100) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 15839256684) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3539287) (lf 8707709970787567370278) (lf 1171471)) (node (lf 59926403915789) (lf 702640710196887568) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1080987063388209204) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 129757338239064) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237127) (lf 138549404860483) (lf 13288276038) (lf 1237127)) (node (lf 64325524299797) (lf 7600833263271384809500) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951430) (lf 909801897895477256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753864818872) (lf 8559955859918876213260) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 8117414157133615890572) (lf 927848736896958504) (lf 8707854095871248138296) (lf 8117414157133615890572)) (node (lf 9224227823600260169882) (lf 9297933724652820332584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 105015708942372) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 101165002326036) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3178809) (lf 891816085010481188) (lf 13356032135)) (node (lf 31338833158153) (lf 963877535123947578) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 8855256906177794457646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 1062972119552196658) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 3162467) (lf 6936777505910978658346) (lf 13892968591)) (node (lf 11142328850567594852390) (lf 8264916043329066860560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1843345) (lf 8265006138411358617658) (lf 1843345) (lf 1843345)) (node (lf 16443662515) (lf 9127100424) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970997764232) (lf 878307490117713936) (lf 134155183489116) (lf 87970997764232)) (node (lf 135802102669491) (lf 837755296490618908) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 14966423564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 97865930522636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 878307491996762156) (lf 891820484265033796) (lf 1269903)) (node (lf 68723839311917) (lf 8264961092519480180776) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990819) (lf 14966636582) (lf 1990819) (lf 1990819)) (node (lf 2105537) (lf 9002812830075578630164) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 8707908119275567382548) (lf 1138821)) (node (lf 1319057) (lf 1008901984982138926) (lf 1044946171204403274) (lf 1319057)) (node (lf 1135011022429847708) (lf 783720896652492844) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 1062972119015325738) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3293509) (lf 120952453791780) (lf 11476770955)) (node (lf 32438747488267) (lf 1080971125838446656) (lf 32438747488267) (lf 32438747488267)) (node (lf 12175328513094792527882) (lf 8855446057362144362542) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 1098986074036666436) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 3342709) (lf 129754318340146) (lf 10403094675)) (node (lf 92487031319406406267060242) (lf 7600923328666862616592) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443482323) (lf 9298167925027583557696) (lf 16443482323) (lf 16443482323)) (node (lf 2007269) (lf 129751499767816) (lf 2007269) (lf 2007269))) (node (node (lf 8043618171440365453450) (lf 107212853116956) (lf 9002893911361545863218) (lf 8043618171440365453450)) (node (lf 1515703) (lf 7600923335263932383260) (lf 1515703) (lf 1515703)) (node (lf 14832853149) (lf 12819005460) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131228) (lf 9002839847275296391180) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 12616957988) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 119857706909748) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171361) (lf 8855256905078282829868) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258153) (lf 13556768842) (lf 7047258153) (lf 7047258153))) (node (node (lf 86321394720907) (lf 3440975) (lf 107763280150566) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 1008926176385433690) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611403) (lf 981890277923356724) (lf 15906611403) (lf 15906611403)) (node (lf 16040911023) (lf 1044946171204460618) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243022086335799300) (lf 3473791) (lf 12617187388) (lf 1243022086335799300)) (node (lf 64325524299827) (lf 6715371533333206204444) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426915254355) (lf 9298239996915272777818) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577896681) (lf 8560172030501967134728) (lf 16577896681) (lf 16577896681))) (node (node (lf 88521223348365) (lf 1135014318951071772) (lf 7453376419664914595896) (lf 88521223348365)) (node (lf 138001394393267) (lf 9298167905236374257692) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 1044916484390510612) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 828743699055018004) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 990889780730806308) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 963877534855512118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 16375513183) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3178845) (lf 8707773021182350671910) (lf 5301739535)) (node (lf 130303739125901) (lf 8855139796094808195088) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 8043645207327418089526) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 1099008066416705644) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429642899) (lf 774708755769425936) (lf 13556711498) (lf 14429642899)) (node (lf 31339772796967) (lf 8855211860285916020764) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 74773166751752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 828739301008506892) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 1008898686447255592) (lf 882808886963765308) (lf 221207)) (node (lf 35738222026781) (lf 7600842277067709333544) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 122608834625572) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 111060607123476) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1140924421) (lf 3391803) (lf 1062952873400696868) (lf 1140924421)) (node (lf 10920724715757726105608) (lf 1080966176089964602) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7047159879) (lf 8043618181331607306286) (lf 7047159879) (lf 7047159879)) (node (lf 13429788193594314407980) (lf 891817742196850748) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 8707709972986590625834) (lf 10035172900632860393480)) (node (lf 131403384971431) (lf 7084333429808762830864) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 8265069188806141919290) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 891787497707962376) (lf 16846315699) (lf 16846315699))) (node (node (lf 101165808386184) (lf 963877532305375248) (lf 6936804531906789441586) (lf 101165808386184)) (node (lf 135801968418983) (lf 981870486713958428) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1004411577950584844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 108861046964236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564823) (lf 981879287706239020) (lf 8560199085085080240196) (lf 1564823)) (node (lf 68723570810909) (lf 8264979106917989695528) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 91265841168422) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 7231970434992514236436) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 801731996492808228) (lf 1138823)) (node (lf 15101075617) (lf 1135014320159031342) (lf 15101075617) (lf 15101075617)) (node (lf 516151) (lf 9297942734051098345516) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 12819300408) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3408201) (lf 1044956066809085988) (lf 11476885643)) (node (lf 102816082665643) (lf 981897979403911246) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772278987) (lf 864791188308672564) (lf 15772278987) (lf 15772278987)) (node (lf 7584211047) (lf 945864779774967878) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 3187075) (lf 108863999754296) (lf 14161207443)) (node (lf 133603213598867) (lf 8855301925681393827856) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443400341) (lf 8855401038958056620110) (lf 16443400341) (lf 16443400341)) (node (lf 7986798647) (lf 9002812823478508863496) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129237020685) (lf 864780749122306076) (lf 9002956961756329164850) (lf 51129237020685)) (node (lf 1515689) (lf 8855301932278463594524) (lf 1515689) (lf 1515689)) (node (lf 15101304989) (lf 1004400583371014164) (lf 15101304989) (lf 15101304989)) (node (lf 9335178535360133824700) (lf 891789697939456012) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 14093533220) (lf 2483134469)) (node (lf 1368103) (lf 131952334995508) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 9297996777246626889772) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257833) (lf 778328) (lf 15638257833) (lf 15638257833))) (node (node (lf 11610988683) (lf 3162451) (lf 127554489745446) (lf 11610988683)) (node (lf 33538124898341) (lf 1080987066810892384) (lf 33538124898341) (lf 33538124898341)) (node (lf 1613965) (lf 981897974504865844) (lf 1613965) (lf 1613965)) (node (lf 13577380161132323242088) (lf 122609640079442) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537312389) (lf 94568939282476) (lf 134153036005436) (lf 10537312389)) (node (lf 33538930286629) (lf 8264898035527627112476) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426781003847) (lf 74773166325768) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985273) (lf 1044909887320686600) (lf 17248985273) (lf 17248985273))) (node (node (lf 103914386137229) (lf 107213658423336) (lf 8707773031077955321912) (lf 103914386137229)) (node (lf 102816351084699) (lf 6715389554328785485864) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695256) (lf 1098983322371915796) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105535) (lf 1044916484390027284) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 909828284765110308) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 1008913531129298998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 864786790262145070) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 882810542271004722) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3318163) (lf 103365502009386) (lf 5301985295)) (node (lf 129753983303820) (lf 756683905725431824) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040714383) (lf 8043708257722201391158) (lf 16040714383) (lf 16040714383)) (node (lf 7852679251) (lf 7453115184498247565320) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659209) (lf 89619861766160) (lf 14093582418) (lf 10134659209)) (node (lf 30239992635415) (lf 7084333436405832597532) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 1099000913752653832) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 990868890009763852) (lf 16980598971) (lf 16980598971))) (node (node (lf 778255) (lf 1135014319756378152) (lf 7748524327043827548220) (lf 778255)) (node (lf 68723570860085) (lf 837761893560385576) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 6376063012) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 129752305074196) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9731907719) (lf 3522875) (lf 107758045659172) (lf 9731907719)) (node (lf 101716168335497) (lf 927848738507571264) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973254153) (lf 8043645202929371578414) (lf 5973254153) (lf 5973254153)) (node (lf 16175177963) (lf 1098983325056270396) (lf 16175177963) (lf 16175177963))) (node (node (lf 1224996691971768328) (lf 3342701) (lf 9002956957358282653738) (lf 1224996691971768328)) (node (lf 1071961176664260774) (lf 8855220860888101011472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470404365078690807826) (lf 8043708263219759530048) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329415221) (lf 91268592222216) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6107144219) (lf 1008913528579162128) (lf 828760193877082162) (lf 6107144219)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 945860934504169484) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 127552744914956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 1080971124496269356) (lf 1044942872669519940) (lf 8191210140627507527822)) (node (lf 139101174472891) (lf 8043645199630836695080) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 1062972118746890278) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 8707709960891962720276) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1098969576328445988) (lf 1204363)) (node (lf 352291) (lf 107214866432052) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 927836086473228332) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 12617244732) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3162443) (lf 1099005860212703268) (lf 1155085)) (node (lf 129205167038635) (lf 1135020366734786638) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 864793387331960884) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 1062958370959122502) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 120958627840056) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 8265105194513416765456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443285653) (lf 9298140911126400680014) (lf 16443285653) (lf 16443285653)) (node (lf 2023655) (lf 8707691939896383438856) (lf 2023655) (lf 2023655))) (node (node (lf 85837127663781805736280084) (lf 963877533110681628) (lf 7231970454783723536440) (lf 85837127663781805736280084)) (node (lf 67624059232299) (lf 8265069172313467502620) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810589) (lf 891794096455729172) (lf 1810589) (lf 1810589)) (node (lf 1056863) (lf 9002956940865608237068) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 15838576676) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 138549404860468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 9298023798844391161900) (lf 565315) (lf 565315)) (node (lf 16175145129) (lf 14967079004) (lf 16175145129) (lf 16175145129))) (node (node (lf 10537246853) (lf 3342675) (lf 9002812839971183280166) (lf 10537246853)) (node (lf 59927477723179) (lf 1135039058432458864) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832672909) (lf 1135024762163740724) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200723048) (lf 120952655151192) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1237015) (lf 113260637044803) (lf 127556503011396) (lf 1237015)) (node (lf 64325255864357) (lf 774704901304713244) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 860288693024784392) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153056760913526968) (lf 81373255860236) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 8117288054694580748428) (lf 864783491727163427) (lf 990893079266000952) (lf 8117288054694580748428)) (node (lf 7010609527555859234970) (lf 7895981175048344272936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450662432) (lf 1564708) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056383) (lf 93468420816916) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 1044936275599491108) (lf 11208351879)) (node (lf 57727112241189) (lf 864793393975787578) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575865442498) (lf 1135002771930906670) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941613) (lf 122607492595762) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3473761) (lf 120957688315946) (lf 11745222795)) (node (lf 1433647) (lf 8855193839290336739344) (lf 1433647) (lf 1433647)) (node (lf 1695889) (lf 8265123229802647207990) (lf 1695889) (lf 1695889)) (node (lf 7718199347) (lf 666607514057605128) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416458901) (lf 878304191582781456) (lf 15838576728) (lf 12416458901)) (node (lf 93696104730989123407855638) (lf 8264925057125391384604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 860280996711710732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 91268860657676) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 107213926858796) (lf 1044938474623008828) (lf 1319055)) (node (lf 35738221977645) (lf 1008898681950601256) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990891) (lf 129749620613156) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 7305712375291212873748) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11342585993) (lf 3440961) (lf 108857557303332) (lf 11342585993)) (node (lf 101166412513416) (lf 981890282822516800) (lf 101166412513416) (lf 101166412513416)) (node (lf 1477229060987322376) (lf 8265069182209072152622) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 139104396091621) (lf 945863680263340100) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940489) (lf 3457393) (lf 101167015591986) (lf 9731940489)) (node (lf 1466419) (lf 963849490866274320) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 8043744292016778559552) (lf 16309215443) (lf 16309215443)) (node (lf 1675403390463279156) (lf 101164197019656) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10537361547) (lf 1135014318145765392) (lf 846774592386596914) (lf 10537361547)) (node (lf 31339772813353) (lf 8855256896282189807644) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 990868890211549196) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719085) (lf 8560090967907697573900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830173) (lf 837765199141748782) (lf 909835982286176326) (lf 6509830173)) (node (lf 106115557073053) (lf 8855364989270316662824) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778560549) (lf 1004400584847409194) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 882786896731209748) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155659) (lf 3375377) (lf 7748542319452104507412) (lf 155659)) (node (lf 10805813393) (lf 927848737299611694) (lf 8707854103567829532742) (lf 10805813393)) (node (lf 1135012671898730668) (lf 8855446054063609479208) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15906676933) (lf 122606955724842) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 3178821) (lf 115454627168292) (lf 5033517067)) (node (lf 127555698237576) (lf 1080969471201902627) (lf 127555698237576) (lf 127555698237576)) (node (lf 50033081278475) (lf 8265123225404600696878) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484325) (lf 1044942872669577284) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 3228021) (lf 11946098738) (lf 5570207763)) (node (lf 63225878470707) (lf 7084369458605781860368) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 8855419045659984740416) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 9127526408) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627467) (lf 783715955829489692) (lf 7748515314347014651954) (lf 12550627467)) (node (lf 12953526455) (lf 8264979100320919928860) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 81370236092436) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 828739303156154380) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 990885382684229668) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 113260637044788) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241696) (lf 1135001672419278892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 13288333382) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997286160605194) (lf 3342667) (lf 97867675353126) (lf 9887652997286160605194)) (node (lf 129205167022219) (lf 1080981569252753494) (lf 129205167022219) (lf 129205167022219)) (node (lf 1663117) (lf 1135009369000722484) (lf 1663117) (lf 1663117)) (node (lf 16040943823) (lf 111057050468426) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243022086335799314) (lf 3359103) (lf 108864268189756) (lf 1243022086335799314)) (node (lf 64325255864371) (lf 6346436651858344083484) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269451923604) (lf 9298167937122211463254) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577781975) (lf 8117414143935113560072) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230805) (lf 1080953531236483100) (lf 7748515317645549535288) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 8265123215508996046876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 81370236518420) (lf 778327) (lf 778327)) (node (lf 974959) (lf 9003056020057410568204) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 891810587452260388) (lf 13221601413)) (node (lf 127005875314855) (lf 864791194952532022) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 8855419034664868462636) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 15838576735) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3359067) (lf 9002857875967457067046) (lf 1140973579)) (node (lf 59927477723149) (lf 7084252365015470014480) (lf 59927477723149) (lf 59927477723149)) (node (lf 43435743043599) (lf 1135030259721961524) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419347177) (lf 134155384815704) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1499287) (lf 734172510832263184) (lf 127556637229126) (lf 1499287)) (node (lf 64324987297813) (lf 7895981168451274506268) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 1004413776705437704) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 747674506507878412) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 963862690173468712) (lf 9003002001051137835064) (lf 270363)) (node (lf 1548349) (lf 783718697629237288) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 105015977410596) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 103364025614356) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122313) (lf 3211577) (lf 103359999082532) (lf 1122313)) (node (lf 57728185999397) (lf 981886984287633466) (lf 57728185999397) (lf 57728185999397)) (node (lf 5973270597) (lf 7084387489496965791790) (lf 5973270597) (lf 5973270597)) (node (lf 68726792429613) (lf 1098983324385181746) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7600842263877932630150) (lf 3228003) (lf 6936804527508742930474) (lf 7600842263877932630150)) (node (lf 11142328850567594852366) (lf 8855211853688846254096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1974417) (lf 8855301948771138011194) (lf 1974417) (lf 1974417)) (node (lf 16577880275) (lf 801715503818375176) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165808402580) (lf 927831143100301328) (lf 129757942218856) (lf 101165808402580)) (node (lf 101717107859607) (lf 864776894657495068) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 860285394758287372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 101164465455116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564827) (lf 927836092177694764) (lf 8117459212916736180292) (lf 1564827)) (node (lf 68723839311901) (lf 8855256902879259574312) (lf 68723839311901) (lf 68723839311901)) (node (lf 1597603) (lf 1004400584578973734) (lf 1597603) (lf 1597603)) (node (lf 17248952513) (lf 6936804515414115024916) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 9003056024455457079316) (lf 1204357)) (node (lf 1581217) (lf 1008913530592428078) (lf 8560280153176907939914) (lf 1581217)) (node (lf 1135012671898615964) (lf 6862972516317008347180) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7047274535) (lf 1099000916034355242) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3342661) (lf 127550328864804) (lf 13624254603)) (node (lf 90067113590792198824411146) (lf 1135012670153392192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328519691862294538) (lf 9298167915131978907694) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9298240007368016167084) (lf 1099000917779185732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 3252619) (lf 134152364916786) (lf 12013707411)) (node (lf 102816619585683) (lf 7896071233846752313360) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832787605) (lf 9298239982621621616704) (lf 14832787605) (lf 14832787605)) (node (lf 16980549861) (lf 134149546344456) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 819744752848519196) (lf 7748524321546269409330) (lf 1286173)) (node (lf 12953526441) (lf 7896071240443822080028) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 9932890132) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131196) (lf 8707709956493916209164) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 13153894436) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 123156241842228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 7084387488397454164012) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161833) (lf 14094426194) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731940491) (lf 3457359) (lf 108862791794726) (lf 9731940491)) (node (lf 8633913990596238000266) (lf 1080983768276009050) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832722061) (lf 1008911876090232884) (lf 14832722061) (lf 14832722061)) (node (lf 16040714415) (lf 1062960569982378058) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537312403) (lf 3506559) (lf 120958896275516) (lf 10537312403)) (node (lf 29140480991253) (lf 6862945485923151052828) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 9298240000213807661152) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577896633) (lf 9002893888271801679880) (lf 16577896633) (lf 16577896633))) (node (node (lf 103914654638229) (lf 774711505823563816) (lf 891813887195267128) (lf 103914654638229)) (node (lf 103916399583387) (lf 9298239962830412316700) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 1062954525352886292) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 846758097832935444) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 1044932977064558628) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 981884785264377910) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1459221259480481796) (lf 9298239971626505338924) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 16376389748) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239499) (lf 3244381) (lf 945847187119161382) (lf 3154239499)) (node (lf 130304812884109) (lf 9297861653864642740240) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197967) (lf 8265006136212335362102) (lf 13893197967) (lf 13893197967)) (node (lf 1153054011731837160) (lf 5460866824533992112136) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159239) (lf 878296495001272336) (lf 120959835799626) (lf 12282159239)) (node (lf 31339772698647) (lf 9297933718055750565916) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 122604674023432) (lf 6510288983) (lf 6510288983)) (node (lf 16980599027) (lf 846753699786424332) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 1008913530189774888) (lf 8117450201319434911804) (lf 221199)) (node (lf 68723839311931) (lf 8264925063722461151272) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 111057050353700) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 9932832788) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2751537157) (lf 3440955) (lf 1098981670956531748) (lf 2751537157)) (node (lf 10920940888539839889416) (lf 1080971125435793466) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5973270537) (lf 8264979110216524578862) (lf 5973270537) (lf 5973270537)) (node (lf 13429788191944845590572) (lf 990896933999181884) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1224988445433233416) (lf 3244397) (lf 882798991359115306) (lf 1224988445433233416)) (node (lf 131403384971407) (lf 7600842263873569800208) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 8265105217603160948794) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 74772696563720) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 981874338628845584) (lf 7231952437086679138354) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1008892084880834588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 909832137485139980) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 115458116829196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826967) (lf 1008900885470511148) (lf 945863679793578052) (lf 1826967)) (node (lf 68723570745373) (lf 8855274917277769089064) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 122606687289382) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 846758099712180244) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 846767993437601828) (lf 1204359)) (node (lf 1335331) (lf 100066497314868) (lf 1335331) (lf 1335331)) (node (lf 516143) (lf 819749693805723692) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 12348809272) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3424585) (lf 1062970465587003428) (lf 13624369291)) (node (lf 96218878664843) (lf 1008919577168183374) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893197963) (lf 1008906378532012084) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1004418178912763974) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 3219847) (lf 111063023042616) (lf 12013756563)) (node (lf 837769598262853778) (lf 9298023783451228373008) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443482309) (lf 9298122896727891165262) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 6936804508817045258248) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 878307490923020316) (lf 1098976173398622258) (lf 51131384569877)) (node (lf 1531963) (lf 9298023790048298139676) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 860288693830090772) (lf 16980386013) (lf 16980386013)) (node (lf 9445872510601273245884) (lf 9002902897670079692812) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 720932) (lf 4630618117)) (node (lf 30239724216359) (lf 131948912074804) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151776) (lf 8043645201829859950636) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145189) (lf 1826904) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293082253) (lf 3227987) (lf 129753513033766) (lf 95118293082253)) (node (lf 24741897609229) (lf 1080987068958376032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1941725) (lf 1008919572671742004) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323242088) (lf 990907373118521426) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1286293) (lf 10939293748) (lf 108864805060676) (lf 1286293)) (node (lf 33538930286613) (lf 8855193845887406506012) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426781003799) (lf 12818907144) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443580601) (lf 1098953083654438920) (lf 16443580601) (lf 16443580601))) (node (node (lf 121508719730837) (lf 819747502097350696) (lf 945857082723811384) (lf 121508719730837)) (node (lf 138001260109995) (lf 6862963506918730334248) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517664) (lf 1099000914557960212) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056439) (lf 1098959680723779604) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3195187) (lf 945857082320945188) (lf 10134560903)) (node (lf 1384489) (lf 1080963977066709046) (lf 1384489) (lf 1384489)) (node (lf 5839118407) (lf 927837185984856110) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 1004410480989077554) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3375457) (lf 107763548586026) (lf 9731956875)) (node (lf 1062952877763674252) (lf 7084306408210998558736) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092016033906830) (lf 8265069186607118663734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 8559919828922833928200) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416376981) (lf 819744752043212816) (lf 129756465823826) (lf 12416376981)) (node (lf 65424633258023) (lf 7600842270470639566876) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 860268902083624972) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 1044912086343516172) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 783720904101576748) (lf 8117459208518689669180) (lf 86441664369572614215221262)) (node (lf 33539064438813) (lf 864783491727261736) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 14965997604) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 134150351650836) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11342520455) (lf 3350935) (lf 1044942872669356068) (lf 11342520455)) (node (lf 128105521160359) (lf 963875884313002048) (lf 128105521160359) (lf 128105521160359)) (node (lf 7046995977) (lf 8265006131814288850990) (lf 7046995977) (lf 7046995977)) (node (lf 16980484331) (lf 1004411581708681284) (lf 16980484331) (lf 16980484331))) (node (node (lf 79724190736521) (lf 3285391) (lf 990885382684606506) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 9297942718657935556624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512451469747699730) (lf 8265069192104676802624) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329300533) (lf 6936723444023752441864) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3959644171) (lf 1080953530431176720) (lf 8117396152626348228658) (lf 3959644171)) (node (lf 9076653868811560468630) (lf 7896026204447548293148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 1004418175020449804) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 129751768203276) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1318945) (lf 1135001675037114412) (lf 8707854102468317904964) (lf 1318945)) (node (lf 103916399599773) (lf 8265006128515753967656) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693605) (lf 1099000915765919782) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 9002857866071852417044) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3490077) (lf 11408850980) (lf 1335435)) (node (lf 417827) (lf 105557411659811) (lf 417827) (lf 417827)) (node (lf 1564847) (lf 963864884029063212) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 13154902084) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559947) (lf 3195211) (lf 1099008059235991588) (lf 15944059559947)) (node (lf 129204227498123) (lf 1135020368882270286) (lf 129204227498123) (lf 129204227498123)) (node (lf 8634058124478159274122) (lf 927843783054671924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1062972120894373958) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 3441021) (lf 127555697705016) (lf 1220629)) (node (lf 8929061901273685835922) (lf 8265123208911926280208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134155184259268) (lf 9298167932724164952142) (lf 134155184259268) (lf 134155184259268)) (node (lf 2023639) (lf 9002839845076273135624) (lf 2023639) (lf 2023639))) (node (node (lf 85837127663781805736280076) (lf 981874339434151964) (lf 846777890921480248) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 8043744272225569259548) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353181) (lf 1004411578487455764) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 990868890010189836) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 16375513124) (lf 9463472261)) (node (lf 100617059377319) (lf 138546787147828) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 8265069181109560524844) (lf 581699) (lf 581699)) (node (lf 1080992019110461608) (lf 15570821224) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11610988677) (lf 3359063) (lf 6936804525309719674918) (lf 11610988677)) (node (lf 59926403964941) (lf 1135039060579942512) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906414733) (lf 1008926169741606964) (lf 15906414733) (lf 15906414733)) (node (lf 1657395039200706664) (lf 122610311200856) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3691175955) (lf 123158389325859) (lf 129755526299716) (lf 3691175955)) (node (lf 64325255864341) (lf 6715389547731715719196) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 882780300131205128) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999134904) (lf 6789068428839538032652) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 8117414157133615939732) (lf 864783498371137576) (lf 1044936275599753272) (lf 8117414157133615939732)) (node (lf 9224227824150620029098) (lf 8043555127638289121320) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304993) (lf 778276) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 7305676346494193844244) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 1062950674377408548) (lf 13355835527)) (node (lf 31338833174537) (lf 878307492936286266) (lf 31338833174537) (lf 31338833174537)) (node (lf 963883583311200390) (lf 7896026214343152943150) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930667) (lf 990889780932476978) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3490145) (lf 127554758180906) (lf 13892706443)) (node (lf 25841409253391) (lf 6420241635954756255760) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079631) (lf 9298167919530025418806) (lf 16175079631) (lf 16175079631)) (node (lf 16577896691) (lf 81372987424776) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416360585) (lf 864770297587589136) (lf 16375513176) (lf 12416360585)) (node (lf 93696104730989123407757334) (lf 8855220867485170778140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 1004396184787566604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 819749701120606252) (lf 8707854098070271393852) (lf 1564833)) (node (lf 35738221977629) (lf 1080956277062271016) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 129757338239012) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 7748434233061047418900) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 756683911430455428) (lf 3473729) (lf 1044943972181000228) (lf 756683911430455428)) (node (lf 127555698237606) (lf 981890277923381312) (lf 127555698237606) (lf 127555698237606)) (node (lf 1477237857080344584) (lf 8855364992568851546158) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16175177957) (lf 107758515585092) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715081) (lf 3482023) (lf 103366038880306) (lf 10805715081)) (node (lf 32439284441139) (lf 981863889644191760) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798452) (lf 103363220307976) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12550643867) (lf 756694358065217564) (lf 8117414167024857743410) (lf 12550643867)) (node (lf 35737953558569) (lf 9297978754052024352796) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305051) (lf 1062954524816015372) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719037) (lf 6936804511016068513804) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362346513) (lf 878304193596047406) (lf 8117477228414757322822) (lf 4362346513)) (node (lf 139101174472877) (lf 8855401018067335692328) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906709733) (lf 882798991828877354) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 8560172037099036901396) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 1044916484390453268) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 963865988708352046) (lf 8707908146763358076998) (lf 12953329821)) (node (lf 1135012671898730652) (lf 9298167911833444024360) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 990885382885965866) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3227973) (lf 1062964968028782628) (lf 9597722763)) (node (lf 1400875) (lf 1080969474624847936) (lf 1400875) (lf 1400875)) (node (lf 12175328519692063694914) (lf 8855419035764380090414) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127590573) (lf 1062957271447494724) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570453523) (lf 3277173) (lf 120958225186866) (lf 5570453523)) (node (lf 92487031301390908245950482) (lf 8264961079325340647440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 9298140903429819285568) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 120955406614536) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 878297595318222876) (lf 8560172053591711318066) (lf 14698111115)) (node (lf 12416639145) (lf 8855274910680699322396) (lf 12416639145) (lf 12416639145)) (node (lf 14832853149) (lf 122605478903828) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 8117396131735627300876) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3522847) (lf 11945787428) (lf 1089541)) (node (lf 29140078338053) (lf 117658683621428) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705601568) (lf 6863008545114027376684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 14966898758) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997285959254020) (lf 3359055) (lf 101166210285606) (lf 9887652997285959254020)) (node (lf 6862972516324592599178) (lf 1135024766928781398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906463941) (lf 927847081589604404) (lf 15906463941) (lf 15906463941)) (node (lf 16040943791) (lf 122609103208522) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243022085866012676) (lf 3383707) (lf 111063291478076) (lf 1243022085866012676)) (node (lf 33538661834789) (lf 6420223628153316507676) (lf 33538661834789) (lf 33538661834789)) (node (lf 134155184144532) (lf 8855446081551400173658) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577781943) (lf 8560136001704948105224) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186381) (lf 1080971123422527516) (lf 882806687940509752) (lf 103914386186381)) (node (lf 103916399648939) (lf 8855419025868775440412) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 122605479329812) (lf 778319) (lf 778319)) (node (lf 909407) (lf 9932406804) (lf 909407) (lf 909407)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 945853783786012708) (lf 13221666949)) (node (lf 100617059360903) (lf 864791188510081078) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 9298140892434703007788) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 15839518828) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3391835) (lf 882796792335859750) (lf 1140973575)) (node (lf 103915460059277) (lf 8043483056850111528976) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920488879339945998) (lf 1135039055815114804) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177961) (lf 1062970465587028060) (lf 16175177961) (lf 16175177961))) (node (node (lf 1761431) (lf 878287698908119056) (lf 129755660517446) (lf 1761431)) (node (lf 93091568025198314593337364) (lf 8043555121041219354652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 945830694914506760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 9395535884) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 963877533915988008) (lf 8707908139066776682552) (lf 270351)) (node (lf 35738222026805) (lf 6862972514117985091624) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 122608700391460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 107762072190996) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 22541129293831) (lf 3326265) (lf 990895278289027108) (lf 22541129293831)) (node (lf 57727112224777) (lf 1008908582051905594) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047012421) (lf 7600896323561772761134) (lf 7047012421) (lf 7047012421)) (node (lf 110016824881924623630630956) (lf 1099000916571226162) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1187857) (lf 3309923) (lf 7305739408983605051434) (lf 1187857)) (node (lf 11142328850567594819598) (lf 783705503489703952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079569) (lf 9298023806540972556346) (lf 16175079569) (lf 16175079569)) (node (lf 16577880243) (lf 846751500763168776) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165137297544) (lf 927848735286345744) (lf 134155988795496) (lf 101165137297544)) (node (lf 135802102669479) (lf 927827290380206108) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 860290892316508172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 103363488743436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826971) (lf 927848737165393964) (lf 9002902928456405270596) (lf 1826971)) (node (lf 33538661785629) (lf 7084387486198430908456) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 882796792805621798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 828743701202665492) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 765703198936973348) (lf 1335429)) (node (lf 1843361) (lf 1080959579020197934) (lf 1044950569250914386) (lf 1843361)) (node (lf 532543) (lf 7084333445201925619756) (lf 532543) (lf 532543)) (node (lf 7986798663) (lf 12819251250) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3211591) (lf 129749620555812) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 1135014321366990912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 9298239972726016966702) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 909835982755938374) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3309943) (lf 103366441533496) (lf 14161191059)) (node (lf 133603213631667) (lf 8043645186436697161744) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400389) (lf 8043744299713359953998) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 7231925392399170682888) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 878301993364799516) (lf 891810588660383794) (lf 51129237069837)) (node (lf 12953526441) (lf 8043645193033766928412) (lf 12953526441) (lf 12953526441)) (node (lf 1843421) (lf 14966489108) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345000124) (lf 882782498684698636) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 13288128548) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 123158389325876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305118368) (lf 8264979109117012951084) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145191) (lf 14966997074) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049483) (lf 3490127) (lf 11140792358) (lf 95118293049483)) (node (lf 8633913991695749628042) (lf 1135026963804553306) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810629) (lf 1080969471201902644) (lf 1810629) (lf 1810629)) (node (lf 8855513644349823500462) (lf 1062972121162809418) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220755) (lf 3539327) (lf 127555966140476) (lf 1220755)) (node (lf 64324987412517) (lf 7084306414808068325404) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 666607518017028104) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798329) (lf 891787498916200456) (lf 16577798329) (lf 16577798329))) (node (node (lf 121506840682645) (lf 878296496611885096) (lf 909828285704781880) (lf 121506840682645)) (node (lf 138001394393259) (lf 6420241649148895789096) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 1062930883168428052) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 882786895388770324) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 1098976173398310948) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 981891933365026870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1876165) (lf 819750793317351470) (lf 1876165) (lf 1876165)) (node (lf 16040943819) (lf 860288695843356722) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 3277149) (lf 8707854085975643488294) (lf 5301723147)) (node (lf 103365704237196) (lf 6346436645261274316816) (lf 103365704237196) (lf 103365704237196)) (node (lf 16040714439) (lf 8855301946572114755638) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 630578717038575624) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 783715955024183312) (lf 127556905664586) (lf 14429642887)) (node (lf 65424767508519) (lf 783712100559470620) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 1062924286098661384) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 945832893064970252) (lf 16980599019) (lf 16980599019))) (node (node (lf 778267) (lf 1080956280485314600) (lf 8560172059089269456956) (lf 778267)) (node (lf 33539064504365) (lf 8855220874082240544808) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876163) (lf 122609103093796) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 120956211920916) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2751602697) (lf 3473723) (lf 891820483057057828) (lf 2751602697)) (node (lf 10920940896786378440712) (lf 1135009371618508858) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7047012361) (lf 8855274920576303972398) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314358828) (lf 990895278490615868) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1224996691971784716) (lf 3260781) (lf 9002902914162754109482) (lf 1224996691971784716)) (node (lf 131403384938639) (lf 8043564121643404345360) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 9298167921729048674362) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 1044909887320260616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378259) (lf 981891930814890000) (lf 7305739413381651562546) (lf 1946378259)) (node (lf 9076653869361651925158) (lf 1080949679992504348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 909804096918732812) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 9395961868) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564815) (lf 1008913530458210348) (lf 8117513256112264724548) (lf 1564815)) (node (lf 106115557187757) (lf 7600923341861002149928) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258149) (lf 1044957720237375526) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 8117414150532183326740) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 91265370996772) (lf 1335431)) (node (lf 303139) (lf 107214597963828) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 837764092583641132) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 14966784056) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3457353) (lf 1098999263142838308) (lf 13624500363)) (node (lf 129204361732267) (lf 1008919579315667022) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772377291) (lf 1080963973643681844) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 122608834773062) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 3375485) (lf 115461069619256) (lf 14161240211)) (node (lf 1089973376620322978) (lf 8265069165716397735952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832672917) (lf 8265123242996786741326) (lf 14832672917) (lf 14832672917)) (node (lf 13798700558169410289718) (lf 7453313342881852227592) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 51131384569869) (lf 927831143905607708) (lf 9003001997752602951730) (lf 51131384569869)) (node (lf 33539064487979) (lf 7896134290838605381660) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 860290892853379092) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 8560199054298754662412) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 14764703780) (lf 2483200005)) (node (lf 30239724199943) (lf 131954482479156) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231119008) (lf 8265006130714777223212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789388457) (lf 14765514844) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537279629) (lf 3277139) (lf 134151559610406) (lf 10537279629)) (node (lf 59926403964965) (lf 1135030262339436640) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810573) (lf 1135020364117164084) (lf 1810573) (lf 1810573)) (node (lf 1657386792662171752) (lf 1062972121699680338) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220741) (lf 102265520676922) (lf 13154058308) (lf 1220741)) (node (lf 64325524332597) (lf 9297915703657241051164) (lf 64325524332597) (lf 64325524332597)) (node (lf 103366625961301253300994070) (lf 9127583752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248886969) (lf 9003001974662858768392) (lf 17248886969) (lf 17248886969))) (node (node (lf 121508719730829) (lf 837761900606865448) (lf 8117513249515194957880) (lf 121508719730829)) (node (lf 138001260109979) (lf 7084324435803647606824) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537184) (lf 122606686879780) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 91269397528596) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 101160975794212) (lf 11208302727)) (node (lf 31338833174565) (lf 1135007172595253302) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821735768159698950) (lf 981880382318608430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 1004411580500721714) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3408225) (lf 108863060230186) (lf 9731956871)) (node (lf 1062952877763674252) (lf 7895963147455695224848) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1843407) (lf 8043744286519220420662) (lf 1843407) (lf 1843407)) (node (lf 7986896979) (lf 8707493781512778776584) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416376969) (lf 878301992559493136) (lf 14764703832) (lf 12416376969)) (node (lf 65424633258007) (lf 7895990175650529263644) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961290) (lf 76972189581324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 1062926485121433612) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 878297596391964716) (lf 8560181066288524214332) (lf 1319067)) (node (lf 68723570860077) (lf 963862685005807656) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 120952655151140) (lf 1892547) (lf 1892547)) (node (lf 2105597) (lf 6936777493816350752788) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9731907717) (lf 3375425) (lf 1062957271447273508) (lf 9731907717)) (node (lf 128104447402121) (lf 963877535526600768) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047159817) (lf 8855301942174068244526) (lf 7047159817) (lf 7047159817)) (node (lf 139104127639725) (lf 909834883244310596) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956873) (lf 3375473) (lf 1062942977796276266) (lf 9731956873)) (node (lf 1071961176664227982) (lf 837748699420852240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512453668770955282) (lf 8855365002464456196160) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675407238955417700) (lf 93467615510536) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 6107389979) (lf 1080971122617221136) (lf 9002839868166017318962) (lf 6107389979)) (node (lf 1515577) (lf 8043600157037493141532) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067610) (lf 122604942458892) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067180221) (lf 134149814779916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2214830097) (lf 95668450787374) (lf 8707908145663846449220) (lf 2214830097)) (node (lf 139100906021037) (lf 8855301938875533361192) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852564549) (lf 12819185706) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3522845) (lf 846770192460890148) (lf 1597579)) (node (lf 1368227) (lf 105564055535668) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 981879282806980652) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 13154115652) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3244363) (lf 93469628776486) (lf 15944059559941)) (node (lf 102816082649227) (lf 981902379597906006) (lf 102816082649227) (lf 102816082649227)) (node (lf 1663173) (lf 963872580610506804) (lf 1663173) (lf 1663173)) (node (lf 16175194343) (lf 1099000917913403462) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004465171) (lf 3473789) (lf 129754720993336) (lf 29139004465171)) (node (lf 33538930286643) (lf 9298140877041540218896) (lf 33538930286643) (lf 33538930286643)) (node (lf 120960373522580) (lf 8265123247394833252438) (lf 120960373522580) (lf 120960373522580)) (node (lf 2023607) (lf 7231970428395444469768) (lf 2023607) (lf 2023607))) (node (node (lf 85837127663781805736230924) (lf 981891931620196380) (lf 8117414170323392626744) (lf 85837127663781805736230924)) (node (lf 67623924949035) (lf 8265105201110486532124) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 909808494965243924) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 1044912086343942156) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000343173) (lf 3506473) (lf 828760191729549348) (lf 10000343173)) (node (lf 96218610196615) (lf 138551552344116) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 8265105209906579554348) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 15570108511) (lf 1925227) (lf 1925227))) (node (node (lf 11611119757) (lf 3424599) (lf 7231970444888118886438) (lf 11611119757)) (node (lf 33538124849165) (lf 6346382602065745772560) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611341) (lf 1080983764853276724) (lf 15906611341) (lf 15906611341)) (node (lf 132507192107241) (lf 127550328922200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 123156241842243) (lf 134153572876356) (lf 5838921751)) (node (lf 33538661720085) (lf 6862963500321660567580) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 1004410478170505224) (lf 118211661586583) (lf 118211661586583)) (node (lf 135256306679992) (lf 7305577262904345001996) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8117414157133615939724) (lf 878307491728326696) (lf 1062950674377670712) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 8264916056523206393896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 1826852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 7748398204264028389396) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 1098979471933243428) (lf 11208417415)) (node (lf 57728185999399) (lf 927843788759089210) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035941177349128326) (lf 8043600166933097791534) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792478765) (lf 1044940128856637490) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745222791) (lf 3514795) (lf 129753781469226) (lf 11745222791)) (node (lf 61026049810471) (lf 774698304234946576) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174932113) (lf 7896071256936496496698) (lf 16174932113) (lf 16174932113)) (node (lf 16846332147) (lf 7231790284410349322248) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416458889) (lf 864780748316999696) (lf 127558113624156) (lf 12416458889)) (node (lf 101717107957927) (lf 9297942725255005323292) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 12818939916) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 6936741460621285212172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 837764099630121004) (lf 9003002003250161090620) (lf 1826977)) (node (lf 68723839311925) (lf 1134999473396023336) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 134155384815652) (lf 1925283) (lf 1925283)) (node (lf 2105585) (lf 801722103438393364) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1138699) (lf 3506497) (lf 1098987168514752548) (lf 1138699)) (node (lf 127554691580040) (lf 981891934036115520) (lf 127554691580040) (lf 127554691580040)) (node (lf 1477237858288320520) (lf 9298086850338686091310) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16980517101) (lf 122608700555332) (lf 16980517101) (lf 16980517101))) (node (node (lf 720655664502898824) (lf 3506545) (lf 107764085456946) (lf 720655664502898824)) (node (lf 30240126951443) (lf 1008885487811067920) (lf 30240126951443) (lf 30240126951443)) (node (lf 16309248211) (lf 8855401031261475225664) (lf 16309248211) (lf 16309248211)) (node (lf 1675407238955302964) (lf 107761266884616) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 14698127515) (lf 878294296783290396) (lf 8560136024794692288562) (lf 14698127515)) (node (lf 35737953542185) (lf 7084387479601361141788) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218715) (lf 1062926485121916940) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653501) (lf 7305739392490930634764) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509830161) (lf 864786796906020910) (lf 9002920943954426413126) (lf 6509830161)) (node (lf 139101174472861) (lf 8265123222106065813544) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443580645) (lf 1004410480452206634) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 9002893894868871446548) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p35350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70a93ac41b24e919be10f866ea6bf246c48c876e85eb092c128861f05e920f6488883ca6bb051c999816290bf244442f5249a4920c1a9abd3570df54d6e35186cca6b305f40dc53579116242221ac20708694d561068434a6a7204c48442ef8f8e0bbc0f9446380c61894231535181be036c012534f8bae0064127534d88361c7c0a28370a69716843ea85b6a6933f3c89681911ee14d1e20e80d924a94d160fc83cb268705c40cd5341830e03540f9533f83f623840cd881f9106207a997c201265d4cf63a983bc8b7716842dd533b8d3e1a742f35339883605141b653378f5a1ed43c553358892110c29140af82f602bc0dc53338b5a1c4499287250a914cc63ec929f2646179a997c5a10faa16dc9568426a65b175c00c8250877f10641df532b83ae07840b0484790ea211a994d31f264f080c0f081bca64b015c12853238c46187c3e3532185260ef2183c21d060d4c7e1018160a63b0b147a3531b8ea60efa94fc7d9253d4c661058168a62f05141b95315888a186422f5313843e186c12652458192104c34b87d125621aec424d24510914c4606482e6a61f08141fc859f26150f0620c83c0a61b10643a983c0a61705f40df53098cae025c15642f7883a0bda983c417040e10ba15dcf5d1ece0aec7ba530585e64c0e35586a70bcd4c0610d808105214bfe97f91f308de478a420c2bd10814bfe23a846924054bf63da87ab0e814bee3e5876ea5f3051c2a352f788321b7c37183c28feb10fc32287f525e14bd601a922aa5e7075c0f08162a5e3086c0428290a45717cc22648418be6190c21d821b010200d414888410899222e469888a91cb075c0f0816890874974093481391a6204a41cc88d102b21d440a48098ba617543af47118c4a48aa09ec1ff0fa2168434b841501920e5446a88db124e23f44108849124a202447d92ef05ce03bc07886b90d760a1c306804b010200a432185e90522211442188d3121a1fcc4728839000e171c11d813d0e2207543d4816d0e8a0f02977c697082a032417252ed9232246c47c52eb87fe4ba63ee8434a5cf1a5c33186b8a5cb1f3c21252e38b421f442dc52e1842210d291ec5f124794b7e91f8828a5bb1b540818127060e4b6e429880ea5b34af43eb87c6a5af1cbc39b87c690a7244c42952d5a5aa17e42fa91f8a5ab41dc2f8907882d740b412c90aa82cf059c0ec816aa5a70464283435b88260d6a954c40f25514b461af922aa59f103c3e892ab25624b3643b92cb924e2122964c8d7258f246c40c52c5841a4b0e0a38168a5831f442d0869509924afe35d9245114d4af63a7874d0bcd093e10f824ea457087c9154437882e1f8c1c28436a577105c21b52b9839a03ba95bc7510b1a1e4295ac1730ab94ace34b86baa5631a5c11a82e6a55f168410092a90b724ab643f88dd91be2372955c41306fa4aa61008428a54f010c0848024a54b0514106838302d14a8e3a5817707454a8620c875b253f1a743e3529d8b5610643ae87c6a5371c243c741c38dda046418c41c18382075c0e1528b8b8e4a2c33652998662040c09452978bde08ba3fcc82b122a1fe294ac0fb00f91d0e1a082c104611cfe3a187ad0e7d4a4e3ec878aa52323b4416528f84ce45da946c7630cd94a2e475891311c54a263b186fca50f085c01982c304614a163208668a50708340b252818406059293fc0c1034206ac0f9527d875a07ca93dc66d24f3221c476c90d11d949ce0d880f9018121069398840a4ef12dc7c247f18fe2241c37e52758e5205441b8526f811249ba44dc89b24e7244c44252719136244c414422d806a086c15a85fb045949be043926d82b2054c0f9526b8bee00e422652698d8a1afc3e352678dd61d7418d52658bf20d1411852638e5205442a3526183f607542db8821124e235292fc12924bb20bc408c8f51021496e44d89130ff5496639587310f8d495e0ed81d905ee1ef41b952558d460bda929c7510acd494604580c08cdf186c13a836500be0942335c66f0b8219aa927c15b249b05540f9524b8c8219b2084c10b021207ca924c8531226240a923c41d05e948762d786ad09a91e5615d90248f271e4c3d587949077088c90e47f78fee20ea922c92711ed490e48192419226226a91fc913108148f63b2866c916f051c0f948678fee219a447c7f1116d1fae3f5888e8feb122c3fa8844914719b444d891311d520de48a883685e3107417847f58fea228a41ac9131069218e41a891310c548ee079923991b648de47e8808a46b052c0a78024a46705340a48024a463050c0a08024886b105c21a522f8ea205fc2b3522d819203c2915c06304a148a61f882070869109e2078426a44f043418c52259eba0b0c86f52239e8e40ec15e901ca443087c17482a6a43f0b0c7bb521d821a1b8c18c521b83b207840df521983b6078c0df4f2f88ce11d42388f2ea2ef085c116503f843e175418782529db740fc76d917720da0c848c0503fa07e0cdc18f8333209d3ce679c8337066640f28d0c7b30f5605f41df5177864a0cec820505fa0560cbc87e4edb9db640fe82f832b068240fa82fd05f064e45da79cd0290682448276dd05122d60cbc8d04ecf8f661ec4766c05b00be07ca015c02b1d9a00a40168f389d9b00ac76d80331d9900ae0158031006e3b3a90bc2c505763d7290ac2bb05824072909c2010849) (ReplayFast.packedGroup 6 0x1154389c715027e14ea34cc74902e210442ba87cd03f6168446a88d710d24b1c48383a50746066c0ce87710ede4a7c04086430daa040c33488eb247e214c2e3828f060e1c4c34c88e2a7e701ec9f8c20b01fd4fbe0a28370a73f1a549cf53ed8196132423786baa7d703249f4c427275e03ba9f3c75703020c4c1e153e58d2e4f7a9f1c0d927c30a4c92353dfa7664f769ca86b8a7b70e3495d481f903e248a9ecc1770e960e927b0cf61058643da9ebc7050f154f560ed81e902c54f4e02b824ea6df4dbc2dc52b9a57206729e8c61b049d4f3e9d78426a79b05fc2b453cb8d2a131a9e4c06f01e14f1e0b98573278b1d1c2ae53c3892215a29e0c7850a4d4efe948866ca74b07ec9d253bd817e4eee101813503754ee624a8098a7231d249398697051223dc965886927220b929dbc4910d7b06243ae85688d6f1af43cc86b6a76b07ec2dc53b383f24ec63e98426a75f202c43f522f8b5a13e491753ad81b2491a9d5c7d5084d4ea6342870d0f154e9e0c98fd0a74b4d34964819ca7471f5421393a1a55a16e29cfc0cb098d4e760659368a73723ec35d539982e206729cbc69508aa13229cac88112014e4e9c585baa72307341d2538fa68201f29c6c5b92717237447f53898d46491a9c3c6ad248d4e1610785bea707083c9bf53818d360b9a9bfc58f0b7d4df6078880d0d754dee0ce80f3103748dc40d5379911e22229bbc7470ab54dd69768770a6e707a40b453718b6e4dbe3b8936d920e235a9b5d34d26d348e4078536784c240e29b2c0b70375211e4238826a6c704bc0b2535da23e434488888411ec94d06029805503e54cce0038824a663083495d523ba4764d32990c1d511cd4c7607786b9101b2034480531781620092988c0cb01e14c1681685f720794b9e3e685750b6d4b9647d86b8a5bb1a8c17952b590e62382957c28707494aae08c86ed06354a7e3b785f10ee104f620c813ca537087c99842ef883a0bba93fc04324fd49862d0926085eb087c17a5299843e4d7294bc41b262d4a5620e9304a51b087496e5289843e4cca939c7cb25cd49962f89288a4af17c4946522b881e4aba909c5ab268124be3a7929e8feb02143fa492d85824c72495c415262124a620e9320924f103c9724925887648aa48dc5a3256924660ee9256922b00dc9324913842e4a5a488c7d52555243601e927291fb00e494c48df807a4a52469c7d7253510a6207842885cb1054172429184360a42147c21b051d123e21f848e919307f491645b98b4216e21aec41306b908ee10c823a85cf105417342e1882a0b82245c43f09150e8620883a085c71054171422f842e08ba115c21704550a3610d828c8463085c118430b843a0c2a184c21d0611220e2079212884b103c2124423881e108a210c40f0841113621d844c89eb110427a4457887a115a278c44109e113ce22084f28ab3168c2ac455d8b461572263c5a7098d155e2d185569043220c410488191062202439c88310e521464418850901b220c40641d591be075240ec8df103922be46f88ae90eb237c464480b91be202a419c8751065200e43a880290af21d442b400791a6001a400c8d3100122e646988b891f723f447d48ad91fa22b244bc8fd112d213647e884c90b3244442c48bf922222fa44ac9111129241e48d8918918f246c463486b923621aa471c92711c51fce49387f2918b249c46248bd924e22f2453c927114d21a6493886890b7249c42d48f591ea241a467c8f5119d233648688cc913f243444f47fd921a1ff2432c91510c9171e48985c68fd3244c3f448b3922622ca3d4c92b0f51243e49787a891d324a43d448e7925a1ea2471c9250f511c5e48787168b8f238c2e3482791d2171a412c8e70b8d075641281d49047208c0ea4821904e07523f9c82103a9001e3f980068fdf1fbc00347ed8fda001a3f4c7e9000d20660fd85a10b72235c48d881902e2066c48c87490ede2354493886906620e8a9b0c4cb09391d0e10b85f10e850e8e20883a2874b10441d2455b8b46156a29cc5a50a7114de2d285368a77169429d44c98b4e1322244c43f0911123621f848c890f10fc24344f7888213da2dbc5a10b6d16ce2d085b28b6b16842da534b84024d2a99ec4192679494e2d59252a64b087c99252f98b5a4be298dc41926354c3e05b930ea5a31894968534d83fe4b8a954c7d525514bc632292f0a5a71bb4969526b887649aa943c5f5250d499e1119266a54710449515255883a4952917c58d245d0bce20e82f285f3107417c44d58b5e1352153c221054d0aae11082aa8553088415445638b56158a24ec4470939489e111922686df106c1b7437388360dca1bac41b06e90f0e20c83c2877b10641de43bb88320eea128c21f04a1093610f824c84a7087c12942ad84420ab2910c08f24410c5611183148633088c18c45078892141a125c21f0495118622284608a9716b42a545498b5a15222a3c5ad0a8d0db620d836c86e3106c1b85229883248a218ec22306390c5e11183168637088c18d42af84420aba22fc44508bd116e222845a88bb111422e45438b5a150a2a2c5ad0a8910c620b84308867105c219442f882e10ba2dfc5a90b7d15ae2d5856a8acf16ac2b345658b5615922b4c5ab0ad1118e2228462a65b0e2c9a6530984424c222f2c5e526594bae10392eaa4c716b493141c38446)) (q (ReplayFast.packedGroup 6 0x75292ec103065a4972accc7bb03ca143c28a8566ab2f106c20e95958c4a018c12955938ba6004c12955918bea08c4948924aaa03020ca8080a6a8db51b40cd558581065612ac7c05908c1563604286450919562e04180a6ab131e240db8408ab0f222c22655859062200405355838832106cac0c1190dda0c72abfc419083a55aaabec419083a508aabdc12726a61beaabcc1eb03ba0582abbc6e3062d55d61e58ca4aae7514c05355718102029aab7c7fd105955b65b28b63079a2dc2ab5c08b054d4976093925d1225559e01b9566aad3186423044f58db6041c27a5567908608baab2c2310df623d441755638ec255860c68406aabf1b5437d555d8f0a1012aadd2392a5155663d987c10e71555e20d841d2aab015c12555538d2e1ae2aa8c3df124d1046208874911c5553e3e993e983fa4fa2aa6c221043e0bcaaa5c7df0c761b32373c6eb0dcd55263a48770a93300949a89498aa8f491c17b82970482179aaa2c20f028e16fc3d68548898f034c2635543828e058aa5bc7ad0f7a1b32460c56f0e8e1f340fd942d07d652da45ec0b7040a06fa3ccc0cb118222f445688d509921e64a945541841a10baa9fc1890eba159aa9ec7d70e121cf2a5cc7cd297154ee3f0873caa73035406b8024aa6f164c3f0952e82f305ec0bc946380ee518aa9ad3af085154ce0b88749074554c63e6856f0b7154be10485beaa5b1f849bf552b8faa54a2767c7af1d9e0bdaa35c1ff28d554a60ff85baaa4f1c5409f835caa4b0e3ca8c522985ee50343d79228aa4715d40ce552190be21b2a8fc86b11d154768a284692275546e1319038aa331f8c95d5517a07609948b255159df644741339028a54f022c11092a6aa273dcc1619038aa233d941619028988f54446238571169954462b78575168d543e81a915b05863dbaa86c1510a95542e3a3936ea43f40f490f9168aa13045c08981f2aa0f18b423f550589f2150aa81c1bf261605ec15655018ae61232a7fc41902fa07caa62c13502c5503e2cd940f298a0092a7ec2b51b754ee60bd80dd277153ee8158f67056a434aa54c13f295153e61e494f785124f62a7ad4bf1db54eae14483c90e9605dc9d583a529e721ac43c54f1811653be32682aaa9db4b34172545787f2515aa75c201275550562c49414a9d305f498d54e783fa4bbc3e992cb10ee10a2a72c74b293d516e471945aa57307dc405881d2571538e06581f729c350b4a6fd23901dd537606f824705ed536e097813700490c0e18183010fde223c27b4823904603baa6cc03d0181535e27c8546a99b53340c18314a9ab012c11d54ab8d5a52aaa66c1c3299a0c5aa69c655055953463a38770a94352840cd54cf865e3c32a66c6eb0acd532e3da926706e1532645688daa98f02fc20254c582f204c40dd54c385fa4a8aa60c2fd074552fe0868314a97b05442a454bb828e1522a5cc5b7296f4db43b754b5826a06f29b7c7cd26dd52ce17e917ca9634d4417b54af8892111c2b254ad8b360feca21c0bf288552ae07182f6a93f0a24977949f07494c5e2cd81e1028605049dd940f262d52a638a835aa8c312640c38568a6c74d8c0b48167026e48c29b1c07500f248c49b18024a63b1a54402880b114e23fca3048ab8f9607dc33180a1263914ee29d88aaa94f060c0f954958f5a1ebca4a54a5903e0672a51c583276d528640e8870a93f21ac425457d8afa16faa4ec04324a1526e02180c0903315d440c5499852a491aa4bd3b709d1524e11e82f305e21ef4a495495847a0bdca49c1e906e552464098844a91f18940318460a91b08d41bd90a6a9170a4c9c3c0e3270d5226401888ca90f001c422416f823e05baa42c89f0fd9512e20c944aa90700fc9a08024a9034db42db547f87c251baa3ec62108c14f0e3a893c2a8f721d40b9874703aa14b42ad5479828a0592a3bc201274551d645f88d8a8e7080c0df5471918e235aa37c427033a51b640e887ea8d7032c07754698f6e4f82a12c1712849519e42486b8a8cb05e40bd8024a84b0f64a12546380e60092a30c4c908d61aea974c21125d1517e0bf81be904748dc411545d918e22a2a2dc8f70d715166316806f26f9515e0be930ca88b1a5c06488d511b64b2c91b88fb25de511407754558f5a1ed43c85453900623caa28c7530f21513e14490d2a89b1c843e344c78d36131aa25c757077e1b9e37387c6a8931a6c1725447840e4c2aa22c2bd0d71510e09a81c0a88321fc46e85baa87f00d4053543d8caa0abaa1dc75b07810b5634582d4a87313e42b387b50a8d50de3f48829046150d60648697263950ce1f287cf084d50c60fb942d0d330f6434c542f819203baa16c5750f9a16e2a15c7dd26a950a646d88fb246e235496580c90d2e4acc495826101e14ff61f293fca84f1edc1e054258e920e92a11c64d055122de2d688b6a8431f3ca0fc4270ee250764838878a837225c46d5419826604b4012541785120e9229dc8bf0a7550563a8941382fe4f0aa08c17f27754e4e9c986b8a81f02ec09c81baa80f0284a0353df8fa64f7aa06c2f105ee1a9c156540b90662232a04d2390b75501e064828901de4bbca02d2cb1009500e9198372a803034c26453ff8aea4fda9fec1f90aea4e8a9fdc7e527b54fe63ae856aa7b708349ed416f82de066a9fbc1fb01424d349d288db039a48dc07753f58a9a) (q (ReplayFast.packedGroup 6 0x7b40ef8162ac770fe43c756398b5a16bc2318e26ac6f1c242065635806e049ab19c273264958c604582aa9ae30d7c18b4d5d9aba58046b8523b83fe48eab17c1b308193abe18c83c29a573abc2a88eb6975b34ac5d6562d8572065c053562b8ec61bdab14c3951081589e2338e209a5734ac2b88d2c9c170b0c15a8e0aa9131134a4480a6ac4b49046c8528f8bde4a3ab11c5ef22ed588632682aca69708043ea8429255a4d2ab0fc6b109d135266a496051d2935166a296051d21502606581ff281203c23f7c43f046e041c3f75615ac2a1ec43df8738ab1316b42d59588ac3b1934346561ba7161ae2b0ad6151b1d08de2a88236ac331b8cb0bc10d0635585672096138a3638842388e349ab717ec6ad4d958dc63652b08c2bd2ae25224492560f8b3e06f25ccc551173211545ce47ef911e1fbab06c7ed113e3642b05c89b1249582632088b5111e227c444848d00022492b03c6410aa2121ab02c5ad0b5e54ba3f8c7f11111495e15e9256ac070e5420356018b5616bcaffc0970cae1272afec6e30635034600980c0819f033c06887e8abf7241c3b655f98b5a16ac96955f78b5a16ac2d7845b08ba174c009849cabeb0e9c20155c78076571aaf9c12726a61bf2a24c0d3289157c695d8cfcabdf07ecaf6d5e30b7157ae33f86ccabd316b42d5856f0aea2e72a76c0d30d3653b2af3d39b085157963e8934d2bc74e2c35d551f8e96547ca6155e18fa6108a9cdd39b10f9577607384e8abb708043ea87470ade0f7caa895bda83a1dbaac4c10f0a0d4b4e22492d2ab0f0d14117552f80b211722cbc7db0b2e54baa0fc7cf0e8e507aaaec64124f317cc93c46d98db21d24184550d841a0e4495d54d5843e09f2a37c7df0e814b6e1c383729ccb040c36a8331024e4b6c1844d738c3635ca730c2c31229397e2e284f69c9f20443ff4df986820afc1184db38ea2158a6d6c5d504a136a615585d3049d365e04180a29b2b0e9c18d4d918106360e320848a9af3190c15e93009ae70d7c128460d8c1a53526b3c843250d3596394950c9ab700ec11848a381061904451848a9aab0a640c283ba91fb4de422648279062222c11cc03b0bf6113203fcdbb1ca6387401d85fb0472209c47e8d651aaa359caee832d020608c44148831105a20cc429881311da04a40ca807f1af20c2428586db1ae523f647e8d5b064e0cb46cb4d5b9c3217ec01d8d8291fb17ec01d8d911ca20cfc6c148278bf600ec4138d5b11fa360c7284d8982c609e40b248fd8bf600ec47e8e731b07561caed4d6d8faa16e247ecd8b1c32040c36a85fb007623f4aed4d5b904e17ec01d8d651aaa359caee8d83020608c436a88fd905220c44178853102623d418488fd07b21bf211ccd5f1b7638747298239059a365429382cd0832105cac442398472209c7218d6d0bf600ecac395bd0461209e6ad8d91068a399211ccd6d1b5208e46d6832d1cc108e62fd803b089a223441982391b22362415b882684730cb411c8df89b5317ec01d95871b5108e615b82389b53106420b823105621c242024d958832105caae4d7d83f251ba6b6c2c72afd356e197832d1b6508de0838236904f17ec01d8de1046245dc190825b1b2a1cd46d442398bf600ec6f0844d111a20cc11891770672096c72787351cbd08de36d84f680ff0e5c6b68d5b020610ec20d841d082e06541ec83cb1af2492c6be878319a231e41828de10432106420e8239046e209c3f4863f00fe0abaaefc419082e305c60c83cb1675577615882b30582356cabe8d7cabb708c415882b32afe37daaecd587046119b6321866cabaf0f3460c55d591ea23baae9c3e51865574632d82d0902b0cc440a55cf82522044444844c902b17dc01c8815111a113240ac103102a049aae6c4190836105c6488c9307962d82ae4c55109ed394e6dd82fb2b9217ec2fc8e52ab933874adb8d8b2b0657241a2926b111223d437d86d31c59572e3218668a4f3113493c8668ab93571472455c7ab0e45daae2c419083655daae1c01b062956de20c841b297d561eac38830ab530b0c8bb52578c86495aacbc0830aa21232a80c22b25234a443344de1ab2e12cca8095b71b76378412a82672b895406adb95a92b8636ec2f79177105220c44169241100223b4ae395a92b2e570c6dd95b70bde357c24f84af1c5238dc92586412a01571e72184b12b2d56a6ad49596ab7b0adc6fb55a9889636ec6f095c72b5256f2ae3cde10562564c6dd82b51bed5716aab8d34ab2f3874adb8de12b2e119c71155bd9bc20ac4ac98dbb1ab60adcade55a9897a12a4ad495bcab8736ec019803b1abe12cc70e55c18106122aadbd5b71c7935b66ad95a51ad956fe42288012ae14b3e06992ceab7b378415895931c3a390c6fb84bd056a357aaddc105024d56463b19590ab7307ac0ee8168ab6f106c6f0841d262609d40f581dd2b6b09dc0b455b388321074ad755b18bb60abaad7c2d9059e193415748478c8a211c9784291a47e0a42ac9c419083610741549593054d56b644486d511ea1bea745c01504a5394e20c841b1d1655dc72955ab8102028aad4c7bb08321f1420d841d056256a42e9865904a6004c15355a98832107415882b7055237daad3c5d304a5569620c841d2b47195c04b82aeab431914245559f8bd60cc4aaf559d8bf20cbc11747f98ff245daacdc5a701a6) (ReplayFast.packedGroup 6 0x5c6602280c0ad571f143e182eb05da5aaa93ec7c50f865c64a40927cae5704541d48314ae53017422f57278ca20aaab92c2fd29515c8e04981f2ae434c8c129419f83f6067ab8fc44908861472b5ac221044629ecb5a8a5aae3b160c2b1571b82760dd2930c57102e64982a91c5832a7d41362ba904d2a455c6632882a8ae2f08d4a935715915e21fab88c4552e2216eab89c6150c795c46a649400ae1f005c22f453b81a614eab86c21f04f55c2e2ea85db0d5d5c1e2cf867f2ca90dbe1b78b3b0796305a4c1c3dd13054a6e3e287b70f861ef499d929b0442088cb83436f87ba0f1c59f414d86e20dbc0a6824eae0f5c1c1ba454b8276152ab84c67f0f155c1e0f083c289ff13fc2488562ae0b166c0e05703843e088c1b754a1aa660f640b894a0acc31aa4b3057018f5e1ef438183930e795bfe5a583e518995bf6b7c85e6adf70fac5a0414f8a8e150c0a7845eadf3112422285428ddb088c22486ed0bcd13260e384c893df27b44f785e6adef22bc9cb56f5828a0e2c98c56f386624122b78c74b02ee156ab77c32d2bb141f683e846920e95bb6110821f2d355bae2b68526add348d42a444fb89f64be2b73c17f03755b9607281f2adc707ec56245898b1215a2b70c14729ad5b6eb6d85b4a903023c155453b827e14ea40fc74702e61dbc40f819a87431d241d053cda902552229dc4550e2a14ea2c6c58d2799547e2d1951eadbf006c00a80e4adbb05441ba419f87d6067ab68c13f0a71547e209951ea67f4cfc2dc509b870a1cea826d2c90b6d1fe63fc96d1209a426ab6dd2c91d794136198834520995b660eb85668a7714ec26456d783c20dd29ccc1fb07aa4e629d0c7d52742220ab6ac7d10b755b4e3e885b2ada31fe47d952ff8b2216fa794d2ff1e5141be23a846f20dd5aaeb5581f2ad9f00ec22656998fa25a642dd44578c26115a038c04b00e15b360a88372ad9700ec1175239a47203aab59c1152d655b260fc83e5124d5b1e4638878ad8b166c9dd556f806656acab79176a94b05cca5294d0ad8749c424656c1806e45dab5fc3452bb1067e2ba942d2592067a40cc7cd10315af622f80df05e15aee02f8250ad5f0224b5756b9a5560dd2b5bc5890f155ad60c483c29e67018c127436580be0d92794cf331e5e3ca2b55c1e32d560bc2b59c3a906355ac62c184f90a39034600480d0a0270cc480956af834e03021b2c36504a15ab6b5696af1dd2119477556af88da11cc83756a384025a8ab56ceed20e611a483d541ba83616eab55c3ad01265032b54c3ad05595a9e2c79658ad4b07a407f56a38faa510444156a184224aeab4fc01b018102a6a848506814b08f496d400181520004052569d80b24c52b4dc0d905e15a6646d88fb0d6530ceb4c83df078e30cab4ccc2d07a630eab4bc1d703c603fab4ac11106315a4e02c845e8613214c18444cf899e59bab48cbf907da2cba094c1292d1f0014053568d80260aaab45c2eb055101c601680708fdf08743f755018bea54026b3c0331acd211e21f8846a9335534a4c5547a606551ab16c0812c5958ae2f8962aad1300e4226550b8ade542a92ec03724b9544ea899164aa4707eca91531783b24c5a9f2c7d327c94e461eb9390a7d707f49f5481987a62062946c331251959c630a9670acd70454b35565f83fe597ab26c5712c9956a601995a8ac8300dcb204e278662389a730c2171cc15a1e01a844cab371054acd4ecf81be3b3a9d4c59927515a160fe942ea7ff0fb49ff53a383fe4e8a958c41525610a3e15e828ead071f9495d4243829a090ab1fc3e127654a3e016928e8c1b098430652db828a4b6aa99c3d92a6550ce0fc9432a85b07eca1653c38b124f0aa09c20f25854bd62c59412887710ec97a4915842e2452441c7d5110553c616594f09bdf58fc6f75681ad025a0c53783cb13515a0e1e683e513215a0652d8a8d07b2264ab3fc223044259f6202840d02fa0f0aaecc5fb2bb10a3e0408643051d59eea0682a6a97b1ca4a5e56798c2a185c3e356758b0e59d2b3bc5b929921322b3ac4f902fe159aa62c203298959ce0f081d9037559c632385fd0bcd59be30e845eaa3701740f9424384860dca8ccc2692a3540368068fdf064e3ec2806c33f065241223fcc7f923320d147f047f9865e0cb4806407184b21fe4038566d9bc2096469a566b83ce0794b34c6e70635599e46688b4accb0f1c1e58b6c868f0bf41a353ed8d2a032c43f887d101622bc47d93ed01e1598e1fe92e8acc31a942f3565f8192537c9a6547f83f61f54a3f522b8faa48aab2ec6630f961ae2b2dc0cb0d2a1322b2cc2130fce16fa334cd910c82130cb0f8668abb300ecaec565781160ab2b2ac7af0f6e1e2ab29c7d70e71529e105921328c616aca53550d8fc65432219c2070865594634a95e4ac9b05cc75e564b83f6066a924c1ff2a613af60fd819c9c1b3ac4b008e0c97330d141988dc088c7118c0ef81e70c4e592c287964d249235dc7599615023a14540dd86272c2a3af40c985ad0b5616bc24f8b991d4d593e3c2840cac9b12ccb2555c9820a5722b25d62708c513d629484f4ac930cb46ea47a38ab61e8c3f9564787060592b22c6e10a0d497e01b925f045d590e1d39618ac830ce41174e5f8aa2397cacb563f9bda492623584629c4f040c36a92492b3d118e2d685af1c4e118c6f1563d823a)))) (q (q (ReplayFast.packedGroup 6 0x608e098813926a160860fe83c9084d4e060699380b03f1a6c11a892aa8830804a20581d8e361c642f346878fa6232440692b28cef19dc343581b8e3a54f2c0cc6950d7154d60fe9534a6fb07f406587d30d2a4df2c0bc38b252d605638e87389b2f365c92d8d90aa6b54d40785813872609f2c08c71f0149603e3f196a0b01b1f44a94580b8fae1e2ac04c7012ca5601e0dd809b00fd5f2638e8548af171a5c0649458abaf575c782915908ea44daaebd78b08ee11c477f425fabae5f24132825f2021601622d973b300718843e35801a5e606eabffd48f05ee1ab4b9d417b826604b420e935103e605eca0c57fdaa9a00949a8805705ed5fee10f82f8aff3003c00b807cafef07f4bd957f5888e110c26056458a4e591428f57f383fa109abf8c1fd0fa64fb42134161828a0582bf7d6f711fd5c3e2ec970eafdb112428f53cfa79e03cabf5c7e10b7d5fa62ea9728af8f17242e9868cabaf4474be39028982f30cc60b95d718495f9e02c807cafcb1004bf1c68b0f254b861fd92e0afc307dc1f680a129495da6324868c86b721ec43b885f10d25da41ad57df87fa50aabeec7b70f561b32bedc5990f255ae60a894bd24c63cccb5c57d98b2259629eec6350c5e4af231bd449098e22bc42746318c6218dc95e412b88c63902092c7d327ba108a001c12b00060492bebc6190c7957be3e895eeafab064c0cb8fc4a74f4e9c7b95225888a4892bb9cb2f17f20f645f35743aee65d0abe9c2eb2f4d5f463e887cd1a195f3e5c88d0b0ae6340abe6cd271a5a15cc5d44b33980e15cc59957cb8c5a1adabd5cf73056a43729d5c20127555e462fd97aaad9b196cbc852ff841e4bfaa00c69b28015a2e328968aab5317d4ad4458d8ea2163227dc72109f553a639496cc9e671894799444187f253a2181c441060551ee2d1947aa2274474888846722254ece9d996d4af9342cc12b9038af371afcbcd57c784b6429abe2d0c704ae41ca912c61d0bcd43ae7a690eaa447488cbc19225056a3dd2be1c25b2169485e30a86010c79407e07d82d89ebf09bc41e887a9e9b485c80f8f4d056e3d7a80fc2c3203d5f0604983b3022a062ab37c0592cdd5efe0ab81f2af7b40d48ac825b215d5eee3169698af4f015cbd357b983c2159a807c577110f23344434f459e8a0ae48074f5b9ee6096c7ad56d3a25e3e86815825b21513d867b08fa0ac371f44b0d96d2af6f187c126538d8fa24e3435c57b1af625e02bc1d223056e489280fc2bd058a407a87bc1031acd3d867b09023057a3d427d0d0f71f420ad48474f23ad4a4c62617cc2f2f053c7e78f8f22af6b082cb528162af674ec4bd8d3952efd568604295a09eb30afc1598f58a667014499957af84420b42779c2631de55eb62fc9168af5717cc2f69098af5317bc2fa85fb23ed5e9e30f824ea60b4c142fc85fb227d5e9636a86fc9f770adc7dd57a3a1b20adc8ad4ef5a6ce3c2477a8ee2a6cf5e8c9b39010af47099c12c90b2a1833c241328ee29deb099c12d8ef29dcf1b4c37e426184c23c9c773825b1de90986860906904c24052860c25904ce430277bcf0b1dc60adc77b57a19e0a42bc12c9034af3f450c89b84691e095e760fd96daaf371854bccc5fd0c795e5e86e912f056640e2a8ed51d08de11d489a55ed8fa257b27b0c2b71ec15e569188168a77f0b0c9df57938bea08babc8c5f325a95e0ebc18b90af1f444488984691df55e3689e914708d23c2abc2d0df2f0a4514232913aaf0b11ac2389134a1bf450c89b846722b13cbe86f97849e533ca4797978b9e1211cc89d5215a42a40e2797c4771e5e3bfa90ad0dd056e459286ad0d5056e40b286bd02f056e435a86fd21521be0acc81d57898572485c86f57878be2228abc2d0d322620adc81553b38fa2578a9cdc7d327364ecabc1cce307aa30da875cf8d21d60ad483548c38f7a18740a7973a90e721cc461564b82e615c4b2557818fa610a2bbfc7d30d714e2e9c586b6a883510495453938fa24e4abbec2012ef71f542dd9779a55a53aa617cc2f170a0f245a457778fa61ad2bbad395276130be1f083cb185d1e763ce83a4aadf0ad4ab75773aee60f341f28b84aee733bc1e58baaaee31d1c0b985730ab54ad6a1692b528495dbe03c8284adfb13ecb7e576d83c207a404c9230aed71f143e18651055e5cfc04781f2aed3072c1d157678d065cd2bb2c221059d5d8e58a83eb15f15d8617e88e910d654cabafc05104755d561ef9754aebb0f441e98b94aeb715bc5c750519fca45ac1969050aeb308042dd57578782585abaac3d319c91a1e34385e6aea70a1413e807504a548e691c85b8aea315fc3c5574f880e0b4222bc05108ad5d363e69676ae975d2c1ef83e515855d2e56683dd16055d262c185070a455d1e087851ca37b46b48de8467234d4f362ba93ccae8b0a6404c573f81265cfaa0dd41b08fd1abe2ec85df0d5d5d0e5c88ce307b2342aba0c6e30631476e27e8546a3972dac5b6856f16e13c7e8e5847108ee3c7a8e5d1cf08e63c9a791d1db239611d4791573f8ca20abab9ec205016a03fab9dc61d08b55a960ec96a4adf32e542b88d06add35be4b745739878e0f741ef8b88ae6f0b4c16c83f5055d5cd611082d2ae67331c1f28b6e8e1b1c34b2a5731969e0f9462d572f87ba0f7c5af57218f8a1edc3e187af2e415cb6044808703e5) (ReplayFast.packedGroup 6 0x29fa98eca8b23ba29cc4b18449263a5bdc54194c931f760dc53b56f780ca47745398a8b0d2a032c2218445089263d454787cb1e52189c35d983711fe5bdc53b58f5841e628a98eca8b12c64c743e898f515055fae10797eaa63b258c98e8a8ab1f34e5c53b531da3ba29cc06598f5150607fc078923711b64c74c0658f5a3ba29cc06598f501e22014453939721d229daaa4c3d92a9163dec298a7eb1eb07dcc79d53713295c7e384971eb0a7111c2249852b1e3162c8e651dd8d5a4772c77ca5d0e8e4fe453f58ed94fe47344ca479988aa4fd42a68798a3bb111422380e309a943e622284470d421352874c449306d1e563ca91dd21d20adc8334795a1f21e5484a50f985660b0487c54afb1da26ba956c289243947563ea952b255a60828e6c17f295d3c962218445239a47542348f24a43b51aca029448a343038c90e4435a34210d2c76c9b307b626fac75c5c90baa18bcc405479871651e2c74c7112955639e2c581bab1cb080ca7f573987ca55b2abad56d2e7255d295dc20d0fca0e0c95d56e784065b9a8f0c4d91ddd41ae341935aa09f60dc955932c9fe73fcc835834523c13ed67da83411fc53ed68278fb506563ea2827c3290686413a21bc211086d638e20382d8b1c3568c26058df87064ce2c6ed22313595d160c29744b1b707ec2b8933ea6df15d40fd936eb1b3136ca9758d78c421c74ac7566f8caa0ebc1574fff8d4259ba7c9cf931ffd635632386490f8d5b96b9696e49fbf40247d8832f1fbd634e98185e70c9a491ac68c4ab0a3d633e38f953cb19b191c32693ac85470a8c35393acb1975b74c64c11924c5631e05982d2b18b052cc5551db8e3a476abd4c7bd0f5e1d02bc8d7a92f2241dc2f49074b1871c0438385e6a60f0fec98358c1840605ec0b258bf87d6339ac5ec2ab054e19541df58bb8b32149ac5cc71f06e962c632698b0b16f0b24a775749ae92149ac5ac2d901160b42c59c68105a162c6b1082a9011e0bdac57cf5503263ecac56c0d905ed62ae38e8546b1531d1ca38c17328e15326065854d272e5324c06550783f615c42dc42cb8c9a0b2cb2b52edadaa236444a95068d6b4bb435a5789828a5aea15dc3c52f120aea496c92d20760afc7ba56dd8e525b72c53d10d065a3f527ffcfff20f156feadf8d78b14b0a6c3ad83c2aa430f4c17e94c32a4252a2c51c5910fb616fac50c4cb1ddd460631a981c9feb0944989805b248d3f5e1978341068a3f5a7f1cfe3065a0cfc8c04fe39fea0c9c7f1589f8e3e605a9e7c1fd07c202849e753afa75e03b2c4ec38d2a81626e0b883d9033952962b994a4a6ab1f8c9aa547183f615c497194710ab555b6ab697392eba2dfaae6c34b063e5732c4cc419082e101ac4bc2fd22d551362d6944caa4713e4a9158958dce0c7238bc0070e2d55ee36981052af5060e0c185010ac937e62fc8df8b07317ecb4341c7807e60e2076c0ed038e03ca6bec7cf02e615cc6be58938196553ac48c5b928e21572218c3fd0861623e198903ca7174e2c9a644338fc610cab91c2a7011e5c8a853c25704b23bea779cef3214d623638f8740abc71a5c3e895e3301951163e894453019501e0fb9406b11709dc39d4307820e0c1ac44c6330c72179a8c5c22105ad3ffe7c9918b065a3ffabfdc2212ff5621ea5e8f3329d1621631d87df07121d0294bc71f252d620ea3281b8b1034cec366587f89965a72c3ec5f5252256a2c3dc2c92af961e607d8f74b0ef0df411a90a6afab5f5479d81951ecd4cce10c9332b0eb16b42d79862b0e71c24b2944f78da613dac38c03b00723ea2c37c18302354a0e1c69282b0db15d40fd94b8b0d760349569780b0d31c742a158678e161c0c2f35865883a1aac3e358638c32116ac2bc18730ad612601e9848b0c3080c0b1442f842210bac2fc7ad25f15076a0e842688670e14219449b8eaa179c24d85689087040c421585d83121d741df585b8c32563a325c4470c06192ac2cc6631b2d615e0c180248a0b1d5428285e7092e158a282c5050e42053ab8ec4972e3961563d786a12e2609e439e53f983124fe2c29c5851b651d563aa87590bcd61462fb9686b09f185c39085e68c97192c2f3448f8b4e168c0428645091d30fe2d285a119da30fc1eb8d24b09b0b6caca583b890e60ecc2358158fbe6052c22c5a70b46611271cd8471c71612e2d185a50da613c2b33c5a30b4a1b4cc23966709e1611e2d185a1308d61260468024a6f3168c2d286d326f22492c23c7630aed4de69bc84f0890f169c2d18641090d59061329640b08b020c2445843832660fcb338578b083064c2bc583f8b46169408284f2b07b1224c1dd241119560e60878024b06f1c7497c43078db60c1abf2c59f2fc910c63ee8430b06b01cc98c448d8c8212329d0c201274141f638087072cc141be20d871f0f8d3f6638787bd06ba08cc17b4faf8fa65e2a777c0631ddd3e7e31a862f0bcd3b3676682529f273ebc1a2832f1fb13e3e7c78f9308ce3e7a774cee920de41f296fc57b2cb13bbe312845e9dd74b7c1184ee99dde3ba42338eeab0671c942a454d3875e534a7d7cfaf0662410ac18c6e7062d60be2328f00aacb17e4ab2582d8026036c12892549a37115468d46e58dd21b943e3582b8dbe1b743e3582983ee0fb4050819c89ff1d5427f58278ea60f0ac12c1fd07c6109a9e4c1fd2791)) (q (ReplayFast.packedGroup 6 0x2a0c2aa84e525c22a2c32d868b0fa2278c144946705c9165609d84550a8a29da2aac4c9151e0844500841512c603242aa8a8b0f22026c2ca931d14fe168c5118a83149226540fb817309ae03bc4118a73100a26fc45398f89493288ca9b8a82944713245478595263a29fc3c8809b042215545458a0112c6032400f85dd03fe597c0778571100a265496580bf25de0aac4f18289144516563c8809b0aaa2a2c4b18211140215b42ca965f15051e463c88a8312371324c7a8a8e8b2b13242ca8a8e8f231e4448d4a23a8ae297248dc96303fe0844500855515161a5cbfa865b31f64e4a3c8c4c931fd15562648a8f0cfe1f644b18599263a5fd42708a7f01362a0c26c81ff14e663ec2aa899502e615c4b6d83c50f221d4c52e83d11445155604d896309922a3c1088a01003e177405f82ab13c6515c90e828914b913262aa8a49150613244ca856d0ade641a3b5c09b01dd155626489950b36155432d8a4915061f341088a012fea026c3b58963019207fca6f85b88ed7132405b89948aab292454187cd0992265448d8211140210542aa8d65239a29fc2b78e8121d229dc792876b1242237443a85b90b660714295c52b0ab53c966b284c9132a110c22486f1026a1492740c7cd0b42110c22488e3122e1dac378851c9acb13242cd899494931324c7949bf827663f248dc44708921d24c7745558422280434b869b1516136453944c98aaa54b454187cd0aea132453f874731f605cc8748a7703f616841088a01082a16dc93088d5027e2314524855b0e3e605c29a934f11c6621434b8a8a8aab084450080c901a6258c2a5c4db14e51326a968a83088e11249fc8a5d1032288a108d50d0422288a1c1c0b9059d08461c182112a1a2654224844709924fe453f8173151e48a454187cd07d607ec2b9933f11820474378933489933c9427183830422543452e8a8f132a20645414365a47251744d5421187063c94264985325d20fcc00f85dd2cc60ab49d687c301b250343ee96a10422107401185d7031607cc9ed8364899363dc1c1899524522a0c0fd84c90cb647745398f2501b2152cc7d867f15161a54bdd89bf097e4fca2a5c383132a48a454184c923ba29cc79281730ae207ec32d85a70886111422498fb0b6a235446d88e111f6246c33f8a8b0d2a1f44b4c8d651e6247bc74091e50aaa131422a88e3104229dc387854a9e6315c4222847508ce01ec798491b8ae207ecc7d85b511aa231432d8443088a111c8f491fd1236119c3cf920d2d321b1c545522989c63c92264cf2509c613244f18383132a2a0c0fd85992fea4c7404d8a7f0ae205ccc7d96db07ce288a6b2ca8b137e18b435d44c99e4a110c22380b9086f166426043839e4a0e0c97083830d1610da1c1cf25070647745398a8f2c662a2c34a98f114fe132432d84e3150615bcc7d961a89933c9421b80b50b365fd221bcf2509ca3c9421b85cf0bba1a342cd9228886f3c941c18445089210dc6b28a7723ba29cc06c801f268e58cc987940d047a13244df563389ca3c929a3d2e11e49132654586950cb6138c54187d10d7223fc31698fb08aa22bc2649698886f3c9427284371e4a036420e8019003e177405b930f055a50349f982f4a5c3110c22380b70b3e130221bcf25070610dc9708f2501b24c1e05b93f2a5c3278c5458a8f0cc6173c2ee868d0032175c4df8251216a40ec8988259057e61e478544379e4a0e0c4f180d90032173c00f85dd0bae10dc4df8251268e503454583f9151e1a345118663044a40ea21bcf25003e177421b82ad07f2139479280d90b9e17743469229036e4fca914c0b72fe910de79285e100464eb43db843702fa3aba21bcf2507064eb406c82f10f5e1ef44f18405086e1e1405b9222886f08142eb80b701fe58ccc454383840a036400f8383245210dca9285e48707175c983838301b24b84b9e93070f5e58cc17b443587e210d27ebcfd71fc5640e3209332b2030304911436786ce0942c7ec44508921512c76c81b2c995f863ee933092df251c8e6896eadef02fc16c545da8ba2ae2792d50d1e4952e63d58562a8bb15c4558539da20e458c1979036a63b111c2248db28d3350b440c8698a47348e42b98575155548e64d1856f133d3c9679286a3263948169e5945d123547d614392b49e4b4c744b191dd14e6032c221844709c22a0c0ff939d2fc2130404d8f2513c602fc4ca91f5151e1f342ba9901247147d6c7d8447089247d42b896f69e4b4c742708a83088e110c9ce89632fc2130400f8011056203047928a8f088611243848793036614928fac1ff31fa16d2792d1cd14fe63ec04d91dd14e607fc065844308921f34c76856f0e8e48e446d8065246e47d4c818f25297206cc3788524a3eb110c222920508d247d2bf0c1ff0cb61a0c33f89e3151e1f34c7688d7120e5f844ca91cd14fe15bcc8257e18aea5f82c76d42d2a6263b2c83d1cd14fd4e764b1931d09c22a0c0ff856d273a196c341867f13c62a3c3e685b911ae241cbf089950b1629fcc82d4d107d2288abf0c1ff0f9a16e446b92c7088e11241f698292fc24dbc0b68a7f0e8a15aa9cec59b2739640e162946aa73b4c744b1939d320301bcaa589bea73b4c742708a8312c607fc8ee8a73132a4e74c8058fb88921534c7d5901a85a63fe2cc8a8eb1fb236c91b946aaa5b083ca9656f79b66) (q (ReplayFast.packedGroup 6 0x2a8a15aca9f133605cc08e85190e7a54ec3e498db15450a462f0802306360e9c1ca8445056a14643d18837106a20e442082911efe0ce479f4841888a111c8008339235520e687383391f7920d6221844523460ce47fb47a38886112429487a3106a119483848358886111c22483391e823fe480282911f7d0ad62f0802306360e9c1ca8443088e112441a82b50a5248247cd908921e60a448f842b58886111422391ff1f2a479c83f90ef0523020c01985fb056a1914148844c906b110c2228447106a20dc2fc833b23563dfc87391a301065a1c15a864505230a444424837888a40ba41ac443089214a43d1833b20e23d3c8108841096a421a3d1c443089211948d245bd8616111422488370b7a1e8c28c8839067620d241cc4450892464c2949190906f0c2c9968a4b08861114a8684c906f245b4232916e8b7b111422485bd0f460ce441ad16f0a5245c23d1c4450892411c29490448b7b11142248fdd0a523f6a185c30b0b7a43a451445bd8bc2008c2de83190a9a28bc1c5871f2a751b6e46285a50a5214c43d145bd8b7a11142248465208a46347bc91910bf61b4c9ab96868b7b110c2228449230a14a48c1431fa9e654ca185c5e100461464185831921d228a42a68a2f0b7a51e2185c44321fe0c2c2328443088a460c8228fdb30e217ecb4488392b750c2e2249102860f5e8c81a423793464f3c4b94229a1b20ad47b7422783ce1f1a083c229020e26540ae9334820f089c08384430892415c8d391b5238217ec36d86fb1212242c44588332d0e179412a8f848453041c88c87350886111486f4227820e0bec2218445060e0cb41978227045214647fd8fe720061cd423390068453265453f815d2011089e183823b0452089c083830b1386110c2238449234e46d48d7823723750c2e22197ec846f23f411b4307820e415c4ca830721220cc452e4307888a110c83987351d01041e11d82b1003e17742218447089220d4183831f06460c848328fb120e642048429091020e1b6c28c908b140a08dc45d88b52c12215c44f908f2b1a408cc5b82ad04220e541bc830a860f0c1c41b8855a06a095c8574837860e095417d80190bae4cb412845e58bf65b2a183d04d132a1114224903522a6450c2fd84672d9645644148853060e0d241a590af04ee179241ac443064a20d441b85e5069243e489b85f70daa215241bc837064a1b5422184492f8a17dc857834b04ae421442ac30710ae242c37d4837906a0c944d9483590aa0c944ca8443088a112412a883523c647b48f98277218e0d2c41b8306906b095442a83250daa26542fb88350df6240c485885310660c1c1a596cb202e09dc846483584aa2654222844924024214907803b04ee08bc8668829069620d448d48558de20ddc313873e906f215441b891a89bf05f41dd423b89be08ec7a88f8524ee2654221844504f212dc7c74f85932a0064008807d231e41ec07d8f84a31f2654221844501f63e3a83dc99502ba110c22487350a453d4611d904d132a00642e785d70022111483d90571d0209e47a8507ba09a41ec233823b132a111c8c7920b235e09e48de518fa09a17ec01a899500320044041918f04aa01f407380a310062234b43518fa09a17ec01a896f1062222cb43507ba09a00d411d89950bc2008c00c8011088a111c8fd907b235a020c8df80a301ce01f40ae8255070e09e48018319240649748c751bfa09a111483d85fb047646b44ca8803111a5a240ae90028477110c2229785209a26542f08023088a40d48a185fb007646f412a827722ee42bc41480510c2620d411d834906960c6488251bd932a00642e785d700223d4603e8f2589ca18f2740d07b08ce42324e1c15d1329170610b8033010650da26fd04d002200644ca84df00fa095422485c10fde42122e0c0110032265426f807d04aa111c2e087ef210117060088019132a137c03e825522ae17043f7c5fb2b8d170600c8011132a1124221851f02ba01f42f08023088a41ec233908d04ee405c02889c31ea200d404187ef0b81270e2a884490886147c4ca815d0bc2008c25c908f2c1208dc2e0d049252e0c6226fc9950886111c22480e709be41cc840908501f63d4401a808301461fec4019241111a1704b4344df932a01942e785d700f63c947408f310c4e18f43ef84e709be5a8487484c9209a45cc4e689c304021f54a0d517386fe576287cc44922a5413622191369e63110c22297849e4b2654221844902ba147a740c5cf0886175c2228447234e46bc8de803b0c7a1ac4363955d237d260e4c189da9acb5ce4aba4a8faa1a1322545c39109912a0ea86840694ff45cc19791c094ef499c2b14a73826a147a524c38b063104f6a14813c8b831704acb8a49211529760ae8fb0949317cc25a908e944700b42fa929122ed281622384492102154484249c78f9a41324e1c9c708aa270a500c5230f0e147a4f1c71f310926fe28c84c0932b110c222979e92df17ec8bb49638f6a1eac39e491b8c265d7a3c8c1fd0f2203c406190f88f2323249888a048b2b15b42ba856f12dd155604d854b8cb65e0a264c4c9151e63dc1088a010aaa29cc069891b1506152c4ca81fb31f6168420a8445089205cc2b885b511aa229ca0085950fe5155626d85548a9715542a584c9151e15543c8930f14b91e461088a0101a61a6c2648a8f1236) (ReplayFast.packedGroup 6 0x111c90c894d89aa13a24a3c98723ba279c1f08998803f033c54781fd2ef6039c00f85dd0886111c27491dd0556251c26082bb0b3e260a4a3c01f0bba0aac0678a8f2a56236c91b80e70022026c060968528ae275c8ea89fc846f16141a385d70bba173c2f089ef151e07f407387d30fae251c032823701e2167c91b880b10fa23fcbf998212efe0f14534865b28a1251e067899491fb63d447e89a3129923f647e89a312e523f63588a8f019e0804bbd899b07b60f8447e894701b24c1c4c54947803e17741558a1b28ae262a47ec01f0bba255c4ad88fd128d255e8ee80cf0892259c4b98977306e6044b6a896b1356255a4d9c0cf047526aea3a93f49347033c03d8994933f01f44ca498793ae58fc4c3499b87925dea4c7c0a105123d7249ed0a71de521964649405125520ae432882a92435de4a95491d8f6e1e3a48bc71f06e523f6155945691d3524409348bb9eb23d1242ec2030371216634b95ee90af434481482b7223d21060ff9444906f111c22488e308221d1c420481f83fe4da2296c07b1e5114ae54e91dd1425132634d971086cb18b4959434781960324296421187b24d0a067d0e9019e110c224883710ba5fac4d1851d0a3e215c378811d145e2ae41f58211156a0d1c1b28aab0992207449087a3151d13260b987df0616066c26481f707225a844b9434790ba033cbf58211156a215c55c8837134628bc1f584490886147c08e851d0de21784011844727f2158c534831b265a294c17e953310da21641a3837706f64bf431d89cc8423217406797eb10ae2ae45178211106e268c40f85a50bc2008c22384490b0a1f2c29593f90ac629a418d8745265a294c38a97608a57217406797eb10ae2ae43e58585106e268c51783eb0892110c28e86f10422207c2d28365155605cc3a392fb1242245c43a852b11c521861bd971690bb153440f4857819e5c7a40fc837019e110c22384491336147428f86f1023a28a442b8aa303f61c2455385750f9a0fac40f8a9f27f2298cb0c94a1265a0bf45254857819e5faa41cc6952f6520de0678443089229ca41ac7d50f9e2ae22dec38b319d033e25b80ce856b080c0dc81b583c20592067c1b50a9a033c2c781b50ada16642cd85831572268c55584e509b225cc54b950d03ee032c21c84c8819f163c0da80cf106a16f415a82110b0a169417d856d265a16642cd858314a62ae44d18aab0e2a1f2c0b9874711ce23a440e8875120e156c41b92fb10721bc40fc8a8b0e7d20de1e283e5106d20e63e5929f033a066c97d8031066255ea108c40f082a084450648358b1e06d42a68ab48b7b189c2c781b50bc2173c2ee85d7056a16f450684b5106a23fc47b8901101622bc965888110721f4c42e897325de5a14bf98857057227ba42ec4db152e216e22a940090af1f4c97797f3050e0f1416b48398b1e0ad42de84b510721322420caab27f229a241cc5e10b9e007c2ee85d7107227bc15592229073007c2ee82d905a60fbc15748358b0a1aec3e588348db71f4c35d45bd8b1e0ad42e785d70b7a25cc06c93f30c7916f68ee95dc8b0b1a5434b852d952e477450642b58a9a06d687481b52a5a2a8a0dac0cf056a1664a8684c904022a9c1e282fb0886112451485bd153e14b437883250662148caa881b510fe266c40e964a8a5b2a7c55395db265a0de452542b58b36266c067856d0a5a132415a82fb145216149968a4a8b0b1f3c1f2844708920bf41bc8a632d924fe443f8879153e2074483874706160cc43b7452d883e20da067d0e9019e14b42cd899a8a5b033c2c7859b0a9a268a148d6a502d1033e2c790e90ada111c22480cf05222a8c54f81fb27f216145318aa70e9254cc3e683d9294221a408e8917266a1bc43b74291819e15342c18aaa819f43a4148856d019e1b6c5518a9726aa132441c84d9156a07e48ee8a0d082a05cc3e984270a5a032426d897290730f9441ac59915711b6e87482910ada20dc2a6947707ca0ad2296c5a3088a112443f887703aa1b6c29691d2898b51b4bf94439881e51ec41c40cfa1d20a442b68599019e20dca3b83e507ba28fa067c1730872110c2228aa3127a2ae43a38837081e07e41f288351072207443a947b033606742ad84c50062041483191c9019e2214c1c483990fe50ca41bd355099120d622284470892474429491d8852343a414845938e3e1cf215ac599154d0a4614882b5071606d41c884c9023a0ddc1e2856d0b26266c0fc8835258e21e42104835888e11249a2830b14c64fe454f459389920f142b684470892164ca54898f03f2108443f881d268a0c2c52193f9149d164e26483c50ada218442d881d10ee220c41a8593061626ac3e78422906b0f142b6878125fe16144d18aab061707e40b9819a856b0a441bb93350f0e0ad4996830b0722164e1e284c90b7a2a7c5588a4f2952216c43b88832d922aac2c9899e86170c2c14893350de21e1c15a932d06ee0f141c884c9106e20e45538835295120e62b695db0f462474491885f110252a4b648aa30b26266a41bc56d14b2576c3d18a531246164c44096c9131d20d62b6885d10b6241c43b88830f46163c55c47a38e8e1f3c3b745bd888e11249fc8587080d0ad62f0802314910a4618583c50bc2008c22384490b3616f418c831b27f20a444cd8a9f319e1c7c55382b5266a51e4378820f1182))))) (q (q (q (ReplayFast.packedGroup 6 0x27fc2718a0b0faa270c9638879133e10924e1c125001e007407980c109c6282c4c2809b1366249ca8689c281e7026c493950d13fe02dc4a780f31416138441cca0f09ae624c50140f3aa1a27fc05b894f124e27344d980f313ee266c210887710d221fc40588dd044611044fd81a70136087ca358a0327862824a6189f92dba281c26c8a0f0a9a6032079c12513aa54344ff80b7129e26cc0d984b90136273450887cf304a21fc4058839141651ac50184d9024a2754a8689ff0f9e253cc12887d11f621fc4058223043e283c3318fd3207642d488580f30d6e096492e4839939a249c09289d52a1a27fc27084d7141e280c3318838939b54344ff820103f2282ca9b8984933315bc4cc49c3ac9a28240c4840293730cb40cc49b3924e04944ea89af844226ac25c8f2e93570884a7d4927824a2754a8689ff07b627da092c221024a249c00f498784420b44167865b01365292493c987142227dc4cd8927130a049434183c52a1a27fc0fc973509b2026c05c8a03129e108443f880b28d663d45054987924e1d844c349a78cb65cd24c3ca11130a54344fb8407134e06245044927824a249c2708a0a924f0494493897f817e1a0c8c54927924e15b420089871421249e4ca83c513ee266ca8689ff2a6e4e84505412592fe049449397e51309268e8ef9067065e45f2493c1252a1a27fc0fc8a0f0fa627dc1ee899b084a21fc46e98f514164b8c09298f5141625fc2b6857114121a2c3a8980a8a77088c11083f7267904964bf950d13fe2844092898503f20f944fb892710fe21dc40e8869134e28240c489fb080e54cc4d1811d066214ea4d3d50d13fe07e44938879120e21fc43a881d10f6217c4cd83e5043e05cc2b987471316066c2ad833109d6627cc1b89f92952281a4d1d50d13fe0f940fc81710332026cbb24125824a267e4fb899baa1a27fc10f8379313e27e2092c0bf142254344ff898313f60f34092894f2a6e282c9d1856d0ade504450441259422260c4fd950d13fe0f3450797350cb6136c501869502492666a9b8a0a932b02fcbb2497f941e1c2450886f12a1a27fc111821f13ee0f7c4bf8a0b0fc254dc4c281f9124e21dc43c8869120e262c50481890af627ec2df953305fa0764c5c89f8931715cc3d1497faa1a27fc50889f707be1bc4100897f130a260c4fd8749124e21e448392fb0ada261e2b78a0902fe4ef2493d50d13fe0f7c111821f124e0ddc1bc933913f1260e111822107ea137a4bfd50d13fe4ff4508497b81365cd24bbc0b52ec925ce1fe8221316525ae10f90a8870708841c1426182ba098229dc2231fc641b20c4c1890a75259e3ea953492b7186c13b932492af1954b1846c98d2a041a360c6c10d9260aa4a8c5fb0bda40e24a3c25b24b923f63de87af0e7121062918837808201f241ac7cf2b7a108a3c8d05f2265178600887570eb63e7a2eec9d100de25e22ebc32f2ac9173ebea93488b2b0f64658458583f607e40fb8b108a77088c110875d078514ce27c98368a5b07e40fb895e8a5715d43b844e7802207a406e80e102d2071c0b241078fa6579a067c0110e061c2caa34023a7da5e02008c0cf020e00442f0802322322924882438f871e10c2224c38f088b18ec13e44438fbe41aa1a3c7df26b508ee34d853a846f1f54a2040e7858e534a00fc68305a1006613b863c8023033c00882b10475004611b80e7003e2a3c22280cf00320044273899e846f007c5478595046e007c547841f07b60d1c1be94ae868f0d1c1bb98cf142d0d1e547801f068e110c4e9837f147d110e5478201019e0f8cbbd4347803e08dc54740e7803e2a3c0738237935e0dfc4ed40e7868e173c2ee80e7046e1a342218ab8846f0d1c11b801f151e033c22487d50b2a0f841e484430cb65d6446d88fb0a564c3c53697cb137114ae4bf97cb134d110e11b85950b9e007c2eb863d088511265478445939a0dfc5174443888603ec496444388861114794434789c608da073c2370b9e007c54785dd0ec20f8c346859509c6039a11bc5cf003e175c31e801908860044222807d1e51039e54787cf0b9e175c31e840f088a11244e68ab5306e18b42c2866315464844bbb8ec9240e23dc2998836803f2a3c2e785dd0886111400f8237068e1a344d9852b0a5a0f8c2ca8ab500f6039a2caca8f019e5df2296ca8f019e1652295c9b3068e2a3c00f8237106a033c22498370a5a2ae44bd8aa7157a5324420852a8a5b2a3c06783e30a5a5df44b9452d951e033cc12887f10fa237447d952b156a1614b2e43478a5a0d1c4d9452d8c76110c222852c868f08dc00f8a8f019e0d1c2cacab904025dec1ed8a3e888f12dc0dc4347846e2a3c06783e3068e25cc2ca932e868f18ec547801f046e20d40678443088a07f4c12887f11ba202ca9583472a3a03c211bc2370c763cc211bc01f019e173c2ee868d2fd608ec25b950e81cf198cbc6401fb1ea039c00f87d7151e033c22489a312ee25ccc1b863b09b219fc10087d512d6259c264935b12a1039ec7a8a8f03fa007c06780e713e62ad4bbd83db146d039e22184450c76136433f8f2900ca18ecc7a87d7151e033c9ad8791100a48dc96588db302654ac1198a0d27022a5a00fc8fd31ea2a3c0fe80e70fa61ac406782372a565dec46d88e1078a23ec440801f0cb6554cbbf98190d1e251c2cf84b9088a) (ReplayFast.packedGroup 6 0xb74c7a8260935f53ac96682e6929f1f44519492788420ddc99c42df94b605c44c942dd85ba098434597af05bb249c111822104c24cf4079821f129e277c4c089ed02e207ec4fc844121520e7c16f82dd141a27744d7942b13c1283617e89d893f3088c1108261267a27e24d7c5a101e61054111821f0faa53ac43f887703aa2834471494f84460884130933d13f226ba493c2612856249c4a74a0f870e0db24a7c2230442098499e8983129e2782504d2e904c1249e15882230442098499e89f9124d281634b87d128ce4bba4a7c94f21a525ae4c985751501249e11090d289bf249c2ba84de924f26742b789a089bf15cc554426189be12e4502826089bf137c4d5826089bf25ac13082b126aa088c11083e307da249c26f899292d709849aa822304422a344b583c907c229bc26f89a892d709840798221141e27444b5823514ae2824a278a6e941f0e4c13080f326aa2a34111822114520a245378189077628240be8aaf02da295c4d485a303f228ec1bc8a0f10fe1082514c223043e088485090e321ca0d2c99c8a569437261c52049fb90fa23ec43f880b01e60884bbf89fb2d09285e3a287470e925ad21abc3c706ad283e07984150446087c110837922d642f4872835305ba0752505c877259621fc20a80c903fa24ac1ac81d493371f3cbf994331289263652b899b131a248e49188812865266e4c68a4113160624526435786f2625a130c26107260984a6a8627043e09ec032898306ae03cc03d894b0d0e18ec4f8498384420ef6bb284b905a10d5e130935513c20d5c1c99355151a5d944c18a5b031229ec4cd822105a2196ca6a86270c760ef24cdc573017e264a4c3c223043e261a4c1d3550446087c4c18a45130f0e2499c4983a6aa110417e8a1e8883088c87e4357a6aa27844c3935513c22a344c1899307d6287a130d35504c20d5c54689e114b611041e98a1e88835d949aa89bd017211021abca0b070603cc1ab826126aa087c4fa899b215208d4c4f89dc94170d5c1309355141627d44ef894b13361f3c0fe97f31c36283a505d3552eca110405f96808883005c10f800f215240ac12c807d1df90d5e13080f3082a088c10f822113a226b44db8a0b0f9e0e0c4a490a91c36434c87e80c903fa110416f839d10fe21dc0ea841102760d5c387837513690ef60798a8714f61a5c1de499b93362782509c17f0b0e4eea508c63d2da5283e43f887701e61054111821f044242a486990fd046a0b7c16e839d13ba10440ea8a0d8e1e5c6a505c9d1079a26da4c3c9952d0120d610194b48d6b02fc4c843bd8f961ad2130c26113a2282452b822304420eec0be89a901e608d49aa8a8d043e42a41ee8a3a84c3088c11083bb02fa4d5413083bd13260f7c4c444ad806a55c21dec0f326aa088c11083bb02fa09841de8a09106a08d40c483e507d6278453d8573130e0b3c10f84ad097e42c2256c395043e088480c90a3219e12b486592f1247e20a425d8d5b2191261e9aa83e513c20884ae84835948a0f944c643bd937a0f944be4261a6aa03cc1de8261046a261c4d643bd844608841dd817d077a1d145048189148a2774526898d03f215cc5064261843e405411190b9044242841dd817d077a1d140c4839526aa20d44c38a0b06f60cbc19690bd218a3ee439a8260930f088c11083bb02fa06244de89c912fa1f3c0fc8986941b35f44fd94209417087c50590c3043e4054aec84b1217d282e10f9355072a06241118221077a1d141dd817d214242e480a95d1106b27844d689eb13020df42b981f91afa20d4a0f8033065e17e47758d789413088c10f8221077a0eec3da96d6940f02dc4d54a0584423cba501c65b28691ad635a94d093ff269c4c649fd840e517a4fdc65b01360b5a4d3c223043e637a00fc221003d049604d89a681e703cc10f82212d3604924fcc9f913f6277c1f3899093f70f3c1e8898093f3276450c83d5131127de1bf83c7136d27ce0a397c893df0ac400e8221001e64024eac52f12d1109605f9734824b03cc212812513aa13a24f3c57128ed276e346922293af0e7c1a983552641275610f822125b9274ec138402939b1c3c1ba49b38f9e60924cfc0cb2a69266e1e689de930b18b4083402383fa1f4c011494f929e26041e589de929f0f241f08990924f278454683d714b520e64f88a87079229aa220c3cd2fe5109607186ad2ff50496079954d0442087c17881db0f5e4dfa079c0f308822614493812513aa54344ff84e509c213644a78a0b140602843ea80cb27d103ce220898501e604944ea950d13fe0884507963f10fa23ec2128a030d2a152cbbf4425824a2754a8689ff08822614507842501e620e426d894e907358fc43e88fb0fa608849e784772446196c35b442588822614493812513aa54344ff899b1416138c4a780a110721094079812513aa088433f8f6093372734493950d2ef627fa220c425139a249ca8689ff13ee266c210887710d254dc50589f71336249ca8689ff2d46088c22089fb13ee249c10f854d140e627c91789f9298628224ccc6952efd10964d981252a1a10945048189080910964cf8a1113322844a8689ff124e10924e1c17d2d89267e092950d13fe26144938a11136610240c48a090ae610964e684250cb6507a212c12513aa03cc110922281e70494007801d01e603044e689272a1a)) (q (ReplayFast.packedGroup 6 0xcc48204f7f81c2009241ac58702fe20d27bcc059106d3d860b981fb31213d660ff936a8e43150ca5e872106313d4631a85e10eaa062a7a7c3b1080d3d363de87af0e753d262bd85bf03b2535a7a2c61b043e214a00cc61b0031187630e98029e83140c371811a80230044c604f3f8022634a798c011318519de00886769de70044c754eeb802252c2740c0112301071e00881c69c4f0044c444e1b8022619a6fcc0113091141600885048937004424d475580221d526bec011309d359600898809ab70044c2b4abd8022620a55cc0112ff92ad6008982295630044a324631802218c2555c01127b92a9e008981c82f700440bd4aa38022500a54fc01120f92a760088f9e952f0044bca4a8f80225db2545c0112cc129fe008929a94e70044a534a6d802259c2534c01128c505e6008817894c70044a4c4a5d802254e252cc0112a8d294e0089418949f0044a6d4a4d8022503a525c011254d290e0089302947f004498b4a378022520a517c01126c528a6008933a944f004494a4a1b80224b6250ac011257928460089232941f00449184a07802248d2012c0110049179e00885e6931b0f4ca61455f8dd2157c28348538022496432a986688471d8c33543098612087c77a825f10a605742114853843e3bd412f815d1f6d0c2642986d901e6088c1848235131a00dc12d9109251a459a4c6c2232072409c713903c861303cc111821f0442404485990a5213e42dc01b86d50206567c2eb890305120c22429c11d0db2088c50387f904b6203ec4790268db3087c12f8709024d108e7d3825b1fa1049e00f821f0e6a3bd41bb86f101e60e2ca86815d024e08d44c68a1514ae2914a9b8a512bb629340c48587080a02fcb734127803e0f14111821f0442427c852901121663edc08180370bde0cb40938a1f1476203c40887cf10a620bc21186d9046221e415b95fa941b007c29d84011321282601b85d6931b291400f83c5080e0e544c645d78daa175a503c223043e280c80d832d2175280e111821f068a404a424c849256527ee929840693f30624283422783ca089a4fbc223043e62e2220c1fb0881271e0fd89c693170f944c546db8d2e1b6a4ebc41f1ac927361e28fb493571d44b5b4995840261aa4c1c1fd1f5d25fe06593c8877b5aac1de423b8a9a08ea4bbd67f003d25be01d896e927b59b46dd48bd8ea2162245dc0331bf1211e2f796409073050cc1a476b83fa5e0235ac7193011165e3ea97d089ff160c27f40e78116039a2a9c01105b603cc9a84303843a0c0a264c1fb267d11063e693cc877b194493e439f8a9a132210dc21b108d0e0e1e3975c86ab24f4808902904ba3b8a1a9c56f27890b7611082d58cfe488a130c0f314320a244ec401f81e6088400f82d5289e0d5416a801f05ba098407984150446087c2cf897f0cfe27ec4fb94550b4605dc1c1894b019207fc1cf809b077a279434d946b1046201409d92cb10d20dd449592a306a627721dec4d906a90e7e13082dd06aa1f6433f92b7003a177c1cf84d909390e7e1aa82610cfe154a1c1c4e506ab0b5400f82dd07060e7c4bb8355077a11044f089dd0b2e27b4a75887710d222f40bf89eb298627622cbc4e30705110600f8383140e0b721dec2dd0b3e09821aac38305ba02dc1aa8223043e0b74130859f2436283a1aac38305ba25dc1aa801f0ba2087c2ec8a1113590e7e504838385ba09849758382873b05dca72438384420ef400f844106aa0b5407984150446087c110894b13e22784064869703fa1f4c9d890d32152386c43b839d073e1fcc4eb88e3027627344ee435585aa007c0798221289d0b5600f82230442098499e80f305aa25644c189df06aa29ac3b58a5b13561f4c04d93ea86ab088c1108261267a1ad216ac2dd04460884130933d016e0d5416a89de86ab0b7405b89ab003f0e0c2cb835504460884130933d13be0b7400f859f117a05fc4f5874b09c627b43e885a1016e486c0798697082a00742ef84db13ca5c3c24e80d30aa6196c35c945b11fe1c3c45793970a9227a22a9c2dd04c2167c0e087930a3613021aac35501e60a2400f82dd044202dc2a982bf1eb9154e110901c86ab03cc2cb8697003e0b74111822104c24cf420a821f016e138c2cf88bd1e9a22ec533817f09b616843e88a6514be1ae406988ff11ee22bc96584c7272e512453082b305725b747a48f531482154c1aa945a8b2f0e0c00f82230442098499e859725d220e22cbc4e5003d0e0e1c1801f8b2e26544fc83c9078e007c4ec49fb84c21f6416e897f0cfe4adc4f549f98ed626542cb801f13c20f3c50f49f785ba25fc27089ec932b088c1108261267a165c35ac6b513be19fc797494f9eba0acc7a346b585ba0634111822104c24cf434086b505ad165e16e826125d6165a3b5c26125d60b722cbc2dd04c2165c4ca826101e6253c1e483c7145a254c4ec8a3304021dac34b89fb2f020ddc2a6981b144d253e4a7899504460884130933d01e625645358a1903fa1a5c1ed89df13f65e041bc8a1a929f2654111822104c24cf4079894f12b229ac50c81fd0d2e0f6c4fb89df13f65e024a7c99501e608841e483c7145a254c4ec8a33129e27e24cac2dd04460884130933d14b6287c1e7899513c11dae0ff80f30d2e0324110980d2726236c32d92370ed60b5a4fcc2012eca0b4404d8a0285bb) (q (ReplayFast.packedGroup 6 0x16840ff82df12e61a0cb9a809b01de201440392372596229c96388db05ba05c416a942d2c9a1fcc0cc8a9b1286048408f84c728025124027828b0fd90b7620f80f3132e0b74c0f89fe85bf021416f9603003d0b7e17081ff0b4203cc0648175072a0214297801f078a105410a868106060b7c4c9893914e2287cb9a809b01de208c90e8805100e0a2c96588a7258e4e0426381992c9a0134090811f0fd90c0e079801f078a1f544bd93ea85c305d4042852f0da2007c1e28223043e2a544d081f705c22a041818ab70d0228b41d08a51124e087c11180f303ee0e8452896dd10b50e8607980c9003e0f141bc842110fe202c4bd80ee86071b442978175152a02144d082e1150205c4079869b0b4e007c1e2899b134a1f3c43b8a0b08210b8649f8973156e28b47fd894085bb264c9fd897c85ab085451d89352861072e4b98953103225e20bac175010a1b4400f83c501e625144b28971129607ec0b882890c6e5124241884f10962374457959b10d65004a0b87970e8a1d2c2dc85bb12da15b429881778ac613e44b44175810a1b440798175152a27b44d0828903ee0284a249405285d05d600e8085001e0304297817501e608844cb898f13c905d600f83950806102c00e800f018203cc16e8175109e4e049fd89ad046a206a0bac1ff10164c4403793fb1359021629786d1003e03cc04283fb07e20ffc0ba897913ea29bc54d8ab7051207fca24884f10164c449fd85dc82eb007c04283f107f614bc36880f3078a0b540ba8a9513da299c51682892892212c43583a105fa269c5284175803e0fc41fd80f30446087c0ba8a1913be05dc53096dd148211244db8235044a40420bbc01f07e20fec0ba8a5f0f9a03cc0ff839e82eb1f340ff80f30192007c1e280170bb21d242c689e5144a0a2422f89f3152215342dd88d911aa236c45f92cb10d248dc17282e1074a0e8407780f10f4a072c0bb81750052012c18185388b1b1d243e685a101e61054111821f0d36163442788e728920a2445289e92dba2774c0f84491359229638a881b934e27722c6c0f30f9a07fc46e880b115e54a4800931085ab007c1e280f3082a088c10f896512e2252c4ac89530b4e1a6c3e6874905125124427884b109a2374457886b0f5250041d0941705fa07144aa85bb2dba2752042c52f0da2007c1e280f3010a25944b8895f0b4e1a6c3ea977d29d651dc43f88770ada22bc263940109060b544bc856f12da05fc0c4856512b213e44ea841085ab007c07983f9080216344ac894b275625b2042c01f01e602143fb82d5156e2a541fc840114ce27b414486372892120c425858d10d653e455442d581e6007c1e282210faa4fac04d881b1536100416a89e4903703cc00f83c520051fde00f83c501e629c454683f90802296c4f082890c6e5124241884b0b1a21aca7b8a7a810b03cc111821f103626940ff87cd010a29c452296dd073e29d2042c7cd031a007c1e280f329d651dc9f5887f10ee15bc04d880b115e4b2c46489750052026c079821f0442131ca00944927020214ac688a50fee200c48d80a726ce1b1c91149a5803e0f140798223043e2a0454a8a510f9e5b74bf9885b954221fc457885a9037007c1e280f310362a0454a87cf2fe621fc43b880b25962324c0f80651396087c4c6c63b04fd206e079801f078a1f3440d977d29d651dc9f5887f0ade026c40588af119240044baca131525206e0ff801f078a03cc538881b14b60fd40c489e114f654c4a8588d511b64b2c91b9449057a51aa40dc3950ec2007c2028683084914be3688975103626940798a990d36169c559801f082a263455d87cd200a2a1c1fd83f113e229ac3a482892892213c42688dd115e1ea4a94924928021c3c2978aad08a65414552500595662a644c68abb0f9a007c1e280f328ee4fac2b7809b14262ab24c6c01f078a03cc1ff83f908022a1c53589f129d60a24a76481b81e625d43688ab31532007c1e2881b157626345439003aefa53ac43f880b115e2324800c46d2801263600f80f307fa0fcc4f88a6b01424ab240dc01f078a538c2ba80a128ee27c454383ef1466206453546d1803a03cc16d801701ca54dc27086af153263d455d8975134a07dc2d380f3019216a420a85e3004200742ef8a330da2105c10987e7103629ac0b892df155a062c3af81f302760754438898d20de29524a0c17103ee169c07980c9003e0f1420a821501de208c4028807259621a445392c728924e04a9984c731360664145804d060215cc09087ed8fda227cac6481b83ee007c079818907de2ab44f881730ae60284c14881b285d1b465198abb12ea26940fb80f30d36169c4a0801f078a10542038a8703121f3c4cd8aad27d621fc43b88790e8e15cc04e809f103a21d445792cb120e238c3b7877102de4a7c9e3940127021844368990293733d1c4dc8f629ff7026cbb34ff981e61a6c2d3898903ee28ec00f83c5082a10342038a1f05620e540c487cf286628ac43f887710f21d1c2b9941f10ea22bc96588e3120e1dbc2f893c72802512430786d104353fde10f98132ff13f9ea9b89709fc754dc5404fdda722299a7edc1e503ba601a7dfca0f02c53e3e2c5817f1f1d3ef62fe868c9f730184a8d4fb58fa24ed27d8c0a127d13ebe10280b70b363e7e55881ba9f2b025c32b82aa9f1f08149b24f85a0da) (ReplayFast.packedGroup 6 0xe4c140413b82762aca077c1ff01dd08563e886ba842703247ac419d81e6087ca4641998e6a3bea0bbcee302eb533c77c416da14a404419790b6809f3d6423796508097012c02785b12c3d0496236965a81a720644db408583fe032443f88dd1016603423b80f0809703cc0278697003e0f1404280c901a604940258a81156e5fdcaa7865b0cc6026cb9a89ec8097049406980f3010a0324027804b0d2e007c1e29537132626a4bfb954f0cb6198c04d973513010496069804b009e049409dc01f01e62adc4d083fb07e23f744f6412581a603cc027804b05b61ac4357953701e61a5c00f89a90f9604941f7898925be26443f385a9082e007c1e285e30bbe26743af87c70e1e547c4ff41258d62174400e85df0442003c06089db1301034e0798085009e012c00f83c501a60ffc1fe83f3134226044c8839d133a15fcb2c40d381e60214064804f00961a5c00f83c50442034c4cb8a7108025fdcaa7855513c9048604d922281a70214027804b003e0f1406997f11325034e3b0804f003e0f14bf887f6810b012c7f38944809703cc0278697009602144b2897112b2034cc7a89790f960484079821312a6269c4aa82fd2a6621bca92884d25622522090c17101e6034c2d3801f078a088c10f852d12be109c43f88772b364b2c208813b05ce1c3c1ac837512a90216090804b010a0634205801e8243013c0258085024204940b697d913d905b607994072fb2299a092c0f313c2501c52d412181e6032400f83c50fa63ec4bf889e4810b007c04283fd009e0134c7a8a80809b03cc0648697003e0f140264085aa1a021208fcfd51f820cbc7d3408580960634203801e809b5fdc092954e8097013c00f83c50096013404283ef0a762a34bf88a9a810b013c025804d003e0f1404289e513ea0fccbf889e0810b013c025804d03ee03cc064801f078a0284a17954f100e4b1c0428ab72d4e2a32042c01d031a003c060801f078a088c11083f3304e05b44dc8a1e809b063400f83c501e60074110800f12f20fdc1f980c11296257c2a593e48097012c4a9804b0ec20634079804f0d2e032445589d9003e0fbc7fc8a248097013c3b08189031a03cc34b801f0096103402680c911565a9c4f6404d8f96007c1e280f312da252c3a385730cc64dd4939404b809e1f2c0c4839501e61a5c00f83c5082a0ac41f7852d009625944b6895f0b4e034c0b987470ae6507c21392050cc221fc43b8875115e4b2c47193772802512430780848097062400f83c5009615cc53d97f11525012e07980c90f9606241ca869700962a0449c8a7114f6285c2d39205090a163c026965b08a6551422a8a74810b1b5c10d404d82e603cc064801f078a105410a88a9116222b496388c710a220843d4816f033a4ddc173804d0c220d6404f86d70a6a1c5a025c0f301921f2c34b801f078a0854bfb954f2fe6197404e809f10fe21dc40e880b115e4b2c0b788c925de0b9c0259301108a001c21e965b1275013e00f83c50da214bc042804f024205d408f8a67134206241f7853b03ee2aa45408ab7145a1d1c4d284df2842196c1d0411f856203cc064801f078a07fc0bb8199023e25cc1f78a1914be29bc34d8575285a5d3446a88d72596229c96384c702de538c9c0809d013e24dc079821500a2001c42292f12891047e0ff85a101e6032400f83c5082a24e45388a5b0d36062429d8a7b151a3fe40b98571285a1f3450b811f2a15066600f83c501e61f54a3b94eb27d615b42ba857110fe026c457819914be29bc53284c70fb21a043a889ab0906130428785628333062429d8aae82ef007c1e28991141a06241f789a91326137ca3b417581e60484064804f010a14bc368801f078a05dc14581ff02ea265c4c9977d29d621fc40588af200203c20bac1ff003e0f14079817503320284a17923711b621f4a1694eb151a296c3a996b482eb007c1e2857102ea51dc4f0428b81e6032400f83c513da299c4d08a81014206240fb8fb1285e2aa43e487cf100e05cc55b92c70ea6067433f856d0e121e2a0bbc121009e0214368801f01e605dc4f68a67134202840c483f303ee50bc5548ab7100e05cc26f81cba58e60a20bbc01d010a003c0608121009e14bc00f83c5044207fc0bb8981132206241f9899d1352152ca85417783fe1f94079817703320284a178805100e48dc45392c711b650b40e58a5f14de2994263875109060a2c2b685630cfe26ac28784c085171d4400f83c51d7a05b42c441cb803e06241f98aae8333277c0c489ea82ef07fc2d080f30192007c1e2841502e615c40ba89df13ca24cc1f9869b13ea2764a1687cd2a161d1c08fd74d118223547b098db0c82238c37a811e82eb07fc00f83c501e60284c76942e8243013c04286d1003e0f140798415128a2594498897112b207ec2d380d30d3606244b681730ae205d44a5817707e625e44a9942d0f9a542c3a3974d118223547b098db0cca197c471811f8de6280c2428121023e183c9994177803e0f14a3b895e82eb06244b6857102e6007c1e283ef0a76257c4bc89530faa4e84460833d31b5013e042852f0da2007c1e280f3082a05d4027894512ca25c40fd81710396169c069895f2efa53aca3b887f0ada15d42b888af03aa25e44b684c7280214c43a8848302ed013e0ba82b1010a14bc00f83c501e6105410a80c905c2)))) (q (q (ReplayFast.packedGroup 6 0x4c146df85891c410136258804c842f16ac2d683ff25a610446d1404d85aa16b42d7804d042e618c74f4217809a36fc10c82d50bf2085c1d098751b3a3a7428887631d2a1b4c37b8903120a490445988ed08aa3a442a8848d000a13da22ad6010952380492b8d6a874316b42d798631ce9085e02682d50b5a16bc10b876330c63a7210bcdbf0bf25b3c44488f50896013416a856d042e14742d685af2bf2618c72b42178bf20cbcbd2404d9b7e08641d0845508b610f42b6851d073a13acafc86cf042e184c6f98de91bca00ec197804c842f17e410b84df2d9e3a2472a832f0dfa240c2e386410c8639e4b008dfe89bf17e410b88851112171c47a86fd065e177432086430bc658046fd445b843236fc1d0843d042e15b46fa8ecb1d1a184cb6696cf110a0e74367845a88ab086426f84551b69137e10c87631b62115610c8dbf074210f410b856d073a1b3c22a96cd0ec637d474686132d9e221422dc5c70c82190c70644558ada08646df83a10a3a13ac6f98ecb1d1217742fc832f0b1209640ae8d5087431ec43dc856d0f160e846d885111d6e3b0c29481e708aa127c69543a1842e17d43d887b90ada1e2c1d08db51d8a14440f38eb90a5211542a8849f1d6111562d485ad0b56347c09a95e8874310f42d585af0ec6079c6f68da70c26144475986d30742346c26f960109523814296864325150e862d685ab1a42127c26f41e78b5216b40f385ab074234846928571174612ccb6243a18b5216bc2a684551a3908662ef8ddf1b6e37742f882190ec6179429783a11b9e58046dc95f71b9610f430988252516222c15e926b1ab212a46e343a19bbe14bc10c8ddd08b60e82297c6d30daa14bc6e8445b8b5a16bc305861308b6372a1d0c43f0bca377c2f888250b8e22e448195c924ca3744afc83a08bcb19043218dcf2c0236e22efc5df0bea17e476545df9c9a0d1472387630dfe04742b685df0a4257e470845e38b5a16ac72c92d31d45177e1a289091026040cb1a45dd8b5a16ac73192d31d6d163637e85c524791626b67940b0bc914beafc8dc085ab37bc726852f1c820b542b685ad0b5636fc710825b2d9e00ec44688332b3a3844969851c8a5f12cc72082d50b5a16ac6df8d6304b658540c9834524be040c082852f1c2115fe5668ac70ade2b222aac5ed2d11152e0f681df02d114eeb028e968a73209c2f2453580ae01f2298c5f726ae5b3a297d2d31c5d14b6297852d2c02382c6ee82bd1b7114b669582c30a5914be6c08d591aea0adc2a88d5c8a5b373c2a88dd089bf3a9c2a88eb2898f004c03e4449872254f221ad6491cb5104675c83451ba10ffe1d08db51b0e0cbc6c943a19732399c1968dde873b149cac4851c86b3007466242d58bd617bc6ef42818b321c2499b42618e2a5b42115c6730cfa179a0cec6750d0a2a9a09dc09302be5efa090c0dd01c2293a069c5f906761bec485950d313e20cc60c8c1506fa08aa026c5f70ec61fc4492404b8e42052c2a2401d96da15cc65e400f81a6254c09080d30096007c00e8221001e01344ec8a3b0276287c1f983ff04c2262406080a11eb904ee09d87d30faa28cc26e8a2c8277276407980c9003e0f14bf9887710d204ec7d8898882772764079801f07f22864a7c941514550136069812114760a04519801f07fa013450f408590fa23ec3e58697010a1aea090c0d30096136426b89530ec204840ff81fd03ee0b5409d819c8243034c0908a3285c30284a70412181a6048417088dd145a50b4a98898914560c0e0bf82dc85c3007c1e2887f2762034ca868a1e8243034c4ec85d10bbe1d8434687cb01e6088433181212869034e069828189b2012a0cec1ff1fc505b638e873c81a70a0406980f304464cb44aa816d05c208d40ce839312910b860b6822305c10b7e7a38f63065e3dda140c0d30446087ca86932d02da0a041c998132e1a0674313806505be0b861a5910d0676409a16fc0f3148a1a1c52a428181a654340b68223265a03cc064801f078a0b7c11a8a4514aa07f41408697009a539cbd8954f057a277216fc0f30192007c1e289bd139e07f41408697009a539cbd8954f057a26b20b6c223043e05b2140c37f06f226d20cec22303134484814832f21f5034e02584d9003e0f1407982210312034c3c2819d0502273c4a489bd0fa64fac026809b31b90a060c485d10bb218f436c419d8312034c00f878507fa0ffc4f789ad0db21cd44d3819d13b9034e0c4801f078a03cc111821f01a61b6409386272672067452a895514ae1a5c3e586bb12022204bf9950d1489034e00f83c501e6088c2e885df139e25244e8869701a61a344d693910cc627bc4db97f7086a26f2069c9d11292273c02580d3009a26f2069c01f09ae0fec1f789cb01a625f20c4c709050254341c98203026a05940f081e9028e062416ec0bf2d89062600b85d908c2012c00f85e3004225dc20287b70312135428384a1093e147a140c70905020b7400f83c501e654342068ff70c4e1cc49c182df28ee2a1c42c899285bf2acc4b8804d15010b7610f82dc85031c242b697eb05be2adc55989710f960a04a86896a85bf007c17089a905be137a170c01f0aea15c455782df83122a0a16ec27f0e6a09ea16ac1ff03ee2682145c203277604d40da428181e61a5c064898714a2087c0fe8379020e54d431380650437) (ReplayFast.packedGroup 6 0x14452780d5030a1972028d89f09c6101c20693e3126e02e420c83c52d3a27cc105852102260ddc39b85af253a1d141d785070152040400d80c3093a0b4c32d8051195a4dbc658405183f214ac65c8cbd198a014400e84388a57165c441887f10f222bc483852b196e331c9cb8cba929712bc4a54955867e0d047ea494b925e176449f86170c3618542ea969d008220dc4a2820b096203dca8689f3313e252429081c31fae044c0ab873712961eec4a9ca730151252e297878b0832101a089c963022525260ae8a4f02a604bc39e953d06321ecc76d81f3030a101a4a2c1351f5d25067ef8345065a4652089c52102ca044c28381e1141e12642b4493f925e186c30a85d9106e0104105851b0a1e14547d7862f313e1cd4384816503c207a40f58141141e16ac056893f12822024ba28299094e0b4a4a1cf4b20b2064c7d549418932159249fc0ad0baa0c6427185d9301e3bac20685cf126e24ee49a902b127340a419a8fa6926f2ca45b28b6116de2d9c5a792cf16d924d621e85c1a21e0cfc7e1443d86660c8487e4229a04a3d4c15e909480a342bc8ae903522863dbc8a585f9045210f402885c092670614498c181004924be41b86011e49249e0e1852102ba04bc48dc73d0e320c62481cc911942314464e823b193d231e610854d183922e62a68ca88a07140c29048b18c0222c4020849f09b61354070807c91631a84b8945418a8251f2456c41f13ae101c88748ab883605140f948a98fbe229631d935a90df05f4206486b81ba03542744205840a184a42dc20b01b207ca42ccfd71f0a3eb2429c4f92e39213614f8185284e491a425c6c7104f17f4beb4825874e4aaa411c20f1043051c0b2481b80be016c0f948078676095c5eb4805834207ca3fbce73065e39423f8c75307e61e3a3f6c92d221d1f9e049818a8f8f024c0f947c38e3e426a3dfc74907b261b23dcc0cb0d2a51623d8c39302cd1ca639481512d72632c0128a5d030a07ca026c04d1f711ea60268f448c3b013430e413b809a04ea360c04d0d811c8602688528e2f0134c1846fd809a5b9237ac04d31a91bce02698e48023013400846e7809a5c8a372c04d31291b6602698648daf0134b34417b809a05ea368c04d2e591b3e02686e48d5f0134c15469b809a6012340c04d1d991996026938e8cbf0134837465d809a49b2321c04d2cf118de02686e68c270134a7f4611809a292a307c04d2a11182e0268a368bd70134a2545e5809a4d02177c04d05dd178e026927e8bbf013449745dd809a4c8a2d7c04d25ad16b60268a1a8b57013492c45a9809a49a22c4c04d2541152e026926e8a7701349274535809a4932084c04d021114be02687c683e701340f9452da332430210cc2032ce60592054c04d0dca02a20f6caa70e79077e0268fb908bd04ae026865110a5013671a821908ca013472084710431013610c81df009a38ec2d7969d03da35ac25a8e9d0876077c2d7969d0256223441992871b9513de02b827727a111561f293a0843314b471042178baa173431e41ed809a12dc71d41df9c6a085c0268e3b03da077c22a82191a7d1156225846508a9137e0b998da8433145c0b14217809a38ec23684af08a904ae095804d1c7607b40ef81630a2e08640f681df0256058c0268e3b0a2e085c22ac4551c8261d46a084731ce9085e09584f71b4e35340268e3b0a2e39fc10b8e9708ea61d47204217809a38ec28b8218825704ac0ae8d8f042e137c08e85230a5b01342578e3a89ef137c76283451ba91156238845489bf14b426f95d709ee3884296c04d0a2a38ea27bc4df1c82112cb1384710a75137e39a812a895309d46b94217809a38ec275850b0a1a085a095ce1702560ddc3d887bf0e7904ae1bb81ed03be059402685191c750136095804d0f621efc3a0448da48222cc72f401d803a15d42b78b6a88b70b6416983a18536101a0f8c5fb06721622095c12b0f6201343df873d009a1efc0f683731c2e378c6df825703e2146c41d8e211c220e762fd83210b1107c602681ed03be0592095c04d03da077cada861b043e04ac02687b10f7e18f439e8e1b09ca07c429a804d0a95086626f8d4d08d239fa0f8c04d0ada1f0c0f881ed0b5a1efc2d58009001a1144128824f2c8a0dc492382a12c3104ae2ff839c809b04acb1c804c83cf0e44203412b809a1ec43df845b0e72013422d812b02ba09d430d839d0c7a12a410c81e708da38d20f3cd4d03ce12c42464219809a116c2b6851d2bf20e84026845b0256057410c84df88da119469f439d8ada1734300839c825707b40ef812b02c512a62b687b90f625c22095c04d04661ec40ef87bf095204ac39c44a9a8f2256a246cd530ec63542231c61b0c79116e1198735025510d62e993d2809b36fc21a8e410e6a013221ac04d08c6096c22d84350a1e12a423584771a92123424f8d44891b12c4259963d2c0a3a742468d6a89533acc25884b3093e3b0c6bb8ea7091b1904ad492712b2d10d622d804d08c6096c08e85ef0ada147c22a95f90b1211c421a445b809a584c6c74455ac4e16b42d78e7f1cea11dca978d3e882315bc59843ffac3206ea10cc56d073a1b3c7628e7f0a623752026c2190ada013428e95f9074339346df832f1c210b5616a8c1e84330e84026815d04310e8602696ea85ab30842b78c248433378c6df8d3904b2)) (q (ReplayFast.packedGroup 6 0x2b5e8ad82c120690ace6fb82b31b75253e1ed83e707d22e5215cd4fb129e0afc15c901c959b0ac4abe8acc925b24b48158f67058644c2566cdf729fa357a563c0391f4d2aee2fa97ac957312d4bf54ab793ea0dc2559c20d2d052abe4fa93ee8cdf07a433782f6955b19bc0b14aa98c6a1f7c317872f0b5a14ac2024aa588461032550c0932d511a0699581610d012a6e0be8404953319642f34a958d0209ea549c09305592a460218166951b17dc2fd96cd21391a0630d8680950f1abc367852295030bac13d4a7b975a15d42b78ba694371ef43d7873c8eaf1d5c3ad8e2693df632493a49df8c3260ca4d2c4190a5e05e62c48a1a81f3283c4d240ab81ea03e401e8179015627ba373c9df0dcd29d6553873892fb09f402b897c94e31f64af54a6f8aea5d6a4bec27d28de1f044be4a6b8dea1a3252bc65514ad299e37a875e94cb1f643664a618e36094a52fca410cbd296e93a948e94af0ebc15447c38fc61f0a52ac04d08c1294640d824a94971b440c54a459d160c624ffc77913fd29063da83ab06e128ee20e82f3248e016c50f4a3780b609424d0c013134128ce1409872945b00f43324a2b8fae197a512c6a305b603cc20e87df154e14ba50fc5dd04a1012e0e1804a94371d5c2f349a18012268250cd44d0e4a179a4a0c7f91f2611c47ef89412de6424250bc5db055928561d78404941b4f9c1e18a0b8eb6179a501c7d7135527fe3c0852e93eb1c9c39185e693df283c0f949ed85b603cc35586a713d7386c47e46538ca614ba4f4c72d0e6614ba4f2d8b105e5278e32685e693c30eb420149df875a07ca4eec2db01e610743bf86750d0a1b3c2f345418eee1dfc297406180c215024edcf15233611cc8ce49d9811e03924eac7b30f8a1b324dcc9b9239e11ac8e449b988ca11c48eb49b7954e1cea4d4c0890181269e7a6954a86cf188c1b3478d8fae1e324d2c18103e5268600a8ab8933b078c0ed81bc93371ed43d5873a80bf022c02f949a932f5a441f083e3166d184619c956680bf022c2f181ab00be18424bdc203116d1b0633d87d90d821dcc4bd43138626179a4c9caa70b5926460af81570da1263ea77813b811e04ea4c4c15f130f055c0f9497d8c761f7c97e89e30bba094a4bdc5dd0bcd25e6a37873f0c062a9a4bbcab103e525d60868024926f1d8c3b49132901f24dc407497392e63d5c2f48f5492e717bc2fa8fa292e33dbc2358f6a92db02e405b9636829357f418b8149122d25ae50a878a92d30ce419e903c92cb283c940495f8bb60c5a152c30d054a00924acc29b0cb1254e0a0811a825300c440988010251252e0828d6692931b8c713493f85a60eb416c4937868a629a497d0d7228d249e8db81931f05240e2fc80372b0d23aea88911e910723ac942405180a201ec44148ad8f821ecc39e414f8e3a053a441d52d00a218ec274485585861904c3e48079c3607b23fbc6412d85024604a80910cb91fb642a91188d972b642a68ad68a530ea41d982d6893b18dc18c4017802a005c009862f1ea110a63b4866a88470a042d643059ebe10a2095c083032600c40538e4f0005034e3aa856881530ee415740518152034c25797eb09d21b0c365849f096212cc028805700aa005400b80132d3a1804211812b0a36057409a81592f920c1439e89630f822a9c2b186590c16062c14d83ad118e24b43f69133205644a485491250a52201a095c42301a612bcbf584e90d86014402b805324aa1b2c25884b3002e1484095950d0e561cd4384852b0432101c16c85cf167504ae00b80130562488c15582a70ba610640954423895e034cbf5849f096212cc028805700aa014cb4e850f0a225f2427486b124aa627c0e18883093a40ec81e90370be2108a24ec49d0fed220e00a80130562488c15582a70bb61af428347f79faa45a47bb90f7221912762fc849d08463f3c5049106893b3f4c504910a88471d8c21195d50dfd0c168ad950f1ede452c8ab903522ba00ccac840a981a6127c25884af0966014402b805500a6005400b969d0c025f24182850f0a22627ca8697eb038613a44e6862f0d961b0c24e873d02be220c29587f70f761d5405447f7aa1a089c2d796c51b76101c3fb452b88321784297449da66e1cbc38c82191db6141c1d0c6bd080d0c1602880d3093e12c425784b300ae005c300989f2a1a5fac27486cb0d860c14290892702ba04d439e89631db64cdc553865907421032182c62f2a1a005400b851b0e561c0c70d87350e120c642c48219080e173c49a956d2055044e81a8fcd065a4412069c07300a35a740208837041624bc2ea85d90c2a185c49f8051095e034c28894bb01ee044c39b81571b76254a069c051206612bc0289037125e185c02084eb25f212bc41b85d9128a24fc30d86150baa082c25884e301ee139417b989f093a220c290815d149e25244b19461003a2f7c62d8cc5193232c466392cf196d0146497862f1296010441b892f0bb2251449f86170c3618542ea85d304165a744f9989f095e138c24e84b3096203dc17b89371106014480f85cf02ba293c0a9812f0e7a0c643e487b30a5607cc0c28093115a275c797890321fa44cc60a830501a5220e3eb953d13561e2c0ae87bb0152148204cca5d004a141c0568d5b09320262295ccad1952329c62981fb073d12761c887e30e7901464a284070832) (q (ReplayFast.packedGroup 6 0x1a3431e86170a813d7e19d902a9ebb044418d4f5b9e72443a7abc319038663127aac49d038604342904f5399420f346624e238e661abc7114e478bb6391a7a8cd0d0ade34127a2cce307a6342a79fd07723f20cbc8c44e238ebe27a26adc4990a3d27364e68858941b388c83441d983c20762504ca09101e047caec8ac68ad7356c2b5418183022832793c07f0362069c0f94e9d86365c2c36b423b9d3a3e9a088c11104753c963e087b30e813c863da96749e2b1f84c464f07875e0b4a780c2172e913bcead783b3059d3bae7398e1a9d9b0fec0e04ecb8c061bd43b9868c9d170b4c74582d89d8b2f5411b8bda9d870364b4d4e9f8d7a4aaa5c4cfc91d3e452208ad7410dc604540888b89062d3af61a2903492d325a48148fc3068a4482198cfc322420cc487d4eb7867e3ada27ad02f206613d48134eb9a4460e9c4964eb7865a43f239dc7d70e753ace19d95d89d631a2c16982d907ee568a757c3390646409a753d0291f860cb487d4d598fba3562329c64f0ca527f61fd89fc920b0ac44824e3b9c7600e401a8f3a92d325a47d38ea386763f5274fc345205d3a761a1903c9d2f10344964e679cce40e274ac25b216d3a3602b97d31d193a463ba8e569d1b197c50f4e8b8526101a744c5d7214939fe384873e95b32b6481543ed87da0f846584e79a062440419791508e531ca411196dc9ceb1b1418d4e738caa19444f44e6b84b63edc19690a49ccf3f441a291669cb7106c38f86f4901f4c1472d811f901e047a18ec3b32b620c72731d3872612468271ac03b1c69397e2e985cb0c79396e50495d9089a40f4ad690269cb301642674e578f6a1eac39c4e55af8640ea377c7bd0f6e1bbc5454e51893e158a727c58f0a4d24167ca92228ffb1ff44824d938fae364a726d0b122be096c81b4e478b9a1a3217ac2f5227514c636a85309c83141c28e4e3b9ed200c47e342bf9ee640e415f912e9c6b00d47a34e2fa9ba298a17ad0ab04b640b206cd55700ae555406c82f49c47388c19f83271fc1388e8bf832d1fe138863e7899e9c1b3f4481c832d221107660ec81b894f716c453d405fab26017a295c7df0a550a9611082a49aa715c47b040cf9c1a033a273c1db09cd2d8e7068f3e957b007c55e417b840605ea1b7cb6306dd253e4a78d5296c70f6c5b14e17aa9a3baa708c0352c2129667068a58944f383451349c19382384a6c7c6eb1b1d214e0fd92e68eb31d6442948b191620142426c0db1099216e20e885a8fe31f743f8422b9c2208aa0a5c14b23b53846272800e9c1b5bb400745dd84661772262c1f7098910e62b984389c171ef4c2a42bd857a56fa702c20330012b5e56b912a9c0340b489e82c31ed137fe7d38fd305863cea189c181062537ee7e3902d065a43fa54cc4e5001e2a626fad0ab04ae40b26f9c08f012619726f7d13f205a0d147e34a09a27e43fc8168a091f8d131e00584c69bc7378c6f2cde507be0f945b64ab786820cac8254a1186e25c0c508485d803e294c42e436d956e087c1b64ded8fbe1b0c00b852e9bd30b4c15786c585a60e9c16c414d8d7e1b1430d814c9bcb32b41f58b909bc72eac68583dd19892a8eb818aa29bbf0a641e14ddd93263cc445649cb853a0b4a4e2cf310e790c4e00f8313078108ee08a81f281e72a44961823b01e527066f082571b7526d600d81851d5d08ee4e589b5138208ec4e24dd59baa377465683d119c53776b3283dd194137565c89665170937460e185249b9f40347f69065065a45ea6e5c4651c45371e7868473227d370e2328e6a9b8311c48844dbf824e272a189c29b06260efa2cac59519350e0e1c198be940f281c2a34db989f2159254cca29153136de3ec8ef30d9a1a7479888fc9b6b024c1574db19e0e42c412c90368a3f147c307964493ab275cbb949b793e6051cb4e8168934f0f7c5e146c18c7653544d386c104f9269ea6a87d913aa52dc77989a70bbe3cc2360c2331bc21f6433d86710d8226da07ec0fd01ee07ca50cca190a5d369e55585ae9b471f7c7794d5d984a357460c480f823a203a6a9cd532df630ea220c3d908813676553987290375e24105881b10b6093a6c9caa714ea1dcc2974d8f87560c5a6c3cfa704b63eda6c0d02b2bb2448a6bbc3ab0dad299e0bf8a66840b103410284049aeb10348874d738b122a726b5c3d91859359e0c288b69ac70f2cae94d5d87ca2cea6acc7510a5d299e0f2822702fa299a6a9c3df07ba2d32394c41b0e5134ee793846b1e4134c60c08a6893a7274c206425d9bc234ec12e82571a6135463718a289a77378469d82591b853536119824d0bbb37842ee40f9807a03e40124187830e29a26a4cd5b0ac935164a78b6507c62dc21eac3d516c92d8e1e483e116c5061e0c381850ebd35063e693709a7f11dc7804d39863259f2296c52d2a2934ae35197a69a3b3d6c7a34d1ba05a44fc19790fe971310640f9416b82d63bfa084c1090c1e148a548ca91152d2dae5078025021205924facb6b17122dfc1eb8b94829b106c2f389f50c6e053265cc6550a5d327e89184731df932463ef87390f821f7c39c9815192132766af8e43058636ea648c7b50d3531460f983b90a5d0aee15d90ea983f435489e4bada05644bc1338efc973360b41544b8987920f8c5c44b6b87c20fb41ea8ce69663387469a84751c792b667e283452265) (ReplayFast.packedGroup 6 0x55fc65c9656932f00d493c481b83b62ad40dd46cb8d962fe41ed8bde8e431d4c20141318262068402680248d970fa41f18bd48ccf2edcbbe8bbe882315d420845e38f124f02126c24d0c2d0a76c518996849b138402f8167029a56e4333861b0bc60934361938914fe0a72333cab32b72059c47284e5001e017c3ef8da30c6a178c3338135100e146c28b869d0e7a4cdc7aa84b3314a638a333c9df06aa199c40d8aa48ccf2acc0b385e309ca003c6d1863510361f7cadc88e50d62017c15886cb026a04bc403863f0bb61a7418c98a50e42199c5ed854d17ad199e76d84070ec22eec239806b25aa3cfc33388f3106645dc821832520f12eee5dd833b064a3b925ddcf1306423bc2390c7210e125d3a5dcc29b0bcd2a9626c98632f3d0a763ef84e5001e258c39e865f1d022a94126408d811a0a7432c4bb58262298a552c2971fc5277e77d911108e6446202fd52d00bd265e2bd88088e3312bcb2c425d8caa1d7a079c1110631017e472816700be56e4079825d2a1a277c4cb8aa5026a1c62552c01f0e7e180c97e97a91b2628ac326883b261a24024efc9df0e7d265e079873f2a1a09740b3899713bf04d4b27499782ce04d40b380f30e7e543402f87090a36265c78f49bf826a059a12ec167026a0972480cbb717662ec41ab8bb484bb03cc39f950d2c6e0974105814d27e2007c463c0ad15210976a8680f30e7e58dca86800f01e61cfc02f825d0e121c6212ecf2f125a05340b3825d0116082c548406180c2135230bd4b728dd10261068a968543146c4df40f3829a03cc15084b927e10a8620480f305425434adc805f02ce239400788c70972185c101813302d22a3c24a8a968c2f003c463865b0c4e240415c964f0c2d24065df8bc1159e2c9438c938b0ae24f0c5de42a18812053415093f109d1231e2fe864d2c3a2a9c3eb873d1d96190c79842a1897203ce2048627029a017c47282a12a1a03cc9c388c727e2488c5df8bc1159e2edc5d781ff0d2e1b6caf288ff120215b440588812d0a4ec41e2819728e62c92463c0f309b6543420482a101e6059c0a6805f001e277ca4d808d1ff6135425b86190c7a17fc4b1980b2c5e3cbc38c40f3aa1a0a842048627029a017c07993f124462efc5e08acf17722edc3e8869501964df435d92c111fe2374236980c81e7017c46396f5041602b407949df840602c454848c7881213a2150c167026a059c0a682a104ba543420489df00be2a942e485cb0bfe3fec4b184e917761354250980b118d2eee23097ff2d192a96150840909d22a947ca846329552a9620482a1029a13a47fd863d0c32135254cc437081929fe110872093bf10240b395b9029a017c4728147258a1c744ef897b2632527431e85ff0e7a1f5c463ce970e332efc5db8b2527fa2f0a204c6c702ce178c40d95b900be239438c84088bc7139400787df265a1c7c39e96190dc635ca204c4e52a1a18bc31a88c70812488c26c85e2918f13940078a1b0d3a1a845148f310bc64bdc2028f2e8813543409a84e5001e18bc31a949b011a136429685e30a5616b42048f2e90371f7c0b381473156144c0b6471989ca003c31a87df0e32106cc4f932d0e3e1cf46a887a88e33059c09a816700be0534272825d0e32136436184e50bc63274272800f0c5e18d4a868aa512591c66272800f0fbe051c96198ab02da077437f86e11539178e5df8bb317762b3c3cc8bb88a5b1ed438c8a98854308840a6816727e24c64021808b141d09761108043011655fc50785e2829b076c9b9405f8a5a09741aa821f0c365e240b481db00be17f4bcd863d0fbe0a849c48fe31cb60532150c64d2005017e0b383550c365e240b4820311ca543415082171ff618f42ff896300be3f8c9968a2b081a5d5a02fc16706aa186c150863d0bfe258c3008ffb2a1a239412e881b2f1205a410181db00be29fc6ee88c714561032463c3550c3618f430085ff1e0a1c4446396ad1b8e0cecbc74ddd86aa23ac7fb8f5f0e223fd4b564a7f82ce0d5415088e504ba186c40d978902d2076c02f863d0bfe258c7fd950d040624b479c88c714563d6a463c3550c363c147d888c68543059c1aa861b2f1205a410181db043e543447287df0c6a0a849c4824d265a1c7c39e96190dc614ac2f083c114fe1032150c6c305420d5430d978902d2080c31a87df04ba087ca8687a912c6197c6ee93128543059c1aa861b2f1205a410181db1ff20974782892d0d861f7c10f87a912c605b439e865f1d024c4c15094f5118d400e3ef862f1d021c8439e50018c3229527fdca1b0bfe5c4a7fbc35511d63fdc7af92751fea523cb564ff989ca034402f938927a13fde4968eb908053fd613182c31e153d7e76882631e8d3776201840d054237727adcc2518422cec9fe8c189e733ce47ad8f5f226513260e684c89e0b3c1488c4e418bb6128424b8e409fdb1ab47f64ff18e3a11827f6c0e305f13f9ea1d85e69fc7186c7fa4fe18a46149c2c192d29fbf12ec2904fdd8c02118a37fc6510caa16aa30bca1b0c2d1be61d9818a8b871bfc2e186f89faf21f447d8f849f9f15bca988f5911aa0734462937684571c6c1154f059e0a098c81a4fb98dc65aca7d8c7112d765f227d6c57316393eaea478f93a4c61c442a185450c465aea7c2c6630d6d3da630097d684571c641154f61864a409a30bce5f0bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25b6506815707221c244b65071941a055c28a97eb07221c244b684b306ee41aa837c5150a1e54fca66906e9a630614698506b8962407c4968fe5184248ac60c496d881a101c4b68dcf883212c449f80fc941b146c105816302861c0c1c58f3f0726143cc1b873507221c24228906b20e2007c7df84db08ba373c5068d3b870635544a74a0d9a762832838c51b27aa0e444b693f0a0d74f5483589b1824e26c2837c50f0a365664105921330de29a269dc4771a7541ae83593f0a0db02dc702506b841601140568fbea0d32f54a3b8bdaa0cf4f8420350658f9a16ea5d1cb0f162215bc58a4b9d974615bc5ce4a6f94de5be2503d7ab207113f600d84fd140d012ea5e804aa0c70acc70c4fb7864e3f0275bc23d2955351676e8fb71e190fb61f68d4492633f1475b902a893b24c424e5061a2ba44141979034a0af2be49a58afea09b4e2451b82f2a09715c465f4f35864243fa776cf351e220cbc7764d118b4216942d38d10a08f12c4822c683030d410e23591248237046c0eb8164a08361741c15009a01232b2819cdf3059d409679c8d809be737cc52744ab89562a3a811d067065a45f2340c4f70d013cf678296fc99cf53d419a431d81260c72349c7ab0d250606010818086cb1f441b24c3399ce30ca6acc0b127710fc61f89446993b105c6ac4acd959a32726d1c5d91b4537b6328902292eb088c4ba49e38442278a4f8c00f09ca27c24e7c00f09ca273a09ec7d1027903e620c80f882931b8c0a4497d8c7625f26bbc1e51bd91a06abc8680931f55f44c749498446252221cc1f908711a4e3db8d768b8f1a4434985c69897312c621857316912dfe19a92271db52ac67be8197032a3cf20dfcab1037d0f9e1f3836f079e2dfa7f2cc25167615d46104ce787b60f3c1f48ce69efb3f948cf81931ef926565a08b491696265455f4dcb9b9642da1eac36f19360f5460c502385da5202195c32b204d40865219246a033537412387bd15453c163d68f04a01307fc57c434383fe5b8a19ac33506850c4e18c8313062d0cd68048fd5066a44ca804c337067a3f121a1d10f22420d0c7e1500382220c527e4c01d19753ede1a28ee28feb130c86d87f522993dfe38891a11efd38ee76e8fd108de3f226e5cfb7068a40425dac6d30daa440a531c23f2005203e11f8a62876b0cbc8844187856240640c382790bfa5f5c0ae815f076a085c39a838b01f603dc71d8bb501e6203a5dace1d1b9638c21dac1870e6a40640c3827902ba17f4beb82b12f3618f439b838b076a0b3471d8ab90946203c27484d51b1e40221dad019030e09e40ae84c70bfa5e6cbeb82b1157212e45da82cf1c7656ccad7880f076a16ba0c3c1872f09406e1d48406a00b06b40d185e49fb75dac26a4e5986c60eac2974c51a06e1fbc89c493188320c520c3d0191cb2061a394c29505e1061e80c8c5100ee057c0ab815d00b21a2c07d80f731b21ca433c84b50946136cb49970f0baa18844988f9f25f20e443998407070638640c34729a0323144c6c807b02ba03ec71d80f700ee057c02c82b10946136cb49970f0baa24c440792d1062e62b43944dc58fde3712779ce3b101d314634590190722635c0ae815702be0e4c1c584c72fce009c01e8679096a2ae4274900509a23bcc3998c511e9e0fd4b738fdb1c453d3e20384191e9d314616795b318a256ba779c2b12ab207cc779880e9d7b3af47e6493188325d1449888b69fd711c4830917924ba3faa779d72b1de5406677f95d70726209a80bcff12b293bfebcf8eff08e660ba6e8cdd1023d3bfe77f846d2269405613a84629e9f07cc7a7852e8a0f147480385069fe34e1c7f85013affe037c071845c944f289c9f382f09fe33fc477785c92d794016274900529553cb6796832f1e1d403681e90b704b23c326becd7d297504c60d58130a01307bc3215007ae8e149a802c71109d22ed42518f7e85e3154c178500385d6298a7fccff11e653fde0df930b1b692ed627484a3234104e609c8bb486530ca475b90269feb523c9319594965b0f1c5964ff1a70e3bbc51397e905e116562ca8e189fcf078c0ed81b89fc7154c9234fb1ae8a101a7afd2f90f823d7a7caca5d27e1165620b841907071654ab689d707053dfe799824b2f6e016c26a459593ae1654ab64f5b8b36510a473c69711cd3d1606e8f7e923b1ebc48e41af951e058a0d2c1af034a07ca1dbc1f3076e3d72269c3150e2e0c5c08884d32e1533be7ad8f4507be0f1c6774f5f828e151c50cc7ad14313d6e7a98cac9eab05fc2b2494d8946253250cc7b50f7a286279fd227063205040b14ab783fe50a24d1cab71345061e0f9860f030e14ba789c5230386273255bcab7212e0c9c8cb4f058f6a1ef43e08a189de304d498f4ee594a64c7a74bcbd316520f2c5ea4e5b879a5df2126ce970d06396c141824c9d2f3b9472dce971cb53b96141805e9d2f1a0c31d805e9cb718ec1264ddd802658826b9cb150aea2b12170c1ff05c1077e00a9568809b01340f981df01ba00926a8c71317e11f1e04787c6997317ac7f34c07801a5a7a373d4810dcd2f5e05d80b1141d2efe368949a977b043436b46318c624a4a4d3c71b1fe11b2e3658bb1134e2eda223c44703792eee5fc8237180d09761da825c8a5b1c6c2964ab5977e08dc5db4ab3a26644c43b1912c954b5d2cbb18ac493bf) (ReplayFast.packedGroup 6 0x82c05680d901f201dc03d809501fe054c00f873f115a085c53984b50a0d03fe0b2814101fe0e86780873e81ff007c30187090e065f1cb0e864b151d025607c801f01fe0364105814502ca4fc4455883900ee106c5b58095054203e400f80ff01b2082c9f88109915634c403d84e508364cb439f82171eb903fe06c80f92a82036410580ff0212051c0b282a38a2662aa14ec07b083a37cc761410981fe042407c801f01b220e452793f102a6082c384829d0b2a07ca14ec0950541042607c892d041603fc9f8807b00ee007c06c80ad02ca07ac0a08a0f2e820424c7a83a1109a0a8c70d97eb0fc21c6c14e86d8874355541408bb1182a3064c3b8c0a821324b400f83a1202621341518e1b0e12042440486ab182e16ac4dc912a874324b4aaa8709050230745d88c210a9a1fb2140c9351a7640aa07fd3f100f6036407c820b01fe13ec0a38b7f125a0a045d889c103e503fe06c80f927e201ec056820b125a03fc0a9812f050207cc3d987c50832270424e8900850303e449680d9003e02b46988ce707aa360207fc1651e26149c29181e102822ec460a8c190386157c07f837d221d088e1f68d5c824f03e416c4117955e633409341098b06126426040f9822e03dc0848223022e03e406c80ad0416546414087c10f661f140f5868b1e9d0a0632e88b70bc612d425183a10a3d088e08b810901b20a04a868222850301cc10581e901aa0594b9a8a4e84470424056820b044610743e087b30f8a07ac7a78eb1086d088e10581092e6a045c03b807301f20364056865d116e2dac1118fb10942356a111c5991ab610da084d50d022e01ec07c80d9015a082c27280f72c6e1cfc4568109042e197445b9748822f03647914111aa2e447a07cd50d2d2e01ec03981e503c2036410584e501f20594088863d0ba217f46988df305a6100a088c5d90e3634c4a9e840681fb0a04a9e40f9ad2e078406c80ad0416136c39f81650a2626b4bc240d9815a139406c818705b20e4407c84e5015a03640c3822302ae5cd416980fd10b6044420384190a010446272818707ee1e1cc7040fd81b21394056818705a65cd4111815d0416078c0f2893f0126101c534860f140103e6111815d015a148c06c84e5030e0b4c29380f902ae082c07b80fd0f821ecc3e295a5086e3d3a07cc2d3127e158408b87e681b30e44271822302ba02b451980d907161cd478980f9159a577c70c40f9844603641c5815d015a1cd429181c314663c4c0ab80fd003e02b469883d5226640ac891853121f903661c5822302ba2a4c06c8de12b8a03e206cc22302ae03f42728a93044601ec5068a33003e2974496815702ba02b41058d3102220e0c06c96d30cce3fac8974a93844628cc52e815702ba02b42938f132ab215b407e801f00f634c41c180d92da641a252ec0ad30e6635cbc24a33844601ec0ab815d015a082c2728a33080610341c587350e5e1064500852713fe070c1de971313a617446984a33844605740568a330bc61032519ca330819088e1c897b5025e04dc0568222949730b41e88b4084471394b4b8f950442088c00f89d3030e0b4a506c6030e1227ee399872d14d527e670d851c930f253c1f6898693a3523c17c8fed2e7504460f281e3022127363da87ab1d950446088974087cf0f9c1ea46f98b360a2a21aca0f0523293c0b24127a67210d41b640f3883622ac08886f8815b02b407984e5052201ec093873e935b54bcb49872525f10a46259820b015a0a424a2d53f13f5109618483792f9d0c2666e8b790ae6336a056c0ad016e273403b80ad00e6139403d812709622514110842524460c244d649cd815a02dc056895f826a5ed229acabb207617a481c40ad815a057409781370a6a007c2598f948a6b02b409b84b10a22145c09785350966257a4decf0908da45124afc0ad02ba04bc09b96971f2a0884b9a839113a514d60ae81550416088cadb89bd12be3e5452e8a4b0a692726657922b198526f620c82230752297429d49b1a45622e237cc0930df1261e1bb8fe5184248ac1c88c1892bf499c72849478d8a257c6f440ff939a0efc1ea40ad841602b49ea80fe8d6b1d4cc0540ff896603fa18ec1f302220c72093c601024d140669880fc815b12bc056442fab06359cac040f99b76383c6c589471c79036603d9555264a036442d85d3152502b622780f30a420e2c0e1807b06ee055c1c8842f139a007cbf580730416139409395591cae234c280906b01ea02b44c380f90c1e062a280c20b0a02484c534442f81e601cc105842f0ba2181430095591cae602c20684071b9e03e607a86d101f110be079852100f613940938e57085e602cb2986b50d1619d438e8aa7080600844fc442f881a101c05c8dce81e7146c28a80f3085e02dc10c442f89ca181c28d80f302ce01ec09384e3041605940a2814103c201dc28a850f0e124bf4ba085671362007c21783bf141e0e0c05684b1203e24b4480912d1fca311c828837f186d26c697e80772a1a25b60f0840d080e0f0c1108299141d049ebeb88b081e7145428d80f320da03cc38483770a2a146c378820b00e601dc03d80b709c63e3c7cf8dbf024e26c44e889c90722576c4de40f38e12145428d820b07221c0c1c597eb141a055c838896d003e41bc25984b101ee407c496894f01e6312e6238c4a81e739b47f780f32045)) (q (ReplayFast.packedGroup 6 0x54345a082610fae1f841c58733169a2d2459d80ff081a3bf4899922b02ba15b43b18ff3096237421bdc37b164a1ecc360c3930d811ecea868b4109c22d243ea8073157e07f413087ed2fe621fc40593110f651fb6a8680fe86f70f54a868b4104c201cc55f837b16921f544cf87b389b22d0a1ead50d16820dfc59d437baa1a2d041308073157e63d426e8b4d1c422d0a130c2612a5a2d22130c37b168a1534130437b828e01940398abf00de2c9459d83930e3a504c962953d29ae2d245a0894f188e4e8a130c7ed07aa2cf40398abf03fe0dec5a6906511c222041308b4b0fce2444592822baa9608ac1c9863b28dd0f561bd85b10f6603fc1ea47b384c24aec5a5437b8b7a2cf43d98b2516760dec11b87ec8f6709845a593fb168208dc1bb86c084c301cc55f81ff2daa238444086b10b62216c59e826116822654387c379167509860398abf03fe5b5446a886911c2220442d8b3d11b2217c3f3820d26aa0f1413083f316762cfca618b47193a1c745a2972506f620e2130c073157e07fcb6a88d511c2220442d8b3d0826236445f8b4d0f661c3c38d871d168a098438984eb08a622b403988a7157e22dc3a38b4727f2120c248939f168522de3e885a11302238c34b869516722d0c8d084a1093e124c4fc47b3969a1f8c1c884170fce14bc456929d168e311c3d986f112c522b6205935490b71f442de950d00e62afc5a080ff2fe5212e9168b389073549459247e78d1e1f9c5a48839169601cc1078abf10b62d0c06598f5169a1f2c42597a90c4e26dc35d97ef1689212e0398abf06ee0e44425485b8fce135c5a4484b80462d0241cc7e709c22d223f3c98100e62afc0ff87e70ada20e45a586a10d3a1a8c34f8b431672212c5a687cd073e27ac5a284fb1539212e34f869d0f6e1ebc798980b0cf61afc53a48398f7a212ca9e8838909701cc55f81ff0d1e0ddc1c883931682261459248398fce1a3c0398abf03fe311c4c097a91436189c30a93b31c3615343ac8b448fcf01cc55f868f0fce2d2caf286270c5a2c941c997a88fcf1f9c3ea87edaa1a2d023f3c073157e1a845a180cb0d462ce40ff868f0f7a0e7cb3b8b450f8b114ca5d47c1849e09323d9c7470f9a01cc9aa8abf078a07fc3b7936d2a611e3618a83170036285a18fc31f28651b6ebba86da8e431b6c9ca94ea8db30b24b0e46b58fae067433a89c48ccf0b4cc5a8299080d192e88887ef2051183e89f87ef2079178e009800b00fb01cc03e45d98bfa264a254c4a90ba30574aeb44a982ba44dc81a87ef226e40d4bd087352bb2457481a8e310682418489584a906be5cac02d853a8b7f06cc021808b058e165603980c08ac315ec27c8f490b7e1ed4b6c455f806645da298c00d002a01f2072c05301c914062c3880889c7442477c8267204d116622c8f3c893335445f043ed821a12721f3c59f0f250f565a4977d16810e864de846b1a7d0a8e38e9652853b5bfc61c42918a4212bc29140d3917a5f1c069428186de0f9c52583d484bb1d9c49b9168844f45843b29162844718dc12e852e81b303647e3420b9ad630ea102c33b0a71049e2fa93bf2b51045e892912308ca44aa07bc4711bf502a63a9878c8127024c1138655015103d6415891281ab2a5414240b7951a4b5205ac21f00c60092056cbd5265e2f6a055c78b0e421e4a03dc37f06f630a203bc0930766285c7ae4073816e03ec03d86f9016e01dc039807b026a02b427280ab016a061cb9a8fae815702dc0ab807b026a02b406a809b01ea03dc00f807f015503de04d8f2681ab0e4403d80b702ae03dc039820b026a01dc55e80ad040a04d42ce87090a4d02de06a80b700f503564af807b841601ec06a841b028a1b4408b807300ee03d40a2841b071627dc5b54117adea035606a80fb00f5035603d80b901a904261d9900281b33f4423a8edc81ab035400f807b0416036446340ff929e088a06cc39100f612e4271820b01b2550c06a80ad306e144cbed898701ad03661c8807b097212dc1c980d5015a082c27280d881f31c24bed40d981ae575c10b87351e7e5f6c820850681af327c89540d580f603ec03d80b901aa017c10580d500f65c3446340d580f612e403d80b9072202662068599081a100cb1b86b4812b15c4a3f407b8416036407c801f00f607a406a80d7052101ee07c801f01b2082c41c93f100ee025403d841b11562dac04982ce80f7036407c954101b2082c04c814702ca0a8c9f8807b09ca036407c8839012a0264105814702ca03fcbe488270e7d03fe00f80ff115a37cc16b40ff803e144c16b92f90f8237ca04cc09505624fc406c883901f2007c0568099025e293c07f97410e1235541c182cf1be638744e08dc481ff03e400f80d9107202649f88095115a40ca04cd3f100f603fc04a82b100ee03e400f80d9015a082c27281650282283c04c829907420c5438483830502360204cc20b02ca050441c80ad09ca2a3c1d087030132634207fc127012b036410580ff028e059415180ff028e4fc403d80d9012a5f24425873e81ff02549f8807b01b203e400f820b01fe051445581651a6204243019619022d0426105801f021103fe06c80f92a8202549f8807b00ee036441c80f9003e02b410584e501fe04bc52783ed0c065d0414e95550e121c0cbe3961d2ed218f44da82b904be24021f6d3f109ca) (q (ReplayFast.packedGroup 6 0x2004b1684b51c6d2f0e5e182b3072e196c0f58287057638746dd8b4d1abd2f0e32d828703d607740f282d100fe3cbc04d8bbf83722dfe1308b399672362a2a2c07500f200920f5c1eb00fe026c6c585451c3a106420b95832b8a38b472481050bee49ac44488f516fe0f8cab18ee696ff0d146dd45459c3a383c6dd8acd2ddd0d2e4b78dba83d738740f581dd083a0acc6af80351b762b341cb85fb22ee20c44008b7f1c8615146fb956f095a07dc71e841d03ba07ac5bf8e430a8a37dc1598d5f1c3a36ec2fd8397006a2b348bb8831100212b40c686c72b6e383c1e28419082e100c1a581870c952dfe70e8dbb072e0acc6af8acd169b17ec01a91771062222c21d441b856601fa1a5cde106960c8420d841d082e313c64986db192d2d2eb4781228b1b1d942f8858c969317cc5344b398322386221ed10f1e7240ac21e83392c323f12173c69705cd257e020895e94334cdcb2949b9802a003403e497982061b54af948bd8d8e25e23fbc5f50fed07be0f78a1882ab0acc0aa47bb81c622f227ec00d09f90ede3dd83b68a970acc2a548b18fb62ce2402c7bd137101863de8060830b06146ef46938f761a4a2e4c0731161092e12885d5043e1724810824a8357010c06081ab056620121a1c20100e60d0a09ec1ff02792d1e24f8e408263010c0984b45803e32e21dbc6eb076d0ca61e2832896870acc5df4b41aaae3a322abc7470ade155a567c073159d27f62c580bf13f92cfe1c498ce967b3cc4c054b3b8e12602a59cc7512ea129863f087411e2a29822bec20f0af90aae3e382aa837f007c10181be96630e4c39f4b2585b203fa558d7dd09ca003c3ec878b0e0a3592488c88d1cca20cc813910b1cc23d8a35ac6430d691b9e4888bf917be0f7459b4245a07e179c12283188c432ac47be8f8703223fa22a2c64d059261ec373445f8a8e1514310845e901b443c897826520550856078880d04292b7601e839300f903beaad80ee95b301cc56e4509b0d21424aa247f7810656a43fb86410586157c2b98126957f0b6c7fa4abd8b5e017a55dc9a100f92ace25091a0955f0c848864aab84fa1774ba94aa9b15e424a3d9c1c10f652a5e1a28538952b1d1c2b78d40952707041304a8d83d20dc451b4a7b94f65f32113c22717851bbe2ba8fac84bb1bbc26a42279566097411349d5894a1962159cdbb056639242598e531c1e12cc70e832f0a720e5e49e815d13810ace15983971c7a34d423b8e30872f0e5c0ae8e12872f0acc1bb8f24856701cc39a95b90e6a010c15989851162387471889c10832105c09a8709313227546e142b395262a34abf841b1076378420c8a951c2637dc7078e19072e0d2c1598c2695271cd428d8a9316612a56abf81e5082e06cc4e94a939bc208cc0ae827c951b0954158851b1c3a1fbc6dd4a73ab4e0aba534c03529110f8e01c95ce87af000c9a9955e879330cc1eb8cb1184a0f2465243d78ec2305c1eb83e31935297603c863c9497080c09a8a1702ca28ce039800f147d286604787e6942f05f4b6289fb072601cc101817d083228b2506c531063128160be83f92c1d27ee039800f132927e6039800f17ad27de041957293d701cc007860b152d274641d891a938b0bec99649bd94de5f3a2cec7090b3a14824dcc7ad06c612722c9c7e3070a164a494d469125126de04d82d8936b076c0f4875c8a8728642a149ad83b607a40b24995826a28fcc30499389ca003c74085a884c709d47ee422f82a2405a0cac195000500b62fc802d0676098c11749878c0627ea4c2c0732fcd260613b896780ae237a4afc05700f925561ca95608e771c7c39d493780e604b4603493583260982458cf791161244e01e96af098e243433241558366056c0aa8bbe922324441f583e517a9244659483df165d08ee56c8955047524069d7876a91c71a2c20096f6918f2aacbee48bd93a24682443d657110d22de01e80fb0cc922b63c588390e9e1d347134887954206ea42dc4d72bfd212e443844c9073266c3c5455f806656142af47e7a9a637b4297466daae2514c33647e58fca4d6a030c1e900c11ece15c85cf04c11c3e38786030c0a12d4293470f8c0a1c3c2fe85d08ebb00fc0b2470f8c0617f439f428985122812343c28500bd0f560e1953f29990dee272800f155109ae0aa81d884c30dec5a5950d168209840398abf04d60f54592875d0c4e1a1c59c98110e1e2cf23aec26b07aa2c941bd8b4b0eba54345a087d300e62afc0fe82610e7e2cec384837901fe2cf4bf9981110fe202c425426b86f62d2ca868b410fa601cc55f826104d6267c5a1426b80e62afca868b4103fa0dec5a5978110fe202c130884b083a21ec41e875d0fce26043d98b2500be52ac9c389a11be608cc7e1826f04d6189c39f8b3b2c6e0cfc88747b380e62afc130950d16820dec5a587d32a6a07440fe978110fe202c425887b10be604459e87b30c4e041c3d2835d0fdb08cca5547b3aa1a1d7439f87092c6e03fc887475d80e62afca868b4106f62d2c0fe826106ee5e0443d883d07260e2c3ae8b25167a189c9be826f168608cc11a94ab16711d763d9875d27062d223aec38b167a5434039837b07261ecc55f8b4103fa2d2c1bb978110fe202c43d885f0fa609843f389672456267c42580c303a22d0c20e82f71fb21c4429798731cc61d7462347b386ee) (ReplayFast.packedGroup 6 0x16ea8684f500fe543402d858d028a627c996838b0e3e01cc00787d70f0a150429a86bf082e5e6c188830f3022090c13b84031d3a3564772405baa1a0e2c38f805b149654f4206405b80fe0514c4f932d071601cc007840508061f5c2cf8203076e078c02d82ef0f6e1d343ba899b0e9e12fc36b8e270a620582177c07f0fae1c7c007865f0bba0bbc3c58b3d0d4a1bf41ff43b780fe1f5c7ae83b727ad16360a2989f265a0e9c910968b0b1a57d42028203076e28aa2c6d32d0fc60834b3588aa8a6b0e2c39d87c309eb10345258404897f01fc52f8bbc81eb0e0401b80f4841727d410544bd8922468225dc38b0e3e1f84bf5820f28f2146439e420b84c2358c10544ad80fe2af20bcc7b502f11156005801b05e90e5e005839686bb21ec43b885f10d21e741ae43d78e8218e440343b380fe080c4bb439780361ca218ec20f145d0bd64078e168023051400842c98aea1152155c71d29ad0a0e1c9874084bf00341868a10832b24b42e78a92830f01fc32185dd050504ae03f819504b6061c81c92151252095477a825f02be0574039812b05ea5afcaec91671c1a0cfc37196d32d660aac51682d2855701fc494825b207206540c3921502560bd412a8ef504be576419f96d302ba3834b5f916722ca43740398531122657f4b148d1c825701fc12d8195030e485449482551dea097c0af815d00e6010433282ab095e12cc24f8e4d0f6634748a7812b1cce3ee470642ab830e065425982d2830f096c0c384b12275061e12a8ef500e60aac0c38e4d059201fc16689128593254477a825f1252096c81c8037089a2234401819521ba057468e8a07274e12b20c3c07f1dea0954039825f08960aac298892904b640e40ca815d001e12fc3c48a072d7e57648b38e0d0c06061c34986e3145227a2155c92904b640e40ca96d32f2e0cfcaec425b855624a41648d1d0062065412d82551dea097cbde815d00e612bc72681930962488c72a85e9057a19b4ab883950a621d8c3fd87ff0e0e22cc40895fd000639ac27a42c989660aae15597bc84b7427c12d901c832b01fc12a8ef500e60b241cb819507663e820cac3972f7a0654155c47105e906561558707072e0b24494831d097a39543b285c31212204c0ca84bb1c990e5e16483d72da60e5c25c916487af01fc77a82c904aa01cc1d9c2c712250e5e4949039006e0aac383831d05821d0c417882d11ea23b42c642c980fe24a468e80311dea097cbde82ab0e0e04ec1cb83b307ae0b24b108395096239946e082f487af097c49482ab0e0e0c7429a83d72072459487b910887af00c472a83910ebe409c4bc83d71cca1d844aa475f84b60b0c7444707a07a3a548b343b380fe347477a825f027624a40af815d2da606441d982d9125a09847f393592cf50ece2588d1d12525b4c0c8831d05565ef417a800308e220448b39039057e20bc48a43978556095477a825f072e0e2c0e1439780fe057c0ae8073072e0ecc2f28840872f01cc298893c863b0aac12a8ef504be5ef40ae8e671b96096c238846b205a40bc176c04113090aae03f839705da5b4c12a8ef500e6097c09d892902ae057cc4f83911ce60aac15782b1142e0c740f1875f06521c1c80890b3214a00dc2f7884304611d7e3718a0c8e0f0ca498d843f046a1f9a18ec07f04be3bd4039813b072e39cc1578a17313e1cb439982ed2da6055c0af800f13120c74049875f0e0e36723afc9290652097c1c8989f2f7a01cc007843f0e161c0c91287e7046a1d7c85947e7ae62314a3afc46b21590e5e4f6807f04aa3bd412f8391313e1ccc17696d300e604ec17b89a10d5e078c384853115ba217418c8383072e03fa176c07f1dea097c09d815702be1ccc3968e7305da0aac1de87e705ed0bb603f8ef504be39cc1768989075a36d44f682f685db01fc77a825f00e604ec739800f05da0394b3789e90d531aa470d42ed80fe078c09d87330e5a261c739839102be057414982ed0d5e27a43ba875f31ce101a4c3c07f00e600f416396af0fce262227ac041130a143c27a493d87160c52494cef504be05746c38fd091cf568c7ed463f892213522afc07f0bfa1cc439586330dea3cc453542ab80fe0aaa21fc43f0abe324c1f28c988abf0fac1ee8cd0887f2dcc5b083df16f910761498a26883700cc2fa866c88332cd40508bc0830f01fc0c38986882f29b47a643bb882a239a1cbc2930776078c494434b80ea01e449942c5847e0bc2159c5f50bde45920f5c43f010658320f2c0510373127c26a407f9bc236ec03f825b037238f20eec2790b9101fe6dd807f093e12c425984af1c52390c6af87f71c6d06e603f82550b9224f203fc07f03722b346dd8e1d1bc2096c3f741b98136106a093d04505a5029e03984e880ff06e40f58e1d083207740f2841d1c3237dcad18e2900fe508cabf82a91c86357c31f85f3058a2efc1628419082e0e5c6dd855f024e0f946b5407f883a1064ad18e291c3a0ac403f82b31abe00d404189b7031a029c40088311c3a0e5c1a549b780fe0acc4db904505b126de70c807f1bc2384cadb95cd1c1d01fe4e09045136e01fa4e0c2b113822ce403f49c1883a1064ad18e291c3a01fc6dd89c10bf6157a0dccbc3050e07ac0ee81e500fe418c04d81b9059e2dfa5e1cbc3050e07ac70e82b3072e418c70c8dbb1c6a357c721896f1062)))) (q (q (ReplayFast.packedGroup 6 0xeda2c0c58102fe08240dd4577b08a496cac5448f8bd2228a116ce1f0a3600b204bc649097d00b60168097045a123c6bf8e4b095e127c6bd983b1add123e259802c805f121c73b402d901a2174426802f109601cc41288671c9617dc11684a5089a2234419802d091e3b1c4078ea8891f392c2fb844d1112233c4429241045a168c2d088430aee3ab47348767091e39c470482c702a92096406885d109a00bc4258473094a2092433c22d1c96375c4218dda90bb203404b822d10ba392a426c80d012e08b4725884d10bb35a47438e833076129473b484d90ba203411688671d8e375c01d880f1099219e42e822d1c96219c01c88431a9e00f476084651d3626146ed8255152d219e42e88671ba608b4725803b10863b02433c22d1c96219c6d78d4f1bb611c4764898102ba37c4734820584ae0812433ce4b308e210c23888cb0076490424384651bb234cc6e6987f1b9121764068097109600ec6ab484d894a3aa2421c5f71085212e72585f7012e08b46bf8d7b1087212cc234825845a3b046d28ea50072203eb058486901b025c25b8d60812f392c42185f1012e00d49bc844d108222244679847101a3a842508eb4901b025c72588430be22104406880f094214346cf480f806a17c42268889119e611c4468833110a48fc6eb928711760cbc7378e5d255620941ca8d791c0d20367258843012e00d42f8844d111a20cc7308889119e611c40684a11bad20362f888411c55025e4218e4b10ba025c24f84af101a0474407480d90ba025c24f880d0a22367a407cdcd1d52367cc23880f1cc1203604b885d1086392c4068ea1309622d44669847095e3aa2406c49f012f217472588431cee203442e8e77108608b472585a70b4a21347418763308e233c47792571bfa025c42d88b1092213e468a4097812e124432bc4f91a21025e04b8657045a168c2d285a126c2347c69493372975213642e884c901b39ecb33880c90bb392c4218e1f095e169c6c888a1119e38e2426c4a11ced115e2d385a508ad020e04185a70b4660f44264843845a3912415d87f08e6353a406c4a11d0508b62588e1f045a392c2fb884109723582116c4b10946203425c8e4b1ade39dc11684b51d5108b641588431b9a614444688330ec21c3c75284711d561b1c30c863d2c3a09541168e02909b168c2d098409087168c2d0900f30a12106c22889b2d0d20ae2fb8035089a221492098451d4a1194747480d901a392a407c83311a120361588dbd0962411c70f8eb31c291ffe27c8f548f8f1dacb8a965a8f87468447341a580e6003c0048013028606944b243b380e6003c03c807507651ea67eb89b28f3b00f4548475d828e080c1d9875d25851a1e33d86710d0d1d96b6397708ebf40d48ad8f6f22ae1fdc8a5474d84f6017a1d1c17107451d0e7d9803920e901fe03f89908d6b01fc35a474180fe262239dc07f13d5024603f80908e5301fc802471780fe1f1a383c07f116d1bfe03f89928a8701fc2a1437b80fe0dea37ec07f1225176603f85d8821301fc084407780fe01da111c07f0445035603f80d48df701fc77546f580fe400a372c07f1cb104c603f8130834b01fc0d244d380fe134a36bc07f1779013603f804c8da301fc71146cf80fe400235fc07f14fd1abe03f86fe8d3701fc535469380fe2732329c07f0ca51a3603f8da68a3f01fc28f454180fe1502343c07f1b2519b603f8b6a8ccb01fc4ff465d80fe2a1a323c07f14a9190e03f8a1e8c6f01fc4f4461f80fe294230ec07f12f5108e03f84228c1701fc3d4460580fe187209dc07f027517e603f87168bcb01fc37a45df80fe1b922eec07f0dad173e03f86d08b9701fc36745c380fe1aba2dec07f0d3516be03f86648b5b01fc32e45ab80fe190a2d4c07f0c6d163603f860a8a7701fc2f2453580fe177a297c07f0b5d13de03f85ac897f01fc2d5441780fe16a21ffc07f0a750f0603f852e83e701fc0f9409582e602521dbd4d709f25ee20b0c05911bd03d62ba81fb285a4b24c4d405b80fe1f1c15740278b7a627c996838b00e6009c0b0961900b61cc4177816680b70584996802700b64d541e496191f8a0e2c1a4910f225e40ac406843d01e905860b0831085df01fc13b853106361b5c695821682c3016c9aa802707924cb4955904f07160d2479c910f226640ac89485f90da61bec485886710660e0401682551dfa1724c2d8116804f016c9aa989f071601cc52580ff02c20bbc013831104ee13dc2e48f39109a53644968d8086230e2c39f402785de0e2c39f932d061e0e2c039800f004e389c02f402785de058402d9355149603fc996838b0e3e0d243ad8a1b095a239412a8243054a3ce4898910f2056009c1c0882b2f250bbe996830f00b6627c1c58073001e1c2c177861b0622179c5218651287613dc47242ef87160bbc343431180fe186c50585aa85df627c02b816100b64d5452580ff071601cc00792fd225e44ac23891230a3614540208195126649441e042a5854a50ea0b0d32d061e627c1c58073001e058430f84170c8e180c2f341618716058497e805b26aa292c07f82ef0cbe1f7c34686050c0640ac79c9123101a14e2177d32d061e016cc4f838b0ba6172c324864d0782078c5b188e500e6003c1a593d282c34cb4187805b313e0e2c039800f0c3617f42f389e3287623940f18b6309ed) (ReplayFast.packedGroup 6 0x8b636685410ce219ec55341d9918e197a0c8c191023e053c1fc92ab0b390646471814f25d63064039953718420fe400781d9004e06420ecc7d703a7053c039859f001e1e2c74889630a4e07744ca41918fae0f14a75887d11f61f545d8865b0eee0644611955313321adc6058c1b0c4e096c73180630c8506463eb86710cf628945538d4d082e04aa0a7c8e325d6053c11d8191039f30645d8837d004e30520c8c14f11c60f9c32d92eb2a6e08ec60c8bb118424aa443e88fb0cfe5f2c611414f91c60f9c101814f03b20ae49ac864d0e2e0ab20a7c4b907cd020e3ac8f04806b117c22e402f8bfe170c2f3402d8c32053cc3140059c66073c71f802d0e6a00bc002811d02cd00be0178035000a020c01c84a50322073e238808283233aac40784b91d9100be0178035007a0014041898504aa09e46de81f11c2900be0178e2481a70834aa140838322387a002c035000a034c1168005805a00142898d8c800b001404181cf08e236aa0e7c02f1b3603eec1b985a810700142398d2e800b020c23981cf006a001407d8d36800b001401d8035094a12e46a1880f1a9d001600780350086152c01780350b4e168c2d284a50472221492088b309e600140808489004a016474741cf806a00bc7498d4700e601642a5800f149d020e2388dd9010611cc6994083805e372401a804300e6057402c969d0a96003c0ac84d10cd900be041802f039e119c75f41cf88ca020e01781911d0a11ac73e402f832200d40418e7d005e22743f584571bce11b44c08d3c810700d425281cf0106224444f84651d82121c75240838c4e11a422b84650105073e25c8034812f29b42ff80970bcd00be01a84b9094a00bc74341c992ce04aa0c8c4b30069034e2598d98810700d46a58deb13023afa01ac0d30942034c1db8083006a3694238846508e636ac6cd987f1a5d00d601a81c90ac20edc01a81c90b02138426b9659010635843d385a70b4a2e5c67881911a25072601a84e109ae0724b2c80d3010635843d385a70b46216c6798d19039e06460c88193273611c475d41cf8106358421d8889119e168c2d085791c22381a0e4c0d30392128c0418ec108e23b220e4c0d30106128c760846510563a6a069cd6101a60724c229241110a0edc04182390c9236120e4c0d3076e020c6b085a30b423aa46cf81930af2233c44482391b99034e2c780358b46168406983d9174a169c68b83b7010635843d381c903a61e6c26d84d9163a349c05094590fde00d40e781931b0900d604180d30b4616841ec8ba51ac2169c68b84db163a02840e481d30f4e1e6c26c8d2728b21fbc1db80351b09073e2d185a10b4e034c68b84cb0106128474c84651d7500d62d185a107b2034c5d28d610322064c01687a10f36073c21b865b096a00d473788f90f0a241c3b88d28886f168c2d083d901a62e946b081910326020c225802d0de21e843cd81cf086e00d4694935f11f100d62d185a107b2034c5d285a71a2e358404180350f4e07240e9879b09b6136458e8d270142516435987ef101e37320e7c0831ac217b423888411d49034e2c180d309ca1ac41ec83b7010635842d385a30b4a168426c8b9b162e028461e86830a0a073c21d8997110a171445984f11b42064c75a41cf81a6136432b40d38106112c01684cd0562150c9db849109b6130400786030d26034ca30856303c658843708a8b09aa15dc27c82b10f42073c2d285a119da30fc58d8d230f76527c64045778c061dec33a86050bcd150e26683d91ac2169c2d08b9b014201cc58b44cd80e654341ec808308961e9c2d385a1099a30f46248c3715c64edc2488c2f0982196cbfb4505876e14146b044cd899a124427445059b5e064c76344cd87b2020c225802d0de21e843cd85a109821af432d868b2e8613342828d2d1a12248c3b645058f4e4f7c01686f10f4e1e843cd85a11a161db4972891e899b1e9c2d08ac917525fdc5c843d99ac2020c01a802d031a0f6426d84d9001e133430184a3096a14140bf80d3056215dc7154505805a13341db84b503821e141e2865b07b2136426d86f10f4e1e842d1879b0b42349c58e8d292fee1db4681891f1d9a23ecb2e8c42899b166c1ec84db001e13641db8083089600b43d385a30392074c3cd85a12ce6130426684cb092214142498d27163a51645ff85491e0a17fc1d98f2887b30f642d185a10b4e345c1db84a12dcd0f662d185a10b4e345c0bf8d110b1636e21dbc57d0a860edc041844b005a1e9c2d285a10a32144c35e8db30ac615947aa87b50f56075c0f094d71a222e7c6928ced09b6136415083d91636348c32d86932fee4114af8457d8a8600b42d185a50b42144cc1b8d1e8a8700b42d385a30b4a135c2a185130bee343a2a1c02d076e146428994b90af90ede01685130a860edc2659868876f00b428983b70a86029c2fbd85f270515862b087ad0bed150ea9685058b4616942d08d110922347a1dbc3b70ece13842488d10876f1384272800f005a144c25085a70b46168426c8d170eb20edc2ff85050c32150a1dbc5a10b4e136425085a31a2e1d64272800f0946203478297dd076d2036385802c8ecf169c2d185a50b42347c26e8d0e8107358470f802d0a3612bc24f850f0106168c2d08ea91b3e610c7504083b08a22844478d8d010660fc75a46499bae020c6e645f78f56)) (q (ReplayFast.packedGroup 6 0x44847e181911f1246cc01884af2386064cac588011062245482e4191895e44842f884b31f863d9488d91150062064c3b181908aff064c1d9457d9f86041447590591e96250c8298031076512b64af812a88bf01cc007436d8dda0db20bcc7df0c6a18bc256904d02f2195422f45798d0e36da2a1c23b2aee02d2195c341065514d630c85ab0c7e2022017c72b0ca600ba279d12f208644aa278c67f14ca1c3455844cd8eae4bf20dac1d703691226039800f1e7a18646be44878fb64e12154c64d05521d4c24384b511a5121e24484870f0a1cfa244c7d7090e1934154875304421ad2243c3930c9a0aa44c7870f0ea612c4aeb86c72e2614ba234c20d028a591a233c151142a18da1d2c40d0f650a6e46a88db10d248dc1d281cd01e1093e55984e8828701cc007814725864be40b28059098e071a072c6db186d0346624977d187102f633281ee817702f405d8486817b122405dc0bd0fbe1394007863b0d8602ec06892dd24aa078c0ed8707049a12b439785e113bd034625c862f0c76259c25687b508d2009c51b40bb89721f7c25b84e5001e18d431784d9017a18ec36180e509c212cc23381430a5e1cbc2f0875501a202ec05896e9035714742e5850681a3003c297875512ae25ac60380d111be093c01385df08163cbc62589a31b622ec20a1c4e509b202f431d86c301ca18bc252814301a2237c3e041438c6a12e43ef873d149655ac29640e5801e1cd402f803d11be2aec26380e5028603440d58964817b12e43ef84e5001e02fc6d1848d0d8602f401786bf0e561f7c2c48535097213c205ec48d0d8618ec05980bd017e129426c84b709661f7c27284cd1302237c55d80e52a1a627c14d873d1aee1d0214dc4b90fbe139400786351b4625ac1588e810e5e14b414d82c70706339c6c044cd8c7612e426684f30e3e1cbc282d313049913ce3ef84e5001e18d46d1896b078214aca1e84f195060b42266c63b09721f7c272800f0c6a368c4b584cd0a561cf427882d1209a0e1420344f189ca003c3ef83c1052e2a74374851c899b18d4272800f1d020a5c296448d890e122625c87df11fa1b32243c4e5001e12e46d187df0d9a1a7470d44698fbe139400786a326b6491c29589de88cf12dc259846909b23bbc24387df08ce139425c800f0e163592243c7352d3a0932234c4d91dde13940078c910c5e5a7498a98632e52093438e8527132a35dc1ff44678b861b8435088c288bf2e64156445d8c163fe222bc05309a910de05989ca882f241454c892c87f3070c29043e7880e1b14206414f829e543a1ecd169056e43821ddc7ef1bdd0ede272800f080a05e4b3e43b3891a1fecac5436b8afe1bbc58f857116450d8e29c902886531b142ef431186723a8a186c8eb0c950bce10788aa829f0ac40a7949d060d0b2e7b487df12c605b426c85bc853f022ca6c4229850e196c15b822885133a5c1448b2f07a22f9a144c3dd1659096e00d830d055d09461b1836b04f509063c387750f0a2cea11fc5ff0b5618f211cd0370666446a116cbd702c9023e384808e83ab3e9c7e982c11f89074e9949327039f26741d94005800a0eea0dec0052641061e00281d482f700143f94163800a243a0a8c77d0eea0f020a7cad70366543a096c12d158e40b2096c03b006e3f1a06ec13502c502d649883291f6e3e9a047d7e50b3e023c0e980b5029e12e40c340b580e6003c0a781d303dd023e0bd80b50f2606b40d18073029e074cb2a9337011e04b40de80d504f60a1430d81cf01ba356438b849509aa054423041cf829e074c04780b50f264cdc0968073001e294a0dec00f14a603742d6413392ea284205ac0b5037a05ec04781d3029e01cc007822d2846003c3de8d5914a604b60d681a30e52090c06a40b5923a023c0de942302f601cc0e9814f001e12e490c8d59094613540e7812d026602d413e41bd811e515c1fc94f10c9a080c7fb417b80e605eca9b84e882f7053c039800f0fb205ecb8395ea82f71b1c31840a5826a061a047c8e3014a167c0e9814f00e6003c04781ee814b080c2cf8073001e05f4a2b83f9053e08e40de8ecf14a5023e0a7808f02f6279412080a482f7074c0bd4187840606ecb3981e307664caa0bdc7bd2a79029605282030b3e074c0a78073001e2794923823f03c607a406d817b1dca06f403c877f1fc617e44ee8952811f080c2cf81d3029e01cc007864d0596023ca818aa1037616b43bb877f050a061c54085d8814b080c2cf81d3029e01cc007814529260294a4a87230e4e1c5c99b82390cee588211cc7532c7508b60ce854083df1f5c4564163ace6080c0b181bb03c60eca0e9c393029d073e33a86190bb101ee0e7802700f62edc1bc8bb2811f023cb10414f826a053a0d8c7530dad06464fb924a829f1f5c0e98191029e1dfc3bb85ab2f3206440a787770ce21bfa0d3c95b155906463eb831103221ef4c3941918322053c1fc88e300e6003c97595370bf208b411c82510ef21d443a781a7025606c4179811f17aa2f6c5e98bd927562f120d8c7b514ae07bc17b41a78322053c1fc88e3034e488c1018886834f238c0a783f900e654dc0d881a72cae187c9c384e884a354dc03988e3029e0fe40c8800f045a08e42cf878a847317e432d87770a82047c11c812b13ca2f6c5698bdd17a60a245e242399a9a188c1288ddd1475) (q (ReplayFast.packedGroup 6 0x2c92017c01700e601942e48531042e00bc3e487ad0f561ebc3f087d70fc61cc439b84e9016e06d40c585270a465d24b58856d096a13ac2a481f512d20b5c11f83c501fe0e0c0d28297077d0b5e57c8caf195632c47e78cac847f51dc2138cc516da1d9465e41a5878a0e0c14982d6831706d44d682190c3a1284c2d84d4816f005c039802f0fc213a439b87310f5a085c0ac865f0a92196a017d383002e085c03984c70a621724274802f016e05741c5872f0722055c0af97493176149c18c89f32d6212d42cd805909a2133c3a0852f1e9e062c1dc82bb1de502de039800f14361cf40b685cb31ae196c26a402f802e01cc2748e5f0a621724007870b0e6a08fc70d87092e265f5c24485cb129a135429a84a109220e54b2285ad07620ee49aa82d70576197200bc0730c7600bc1c8838b0d8e005c26385310b92003c01986c30e6a1cbc31a862f0fbe14bc34689a5093a50f491182d3076e0f2442c8d80805f01cc31d81a5004e256c00b802f036a26b426385310b92003ca8683290d8e18d431787df093a0dbcb3d86bf016e05e4779436f876e023c4e943298c6a18bc3ef869d100d069636380730c6a18bc3ef800f05a606943288806834b1b1c16986350c76118cc4f80730562005c29885c90c5e1f7c35f83291de500be36382d9005e01cc31d8017036a26b42638531004e256c3ef80332cf65c9cc5e85eb063100be039863b26aa005c26382b5036a1b1c29886350c5e1f7c03282bb05ae0984013895b25ba5f5401784d92d3a27cc3618b450bbe02d403d8c1906de188a017c02712b64b7431d93550c6a18bc3ef807300ca13743618b450bbe02d403d8adf18320dbc310401780e618ec298815d007e005cbf381532f9218d431787df001e201c327802f168d005e039863b007e01f402981590a761b1c0ae85c90c6a18bc00784c10d86069455d80171aee12fc553852d0b5a003ca86842308b6278407f84172049197e0ae803f00fa029c7fd84568cbb01ec9ae465b893e128424885068caf124c26a419d8fae06741e043599f9215341ac465591fa1a943544649884a0d62055c0ab0819190e07f840d037d175e03985d68373003c0dc84e88c631f5c0ce89aa8c47188c3108ca7195232b43cc8c928c472bfc82b854d15f518860fe842110fe202c98888c918a9187e3818a8b097d185e35186a12dbd18560098009121a01ccb57853a8c0b3c84b7045f78f9e50743d14239847244b20b8c171298117b61968edc837f17b40ae81be8bdb12c42eec4b3095e06520dfc073037e014439f85152fd606fc02884b10c2e13a20dfc041096612bc2ee849f08ae06fc26b84b1225a17b400f892d05b209840c98fc50a361444bed8d49189517b6258849f095e177422b8041096601f412a912d1f1a449c81587f71ecd177600f844f09661a943d785dd0a36382c53a45dd895e17722f0c1352e09024603a80908bbb12c40ca45d987260bb22ebc3930a61115e02c84568017002c3ce41b99e8a06e22a4c1470286152215ac167003e0ad401e89648b9704844d645c580e6009c60397408307060c53b45c384ee118a154c2b1004d038638284a323420aa426b84b90f0a1e0c342800f15161354070886b001e293c3d940918122293a2dec1452d2916a61a185851721169e07f8d74825304a42d2c51b0e7d118e02b846300664f422d1c95b02cd08be117948e897b12f427441a3834606b40f9457b841e550a2b0c57b0ac1168610181352a85167e0a394388b3b167c2ce8aa50fce378caf197328b3b5df42ce8b6d03ee2bfa2cfcaf9195e314caf18cac8b3b5df462c86db1985162e30a85348b132d945a78b6f03fa1b6a0cac2d9032916067718f0d0bae3be22bfc4af220d15f60ee89711ee515e641996c0806b134401a450187820eac2ee42ef86762aba14bd2d3310e070a113c793044d08c6a47827a844720044098193169505e61ca812d1d7238046ff921f1222113209cc0db149e26b2019c6a309ca003c3ef82310c761b1c3178635017600cc40381790e3e197c295865527124b7454682ef05a6017a019d50d046218bc31a84e5001e1a8c29787550e5e14ac39a868d0d8e02ec3ef813906f60f244968f67226640ac11180330bae0a1c87e92dd0b5235c2111c92d1ece44cc81590d30066175c11190fc827308c4272800f0d461cbc295868d0d8e02ecc7182310d4614bc05d84e5001e0a5ca6e81390a0219549c481e303b6036c52645018462139400786a30e6a1f7c54e85cb05210a5e11886a30a5e19bc317863b0fbe1394007904d0caa2a7409a94c50b9219720bcc2310c6a18bc31d86a309ca003c82686bf12c6289414b817912b62aec4da82f6888744ac238912284631f7c272800f26b608c435185792a1a110c07f840d09620ece891912f08e244aa118c7df26b612e435184e5001e15e411888bd0cfa29d45128aa70b86386c5338a170a024eea118c7df0ce64d6a10ac1e3103506460ff821482533f0c2588191224212bc28784b3093e23ac2be803702523e248d991b9238604142bf412989663d940c891210a1e445c2588191224212bc28784b3093e15f47e188eb025200c4082823122360ecc88a42319f860cb40c68621032645d4120950d07cd04a67e180310bea08c441881291296249a2bec57d20a9064637884b3096223ac24f84b30962) (ReplayFast.packedGroup 6 0x30140ff813101e248dc46d953120ca30042a68bfd09221ffa098c9cf00ca2652058c095010601cc56d952d180a30240e58b3504d6166c0e880c901962f3c5fd86ad016215bc60093b709224bd425e8bed1eaa1d1422984eb09f22ff4a47854d0a6e21cc17c40b180e62b6c0658bfb01922f3c35680c3012a020ca968c051812072c59a826b0b361f340ff85b928ee23545fb8869040e02c4600817f276e124497a81f3097a2fb47aa87450a7e523c17c40b1aa5a301404a8c090f9a01cc56d81ff0b72235c48388d5118a21a40658bfb01922f3c0e58b350b36273c3a3950b278a4ddc3b7848309d61bc48d080b107e22fb411493d88163166c05884b3026214920e5c575039509ae60483e917b9034604d8a12812b54b4602807315b6273c3eb82af17ee09ac041808f166a10641f0809529d6300443f87510942202c9d4819d28d603445fd426baa5a30141578bf70e121f5c18783c508022cd434589ab180215c41354331a592091a187c5990e125f8a157d7df011e1c242cc87f117da2cd45ee952d180a273c1578571180218c422442af80e62b6c20c8b3501060f3c0ff939925724b1c43888d70b2616e45f2879702e109ae5ee98f5180a4e841bb8379319e2f92123c1f90ae235b2122c0090026091c551420b862a091437a41178bb60c3c157402d89ca003c01686c30d1900b6135820b0c7644ac36384d9022e3bf406b846d0bba4494288802c822f1724b4e811684170cc4a86820a86631b0c192c4e5001e1cbc295407f80fe5362135c4e5001e0c945eb826a864b531405d8016857f44bc81c82bf064e576214ec04300e649420a1c3b9005d034e10b8a4881a313fc5454083aa5a543406980d11892020c6208c3929d621ec42f8c2302860ddc013839318562f04a9394a904660bec0958735023d050e6118c4901a630e4a75887f101621ec42f80d100e62b940418c41004e059c615806506f20c947e19725186203b4525893481a703440a18c3918460f6c1e383df040630c45028c4c81a303440698143878a4d52069c0d1184604bc62480831882153406987c90f9a009c1c8935513a23134615911907e61c241778c3105fa4122069cc49026a098408e84df188a160c0398c49023a04d413084df188a03446118143189a1c24069414398922064a4b8c3081a7020c620854d18461f743f889ab01a64aac83040d381a61472068c1351892308c61c83db010631042a680d081a7129c6d94083853a034c09a826109f6144428b812f0a364be4931831918461eb49c28c4901064e72069c0d32a6e102c62440d3853a051c0a18c39041a4a0c23480d325322f042e4812a828709840a198f51892020c19283773035020e14e89f10ae2311422780832dc1050e14e814318921424411857b05da0e34321429d80e62b941988c492a6e09840fb98f50ac2313462281730ae6158c61c829d0f9e17dc26286f1023a393a2b1c3312d4e3122205c08f02850cc60a1808f0286166413083310286102c62281730e3a4be42758563317604742ef86850f260f14b258817258e231443c96f129d630c41f98c388bbf1c740a1807315ca177c24498728bbf27c42e9867512d61e4c3e487dd078a131461c45638e12050a205c9f12dc213e43928db30a3a125c7984331828627c404782610ae23114b7087592d621c947984143989a050c2b685750ade09842b18c4482870cc40a18c39053a51da0a1c261189a1f340a38143071a4a0c08e8c232a820fac20584df2a4631120a1c20d0e3a27cc1c8814286630cc41bb8325072230e2198c203026a2082192cc2327420f6c1ef808f18990b8619882e106760c92179c8e5029a0bca2cfd4332d8e4f1a296c54d08f108b603981350406003c11641a98a5a026c0399537162217ac68481a917ea01bc31680ed101623fc05f8d09186e3e142cf41a98bbe14b409a82030726074c0d484468bd702ec29645df8bbe14b22f0ca4b011e10122efca4b011e531a2c3c4eb306d14b604795370df214b41c58ccc8a5b54dc2f086f9195a342c5098d030a5a0f142c389c319c5161e1bb8135040654dca9094c319fa21c40a39543306e5f2443a84eb0bb25bacb78452daa6e1be46568377026a080ca3c8a4b011e0e4c39a8ccd19c6342c5fa85872dce340ca90852d19f9161ea9b808f1a16292c6718203026a51e466685870a16340cc1b952119f9167e0478d0a89fb5d5427e456382fe167a17cc0c3039a4abc17c453b8e2204aa29ac6130de914b694c812a86e71b1caeb432986520dca27eccaf079a328a20bc00f1e8a13a21eecc0d18260f3460743db87ba0f6c13043d987b240f21e8c417047d0cae195905e82e30f440b844dd8eb6256221bc679086d133e0049018858b002416244a18e12280a12fc01b04bd04260f1810880ef078c03b4021804213f2122c4e50c2d087e10f824488c70b3c3d9442383fe3f3a20bc03312f9100e3eb8838877301cc37e410983ae042203bc1d700ed0cf611086fa864b0c9419e8fa885c33f5488683230661072e170942d039a072c46b43b7818e07aa1d8c08b2e310dc6202808f08050dbe19c83331f89068605f80b112ca080c0d089370e750ca699c87232c2d0b5e2b2856303c2532a14bca5b267106260c482ef1ec240f211fc63b050906963da8a410dae0dc20c5c40d0b4e24b403d40b7878a))))) (q (q (q (ReplayFast.packedGroup 6 0xbd464041e594f611f444c888102123c6478e8f1b1e2e1dac3b185511a0d042644b88db11322204324859714de0fcc7e497f306f210fa05bc4af0126056c28d873f008e144425880732fd612cc24f84e9098660dc50d812f0372523c4b181d70ace003c0ce8203041a3dc405b8f831f163e247c086d32c0e490cb1540b7b13e60dc3138073295629ec1ac842514de0de421f977d084a29bc1bc80b70a9a3e6c7cc855119ad02de19b842514de1534390837918b9024e02a8093008e0e4c25797eb00e6146c0d781e500aa12bc049851b0212057409a8393072212cc144879305b202dc4968bad044d042602a8391012604d425782890a36086472b980b081a079c0ae839302124cb4bf5807309d212cc24f893f1efe0ffc095875f09a20e8210cc0550726024c28d81af008e12bcbf5807303cb3da409781b8835f485c47e409380aa0e4c25797eb00e613a424f80931ed2485c25c84d4812701cc02a8393072212bcbf584e902124cb424f8f7f295612cc0f283c506ee04ac04a80931d8a2f545698bc503fa1f4c36d80c908ee54d2049c393265a127c7bf94ab072201cc007811f0e5a12e420284510caa13542ec81af08ce1ccc3968391095e01cc007850f0caa0cf41e08093075e202416e894483cb015414485dc80c312cc0ca4055821212bcbf5807309d2127c02a851b00e6003c39f86010a220484c1b82bb04b9015625797eb00e6127c25984e90212003c0b28167135a086402a8061008220dc0f2866d151e1c24110828325fa1f8c32182af12da355208ac073001e006c00a84348213042408a810d008e12bcbf580730a36144439f8a1b306e06e415dc61905f1042608a82bb021a0e2c18a8395008e0a2425797eb00e6105c1ff83d102121e54274849f0fe90aee25781150716489c375828900e6003c2ea85db167a043418a8047026a0f54bf5841709660ffc1e881090a520aec62543f98f16363c3c94115895e136ca3c811507f107960b281670e7e286c0a3985b03c90456a3c811489b712e41c989ac897301cc0f193d5008216ba14cc94705a60a64ae144ab8406187436744a7896e1af2162c01500ea0bd454082c488db02fc06e437580e619a20d1c1f30346406c1ba4469880e0e0c7e24463ae5e1f9a054c3f7015103e604c80f888bb5dd435b44579776198c55a444f8a9e2ccc2088571166d079e09a81e687a30ffc1c5972a8637040c0404117822e2ee418d40818102521c1474373826e25d215fc10f306d0abe2038372814b02fc2cd80a484cb1c240cec7d70339062e039813502b2054c5a1803f02ba003c013935510761c2c28d87090e0603fc0c582af04ca0f4400b898509e5099607f97692c3a43f4891902b0b4e12fc15c82bf04ca1fba0c5c13526aa1c240ac807302a62d0c0ae800f0316024415043d7830e213c17342218c661cac398873504421abc1eb4449953e13da0c8c697019206421acc3590b3902e605c8433896e5faa20ccfbb1f4d07e60fe81f91595102e0658695257e4f2a126cedf065a3c3a0ecc5ff0c3218f4361845d049902e605c84e880671b1c36184e5001e1f6431d80bb03b200cc346802f0a09101654f81508803522c274419d94361cf44b1819d266d0fce2a69528846f153411b43f18b9e0fb638b82d287d3072c34c43e1805e00f44c2820687a71e5c3cf86ba8787054420343a58dca0fb21b9c383037d0a261c982888413103410483c285130a24a868683079e0dcc0ae815f0cfe12c41d280ff081a0eca1e7c6c7051312c418740ad999a1c5467e4049851202b2005c45505ea151409b800b00910f1e09a8e04874b12e425a83a48787166c1d2c1bb15365c121b9c4b106e50c3e25a830f2fd6029a187c30f09ae136c1d295d7104e5e6c0a6894c874b136c00784d7061e0e943448679094612e425a802f0a62131c97e97a908ae009401f81b5135a15a44a684592c890e9625184b9096a5434387805f005e01cc55c92fd2f52003c29884c709d2067422b961d004a00fc10c83a4861f128c25c84b52a1a4114187802f02ba01cc1c58ab909d23dfca55898f08c65e14c6b84d130e61d044378404861f575c4138efe85f3563c4728646859b2a2c4a642af94da5ea2145c7e303d909ae07186f283031cd42ff863b04d61cac39885e50d3625241458073001e389c36f82af059a4cc4007863b0db218cc203818503021512166c00f059a18ec36c8633026a080c52e821909563622157c63b04d61cc439585e500e6003c71386df0e6a17fc1458949055e1b6417c9331080d0be647283c2855f04d43d8428b8e6218cc39585e5003e1cd42ff8806815f04d410180af056908c6c2d823084d718ec3458785003e157a105c0cb0d2a0642103c4a509a904e676e8ef9065a3b8a058c20b0bf1025604a8c092a5a3014058813917ee09ac59a859b13fa02fc10383fb07e2486c90c8c0117ba10cc5f685350ade2f941e994b284d704e45fb80b1012a3024a968c0517ba20640988bec827302c4a968c05012a302409c8b35017e2f741ef826b274215bc5098c0084d702c405f859b04530ddc1454139812a3024a9693fd1809037e11493e101be04e2114c6a714361aac70d413187de4d52058d52d00e602c40e68130816301cca9680b1026313a40398adb2a5a301404a8c090106072c59a859b012a30240398adb2a5a) (ReplayFast.packedGroup 6 0x29c2588e472f8e025c2fe82cd096a07a40df97c90a0d067609f810901c20f3c30184b1033a5874144830f04fa009c80b43cf85121cfa0dfc109059a078c24d419d89625e12070c13f02120a240538599033a042438087730a6203820c0c1bf18a104fe0848289014e19e43448181027e0f3c2518537098d04fe25882890e7e060408486890cf21234187827d2f0a013409f8625306e1b844f1418182120a240b380052bae0424144814d079e060450d85470d1219e4244823088bf004c00d821e886f543427a431782121f920eed8b506e5060e74f8182815b1b7c3ad83a080ab127c8d080a6802b0c5418b80151b5901460848da30d7e0b4a020c5c900ea18ec02081dd0c02014425786332a1a01540028537015a080c24a84c70bb6117c05b8025086e190a263c489098e616cb8084d4892b18cc2498495098e1314281854488bf0e84234865685770ba452c426583fa0aea056c45f04c901ce03980ac82f701cc0bd41b988be06e20fcc07303f1045e22f81168a8f01cc4a6428b88be0a2a2a2c45f0a89100603984008017117c00542cd80e6117c166440988be102206fc45f01bd067622f819c80ff01cc03f409188be024229fc45f0ca914f622f861e8a6f117c2e543b180e60ec2266c45f099914d603985a883db117c0f6421588be0852127c073049d12f603984bc86d701cc1b5429f80e60a7a0cbc073032d02f622f80bc829f01cc0a7409788be025a298c45f0aed07be22f81ee8023117c008431d88be0c72296c45f126514ae039971882ab01cc0aa452988be1d5a22cc45f08b110d622f84348a4b01cc5d1450980e64022282c45f0ad513fe03989d889ef01cc60344f380e635ca278c073154913a622f868c89cf117c4b244e580e626a2090c45f0241136e22f8fbe89a301cc2c244c788be389a262c45f1c3512e622f8df88937117c24d448d88be2a9a234c45f1515119e03994d888c301cca4d445d88be293a227c45f0b19112622f84f6887f117c507443d80e62ba221cc07312c110be039895c884b01cc57b441780e62c0a209c07315f110460398afe804b117c012440f80e62b42202c07315a90f460398ade879301cc57043bf80e62c221d0c45f0bcd0e560398aee86db01cc560435980e62b9a1a6c07315e90d2e0398aea867b01cc578433780e62bb218cc07316150c260398b1285f301cc58042f580e62b0a167c07316090b2e0398ac4857701cc56442b580e62bca157c07316190ab60398b10850701cc58a428180e62bf20efc073161d071eaaf87fd2b5506fe2278c0308222ffa091d13b207245945a68f72807300e40918811111215544929164801f01cc0078aa731ae195a0b6d8bb0819043e0ef978481f7007c13e404db0b6523c13e401f80b2007cb4e8619009a17fc9aa89a70e62112407d86e10bce2a2c35786530bca1964168875b079206fa026d85b02da054cc558073007e5f9c0ae985b04ee53a402c81592a8204d40a986192d3a007c08781c709ce0134217854b0e2e0d2c76d82b9059e0a042888d8082db03ec156985b0a7a05b43eb896326aa016400f81b5135a1d74141825504ee4b6c0e183bf070611a4157902b221e07c4891428380b20a0a156c05904f20a0e46f802e837f616c30c969d003e17fc2e181bf0bb61b847af41bf8bfe1cd40df801f0bce2a2c25f875b2056443c89190a9087a095c29c425d8b3200cc278422f8ada11b2110c109296d086614484a0841b1fbc82d41e783fa11720f2d02f08d640e20efc4d91dde11120ebc4e5026a080c0078a3f02c9074eaae9114837b0424a8941a19e860b0c80540c1856206f40608109034209f41dc8f2e83430ac4272803d001e068492841bd8182123408492230562009c3ef80c102125f740de8b408183030400b41798562488c0bc82ac8183139431d84c7056200f40cb83b9056a03020dec109114a18ecbee8aaa837301e410780750cd9065e09a854b29b1061e39a816682f752ac2744163826a166c0e9414b8192058c0de8851069a24aa070c07301c1042625881090d8e5e1209fd48f0c4a08bc80b836d0a8d04be26c952e821304bc8f08108825f1b1c144812f00b2269ca37412f85121a0c02f410985121b1c13e40b7802a052c23040ad96062bfc2b78afc808f0c647ab81de800b024c101820d03ae07d425797eb089601cc007811d008e056c0ac851b0e7e286c4b186270a2204bc0ce98370ace13a4258849f0372130c229948f0596627c05b810902f6378c0cb8005112622649638881033605cc68194331a510016261800516222bfc5918b07164211f41bc8029238661648d84005814207946848ccd19fa342c6818c37015a11f4209813f0f9605cc3a382f501d2061c0028c7483cb07946968d271a4611e423e80e9087107963e986db098a05cca558c84832f2b245d58b9117521ea436d826105ea2d6a0bdc5970b72236446b88e1112a4b1c440817b0a5a2e845c68b6916ea0de4bc0417b82f62a94b25852d163105ee050819702f6470c8e297872361065e2969433195233ec0c7c3eb09bd05ee2968d0119760de466c410988960dac53d81e501d226f40bd8649021211e42a68fc9173a0de42ba8cd882f726f43e99781020e21fc43b869711ba05ec1f98b9d0592065c26f8d2082f726f4207830902f652ac5ad417b831e02840bd8c4b027e)) (q (ReplayFast.packedGroup 6 0x69e31d81bc82c30e9407f40c1895e1482029cefb007a261401d80cb0896444a01dcefb02e6025c77d80cb039640a401d80530d62030425281d3223d014e46f805302c2029c10387b7034e286a0e5c02f1df505ce219802e825302cc33340cb8196444207ec255008212b2065cefb008204a2040cdc722b90156bf5850d3155013e02a858f009d0156bf5804f995a104c02a8b6503ee072c65780810d2a032c0b98cb10aea013cba64081994e072c6578413009232c402a8b6509ae32b404080fd285a314c46a91a1118a12f424193c719550156a9b80548397138412e8cb10212104c656850900aa1f345b2942d0396235446d8c19114e48dc10584d9194e4c440378bd50c76088410d8e8b18a5086e1cf94010f8a32a2105c09b195a104c05f8b65041632bc12e84d91962538c653420b817e2d94252809b0d62082c05380812341082e656841318a6597c2ba817319610156656820b00aa086603281aa8417050c09a8203104222e202ac143195a015428484130b76236c91b80ed01361be20d5c143137d020604081738092104a040cb65195e32c404080fd96ca32b42098cb1285a236c47d88d5259615d43e885090192084cbc592b305ce01945ea86270466086a040cc53195e32b420993ff183210047f891f51935015620987cd19620126c7a80fd07260e2c04787090fae066c0248b91165e2dcc037821901022e4c316924504162d4c5c580e30d5a0bdc388805513e6093c0d54081811e1c2401984d905462e2c3cc8b8c80931f5c07e82890e1226ac0cd808f037e03f41c9838b06ee0e94384822500922f845ea8bf30ae202045f882a3306e189c01984eb012a57bc3cf9470810315c41e2854d0b6a099446c8bb710be0fdcb928be6809308940cd808f037e03f41c583a50e1201bc0248cab199602042b6877902e60a8c67d87990a9a33cc2da88d9117e217c389886108a631cc26c824e82e7189c019852f1a0a1a3caf2408199560a241bb87090fae4cdc3c596550e721d143a984e90c4e338468281710322082c4368c7319e620f4111404980de08943eb819b011e06fc07e839307160a241bb83a5078a1c242b88599266e1e2cb2a83f90e721d143a984e90c4e441c0408caf009251c42c389b0810308740b9857126f6027c11a8cc9148e333c180938b04263ed47ac829b018e020211ac21d013e15c417e82ff19ca4e2cb2887d11eb20edc6a942258336023c07e839307160a241bb87091a062fd4666806f044a189c31688fd14e23422112ccad037e0e941e287090fae08d40558c370ada028411292b9107e09c211ac3c507ee338ca61886d10e220f4405826f262208cc11a8cf5295631d20cdc08f01fa0e4c1c5828906ee0e9438487d70ec2128412e8599266e1e2cb2a87390e8a1d4c31381bf078a108443b886910fe237443d883d03360d6c22b97f10db6091c244817117c6335415b8c6089132fac63682b719d5091e1e296a30a9a091c244848b02e2335c66998e913e5122e5f482b719d1122662f817118d5115e1e2842110fe202c46e887b107a0254037826f119203c411980c305ee322c1238c8686b70d6c4e4904b19850d6e1e2842110fe237443d883d2fe21b6c1ad824717b632d415b8c5886b72f646598c57056f01bc111c7ed04dd066e0df83c5084221dc434819b2d46153422b82b706b62dbc5b482232fe227ccc748b66856f108443b886910fe202c43d883d16f62cac5bb81e700de4f6407682b704e1115e1e28b8717065fc436d89f3170263a45a8435b884221dc43494c305fa2e9c1ad87a5020d066e5b68b79174a530c5c240fd81f603f2024c1bf0e8a1d4422b857102e601249978a210826287464d806f0b6a5e7414d88d511ae236c04e809f10d223149639237074615740cd80f12622040c322848b018e521222bc281124232aa132c0a104c90e9638480fb2fb505060af80928237050408d41518e3a0e4ca9e40bd82a202f208ac7350e990036006811483d30e9436b405d8f56017201ac1e90069106e4fc829e87af04d427343cf85120b62009c013099d0d3e084961c868f04243664343821222a218ac1092fb9088e2c482f4834b00c411140bd8a8202f2058c0b109a5052639a814880bb1edc0d2403580ba00d215bc2b708350a9629682a48383010439f41a78bfe14f20a1c1c10e6a06eca9b8097040604d41c98e5f0716292c0498315034e05ec1a1815700b6282415881431e5d0d0e09a92f327aa12ac77f41c18376080c1c583930126070218aca4b0716080c09a86f5062a175c9ea41c1838214ecbc241c1aa6e06ec04a8377012e080c049808f038213d43659131224644bc2388456838302fca9b81bb014e023c10180931496025c09a859b1426149c29f84c109261b420ddc59b026a06ec05d81c0837704d41018343017e06ec1a78a4b2a6e025c3ef834705a65cfc36640f781ee38321a8c9f929890d3e52581352a1a080c1b880bf0376005c9794343aa1a1782187d1e113190b3620a834f06a20f5a132c1730ae25e720dfc4d1037d08362b893f6837f0d0c132853483630a2476d419d866a24740d8878e827f08348d440fb9572025a070c59b0a4102de40f980c812f04fc07081091c8e5f1c0ce8097037e3ef432680a7270e0a244b1950d0bfa18f40139595016e34e407d874c837f038409f8109033a) (q (ReplayFast.packedGroup 6 0x5cb89422b802e5c2a112c0170c79088e00b8b6e8443005c651421d802e31da10dc01719ed082e00b8c7c840f005c1844205802e0be20f9c017172507b600b8cc283af005c68441d3802e34120e5c017056906f600b8c6e8377005c66341b3802e322a0d8c01716b906a600b8c62833b005c5424179802e2a220b0c0171461050600b8a34825f005c67f4111802e3432082c017191d03e600b8cbe81431cd428d85d080ff0284020807f1ee5028608e807f030e3dca03fc1050a2a12c400c85e900fe03f47a386111eca17642be407f8a36059c25984b10a360654313807f014e0f1ca8687090e661cb429f84f5080e3c1c1e0407f88a2146c259871931ea08241e3820f0cce136a028c92d05b203e41ed826107d601fca868051014103e609a823a81a763d404b808f01a5001600b800481a7543407c405180a25f6a03fcf771ece0d047a340518512025c0d887db0b220672023c047009600d46f78d4508e63af2025c017023e25a413c89b901a5011e01a8def1cce11c475e4035806a011c8b3913f08e24572023c035227e25a402382791e1a11cc8ae404792d2047c01a804b002e085c1c580468097012c7f04035806a25a481e828900a2005c81e804104c612cc257849f201a01fc7bb403592d208ec8b3915d023e0444786846b17120bb41c3815f02ae070cb95803503e504468b3847722b90056362835f0029031e00b80c6814f005c05341098be60422087c12b17bd042693d8924818f081c05340a1850630ec0508b9481770cac3c88327221901fe8a880378fee458a00cc017006e456c03f80170222447c08791692076031c78580bb0bfe042412b80192169042681d80370fde0e7429c82b122160ccc084913103661712088c0c71e16057401b410f818e3c2c01b810f02ba447a087c10f216a081481d410f806e031c785803f00ae11c403e827722c9042675c961881ff0e143c640c7802e00dc063807f800a44f201bc0371e1601fc89e80c788e6456a03fc037207601448b28f0b08ee456a028c051095e4582028c0171fa6014439a9169068a180401b8f0b202a42d412c89031062204c001819309663dd2028c167006f456c028903b006e44f47e9807f223e044419c8257216a256c15495d880ff005c02882550bc600dc89e903b0bf63f4c05d87350722050c72f91692d7e0ac403f817880a340ec01b913d1fa6456c0f8911f00a202ee238916480a31cd454b9168806f40ec02091651fa600cc88f88471062204c19c80372b7606f48aa4033802e0502010c41708220bd495a8424802f54343ef801700420d1a016c7091431008634e869f0f7a005c3ef84c50e71005e36180bb002e0084019805f06f600b2019c0330176005c08482d900a20c944fd840680a3014401980bb002e18d43ef810903da26fc22d405181760142059c3c502c1022606380f0804303fc0108545016618ec04480870e8212cc0874021804212cc059402181fe18ec1108021025e5e1207fc0b3096606a2059c3430166042407f81bb1e160c3c23791468377072c05981bb01fe095435881d303ae11bc8a08855205d075e78188551dc5074e07f830e839703fc0598ed108de0c3c7b541bb893e03fc0d4c63b2bad03fe0d481cb27f602cc31d81bb2f0a3ffc538840d01fe110a0e5c1a927f606ec3608642837b143c39f41a9845606f408482d305b21a74350863b044206a49f783a704b657f439f41bd82120b4c16c86a10f5e18ec18a8aab0353055c03a815f2ed613fc1d681f2834f06a45c841a1894a129a091c253207e4fba059c1bd0c7604248b2812303ae06843588255039619040599501056218ec08481a7053e48520d3c123047d068635882550396190405981a72a0102ce31d86b104aa048c0e581d3225e21542fa911d06720cec0d0928511e620cc4b780b31f4a3d0c28d8f9081670ce431d80b309663ff2059c3210c7602cc177851b230d02ce0d9825d02464fec206844501660dcc02b823e83431ac412a863b0246072c88e833b06420ce40e9912f10aa042490a820b03423e94b218f7a841716fc7e841d38c8217d41609285144654044798333106625bc06541cb8396048c31d827d093e6284bc241cb8c76453a091c1230966042431d86b104aa06f40e581d310aa45920e9c1230c76127c8a741cb824618ec0e5849f1f2d072e0de863b03963b540848fa304aa1ac432095131445072e0de863b021225cc7d1812304aa1ac4a89849f1f2e4a140ae88f30af23d0a0dec63b2071048e0de81d3021218ec091979104aa082c0e5912f043623cc419896f2071086e3589285085212dc31d84a52419072e10581d304aa1fbc0e5812302aa082c0e9863b0e8618ec358955d094a420a105c63b2072072c31d82c1225e042412e821b0416485210dc63b062e06ec206420b8246039c04581cb02aa074c31d82552e4e0a9c1d386370ff214e20e9c63b2275072e091863b04aa042435882b1094a5e440e591f723d641d43209285144623cc795883302ba5b047fe41cb856218ec12a81090396042431d97910246129425b82b10d62074cae592850cd648348788769058e44ba0e9c2b10c760954479883312de074c8f082731dd1074e31d8255056223cc419896f11e2222c4c6815d0e8624920e5c7ef2131048e31d81092a2618ec12a8109024506f631d810922c9) (ReplayFast.packedGroup 6 0x2d84996989f030609242418497092213145b3873f0c4e102a081c237001504060bf82dd007102be00581af17bd0096005950d009e4e8c9158377078a0e9401c80df015e009207fd34d11ae241c96388d510d207fc3e8989b2a92084495a9533013e040c474828e8073022c01c800307a2107c00580ff274648ac1e280b306ee058a07fc56d0072107c0018097072603e416a8fe509ea20d207cc70903dd00e620f80030016025c03d922b0ada00e41b884f50ea62cea01cc0030016107c03d922b074a0b5441a8fe480534b8c46a92cb0d2e4e34af687d12cbe084ca1492ef125600a415e8399073600e41c088630c19022600581fb01ce4b8c0c68003009e51dc9fe83c5074a13c451e8a39027a275a033c0670111039e00180830016039c02780ff07fa03e40dd40ff81ce4d5402740f982c2050410283ef07f608841f4822281cf107c0018083040a002c07394eb10fe237407c8049037503e610281ff2a6250b407c83030445039e20f83c5074a06ec1f282651496088a055c54d0a6632ea043c709135500ee00587d103fe237440588af0b760494988401185ea088c9cf8b668017021c00884112a1a013c0fe81ed0fa6008c213887710d25fc465a800b0092331459886270db63164a55948b270e09dc6508287035650945b6400b882207b4a868023009e0044bf88cb50076002a02cd01304c500ee027841103fa07b43e9842710fa23ec31386db0d76316434794ab0c164e1a005c709009e10440fe81ed0fa6008c213887f1016002c1bb80972f5200ec0328079119203b462c809b08aa0f5c745403b80160ddc0b380052bad00465ed803b2a1a013c20881fd03da1f4c011842710fa23ec00886ba807718b40f64023878a0e946f18a4b19dd0046a868bdb082207b40278011004601246f181e68047002ca86804f17b610440f6837d192a627c119803b0f3e1a5465a886900222db499682fb004601bc0248cc5286621ec43f883d101609b40769287105249046c8859f294632f2011cb6d194237541d14011882207b4005950d009e0df464a989f0466008c62c871f06ee0914008403b882207b4005804f06fa3254c4f8233004631640a281fd0fa621dc47b93b10d760f1434a83a5196a378c1358f5280471f4c34b8865125609a4424400b8016008c1c8804e804707b401d8bdb0c5a104401187d303fa260c182829b18b100ee0438023001607b4208803b009e1f4c3b58901133e54d404d8cb5039a07440648c5904e252ac1518eb7194208cc1e78287192a0f141ae403b871a002a011c00b082201bc1c98bda8017008c0b380050015008e03280cb0896002c0f680972232059c03280cb08e2008c73f91c720b6331433195d88047059c03280cb007609541b1400b826a1044a86804f0092002c20881ed009e1dac43c8907004632d46628b6d22264bf439f86f10996262c65e95d7007e01642898504801710440f68627083e066c66287a9184204d45b681f70d9232d4083869718b2038c34780ab00ca16b40ac89010216026c005802e8157378c4ed8271080d022ea86804e810f000c610404589f20aac0f08564807b1c2420140398d2e032420a82cd029500969aa83828037020c001c0ab09660ac405580fb0032011401e80030c2a00e400d80250116307c2f98087025a0c1c20c844d110a490442b84b901ce09540f8901d206211c423295a1242a24bc261931481cf0ac41dc401b80360f5c27b4039800602ac02282b1007a18540ab815f0b9e00942ca80330072039c0db900700060ac41de8636807302ac022803d0562000c30a815702be173c01281010b2a063407d8019010e106401c83d9096617c460f804707c500e615880ab01f6000c022803d02ae057c2e78595010e006420c8615004a04040c68735007200cc60f4045815612cc02280fb1dee03fc1834045aa1a011404382b1000602ac1a883b102d90116055835105620ec4022400381f624b4797808b010e0ac4001841b08ce00f425282032a6e12dc223899d039e05f405389850f85000e07d892d0966000c022c08702ce1cd4aeb400381f624b4797808b010e0ac40018045096e149a022c0450a56080c26d4003810e08ec07d892d1e5e022c0ea80190562119c0c684b3025a000c4088889124a40b41609122810f04d404380fb056224b414e8f2e810f04d415880ab008616fc23084e5010e16b407d814f1dee001407fc473183d02ae15882b9086e0ae415b82b1058603fc70082c3011e54343eb84af01550b1e39f82b5808200140b340ff85720b0c00c82b7243e17c4911808f0ec20ac471a844d111223d437b86d5056a57d4bf082b90586488c04782b11d7203fcafa42c3812e1e2424342b981f624b215bc2b1056e24b415c80970c0663d41a7407f80fe3db215bd50d05621c2427a42b5a04e0b0c7b142a9882e01bc5ef42a7828e01542bd42a3a70e029a14fc4c10922029a099c38b313e051438f802702d251e402b803f07e204ca14dc23302f509e63cf83d3091e1ae2139c203026a05920d7cbd527fa2ca200bc017035d024e00b809282f7005c0bd41f9802e07e205cc017017109c600b8400812b005c04a4265802e13f2041c0170105093e00b824e84c7005c25e425d802e3da212dc01714f5096600b826284af005c7a84217802e085a123c0171cbd08fe00b8596846b)))) (q (q (ReplayFast.packedGroup 6 0x1a412b8525301a18b403788d911b602dc44a923711f60314240805916925f2a034c18d0072009411f8031000616cc46c88db112a48dc47d806903a6341c0ef862d009e01bc02c80b7090203145344069804a08fca9685b311b623ec46a88c511b2225404b8031000601a40e281f503fe024c10383c9050606ac3168365017e4f14032834b090611fc2608453049d01a6012823f0b66236c47d9237031a00c4001800100b2081c1e48365017e0d2c10c952d0062081c01292ed08a6093c7ce405980de03b2000c025047e16cc46d923711b2225401880030002081c088806f0e8e4c44078821b0186073406480c53122087424186ad09aa114c23f847b0c5629a2000c025047e16cc46d88fb11aa231401880030c5a0d94be593b30d2a016421c842f050600041a58319009e1fec92085c71b22155c27584ed055e3e4ca5540598c5a4ecc34886950b66236c47d83d311b2225403780b7090207340629891287e496cae0404f8c52198435b4039806200e4037804e80ab15d42208211256a54cc18d80f4809f54b401c8065004a08fc0188207050618b40d581bf059613cc2dd93b311b2235446b86970d2a225443492c706960c6413194a308a60efc23c87bf04222054a994045847e04441418c79156e603201cc04f004a08fc02a940903fe00e401885bb11b648dc07880c300b207cc5c592ed0d5a011202cc055004a08fc0ff85bb11b648dc06880ec809f009402a81ff007208fca96803100b2029c2dd92f511b61edc91b80f10186032431f804f043901660f98b53019202da02ac03900060f2418182ca8073009411f952d0062134401c82070506214c46d88fb0c5a506c1b2845304c60d2a01cc025047e5024a9684d1006216ec46d923701e2032401c811119f231e424891a1009f114c316941a807354b42688025047e16ec46d923701e20324076803111b2225402780390c5a11ec10e845304c500e604d952d089600e2027c0250aea08fca9684d10b76236c91b80f10192030ca04804f283601162298044809f1a3caf2821b0d5a0872022d52d0c7e029a01cc0970b060a7a012d52d055a01246858045031a379401884d103ae1f2c3dc8cf52f1631d435680e30c5a000c61b8097009e178c4dc83e1007244bc02b895f080e1174a518293004a093c4f99644804b257c265948f0e22189426e84fb071613144b18024809f54b415680491a1601140c68de5006213440eb87cb0f7233d4bc58c750d5a038c0378003186e419c77e4045aa5a069a01dc32d1e2100e609580319376101404a803b17e200e43e881ff006201241f994c900ca01a40358bf911aa235c5f788c5258e06ac597857500161b9c40c816f17ce528c5f993c72c9a07aca85403b828e27ccc1b803b17ea083c25d97eb0126002c0e18055054e135cb4e850b128100ee04a8405306e13ac0a3871d006201240328bf9298a535c59798a917e500e6a968bf4806310140248bf9012a00c4c1b84eb084613e45f94031880a01245fc80950fa216c45f8854d07e6532405b88d911aa2fbc0e680c9117e23145e4803108a6523cc4f849880634684131848306a62fca016cf3703263b62014c93b0015009632c860907410086170800a803f5d0448d401d866a002a008c819001754b400880390016025c00e808f05ea0e9425097df078a0a044f3804e803b004420b800b003a0bd49fe808a803b007c1bb8011003a026c0058025009e00a4915401f8022039c04b8019082e198400e809b0006007c0c6859b00021fec4019241111a23cc21d80210053284c0394021812e006489c849f06ea453200fc0e7012e006400884170cc2007401c800300160bd40fd8575285a4ff446a88d7009e21a496389072a820f141f7842500421d24a99821125f600c40e3401d8016004400e82f5003e105c07a8425001615d400880390262013c04482c906b20ddc06f401f8022007417a80390016025cbef83a50942013c1e282810662593200ec0110072002c4718417295a292c0278425079a51dc181807280230044a8680488023039c005950d009e00449fe801f18b606340ff87d1011215b42b88cc10a6632ec1cf80ab196e5df49db83828023007ca868011009e00e4005801d18b602fc7ad8a13078a315c2b793a2803b0074008803900520f147ad40298192039c34b950d009e002c0ff93b10db626bc04286270466043a00ec02d0023007ca86804f001607fc07387d1169e2dc404297f30ed60e0c01487690ada0074aa986bd11fe22bc008402d807200b41bb80a4805b5434027800b008a48aa012d4ad0071007ea86801f007600942b6809701f200b413a817a8077025c01c801f0032009401d80590ed202bc00e81011d15004624184910021040600181a10966101c6c040af8072007c117802480b32dc4022c56d08da00e201dc0a70016013c9fe80250ae233042b68491008a016200fc0e7009e00942b6800b03fe1f4401d818d27fa15c402480af19820aa43dc862d196e4edc4eb840704c63bf400f912e8077012402780e7004a15b401c800b0202472c05f81250ade040c3b5887f0076042c65b4125804a00e405f804f01ce15b4081876b10fe00ec659810b8d5a02fc10a8203026a27ec51982f7012651e4944851e820715b41144101809e039c012856d00161f4408080af0a662da4081837706fa) (ReplayFast.packedGroup 6 0x441b64067879a4e8a022c04500b3001c020839301490116a86800700820f74609804f28ee01142b68261072608b406e405580d2015463880590015015603480970fae021c02a808f16a101561d283c500d231b421e80070082019c02a838f181901a6c7a96a718e201a4a9b8b5080d331940de843d07ca5fc426b8c6680cf012421e405998da543463293fd07be5df4a3b8b510ade31ac302854d18d101560de820d18d5013e0018c0e808b000c9fe8c0e80632304639400784aa54340008041000e0114027833d0c5a63d41a6953709ae0db40188336809f01140038003008201bc316804f00aa025c60880bf00b204ac78493d30bc6174cb9b4059809e001c02a8003182202fc020802f026a080c0a1868106a90156a9b804f808a010400087d303fa18b40378007000654b404b8c1116b60124646943310fe202c02c809b013e002c1bf8305046604acc4f802f03320a642c04045800e000402081cb036663d40829537036250cc43f880b12fe135c1054007800201140e58049020a4ff400381b0808b00043ea8041008a013c02a92a910fe001c46e83f300de2d5cc1b8533009213ac5ac842316bd015600080550081013e0008041009e01561bf800a809f0004022800300824aa443f880b27fa16c404b801904021f5403780590c5a0c1404d809f020e08cc348812b0212005c017816a808b16c404b80010082001c1b693fd069a002c1bf922b0ae212841ca404180822f340229537164d0116022800100825a9c5e64045881e07dc04a8041179a63d45e887cb2866135c9f68bca808301040018baf2fbe2f440228b27002204c45e34045800652b45d74041881e00040248bd127fa001c593403980060602018c69507ca4e6a00bc0170fc212bc9c24017806200e40208115000a013c12e801727aa0112027c041000a1ec2018c0050082061c0184045893e13540534031800a002c11d804f008a0b1c3978737051200c400280550712070c0338fdf0d89019e0188039080e02fc14c953702f501560028601044a005c2d58501075604640708406809f002c002811e808b0b1c39b80050016047c144838b095e0fe2018c39100721804020804504f600c2022c0390c02010413d871908621cc4a8c9355044a029c0ed83ef0b1500e612c82b48063091c145402587520092016d53f07aa568c16b4025865252fa003c13500cd00060278039000e0004012952d012e00c40018073098600b402a870b0e0611a400580451a0e30d4035806713e611645c7849309ba2064670404580e600b400586f1000600c40128001000e00e402784c300aa15340338a6f00d213acc1b804511822e32033c2031466050c0b2402d809e00e40038001004a00c400184c300aa019c25784510126005c29084b303b6080c24f84eb14de002c26a8069130a09740e98b8f00da01bc3168aa9068a00b202ac23f023a04d4537800b00da01a42759837008a063c02a406d94de08fc68381d3171e0fac03784c91eb1019e261804f004a00e40ff8007047e000401880030a4e148c2b6859b09d616e446c88d511ae236c44a88c5258e48dc47d806700da27cc22980691a0e074c53c8a7d171e01bc02c862d2f96027404f847d124a002c44283eb02de1fa2034c1ff047e16e446d88fb246e2354462806f00b203c40e6806880db0114035977100a901ae2a68cfa80d34ddc2ad855904f20442027c007009e20d418184f4809f14cc0128001009e01562a68b8c809f14cc01c800700020094a968031014e528c02285750a9a01bc0978cdf0426206407f40458a9a340201cc001004a01140ef854d007213e415740458002009402282cb0a9a0abc10181430e3a1522022c00705061d1c1038001004a51c427580398a9a60dc1574007804a54b404b8003074a023c02483c905960fdc1df84a103be1d2c10387d1074a0f1438484df28e2047427580c114010006a968001074a023c0df83c5004a025c0018007040e0f24b6a83f711aa002c1df88690942077c95194c305f64cb41674007809200060358003006254b4012803900d206fc0008045018a08fc53785b703a650a463988db11f6341c0278a7d14f230d45c7923700ce235c96388d510d201b491d809f00aa002c67083eb052605bc3f48007110a2114226828d21da12bc87a406d839a03a44e383eb001501160e9806f016d0006012823f2a5a01a40df803914de16dc46d9237006201ac03388d7120e23544628003000206740bc811103e61d1c9e3977109d6011410d946b090a027cc1b812f001613bc1f587e9152a4a7c441404580020444012823f2a5a01a40df803914de16dc46a88c503e65dc427593c7090601ac46d9237006201bc07880c9043a01b48d04001aa5a000426180a6800301140358025047e54b403481bf007229bc2db88db11f648dc46a88c511b2225401880592f9618b40378481087600044429625278d01b67d594aa808b01ac012952d00d206fc018806d006200940228069172a08fca9681bf007229bc2db88db00d623ec3dc8453047e33e48d084831aa618b41e9406d80de4bb2035c0690596009411f952d037e00e453785b711aa23140ef8283278e120c10388db11f6235c9638031000601cc26183652f960d2c8d0845325da01b46cb806a80e754b4053406b89e25932034d52d031a00e401280310006)) (q (ReplayFast.packedGroup 6 0x3ce4aa08001004a043441d805f01f60bcc1688519074a144c143802d047200e41b5825b06fe539a020c009001a0a1407d827b0c36095400580450dc617fc52283a104a2090c0129619054a010c001830d06660102022c0091e72002a018c00d00160dbc77d8fc3067e466c23a912e801301540048031008a5cac08681370aa60ffa02ac00900620114a5f83a7107600340a68a1b248d002601881350062011400492272e5601541ff815501f6034c09083e7045610b40f44055806201140e1883b01f60a6425b851c801300c4022972b244e20ec006805501aa06b40044055842e1cfa004c031008a489c2e685db0baa070ca5f883b01f6003413d825308be0024204851d096e0a6406983e680a70d7c1b0810d100a028407d81371c5e0bc42a9815b254a1ebc07989ab034501161c58045006203ec086800d00be04dc029814502d2004c717891906e60bacc634053801a01140a289171e663bfa022c031026a00341c3827b047a00340188b3f254a0034142863904f60da402e8251048603ec086840d080e0f9c1b9821f05e6023435280a6806300c4012803f8e6a00ce00695d68063011c005402582ce003601280450066028401f8003001a146c3f78030807f00cc0228513007e1464b0c953f01f60284086802500a6065c2a5813502b20b44be0873a80a700cc02280a11076054c02a851b004a000c005800d00a644bc199813e80ab17fc2e1891680a7189c01980450a3603ec0508025001600341868333076501160128045006603ec28a8060808b00cc0228735004a002c1d98053067e3f42029c02500160ecc19f8fc708e23f32022c02500160dbc2e0403380660094005815d1e7101063f791228067009411d800a804f0ed48b34025804a009c28d801702ba1cfa013c02500660114012800b00ca112c065831109660122012c027004a0574005811f02261cd407b4027804a0574001800b001a0e2c2eb9741077500960128003001600343f78f350c95009607d8003001600340208153004a178c2a5830d0676009c3074025821a00fc0ac845d0e76015c012404f821a056409a80fb2a1a04cc50d81c32e56127428e844f0f0204a404c4041800600343f7804080931b8c2de824101f6543413983e6808b002c753832106723f02020c00b00ca032c19c8fc68063002c03280cb06660c848bc402781f60244150401f8a960fb200ac0b901f60b62006c255003e003402b80152a1a00044dc807d007e002c1bf8fc3067e443c4b48d951d4d003607d801f00ae005412a800d05a6009caaa824b03c6076c06d89b9089e26b200fc255001a00bc095401580820034018801f2a1a002c12a97d300ae0d9c0ae80150286011200ac2890029011614482d9023e0f0c1d786368063015c12a801f02760574a868da90062002c174874113c201dc05a401f82ba057c1bb82552a1a000400180fd001a019409380830016007c1ed95e110f620f4020823304de189c02296370765011602b836702ba057c00f800b0476594c2064041801605740958735009500c60af815d2a1a007e005808f28f2292c27a854280231084af081f8801b003412a806512ce04ac029815d0e6a012c005400d84aa072412a801712ce37d4001950d22e60002003d52d001a54341a58007009231e2003c01f001a543402780070ec200441fa8b53001650b446a88c50082047405394a318e600c4bb886f109d60a42020c00d2a1a1d840278007003e00441fa821d16a61f441e284df18e6528c0534007800e0104c4e801f008a0154006834b043a07fc04d87610022001c020800b14962d4c2ba83eb285a067c9d288db023a073491b80eb00ca1ec2008c003002101560069355009e025c16c4045801a01141d28c78808b001cc4e8040803f0034a868c74801b000c022800d011e0162006c0450b62025c02a806900ce01ac006856f0ae22d7a006c0450b62025c02a806900ce01ac036800d00de2d64a519523003e53245ab406f808a16c404b805500d2019c035806d001a4ff464494a32a46007ca648c8280db0d342ba836c80d701142d8809700aa01a4033806b069a4ff41b6401b812e019c00d406b80d201142d8809700aa019c20f8463274501a6022841f00062b64130804927fa304a033c7090151015600680450b62025c3e9841f0006015400883a50fae1c2402483c506da002c4d5839509be541c2b888d5274221a419192a280b3292c008404580ce000c60880590089019ea9b8045aa5a01ac02a841f00ce002cb978069001a5fc463d8b5b03fa4ec443c890710fe21d440e8045294632142b9898b2ee20c2c37884eb023a0a42035cb5b001a01a40fe841f00ce002cb9793b110ee21a4022874902e20c7c4e28c6080d354b419e4045883e0114033d8f500920cf2022d52d1919007e5aa93fd18fd003620f81cb001a0124082400d801a06a43b08003097601140d993fd0361006e0948544801b1d84001800700820e4c02280670fc2083c00680550692107c005840701620d5a006c20f0fc2001c02083930692006c266831d001a007c0c2406780061d8402281b103660b241bc800a808b292ca9b81b3002354340088c7900aa019c0228b5e80cf0d341e5977d274615c4644854d0a66320a008c0452a1a0154034806700222d4a033d3fd1cb6019c2b78b590a6615345ab406980aa) (q (ReplayFast.packedGroup 6 0x3400e8008800b00140724027800a1032012c0050bc1008e00280b280430014069401f800a13d200ec0050315006e00283da803300140414017800a098200ac00501310046002807a801f00144a74007879200160078007002a04dc28d80050056009c4c28465002100560078007002a005c10b82470e6a17fc1d082350c323bfc0b9802f135a031a00ac007005a009c02a847108ee00ac1768018801f003c00a815d000b009c00c800508e600aa00ac00f00161cfc00b8f39031200ac013804f08e60062007c00b008e005c39f811f0716070c06040078726004c0078007003604dc09a801504f6016c01f8231057e00ea00ac6392a1a09dc01b8051002a029cc7a84068037001c00787b1135a09dc02280370372029a003c0fb001e5dbc1428007003605640a9801f08b9006e0078b31135a00e2007c01b0c6618e400780fb316a0b44029827700424a5c014801d0dc60c4c0568148801f006c31c86332a1a03ec007827b00b608c4c2680631dde269c14b85a1306e0544827805707ce0eac1d386ed08d22752007c0fb2a1a00844d6800f037263d4a9b8128804301e403a80fb02b2054c00f8434801f006c005807901f618e4a8681b5001e0fdc52585290252151421f804b097e3d0423480a6801f006c005863904ee4a5c319950d001e0524012400f935a029c50d8021001e1124018401baa1a09f4142807501f6010c00d83a505b262d4168809b00666134020800d149613c40118055019208fc0774033850a03ec13e80750086006cc5a854505b21c7c12f904f09660134bc2401b81f60a1403a827d2a1a006c01a80330e3602f401e8093000a0704101850f096604a40248058807b09f4c269784803703eca86932d003612bc049803d040612cc1f3401ba65a0514142827d2a1a39fcbc28abf04e6101c08c801a80a718e4319827b00b608c4c26829713de014a02dc0171dfd016608d8544804b3abc0124009801224e202bc2db0245015600481e4800f0b14003405385b6045a028c41d000d01161cb800680870b6c530404185b629ca01fcff1000d00ee53180068073033c0034037a956001a01ac2db2ea500ce16d9720805b002481c402b801240b2013c009206900960048fa6803300247714013801240a2008c009205d0036815800981f6004c0088019001600d4004800d0312076477f4019801a575c009c0110026005c2d24013804a004600880a100a60014008c011001200340058045027212cc02040118026003400880190012002c01b8045027211d46fd849f2a1a002401a800b023e143c001800d005617d48bb8139008a11bc41688ed10524904567808306ee000401987c7065a01fc6c89100802300b4050800900160044006817704ce009c00b8050805b0044009c00b00761cd4004800d008a138c13385ec80230044004800b008600da008c0110006002c00980a1007202840018009095211cc68d4013807e00ec00540118966001400582d3001a004414a803b0a2a0f1c009842b08a2136a009c7091d150046006802b00160b4c1438017078a00d41bb8009000e0acc08f8515093e0f1c008950d000100460019177106220044149241006a025434b800d29ce004443b92cb05ca0b8ca24802d019a01c40094035801a00d4142800304aa1fbc0058017001243fc19091108073002c004800d0fde3cb201ac039006a0284029c00b001200340bb80519a3611cc8304035806a002c022c009023e1cd47064039806a002c00b80390142009e00480268073005c01a800b0012383201ac38d006a002c00480390087028405d4039806a002c01bc009016900d6006800b001200dc01a80a100723cb42388eec80730284005800908ea346a01ac0370016010c01c84710069010e004804188ea37ea01bc4b30016010c197804101420a2412a800900320b7c24f84af006e39e2021c0410a220284144800b0086002400681748087000c947882f11ea00248868019176a58ac2bf40418966010c12a800b00760034001802b2c4620a4418882d248223b4020832d00670a2400185ef00323cec24f803306ea3f2a020c009095e0102021c4b3001600ec303800d0c4e09fc14482d300860bac14982bb0dba14541e383c28087002c01d8043065a0034005803b0a1e189c13f8627001a3fd471d40438a2a000c12a800d0056588c41880090083000c7b18fc1034a441a01dc009023d00e6004800d049900d6004800d00763b82019c51b31ea0822004d50d001212cc0198009006a010428d80fb0071010607d800b0006002400b800d04760b640288bad0a2e089a01ac009001a00d412080fb0a2a0f1c1f340358012005c39f8289006a0104069813507cd01060868289001a0b4c3628e75297e176c1b0815b026a014c02d40358016002400b800d006a351473384771d7900e628a81948067002400b800d07260a12018c40704061bd2016c0c9019a028a009ced71b063b4a004c009002600b439a80a10072002a016c0090082002a009c00b005a002400680fb0026017c16882931e7258640b340138012004c005802d001a09ec11e8f391076168a009c02d00120034142803101f6017c0ee873f002620ea016c00b005a002401987350083003406b8341010100e60068f1f067e0362016c009001a00b40058f390dc616f4778402d800e0024006800b0082) (ReplayFast.packedGroup 2 0x150d000a000c00580110026050c000801b001a00840134005800a63d4a9b8006800b0e4c00240078016009c007800c800b00144df8097004600540064005814e002413b80370c4e0194002802502c5001600180190d2e06fc00b8023000a4e6c0c880068013002c39f8e7f003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35350 : (runProg 6 (evenMask 217) (s35350,get4 s35350 0) p35350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u106 (R u76 Z2284 76) 106) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,Z7137,(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4328,(R Z7782 u108 108),(R u15 Z768 15)⟩,⟨Z1546,Z5304,Z1546,Z1546⟩,⟨(R u113 Z2570 113),Z6316,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R (R Z7267 u82 82) u108 108),(R u1 Z200 1)⟩,⟨(R Z1020 u82 82),Z4538,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5495,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2794,Z6553,Z2794,Z2794⟩⟩,⟨⟨Z406,Z3832,(R (R Z7493 u24 24) u88 88),Z406⟩,⟨Z1241,(R Z4823 u90 90),Z1241,Z1241⟩,⟨(R u106 Z2116 106),Z5742,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u124 Z2992 124),(R (R Z6797 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4126,Z7587,(R u79 Z656 79)⟩,⟨(R (R Z1418 u12 12) u60 60),Z5130,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2378,Z6096,Z2378,Z2378⟩,⟨Z3219,Z6974,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R Z7196 u82 82),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4379 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1627 u24 24),(R Z5336 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3666,Z7296,Z261⟩,⟨Z1064,Z4678,Z1064,Z1064⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5528 u90 90),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2840 127),Z6607,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z476,Z3878,(R (R Z7511 u24 24) u88 88),Z476⟩,⟨Z1290,Z4898,Z1290,Z1290⟩,⟨(R (R u106 Z2185 106) u108 108),Z5856,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3056 127),Z6830,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z702,Z4174,Z7642,Z702⟩,⟨Z1469,Z5180,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6147,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7029 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R Z7216 u82 82),(R u65 Z65 65)⟩,⟨Z950,Z4422,Z950,Z950⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5405,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z294,Z3721,Z7350,Z294⟩,⟨Z1094,Z4753,Z1094,Z1094⟩,⟨(R u102 Z1975 102),(R Z5580 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 Z2888 104),(R Z6683 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3963,(R (R Z7531 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1306,Z5077,Z1306,Z1306⟩,⟨Z2235,Z5996,Z2235,Z2235⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6895,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z722,Z4222,(R Z7681 u108 108),Z722⟩,⟨Z1497,Z5205,Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z6184 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R Z7238 u82 82),(R u65 Z129 65)⟩,⟨Z980,Z4490,Z980,Z980⟩,⟨(R Z1815 u100 100),Z5439,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2764,Z6442,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z344 79),Z3764,(R (R Z7410 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R Z1150 u24 24),Z4788,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5658,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6743 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z612 76),Z4007,(R (R Z7562 u24 24) u88 88),(R u76 Z612 76)⟩,⟨Z1370,(R Z5102 u90 90),Z1370,Z1370⟩,⟨Z2328,(R (R Z6047 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3177,(R Z6941 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4270,Z7732,(R u79 Z747 79)⟩,⟨Z1514,Z5236,Z1514,Z1514⟩,⟨(R u113 Z2537 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7104,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7166 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z4350,Z7807,(R u79 Z788 79)⟩,⟨Z1550,Z5311,Z1550,Z1550⟩,⟨(R Z2593 u82 82),Z6343,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R Z7282 u82 82),(R u65 Z225 65)⟩,⟨Z1025,Z4543,Z1025,Z1025⟩,⟨(R Z1893 u38 38),Z5502,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),Z6564,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R (R Z7498 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1260,Z4838,Z1260,Z1260⟩,⟨(R u106 Z2167 106),Z5747,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 (R u106 Z3003 106) 124),(R (R Z6803 u24 24) u88 88),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4134 u90 90),Z7595,(R u79 Z660 79)⟩,⟨(R u124 Z1429 124),Z5137,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u102 Z2382 102),Z6110,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3223,Z6980,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u1 Z36 1)⟩,⟨Z882,(R Z4400 u90 90),Z882,Z882⟩,⟨(R Z1631 u24 24),Z5341,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2660,(R (R Z6370 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z273 u38 38),Z3682,(R (R Z7309 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1071,Z4694,Z1071,Z1071⟩,⟨(R u102 Z1957 102),(R Z5536 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2849 127),Z6615,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3882,(R (R Z7516 u24 24) u88 88),(R Z484 u42 42)⟩,⟨Z1294,(R Z5059 u90 90),Z1294,Z1294⟩,⟨Z2191,Z5865,Z2191,Z2191⟩,⟨(R u127 Z3063 127),(R Z6843 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z706,Z4186,Z7649,Z706⟩,⟨Z1479,Z5187,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6158,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7040 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3536,(R (R Z7222 u82 82) u108 108),(R Z87 u82 82)⟩,⟨Z961,Z4428,Z961,Z961⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5412,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,Z7360,(R u15 Z308 15)⟩,⟨Z1111,Z4764,Z1111,Z1111⟩,⟨(R Z2002 u40 40),Z5587,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2899 104),Z6703,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z550 79),Z3982,(R (R Z7538 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1341,Z5084,Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6008,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6904 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4234,Z7688,(R u15 Z730 15)⟩,⟨Z1502,Z5211,Z1502,Z1502⟩,⟨(R u113 Z2525 113),(R Z6199 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R (R Z7086 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3589,(R Z7245 u82 82),(R u36 Z148 36)⟩,⟨Z990,Z4500,Z990,Z990⟩,⟨(R u36 Z1822 36),Z5448,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2776 u38 38),Z6487,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z354,Z3774,Z7440,Z354⟩,⟨Z1167,Z4801,Z1167,Z1167⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5682,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2955 113),(R Z6754 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4026,(R (R Z7566 u24 24) u88 88),(R (R u76 Z616 76) u108 108)⟩,⟨Z1381,(R Z5109 u90 90),Z1381,Z1381⟩,⟨Z2345,Z6063,Z2345,Z2345⟩,⟨Z3197,(R (R Z6949 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),Z4290,Z7744,(R u79 Z751 79)⟩,⟨Z1518,Z5253,Z1518,Z1518⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7114,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z4366,Z7840,(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5323,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R (R Z7286 u82 82) u108 108),(R u65 Z233 65)⟩,⟨Z1048,Z4626,Z1048,Z1048⟩,⟨(R u102 Z1899 102),(R Z5509 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2808 63),Z6572,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R (R Z7502 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1277,Z4855,Z1277,Z1277⟩,⟨(R u106 Z2171 106),Z5824,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3031 63),(R Z6813 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z688,Z4142,Z7604,Z688⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5144,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u106 Z2386 106),Z6118,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3227,Z6998,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u1 Z40 1)⟩,⟨Z889,(R Z4409 u90 90),Z889,Z889⟩,⟨(R Z1654 u88 88),Z5360,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2680,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u102 Z282 102),Z3688,(R (R Z7316 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1076,Z4708,Z1076,Z1076⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5541 u90 90),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2859,Z6628,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z492 106),Z3895,(R (R Z7520 u24 24) u88 88),(R u106 Z492 106)⟩,⟨Z1298,Z5068,Z1298,Z1298⟩,⟨Z2198,(R Z5962 u82 82),Z2198,Z2198⟩,⟨(R u124 Z3108 124),Z6852,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z711,(R Z4198 u90 90),Z7663,Z711⟩,⟨Z1483,(R Z5194 u90 90),Z1483,Z1483⟩,⟨Z2454,Z6164,Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R (R Z7048 u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R Z7227 u82 82),(R u1 Z104 1)⟩,⟨Z967,Z4454,Z967,Z967⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5419 u90 90),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2739 113),Z6406,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3749,(R (R Z7399 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4769,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u104 Z2010 104),Z5607,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2914 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3992,(R (R Z7545 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1351,Z5090,Z1351,Z1351⟩,⟨Z2300,Z6024,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4250,Z7697,(R u15 Z735 15)⟩,⟨Z1506,Z5221,Z1506,Z1506⟩,⟨(R u113 Z2529 113),(R Z6212 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3595,(R Z7251 u82 82),(R Z162 u12 12)⟩,⟨(R Z996 u24 24),Z4522,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u36 Z1832 36),Z5453,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2781,Z6527,Z2781,Z2781⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3816,Z7465,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1176 u88 88),Z4809,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2104 u42 42),Z5726,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2965,(R Z6763 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z621 15),Z4034,Z7572,(R u15 Z621 15)⟩,⟨Z1390,(R Z5114 u90 90),Z1390,Z1390⟩,⟨Z2352,Z6072,Z2352,Z2352⟩,⟨Z3201,(R (R Z6955 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z755 79),Z4302,Z7758,(R u79 Z755 79)⟩,⟨Z1529,Z5262,Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z6287,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z7125,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,(R Z7186 u82 82),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4374 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5329 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z244,Z3660,(R Z7290 u82 82),Z244⟩,⟨Z1057,Z4638,Z1057,Z1057⟩,⟨(R u102 Z1906 102),(R Z5520 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2824 63),Z6587,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u65 Z452 65)⟩,⟨(R Z1285 u90 90),Z4889,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2181 106),Z5829,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6823,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z692,Z4160,Z7631,Z692⟩,⟨Z1455,Z5167,Z1455,Z1455⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6131,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3234 63),Z7015,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u1 Z44 1)⟩,⟨Z935,(R Z4417 u90 90),Z935,Z935⟩,⟨Z1659,Z5370,Z1659,Z1659⟩,⟨(R u124 Z2688 124),(R (R Z6387 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u102 Z289 102),Z3704,Z7321,(R u102 Z289 102)⟩,⟨Z1084,Z4720,Z1084,Z1084⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5573 u90 90),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6672,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z503 106),Z3931,(R (R Z7527 u24 24) u88 88),(R u106 Z503 106)⟩,⟨Z1302,Z5073,Z1302,Z1302⟩,⟨Z2212,(R (R Z5976 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z6884 u82 82),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨Z718,Z4208,Z7676,Z718⟩,⟨Z1493,Z5200,Z1493,Z1493⟩,⟨(R Z2478 u40 40),(R Z6176 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),Z7057,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R Z7234 u82 82),(R u65 Z118 65)⟩,⟨Z973,Z4468,Z973,Z973⟩,⟨Z1808,(R Z5427 u90 90),Z1808,Z1808⟩,⟨Z2750,Z6420,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3760,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u79 Z334 79)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4780,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5642,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2930 49),Z6730,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z602 76),Z4002,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u76 Z602 76)⟩,⟨Z1361,Z5097,Z1361,Z1361⟩,⟨Z2317,(R Z6036 u82 82),Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6917,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4258 u90 90),Z7706,(R u79 Z743 79)⟩,⟨Z1510,(R Z5230 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6223 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z7097,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3615,(R Z7256 u82 82),(R u76 Z181 76)⟩,⟨Z1016,Z4533,Z1016,Z1016⟩,⟨(R (R u36 Z1839 36) u40 40),Z5463,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u102 Z2789 102),Z6540,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z390,Z3827,Z7484,Z390⟩,⟨Z1181,(R Z4815 u90 90),Z1181,Z1181⟩,⟨(R u106 Z2110 106),Z5731,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2988 u42 42) u60 60),(R (R Z6793 u24 24) u88 88),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z645 79),Z4046,Z7578,(R u79 Z645 79)⟩,⟨Z1395,Z5123,Z1395,Z1395⟩,⟨(R (R Z2370 u38 38) u42 42),Z6086,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3213,Z6962,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z761 15),Z4318,Z7768,(R u15 Z761 15)⟩,⟨Z1536,Z5267,Z1536,Z1536⟩,⟨(R u49 Z2550 49),Z6298,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,Z7131,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R Z7140 u108 108),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4338,(R Z7788 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1547 u90 90),Z5306,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2572 113),Z6319,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3620,(R Z7269 u82 82),(R u1 Z201 1)⟩,⟨(R Z1021 u88 88),Z4540,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1871,Z5498,Z1871,Z1871⟩,⟨(R u102 Z2795 102),Z6555,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R (R Z7495 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1242,(R Z4825 u90 90),Z1242,Z1242⟩,⟨(R u106 Z2119 106),Z5743,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R Z6798 u24 24) u88 88),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4128,Z7588,(R u79 Z657 79)⟩,⟨(R u76 Z1426 76),Z5132,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6098,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3220,Z6976,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R (R Z7197 u82 82) u108 108),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4380 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1628 u24 24),(R Z5337 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3668,Z7305,(R Z270 u38 38)⟩,⟨Z1065,Z4680,Z1065,Z1065⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5529 u90 90),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2841 127),Z6608,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3879,(R (R Z7512 u24 24) u88 88),(R (R Z481 u12 12) u42 42)⟩,⟨Z1291,Z4900,Z1291,Z1291⟩,⟨(R (R u106 Z2186 106) u108 108),Z5857,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3057 127),(R Z6834 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z703,Z4176,Z7643,Z703⟩,⟨Z1470,Z5182,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6148,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3240 63),Z7034,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,(R Z7217 u82 82),(R u65 Z66 65)⟩,⟨Z951,Z4424,Z951,Z951⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5408,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3724,Z7351,Z300⟩,⟨Z1095,(R Z4754 u90 90),Z1095,Z1095⟩,⟨Z1977,(R Z5581 u90 90),Z1977,Z1977⟩,⟨(R u104 Z2891 104),(R Z6684 u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3971,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1307,Z5080,Z1307,Z1307⟩,⟨(R Z2236 u108 108),Z5999,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3123 u108 108) 124),Z6898,(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z723,Z4224,Z7683,Z723⟩,⟨Z1499,Z5207,Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R Z6186 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3581,(R Z7239 u82 82),(R u65 Z130 65)⟩,⟨Z984,Z4492,Z984,Z984⟩,⟨Z1817,Z5440,Z1817,Z1817⟩,⟨Z2768,Z6444,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),Z3765,Z7412,(R u79 Z346 79)⟩,⟨(R Z1151 u24 24),Z4795,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5659,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4008,(R (R Z7563 u24 24) u88 88),(R (R u76 Z613 76) u108 108)⟩,⟨Z1371,(R Z5103 u90 90),Z1371,Z1371⟩,⟨Z2342,(R (R Z6048 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3194,(R (R Z6946 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),Z4272,(R Z7736 u108 108),(R u79 Z748 79)⟩,⟨Z1515,Z5243,Z1515,Z1515⟩,⟨(R u113 Z2538 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7106,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,Z7170,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4354,(R Z7809 u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1551 u90 90),(R Z5313 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2594,Z6344,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R (R Z7283 u82 82) u108 108),(R u65 Z226 65)⟩,⟨Z1037,Z4544,Z1037,Z1037⟩,⟨(R Z1894 u38 38),Z5503,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),Z6566,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3849,(R (R Z7499 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1261,Z4851,Z1261,Z1261⟩,⟨(R u106 Z2168 106),Z5749,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u124 (R u106 Z3005 106) 124),(R (R Z6804 u24 24) u88 88),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨Z669,(R Z4136 u90 90),Z7596,Z669⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5140,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u102 Z2383 102),(R (R Z6114 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3224,Z6981,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u1 Z37 1)⟩,⟨Z886,(R Z4402 u90 90),Z886,Z886⟩,⟨Z1644,Z5349,Z1644,Z1644⟩,⟨(R u36 Z2663 36),(R (R Z6371 u24 24) u88 88),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z275,Z3683,(R (R Z7310 u24 24) u88 88),Z275⟩,⟨Z1072,Z4696,Z1072,Z1072⟩,⟨(R u102 Z1958 102),(R Z5537 u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2850 127),Z6619,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3884,(R (R (R Z7517 u24 24) u88 88) u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨Z1295,Z5060,Z1295,Z1295⟩,⟨Z2192,Z5867,Z2192,Z2192⟩,⟨(R u124 Z3099 124),Z6845,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z708,Z4188,Z7652,Z708⟩,⟨Z1480,Z5189,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6159,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7041 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R Z7223 u82 82),(R u1 Z91 1)⟩,⟨Z964,Z4448,Z964,Z964⟩,⟨Z1712,Z5414,Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3742,Z7375,(R u15 Z309 15)⟩,⟨Z1112,Z4765,Z1112,Z1112⟩,⟨(R u104 Z2004 104),Z5603,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2902 104),Z6712,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3986,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u79 Z551 79)⟩,⟨Z1343,Z5085,Z1343,Z1343⟩,⟨Z2241,(R Z6011 u108 108),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z6905 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4238,(R Z7692 u108 108),(R u15 Z731 15)⟩,⟨Z1503,Z5214,Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R Z6200 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3591,(R Z7246 u82 82),(R u36 Z154 36)⟩,⟨(R Z991 u24 24),Z4502,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u36 Z1826 36),Z5449,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2777 u38 38),Z6498,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z375 u40 40),Z3810,Z7442,(R Z375 u40 40)⟩,⟨Z1168,Z4802,Z1168,Z1168⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6755 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4028,Z7567,(R (R u76 Z617 76) u108 108)⟩,⟨Z1382,(R Z5110 u90 90),Z1382,Z1382⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨Z3198,(R (R Z6950 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z752 79),Z4294,Z7745,(R u79 Z752 79)⟩,⟨Z1519,Z5254,Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R Z6275 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z7118,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R Z7175 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),Z4368,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5326,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3653,(R Z7287 u82 82),(R u65 Z237 65)⟩,⟨Z1051,Z4630,Z1051,Z1051⟩,⟨(R u102 Z1900 102),(R Z5510 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2811 63),Z6579,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R (R Z7503 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1280,Z4856,Z1280,Z1280⟩,⟨(R u106 Z2172 106),Z5825,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3036 63),Z6817,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z689,Z4146,Z7622,Z689⟩,⟨(R u124 (R u76 Z1440 76) 124),Z5145,(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R u106 Z2387 106),Z6120,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3228,(R Z7004 u108 108),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z917,(R Z4410 u90 90),Z917,Z917⟩,⟨Z1655,Z5362,Z1655,Z1655⟩,⟨(R u124 Z2682 124),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u102 Z283 102),Z3697,(R (R Z7317 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1081,Z4710,Z1081,Z1081⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5561 u90 90),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2880 u40 40),(R Z6656 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u76 Z496 76),Z3911,(R (R Z7521 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1299,Z5069,Z1299,Z1299⟩,⟨Z2203,(R Z5963 u82 82),Z2203,Z2203⟩,⟨(R u124 Z3110 124),(R Z6875 u108 108),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z714,(R Z4200 u90 90),Z7665,Z714⟩,⟨Z1490,Z5195,Z1490,Z1490⟩,⟨(R Z2475 u40 40),Z6166,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3252 127),(R Z7050 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R Z7230 u82 82),(R u65 Z115 65)⟩,⟨Z969,Z4456,Z969,Z969⟩,⟨Z1765,(R Z5420 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6410,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,(R (R Z7400 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4770 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u104 Z2013 104),Z5627,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2920 49),Z6723,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z593 76),(R Z3994 u90 90),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u76 Z593 76)⟩,⟨Z1355,Z5091,Z1355,Z1355⟩,⟨Z2303,Z6028,Z2303,Z2303⟩,⟨(R u127 Z3154 127),(R Z6913 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4252,Z7699,(R u15 Z739 15)⟩,⟨Z1507,(R Z5223 u90 90),Z1507,Z1507⟩,⟨(R u113 Z2530 113),(R (R Z6215 u82 82) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3596,(R (R Z7252 u82 82) u108 108),(R u76 Z172 76)⟩,⟨Z1004,Z4524,Z1004,Z1004⟩,⟨(R u36 Z1833 36),Z5459,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u102 Z2782 102),Z6530,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3817,Z7478,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1177 u88 88),Z4810,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2105 u42 42),Z5727,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2972,(R (R Z6765 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z622 15),Z4036,(R Z7573 u108 108),(R u15 Z622 15)⟩,⟨Z1392,Z5116,Z1392,Z1392⟩,⟨Z2358,Z6078,Z2358,Z2358⟩,⟨Z3208,(R (R Z6956 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),Z4304,(R Z7760 u108 108),(R u79 Z757 79)⟩,⟨Z1530,Z5263,Z1530,Z1530⟩,⟨(R u49 Z2547 49),Z6288,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7126,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R Z7187 u82 82),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4376 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5332 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3661,(R Z7291 u82 82),Z247⟩,⟨Z1058,Z4646,Z1058,Z1058⟩,⟨Z1911,(R Z5521 u90 90),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6595,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z455,Z3875,(R (R Z7508 u24 24) u88 88),Z455⟩,⟨(R Z1286 u90 90),Z4890,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2182 106),Z5831,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6827,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z694,Z4168,Z7633,Z694⟩,⟨Z1456,Z5168,Z1456,Z1456⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6135,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3235 63),Z7026,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z45 1)⟩,⟨Z941,(R Z4418 u90 90),Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5372,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2691 124),(R (R Z6388 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u102 Z291 102),Z3706,Z7331,(R u102 Z291 102)⟩,⟨Z1085,Z4726,Z1085,Z1085⟩,⟨(R u102 Z1968 102),(R Z5576 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6675 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z512,Z3943,(R (R Z7528 u24 24) u88 88),Z512⟩,⟨Z1303,(R Z5074 u90 90),Z1303,Z1303⟩,⟨Z2214,Z5982,Z2214,Z2214⟩,⟨(R u124 Z3119 124),(R (R Z6887 u24 24) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z719,Z4209,(R Z7678 u108 108),Z719⟩,⟨Z1494,Z5202,Z1494,Z1494⟩,⟨(R Z2479 u40 40),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3256 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R Z7235 u82 82),(R u65 Z126 65)⟩,⟨Z974,Z4470,Z974,Z974⟩,⟨(R Z1812 u100 100),(R Z5430 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2753,(R Z6432 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z3761,(R (R Z7407 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1129,Z4781,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5643,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2932 49),(R Z6731 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z603 76),Z4004,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u76 Z603 76)⟩,⟨Z1364,Z5098,Z1364,Z1364⟩,⟨Z2318,Z6042,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4260 u90 90),(R Z7724 u108 108),(R u79 Z744 79)⟩,⟨Z1511,(R Z5231 u90 90),Z1511,Z1511⟩,⟨(R u113 Z2534 113),(R Z6227 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7098,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3616,(R (R Z7260 u82 82) u108 108),(R u76 Z184 76)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4534,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u36 Z1840 36) u40 40),Z5484,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨Z2790,Z6547,Z2790,Z2790⟩⟩,⟨⟨(R u104 Z392 104),Z3829,(R (R Z7489 u24 24) u88 88),(R u104 Z392 104)⟩,⟨Z1235,(R Z4820 u90 90),Z1235,Z1235⟩,⟨(R u106 Z2112 106),Z5738,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2989 u42 42) u60 60),(R (R Z6794 u24 24) u88 88),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z646 79),Z4048,(R Z7583 u108 108),(R u79 Z646 79)⟩,⟨Z1396,Z5124,Z1396,Z1396⟩,⟨(R u106 Z2375 106),Z6087,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3214,Z6968,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z762 15),Z4322,(R Z7771 u108 108),(R u15 Z762 15)⟩,⟨Z1540,Z5289,Z1540,Z1540⟩,⟨(R u49 Z2551 49),Z6300,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,(R Z7132 u108 108),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3392,Z7146,(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4340,Z7792,(R u79 Z786 79)⟩,⟨(R Z1548 u90 90),Z5307,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2573 113),(R Z6332 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3632,(R (R Z7278 u82 82) u108 108),(R u1 Z213 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4541,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1886,Z5499,Z1886,Z1886⟩,⟨(R u102 Z2796 102),Z6559,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3845,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u1 Z415 1)⟩,⟨Z1248,Z4827,Z1248,Z1248⟩,⟨Z2121,Z5744,Z2121,Z2121⟩,⟨(R u106 Z2997 106),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z658 79),Z4130,Z7591,(R u79 Z658 79)⟩,⟨(R u124 Z1427 124),Z5134,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u106 Z2380 106),(R Z6103 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3221,(R Z6977 u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R Z7198 u82 82),(R u65 Z34 65)⟩,⟨Z875,(R Z4390 u90 90),Z875,Z875⟩,⟨Z1629,(R Z5339 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3670,(R (R Z7307 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1069,Z4682,Z1069,Z1069⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5531 u90 90),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6611 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3880,(R (R Z7513 u24 24) u88 88),(R (R Z482 u12 12) u42 42)⟩,⟨Z1292,Z5057,Z1292,Z1292⟩,⟨(R u106 Z2187 106),Z5859,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3061 127),Z6835,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z704,Z4178,Z7646,Z704⟩,⟨Z1471,Z5183,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6151 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7035,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R Z7218 u82 82),(R u65 Z68 65)⟩,⟨Z952,Z4426,Z952,Z952⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5409,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3733,Z7352,(R u15 Z302 15)⟩,⟨Z1096,Z4757,Z1096,Z1096⟩,⟨Z1990,(R Z5583 u90 90),Z1990,Z1990⟩,⟨Z2896,(R Z6688 u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3978,(R (R Z7536 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1308,Z5082,Z1308,Z1308⟩,⟨(R Z2237 u108 108),Z6000,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R Z6901 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),Z4230,Z7684,(R u15 Z726 15)⟩,⟨Z1500,(R Z5208 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R Z6190 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z141,Z3582,(R (R Z7243 u82 82) u108 108),Z141⟩,⟨Z985,Z4494,Z985,Z985⟩,⟨(R u36 Z1820 36),Z5443,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2771,Z6446,Z2771,Z2771⟩⟩,⟨⟨Z349,Z3769,Z7423,Z349⟩,⟨(R Z1153 u24 24),Z4796,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5660,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6751 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4018,(R (R Z7564 u24 24) u88 88),(R (R u76 Z614 76) u108 108)⟩,⟨Z1375,(R Z5104 u90 90),Z1375,Z1375⟩,⟨Z2343,Z6050,Z2343,Z2343⟩,⟨Z3195,(R (R Z6947 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z749 79),Z4282,Z7737,(R u79 Z749 79)⟩,⟨Z1516,Z5244,Z1516,Z1516⟩,⟨(R u113 Z2539 113),Z6244,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3299 127),Z7107,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,Z7171,(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4356,Z7812,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1552 u90 90),Z5315,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2598 49),Z6348,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R (R Z7284 u82 82) u108 108),(R u65 Z227 65)⟩,⟨Z1044,Z4550,Z1044,Z1044⟩,⟨(R Z1896 u38 38),Z5505,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2801,Z6568,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R (R Z7500 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1273,Z4853,Z1273,Z1273⟩,⟨(R u106 Z2169 106),Z5751,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3008 106),(R (R Z6805 u24 24) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z671,Z4138,Z7599,Z671⟩,⟨(R u76 Z1437 76),Z5142,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2384,(R (R Z6115 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3225,Z6990,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z887,(R Z4406 u90 90),Z887,Z887⟩,⟨Z1645,Z5352,Z1645,Z1645⟩,⟨(R u36 Z2666 36),(R (R Z6378 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u102 Z277 102),Z3684,(R (R Z7311 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1074,Z4698,Z1074,Z1074⟩,⟨(R u102 Z1959 102),(R Z5538 u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2852 127),Z6623,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z486 76),Z3885,(R (R Z7518 u24 24) u88 88),(R u76 Z486 76)⟩,⟨Z1296,Z5061,Z1296,Z1296⟩,⟨Z2193,Z5870,Z2193,Z2193⟩,⟨(R u124 Z3101 124),Z6847,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z709,Z4190,(R Z7655 u108 108),Z709⟩,⟨Z1481,Z5191,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6162,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7042 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R Z7224 u82 82),(R u1 Z102 1)⟩,⟨Z965,Z4450,Z965,Z965⟩,⟨(R (R Z1737 u38 38) u42 42),Z5416,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3745,(R Z7383 u108 108),(R u15 Z314 15)⟩,⟨Z1122,Z4767,Z1122,Z1122⟩,⟨(R u104 Z2007 104),Z5604,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2907 u88 88),Z6713,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z3988,(R (R Z7542 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1349,Z5087,Z1349,Z1349⟩,⟨(R u36 Z2247 36),(R Z6012 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3151 127),(R Z6906 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4240,Z7693,(R u15 Z732 15)⟩,⟨Z1504,Z5218,Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R Z6203 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3593,(R Z7247 u82 82),(R u36 Z157 36)⟩,⟨(R Z993 u24 24),Z4504,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u36 Z1827 36),Z5450,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2778 u38 38),Z6518,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3813,(R Z7448 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1171,Z4805,Z1171,Z1171⟩,⟨Z2095,Z5694,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R (R Z6759 u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z618,Z4030,Z7568,Z618⟩,⟨Z1388,(R Z5111 u90 90),Z1388,Z1388⟩,⟨Z2348,Z6070,Z2348,Z2348⟩,⟨Z3199,(R (R Z6953 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z753 79),Z4298,(R Z7754 u108 108),(R u79 Z753 79)⟩,⟨Z1520,Z5255,Z1520,Z1520⟩,⟨(R u49 Z2544 49),(R Z6276 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R Z7123 u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R Z7177 u82 82),(R u65 Z25 65)⟩,⟨Z811,(R Z4370 u90 90),Z811,Z811⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5327 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6355 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3654,(R Z7288 u82 82),(R u65 Z238 65)⟩,⟨Z1052,Z4634,Z1052,Z1052⟩,⟨(R u102 Z1901 102),(R Z5517 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),Z6580,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R (R Z7504 u24 24) u88 88),(R u65 Z449 65)⟩,⟨(R Z1282 u90 90),Z4858,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2179 106),Z5827,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),Z6818,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,Z4148,(R Z7626 u108 108),Z690⟩,⟨Z1447,Z5147,Z1447,Z1447⟩,⟨(R u102 Z2388 102),Z6122,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3229,Z7008,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u1 Z42 1)⟩,⟨Z922,(R Z4411 u90 90),Z922,Z922⟩,⟨(R Z1656 u88 88),Z5368,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u124 Z2684 124),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z287,Z3701,(R (R Z7318 u24 24) u88 88),Z287⟩,⟨Z1082,Z4712,Z1082,Z1082⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5562 u90 90),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2881 u24 24),Z6659,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z3919 u90 90),(R (R Z7522 u24 24) u88 88),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1300,Z5070,Z1300,Z1300⟩,⟨Z2205,(R (R Z5974 u24 24) u88 88),Z2205,Z2205⟩,⟨(R u124 Z3112 124),(R Z6877 u108 108),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z716,Z4202,(R Z7673 u108 108),Z716⟩,⟨Z1491,Z5196,Z1491,Z1491⟩,⟨(R Z2476 u40 40),Z6168,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3253 127),(R Z7052 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,(R Z7232 u82 82),(R u65 Z116 65)⟩,⟨Z970,Z4458,Z970,Z970⟩,⟨(R u36 Z1770 36),(R Z5423 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),Z6412,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,(R (R Z7401 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1126 u88 88),Z4773,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2029,Z5628,Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6728,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z594 76),Z3998,(R (R Z7555 u24 24) u88 88),(R u76 Z594 76)⟩,⟨Z1356,Z5094,Z1356,Z1356⟩,⟨Z2312,Z6030,Z2312,Z2312⟩,⟨(R u127 Z3162 127),(R Z6914 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4254,Z7701,(R u15 Z741 15)⟩,⟨Z1508,(R Z5224 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3613,(R Z7254 u82 82),(R u76 Z175 76)⟩,⟨Z1005,Z4530,Z1005,Z1005⟩,⟨(R u36 Z1834 36),Z5460,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2787 102),Z6536,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z380,Z3823,(R Z7479 u108 108),Z380⟩,⟨(R Z1179 u88 88),Z4812,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2107 u42 42),Z5728,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2983,Z6768,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z632 15),Z4038,Z7574,(R u15 Z632 15)⟩,⟨Z1393,Z5121,Z1393,Z1393⟩,⟨Z2364,Z6080,Z2364,Z2364⟩,⟨Z3210,(R (R Z6957 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z758,Z4310,Z7764,Z758⟩,⟨Z1534,Z5264,Z1534,Z1534⟩,⟨(R u49 Z2548 49),Z6292,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z7127,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3456,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4377 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5334 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z249,Z3663,(R Z7292 u82 82),Z249⟩,⟨Z1059,Z4648,Z1059,Z1059⟩,⟨Z1923,(R Z5524 u90 90),Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6596,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z459,Z3876,(R (R Z7509 u24 24) u88 88),Z459⟩,⟨Z1287,Z4894,Z1287,Z1287⟩,⟨(R (R u106 Z2183 106) u108 108),Z5834,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6828,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z695,Z4170,(R Z7638 u108 108),Z695⟩,⟨Z1464,Z5178,Z1464,Z1464⟩,⟨(R u106 Z2393 106),Z6136,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3237 63),(R Z7027 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z62 65)⟩,⟨Z948,(R Z4419 u90 90),Z948,Z948⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5393,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2696 u100 100),(R (R Z6390 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u102 Z292 102),Z3716,Z7332,(R u102 Z292 102)⟩,⟨Z1086,Z4728,Z1086,Z1086⟩,⟨(R u102 Z1969 102),(R Z5577 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6676 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z524 15),Z3958,(R (R Z7529 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1304,Z5075,Z1304,Z1304⟩,⟨Z2229,Z5991,Z2229,Z2229⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6889,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z720,Z4210,(R Z7679 u108 108),Z720⟩,⟨Z1495,Z5203,Z1495,Z1495⟩,⟨(R u104 Z2495 104),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3257 127),Z7073,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R Z7236 u82 82),(R u65 Z127 65)⟩,⟨Z978,Z4472,Z978,Z978⟩,⟨(R Z1813 u100 100),Z5437,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2755,Z6435,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3762,(R (R Z7408 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1141,Z4784,Z1141,Z1141⟩,⟨(R u104 Z2064 104),Z5649,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2940 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4005,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u76 Z605 76)⟩,⟨Z1366,Z5099,Z1366,Z1366⟩,⟨Z2319,Z6044,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4262,Z7728,(R u79 Z745 79)⟩,⟨Z1512,(R Z5232 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2535 113),(R Z6228 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z7101,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3617,(R Z7262 u82 82),(R Z190 u100 100)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4535,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u36 Z1841 36) u40 40),Z5485,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u102 Z2791 102),(R Z6551 u108 108),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u104 Z397 104),Z3830,(R (R Z7490 u24 24) u88 88),(R u104 Z397 104)⟩,⟨Z1236,(R Z4821 u90 90),Z1236,Z1236⟩,⟨(R u106 Z2113 106),Z5739,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2990 u42 42),(R (R Z6795 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z647 79),Z4122,Z7584,(R u79 Z647 79)⟩,⟨Z1399,Z5126,Z1399,Z1399⟩,⟨(R u102 Z2376 102),Z6094,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3216,Z6971,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z766 15),Z4324,Z7772,(R u15 Z766 15)⟩,⟨Z1541,Z5300,Z1541,Z1541⟩,⟨(R u113 Z2568 113),Z6311,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3375,Z7134,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R Z7164 u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4346,Z7794,(R u79 Z787 79)⟩,⟨(R Z1549 u90 90),Z5309,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2575 113),Z6335,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R Z7281 u82 82),(R u65 Z221 65)⟩,⟨Z1023,Z4542,Z1023,Z1023⟩,⟨(R Z1892 u38 38),Z5500,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2797,Z6563,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z426 1),Z3847,(R (R Z7497 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1259,Z4834,Z1259,Z1259⟩,⟨Z2135,Z5746,Z2135,Z2135⟩,⟨(R u124 Z3002 124),(R (R Z6802 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4132,Z7594,(R u79 Z659 79)⟩,⟨(R u76 Z1428 76),Z5135,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u106 Z2381 106),(R Z6104 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3222,Z6978,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R (R (R Z7202 u24 24) u82 82) u88 88),Z35⟩,⟨Z881,(R Z4398 u90 90),Z881,Z881⟩,⟨(R Z1630 u24 24),Z5340,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,(R (R Z6368 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z272 u38 38),Z3680,(R (R Z7308 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1070,Z4692,Z1070,Z1070⟩,⟨(R u102 Z1956 102),(R Z5534 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2847 127),(R Z6612 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3881,(R (R Z7514 u24 24) u88 88),(R (R Z483 u12 12) u42 42)⟩,⟨Z1293,Z5058,Z1293,Z1293⟩,⟨(R (R u106 Z2188 106) u108 108),Z5863,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3062 127),Z6836,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z705,Z4180,(R Z7647 u108 108),Z705⟩,⟨Z1478,Z5184,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6152 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R Z7221 u82 82),(R u65 Z70 65)⟩,⟨Z960,Z4427,Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5411,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3735,(R Z7357 u108 108),(R u15 Z305 15)⟩,⟨Z1110,Z4763,Z1110,Z1110⟩,⟨(R Z2001 u40 40),(R Z5585 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2897 104),Z6695,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3980,(R (R Z7537 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1311,Z5083,Z1311,Z1311⟩,⟨(R Z2238 u108 108),Z6007,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4232,Z7685,(R u15 Z728 15)⟩,⟨Z1501,Z5210,Z1501,Z1501⟩,⟨(R u49 Z2524 49),(R Z6196 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z147,Z3587,(R Z7244 u82 82),Z147⟩,⟨Z986,Z4498,Z986,Z986⟩,⟨(R u36 Z1821 36),Z5446,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2775,Z6448,Z2775,Z2775⟩⟩,⟨⟨Z353,Z3773,Z7425,Z353⟩,⟨(R Z1154 u24 24),(R Z4799 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2076 104),Z5662,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2953 113),(R Z6753 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4020,(R (R Z7565 u24 24) u88 88),(R (R u76 Z615 76) u108 108)⟩,⟨Z1376,(R Z5107 u90 90),Z1376,Z1376⟩,⟨Z2344,Z6058,Z2344,Z2344⟩,⟨Z3196,(R (R Z6948 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z750 79),Z4284,Z7740,(R u79 Z750 79)⟩,⟨Z1517,Z5247,Z1517,Z1517⟩,⟨(R u113 Z2540 113),Z6255,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),(R Z7113 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7173 u82 82),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4358,(R Z7834 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5316,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2608 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R (R Z7285 u82 82) u108 108),(R u65 Z232 65)⟩,⟨Z1046,Z4552,Z1046,Z1046⟩,⟨Z1897,Z5507,Z1897,Z1897⟩,⟨Z2806,Z6571,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3856,(R (R Z7501 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1274,Z4854,Z1274,Z1274⟩,⟨(R u106 Z2170 106),Z5823,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,Z6808,Z3018,Z3018⟩⟩,⟨⟨Z680,Z4140,(R Z7600 u108 108),Z680⟩,⟨(R u124 Z1438 124),Z5143,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6116 u24 24) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3226,(R Z6996 u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z888,(R Z4408 u90 90),Z888,Z888⟩,⟨(R Z1653 u88 88),Z5359,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u124 Z2678 124),(R (R Z6380 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z281,Z3686,(R (R (R Z7315 u24 24) u88 88) u108 108),Z281⟩,⟨Z1075,Z4706,Z1075,Z1075⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5539 u90 90),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2855,Z6624,Z2855,Z2855⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3886,(R (R Z7519 u24 24) u88 88),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1297,Z5062,Z1297,Z1297⟩,⟨Z2197,Z5959,Z2197,Z2197⟩,⟨(R u124 Z3106 124),(R Z6851 u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z710,Z4192,(R Z7662 u108 108),Z710⟩,⟨Z1482,Z5193,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6163,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7043 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R Z7226 u82 82),(R u1 Z103 1)⟩,⟨Z966,Z4452,Z966,Z966⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5418 u90 90),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2738 113),Z6402,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3746,Z7393,(R u15 Z315 15)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4768,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u104 Z2009 104),Z5605,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,(R Z6714 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z3990,(R (R Z7543 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1350,(R Z5088 u90 90),Z1350,Z1350⟩,⟨Z2295,Z6023,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6911 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4242,Z7694,(R u15 Z734 15)⟩,⟨Z1505,Z5219,Z1505,Z1505⟩,⟨(R u113 Z2528 113),(R Z6204 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3594,(R Z7248 u82 82),(R u36 Z160 36)⟩,⟨(R Z995 u24 24),Z4510,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u36 Z1828 36),Z5451,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2779 u38 38),Z6519,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3814,Z7460,(R (R Z377 u24 24) u40 40)⟩,⟨Z1174,Z4808,Z1174,Z1174⟩,⟨Z2096,Z5704,Z2096,Z2096⟩,⟨Z2961,(R Z6761 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z619 15),Z4032,Z7569,(R u15 Z619 15)⟩,⟨Z1389,(R Z5112 u90 90),Z1389,Z1389⟩,⟨Z2351,Z6071,Z2351,Z2351⟩,⟨Z3200,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z754 79),Z4300,Z7755,(R u79 Z754 79)⟩,⟨Z1528,Z5260,Z1528,Z1528⟩,⟨(R u49 Z2545 49),Z6284,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,Z7124,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,(R (R Z7183 u82 82) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4372 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5328 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3656,(R Z7289 u82 82),(R u65 Z239 65)⟩,⟨Z1053,Z4636,Z1053,Z1053⟩,⟨(R u102 Z1905 102),(R Z5518 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),(R Z6584 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R (R Z7506 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R Z1283 u90 90),Z4879,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2180 106),Z5828,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3042 u60 60),Z6821,(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨Z691,Z4158,Z7629,Z691⟩,⟨Z1452,Z5166,Z1452,Z1452⟩,⟨Z2390,Z6126,Z2390,Z2390⟩,⟨(R u63 Z3232 63),Z7013,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z934,(R Z4412 u90 90),Z934,Z934⟩,⟨(R Z1657 u88 88),Z5369,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2686,(R (R Z6386 u24 24) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u102 Z288 102),Z3703,(R (R Z7319 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1083,Z4718,Z1083,Z1083⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5565 u90 90),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6668,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3927,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1301,Z5072,Z1301,Z1301⟩,⟨Z2211,(R (R Z5975 u24 24) u88 88),Z2211,Z2211⟩,⟨(R u124 Z3115 124),Z6880,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z717,Z4206,Z7674,Z717⟩,⟨Z1492,Z5197,Z1492,Z1492⟩,⟨Z2477,(R Z6172 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3254 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,(R (R Z7233 u82 82) u108 108),(R u65 Z117 65)⟩,⟨Z972,Z4466,Z972,Z972⟩,⟨Z1791,(R Z5426 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2745 113),Z6416,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3759,(R (R Z7402 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1127 u82 82),Z4778,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5638,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2926 49),Z6729,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z599 76),Z4000,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u76 Z599 76)⟩,⟨Z1357,Z5096,Z1357,Z1357⟩,⟨Z2316,(R Z6035 u82 82),Z2316,Z2316⟩,⟨(R u127 Z3163 127),(R Z6915 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4256,Z7702,(R u79 Z742 79)⟩,⟨Z1509,(R Z5229 u90 90),Z1509,Z1509⟩,⟨(R u113 Z2532 113),(R Z6219 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7096,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3614,(R Z7255 u82 82),(R u76 Z178 76)⟩,⟨Z1006,Z4532,Z1006,Z1006⟩,⟨(R u36 Z1838 36),Z5461,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2788,Z6539,Z2788,Z2788⟩⟩,⟨⟨(R u104 Z386 104),Z3826,(R Z7481 u108 108),(R u104 Z386 104)⟩,⟨(R Z1180 u88 88),(R Z4814 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2108 u42 42),Z5729,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2986 u42 42) u60 60),(R (R Z6779 u24 24) u88 88),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z634 15),Z4040,Z7577,(R u15 Z634 15)⟩,⟨Z1394,Z5122,Z1394,Z1394⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6084 u108 108),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3212,(R (R Z6958 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z760 15),(R Z4314 u90 90),Z7766,(R u15 Z760 15)⟩,⟨Z1535,Z5265,Z1535,Z1535⟩,⟨(R u49 Z2549 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,Z7128,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3458,(R Z7191 u82 82),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4378 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1606,(R Z5335 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z258,Z3665,(R (R Z7293 u24 24) u88 88),Z258⟩,⟨Z1063,Z4676,Z1063,Z1063⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5526 u90 90),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2837 127),Z6600,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z465,Z3877,(R (R Z7510 u24 24) u88 88),Z465⟩,⟨Z1289,Z4897,Z1289,Z1289⟩,⟨(R (R u106 Z2184 106) u108 108),Z5853,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6829,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z697,Z4172,Z7639,Z697⟩,⟨Z1465,Z5179,Z1465,Z1465⟩,⟨(R u102 Z2394 102),Z6139,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3238 63),(R Z7028 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3514,(R Z7215 u82 82),(R u65 Z63 65)⟩,⟨Z949,(R Z4420 u90 90),Z949,Z949⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5404,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R (R Z6391 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z293 102),Z3719,Z7343,(R u102 Z293 102)⟩,⟨Z1093,Z4752,Z1093,Z1093⟩,⟨(R u102 Z1970 102),(R Z5578 u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2886,(R Z6679 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z531 15),Z3959,(R (R Z7530 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1305,Z5076,Z1305,Z1305⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨(R u124 (R Z3121 u108 108) 124),Z6892,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z721,Z4212,(R Z7680 u108 108),Z721⟩,⟨Z1496,Z5204,Z1496,Z1496⟩,⟨(R Z2503 u108 108),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3258 127),Z7076,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R Z7237 u82 82),(R u65 Z128 65)⟩,⟨Z979,Z4482,Z979,Z979⟩,⟨(R Z1814 u100 100),Z5438,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2762,Z6438,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z343 79),Z3763,(R (R Z7409 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1142,(R Z4785 u90 90),Z1142,Z1142⟩,⟨(R u104 Z2066 104),Z5657,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2943 113),Z6738,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z608 76),Z4006,(R (R Z7561 u24 24) u88 88),(R u76 Z608 76)⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨Z2327,(R (R Z6046 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3175,Z6935,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4266,Z7729,(R u79 Z746 79)⟩,⟨Z1513,(R Z5234 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2536 113),(R Z6232 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7102 u108 108),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨Z194,Z3618,(R Z7264 u82 82),Z194⟩,⟨(R (R Z1019 u82 82) u88 88),Z4536,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5487,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u102 Z2793 102),(R Z6552 u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z400 u88 88),Z3831,(R (R Z7491 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1238,(R Z4822 u90 90),Z1238,Z1238⟩,⟨(R u106 Z2115 106),Z5740,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2991 u42 42) u60 60),(R (R Z6796 u24 24) u88 88),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z648 79),Z4124,Z7585,(R u79 Z648 79)⟩,⟨Z1405,Z5127,Z1405,Z1405⟩,⟨Z2377,Z6095,Z2377,Z2377⟩,⟨Z3218,Z6973,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z767 15),Z4326,Z7775,(R u15 Z767 15)⟩,⟨Z1542,Z5303,Z1542,Z1542⟩,⟨(R u113 Z2569 113),Z6312,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3376,Z7136,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35350 ok35350)

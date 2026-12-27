import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s33499 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 8560280133385698639910) (lf 90117)) (node (lf 126456052433063) (lf 864770298930003984) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595147913) (lf 8855301945472603127860) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 972882535221231672) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476787339) (lf 3277139) (lf 8707836081472738623544) (lf 11476787339)) (node (lf 16174817453) (lf 123157382692916) (lf 16174817453) (lf 16174817453)) (node (lf 1843345) (lf 9298167929425630068808) (lf 1843345) (lf 1843345)) (node (lf 1657395039200723048) (lf 1004423677678944344) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 136354475212896) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769431) (lf 1004421473286946824) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 8707691939896383438856) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 720662262378037388) (lf 900825483422728227) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96718788228421268288241696) (lf 9298167905236374257692) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103322218653) (lf 990873288258060308) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 747678906030800916) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3375413) (lf 8560172049193664806954) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 95667980976156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175328519691862294538) (lf 8265006138411358617658) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 118753631862844) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988683) (lf 3342685) (lf 1062968266563715132) (lf 11610988683)) (node (lf 102816619602099) (lf 109963645616186) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020455122562727954) (lf 1008926169741606996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 6789032397843495747592) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981059645553156100) (lf 11543085091) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1531963) (lf 6715425576528734748700) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 105012756185100) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255332411) (lf 8560181037701221892104) (lf 8255332411) (lf 8255332411))) (node (node (lf 1319067) (lf 1080981571400237142) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 9150422824656682041388) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450695200) (lf 1004410480183771174) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657838145) (lf 8560117993903508357140) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 8560172053591711318066) (lf 1543577607)) (node (lf 59927477723149) (lf 100067101294636) (lf 59927477723149) (lf 59927477723149)) (node (lf 1941701) (lf 7600959383852160712768) (lf 1941701) (lf 1941701)) (node (lf 13429788191944845590572) (lf 1044942878508122180) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301985295) (lf 3260781) (lf 8560235114981610897478) (lf 5301985295)) (node (lf 33538930286613) (lf 136352327729216) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 9150666044325327929434) (lf 51133264076869) (lf 51133264076869)) (node (lf 138555110080692) (lf 6789149491433807593480) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 14429905047) (lf 14362894422) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 9150422815860589019164) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003407855819) (lf 1044940126306500620) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 747674507984289804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830097) (lf 9664364560) (lf 2214830097) (lf 2214830097)) (node (lf 118211393167559) (lf 1116987273641623596) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 891817740988891178) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 7969903248337021779988) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1140924423) (lf 3424585) (lf 7305793459875714990136) (lf 1140924423)) (node (lf 11142328850567594819598) (lf 113261375242286) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714439) (lf 9298140903429819285568) (lf 16040714439) (lf 16040714439)) (node (lf 16175194347) (lf 1004418179181199434) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187983) (lf 3449251) (lf 1187983) (lf 1187983)) (node (lf 101717107957927) (lf 138552290541646) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 1004400582565707784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 6789203534629336137736) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 1008913530458210348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 9298059818845317169180) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057749) (lf 81368088805396) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056863) (lf 8117396131735627300876) (lf 1056863) (lf 1056863))) (node (node (lf 12148121733) (lf 7379472327789397770256) (lf 12148121733) (lf 12148121733)) (node (lf 57729259986953) (lf 9150512897748741242926) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1004411580500721714) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 7969795171841569341478) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 7231952432688632627242) (lf 77978150488493595035746308)) (node (lf 3825524745) (lf 8855301925681393827856) (lf 3825524745) (lf 3825524745)) (node (lf 119310502109321) (lf 9298086853637220974644) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621465800) (lf 1044940129259290680) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 945863679390810172) (lf 7453250302387237781643)) (node (lf 131954281660588) (lf 102266795671606) (lf 131954281660588) (lf 131954281660588)) (node (lf 16175079569) (lf 1080977167783460942) (lf 16175079569) (lf 16175079569)) (node (lf 1974511) (lf 1062972122102333528) (lf 1974511) (lf 1974511))) (node (node (lf 14161436819) (lf 9664225296) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 138555109113976) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426865737) (lf 1062924286098661384) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712016089) (lf 945830694041911304) (lf 16712016089) (lf 16712016089))) (node (node (lf 990878240020267148) (lf 981890277923381312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248559289) (lf 7084333445201925619756) (lf 17248559289) (lf 17248559289)) (node (lf 794719) (lf 1044957719029415956) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 765693304540315668) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 8707773023381373927466) (lf 1409392645)) (node (lf 102815948431499) (lf 105563585773596) (lf 102815948431499) (lf 102815948431499)) (node (lf 14698504331) (lf 7600959380553625829434) (lf 14698504331) (lf 14698504331)) (node (lf 16040943787) (lf 127550328660028) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 3440993) (lf 7969885260326791331908) (lf 95118293049477)) (node (lf 133603213615283) (lf 119859250413626) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605092909203) (lf 1117015860944044116) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990867) (lf 7969624018563054534664) (lf 1990867) (lf 1990867))) (node (node (lf 85771907383428) (lf 11677491246) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 7896017197248293535772) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398278219) (lf 1004410478438940684) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 8560235080896750436360) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826977) (lf 1080987068958376032) (lf 1826977) (lf 1826977)) (node (lf 11953940559313576148996) (lf 7896071249239915102252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101304993) (lf 1004421475300212774) (lf 15101304993) (lf 15101304993)) (node (lf 17249050817) (lf 909808493555843092) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 8560235103986494619698) (lf 4765048839)) (node (lf 15906218155) (lf 113261241024556) (lf 15906218155) (lf 15906218155)) (node (lf 1941645) (lf 9150485886046581620800) (lf 1941645) (lf 1941645)) (node (lf 139104127639725) (lf 1062972120760156228) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 3375473) (lf 8707908146763358076998) (lf 11745222795)) (node (lf 12416622771) (lf 117661166649416) (lf 12416622771) (lf 12416622771)) (node (lf 12544200349672429731908) (lf 9298276037806919712880) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 16644595832) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 864776895999770652) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675210) (lf 1062972117002059788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 7231889365801174908940) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830161) (lf 131951059927056) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 9150593961442522431532) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 990896932791222314) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 8707809040083765051412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205138888510980100) (lf 3162443) (lf 8117450199120411656248) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 123156980039726) (lf 16040452267) (lf 16040452267)) (node (lf 1843407) (lf 9298239982621621616704) (lf 1843407) (lf 1843407)) (node (lf 16040943791) (lf 990902975072010314) (lf 16040943791) (lf 16040943791))) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 135802102669479) (lf 16107044948) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 74771019038728) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 7748434226463977652232) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521685) (lf 878301994572759086) (lf 51129505521685) (lf 51129505521685)) (node (lf 516155) (lf 9298086840443081441308) (lf 516155) (lf 516155)) (node (lf 12839492374438441861204) (lf 882810540257738772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974959) (lf 1044912086343712780) (lf 974959) (lf 974959))) (node (node (lf 1474692) (lf 6641611572038928285712) (lf 1474692) (lf 1474692)) (node (lf 57730333745161) (lf 6863008549512073887796) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1004421476105519154) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 7748461264554416341030) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 8560118005998136262698) (lf 1597573)) (node (lf 162734700691494) (lf 963849490866536464) (lf 162734700691494) (lf 162734700691494)) (node (lf 128107668906121) (lf 7084387493895012302902) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355549880520) (lf 107758515421244) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 24740957921293) (lf 3211609) (lf 1062957271447273532) (lf 24740957921293)) (node (lf 1466419) (lf 12214501430) (lf 1466419) (lf 1466419)) (node (lf 63227757764691) (lf 8855446074954330406990) (lf 63227757764691) (lf 63227757764691)) (node (lf 17248952553) (lf 1062970465587028060) (lf 17248952553) (lf 17248952553))) (node (node (lf 46731190509587) (lf 878297594512916496) (lf 46731190509587) (lf 46731190509587)) (node (lf 136901614297269) (lf 7084324429206577840156) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900407449987481672) (lf 860278797688422412) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 141303956054201) (lf 1062924286098374664) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 270351) (lf 1080973874818842696) (lf 270351) (lf 270351)) (node (lf 565315) (lf 7896017206044386557996) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 860280998456541222) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 7969795161945964691476) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 8707908131370195288106) (lf 10000343173)) (node (lf 1053944579064430763) (lf 117658213859356) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1810635) (lf 8265069188806141919290) (lf 1810635) (lf 1810635)) (node (lf 9224444023324234301610) (lf 891820491177246788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 8117513256112264724548) (lf 6346382602072256233604)) (node (lf 1089973376620331187) (lf 138550948364346) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1089990970752647314) (lf 8265123247394833252438) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 666607515668217864) (lf 16846315731) (lf 16846315731))) (node (node (lf 98966516703364) (lf 12482723875) (lf 98966516703364) (lf 98966516703364)) (node (lf 855786745484361882) (lf 9297969746852769595420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104575551798932480008470554) (lf 1004413776973873164) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 8560280116893024223240) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 94567664025616) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 8265042159511796252716) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1062972118746890278) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 7305793440084505690132) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 882806686598266936) (lf 13355786375)) (node (lf 1941677) (lf 131952938975276) (lf 1941677) (lf 1941677)) (node (lf 1062970471896088716) (lf 8855365002464456196160) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135039063399415980) (lf 1004421477447696454) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622741) (lf 136352864600136) (lf 12416622741) (lf 12416622741)) (node (lf 48934106587207) (lf 860264503768612872) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 6789167505832317108232) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 9150449837458353291292) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956382669815962) (lf 860280997248581652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 6789203536828359393292) (lf 16980599005) (lf 16980599005))) (node (node (lf 15100813469) (lf 6862891436130552741904) (lf 15100813469) (lf 15100813469)) (node (lf 8486466154191170060422) (lf 6863008546213539004462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 1062954526829281322) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 8560280123490093989908) (lf 3293453) (lf 3293453)))) (node (node (node (lf 109960357789828) (lf 3293515) (lf 8560181064089500958776) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 100067638165556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893181585) (lf 963880277192114248) (lf 13893181585) (lf 13893181585)) (node (lf 8855513644349823500462) (lf 1062960569982378058) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 3416479) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 123159664394326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 882780300131205128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259417144) (lf 828737102253850632) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51131384569869) (lf 107214061338670) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 1080949679992766492) (lf 1564859) (lf 1564859)) (node (lf 15101305051) (lf 1004411578487455764) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 8560181039900245147660) (lf 2105591) (lf 2105591))) (node (node (lf 6912598055) (lf 9297969740255699828752) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 7896044232040197341236) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 1044957721042681906) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 972868784883204134) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3522863) (lf 1044928579018129450) (lf 1204363)) (node (lf 1400875) (lf 9150593946049359642640) (lf 1400875) (lf 1400875)) (node (lf 50033081278475) (lf 9150593966940080570422) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 111057050353724) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997285959254020) (lf 3490139) (lf 990907372917112892) (lf 9887652997285959254020)) (node (lf 63225878437907) (lf 131953610063926) (lf 63225878437907) (lf 63225878437907)) (node (lf 63228026216531) (lf 1008923970718318676) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 1062977070374420584) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182981046450943836164) (lf 864770297789153296) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780468) (lf 9150359765465805717532) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904298930377) (lf 860285394758287372) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389615731) (lf 8117450172732132589576) (lf 8389615731) (lf 8389615731))) (node (node (lf 778267) (lf 117660831105108) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 7084369473998944649260) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 860288695038050342) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 7305739396888977145876) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1220741) (lf 3350935) (lf 8117396152626348228658) (lf 1220741)) (node (lf 1417261) (lf 136349911810076) (lf 1417261) (lf 1417261)) (node (lf 15906463941) (lf 8855446063959214129210) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930605) (lf 1004418178778546244) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 3342691) (lf 8707836088069808390212) (lf 3154255887)) (node (lf 1482805) (lf 117660629778496) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 9298167937122211463254) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712097973) (lf 7969660047360073564168) (lf 16712097973) (lf 16712097973))) (node (node (lf 12282159251) (lf 13423370312) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 7379535384781250838556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 972854491702034444) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 666609714691473420) (lf 2072701) (lf 2072701))) (node (node (lf 1564815) (lf 102264245534736) (lf 1564815) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 8265069181109560524844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942187) (lf 105014769451050) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 972878680487854136) (lf 13355901063)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339946054) (lf 1116998268757901376) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211023) (lf 1044957722384859206) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224988445433233416) (lf 3252619) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 119860592590926) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 666607518017028104) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130791) (lf 7453250292487068925960) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 878297596391964716) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 8043681221830785957916) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555816989) (lf 801722103908155412) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910172) (lf 7231952416195958210572) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1008911880453062800) (lf 8264843985735028801552) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259987013) (lf 864786791604420654) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 122607492366386) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 7453250308979743342630) (lf 3440913) (lf 3440913)))) (node (node (node (lf 5033271307) (lf 3457359) (lf 8117513249515194957880) (lf 5033271307)) (node (lf 12953444497) (lf 113261777895476) (lf 12953444497) (lf 12953444497)) (node (lf 1843401) (lf 1117002666804412488) (lf 1843401) (lf 1843401)) (node (lf 13577380161132323242088) (lf 1044957723190165586) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 909801897895477256) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872528070709319761976) (lf 7748461248061741924360) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86322065875085) (lf 900827140072210486) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222010401) (lf 8265123215508996046876) (lf 35738222010401) (lf 35738222010401)) (node (lf 14832853149) (lf 1004418175557320724) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 8560280119092047478796) (lf 2056439) (lf 2056439))) (node (node (lf 127005875364007) (lf 8264979093723850162192) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 7379562419573154644020) (lf 15638012103) (lf 15638012103)) (node (lf 7584161893) (lf 882810542673657912) (lf 7584161893) (lf 7584161893)) (node (lf 3473695) (lf 7969885243834116915238) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 8707908129171172032550) (lf 155653)) (node (lf 126455515504774) (lf 7896071233846752313360) (lf 126455515504774) (lf 126455515504774)) (node (lf 14564270277) (lf 9298023803242437673012) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205487820872) (lf 1004421476508172344) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476885643) (lf 3293523) (lf 8560280143281303289912) (lf 11476885643)) (node (lf 16174653585) (lf 131953475846196) (lf 16174653585) (lf 16174653585)) (node (lf 1974417) (lf 963883575726997582) (lf 1974417) (lf 1974417)) (node (lf 1657395039200706664) (lf 1044957723592818776) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161207443) (lf 107214061027363) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 138553498501216) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882121) (lf 990866691188293640) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018089) (lf 882780298319200264) (lf 17249018089) (lf 17249018089))) (node (node (lf 8117288054694580748428) (lf 105558753935395) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601568) (lf 9150666010240467468316) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980353181) (lf 1004423673115541524) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 7231871355800711905300) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3424565) (lf 7453376411968333201450) (lf 872488965)) (node (lf 102816082665643) (lf 98966515908636) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698537163) (lf 8855301948771138011194) (lf 14698537163) (lf 14698537163)) (node (lf 15906726091) (lf 122610042732604) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293082253) (lf 3318163) (lf 1044956066809086012) (lf 95118293082253)) (node (lf 100617462112403) (lf 113262180548666) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020456222074355730) (lf 1117012562409111636) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13651140118578511626290) (lf 630578718649188360) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 99516339626131) (lf 11543273516) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064487979) (lf 6862999529118679597084) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454570696) (lf 122604942229516) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255135803) (lf 8707754990291166740488) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 1117010368419266646) (lf 1319063) (lf 1319063)) (node (lf 55531042054213) (lf 7379562415175108132908) (lf 55531042054213) (lf 55531042054213)) (node (lf 12987084341976450662432) (lf 1004411579695415334) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050873) (lf 8707691946493453205524) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 8560181060790966075442) (lf 2617319431)) (node (lf 1351139265865949226) (lf 102266124582956) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1613965) (lf 900825484228100160) (lf 1613965) (lf 1613965)) (node (lf 13429788193594314358828) (lf 1044957722250641476) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731956875) (lf 3309933) (lf 8117540278809540624454) (lf 9731956875)) (node (lf 1387141674337476658) (lf 138551351017536) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 51133264076821) (lf 9150666047623862812768) (lf 51133264076821) (lf 51133264076821)) (node (lf 16644980916) (lf 747672308961034248) (lf 16644980916) (lf 16644980916))) (node (node (lf 1269787) (lf 14631329882) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 9297996768450533867548) (lf 33539064504365) (lf 33539064504365)) (node (lf 120410684874907) (lf 1044912086343999500) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227553884) (lf 7969741114352389636108) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 4362346525) (lf 117657408552976) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 1135001672419541036) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892547) (lf 909832139498405930) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 7969939277134040809492) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338247) (lf 3457353) (lf 7453367412465659838520) (lf 40133315338247)) (node (lf 91277957943849737030778894) (lf 11677630510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893165199) (lf 8855446067257749012544) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 972888583004946506) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 3473785) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 14362001492) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 828737102455177224) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 801715504489578504) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 1080971124496269356) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919687724) (lf 927827290783072284) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 53332555767837) (lf 105013293056020) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007735) (lf 8560117989505461846028) (lf 1007735) (lf 1007735))) (node (node (lf 12081004676) (lf 7600833256674315042832) (lf 12081004676) (lf 12081004676)) (node (lf 57730333745221) (lf 8265105211006091182126) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 909824987639660594) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 8117369124431514189862) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 7453313361573549899818) (lf 1106053)) (node (lf 7046897703) (lf 9150449830861283524624) (lf 7046897703) (lf 7046897703)) (node (lf 15638143177) (lf 8265105214304626065460) (lf 15638143177) (lf 15638143177)) (node (lf 136355549880550) (lf 1044957721445335096) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1155085) (lf 3408215) (lf 972885277557686332) (lf 1155085)) (node (lf 131953073684624) (lf 105565330604086) (lf 131953073684624) (lf 131953073684624)) (node (lf 1080987069697294480) (lf 8265105228598277226574) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175177961) (lf 1044956072647655516) (lf 16175177961) (lf 16175177961))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 6641602571436743295004) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769417) (lf 860268902083624972) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712016057) (lf 972852292208787464) (lf 16712016057) (lf 16712016057))) (node (node (lf 990879889489035404) (lf 927851487487967304) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17248559265) (lf 6862999537914772619308) (lf 17248559265) (lf 17248559265)) (node (lf 778331) (lf 1062954525352886292) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 7453250299084138692628) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 7969939289228668715050) (lf 4630618117)) (node (lf 129205167038635) (lf 109961632350236) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772246155) (lf 8265042167208377647162) (lf 15772246155) (lf 15772246155)) (node (lf 16846250187) (lf 127556167467068) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246853) (lf 3473761) (lf 8117459212916736180292) (lf 10537246853)) (node (lf 133602945163411) (lf 123157785346106) (lf 133602945163411) (lf 133602945163411)) (node (lf 1089990970954113218) (lf 1135030259721961556) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990835) (lf 8117197971152999383048) (lf 1990835) (lf 1990835))) (node (node (lf 98966516703378) (lf 13087653934) (lf 98966516703378) (lf 98966516703378)) (node (lf 138001260109995) (lf 8043591149838238384156) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626072694859) (lf 891789698409218060) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 8117540244724680163336) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 1269911) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 8043645201829859950636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821465) (lf 990883183862710310) (lf 17248821465) (lf 17248821465)) (node (lf 17249018097) (lf 972858889278554132) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 8117540267814424346674) (lf 9597689991)) (node (lf 11611234445) (lf 11543412780) (lf 11611234445) (lf 11611234445)) (node (lf 15906611397) (lf 9298059838636526469184) (lf 15906611397) (lf 15906611397)) (node (lf 16980517101) (lf 909835982755938374) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706443) (lf 3408241) (lf 8707836095766389784658) (lf 13892706443)) (node (lf 12148170901) (lf 119860189937736) (lf 12148170901) (lf 12148170901)) (node (lf 12544200349672429731860) (lf 122606687084582) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8121147507) (lf 8117315064743311228936) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107127827) (lf 16913031292) (lf 6107127827) (lf 6107127827)) (node (lf 68723570860077) (lf 8043645193033766928412) (lf 68723570860077) (lf 68723570860077)) (node (lf 8191345281055680184474) (lf 860278798225293332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020088513050138345532) (lf 7453250294686092181516) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6510092321) (lf 136349106503696) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 9298167914032467279916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 133056612319426) (lf 990885382885965866) (lf 133056612319426) (lf 133056612319426)) (node (lf 3211529) (lf 8117540251321749930004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79174032212100) (lf 3195211) (lf 8560172056890246201400) (lf 79174032212100)) (node (lf 11745419407) (lf 131953073193006) (lf 11745419407) (lf 11745419407)) (node (lf 1974479) (lf 927851480038883400) (lf 1974479) (lf 1974479)) (node (lf 16040911055) (lf 1004423676739420234) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 16643981396) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 105012487749640) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295481) (lf 7969795155348894924808) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 33537050976269) (lf 837765192699297838) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 963856087936303132) (lf 516151) (lf 516151)) (node (lf 12839366271999406669852) (lf 882786897200971796) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 909407) (lf 7305793435686459179020) (lf 909407) (lf 909407))) (node (node (lf 12081004676) (lf 7084333429808762830864) (lf 12081004676) (lf 12081004676)) (node (lf 12101460469257547055112) (lf 819754093865517108) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15503777959) (lf 990896933328093234) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 7969822193439333613606) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 8707691958588081111082) (lf 1138823)) (node (lf 162734700544008) (lf 1008885487811330064) (lf 162734700544008) (lf 162734700544008)) (node (lf 8560262138234951729288) (lf 7379535399074901999670) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 122608700391484) (lf 1925227) (lf 1925227))) (node (node (lf 9887580933094851559428) (lf 3277145) (lf 972886377069330492) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 117659958689846) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834460741651) (lf 9150593980134220103758) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974505) (lf 1062972122370768988) (lf 1974505) (lf 1974505))) (node (node (lf 29139004465157) (lf 878300893047848976) (lf 29139004465157) (lf 29139004465157)) (node (lf 136902151184567) (lf 7379472334386467536924) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509769) (lf 1004393985764278284) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904835801273) (lf 7305793433487435923464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 778273) (lf 113262784577614) (lf 778273) (lf 778273)) (node (lf 581699) (lf 8043591158634331406380) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 1004396186532397094) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 8560090972305744085012) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1122437) (lf 3506491) (lf 828760191998033970) (lf 1122437)) (node (lf 1053937981860438154) (lf 119857237147676) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1941707) (lf 1116994970223018042) (lf 1941707) (lf 1941707)) (node (lf 1941613) (lf 1004411581708681284) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3162467) (lf 8560235113882099269700) (lf 1171471)) (node (lf 1089971177462849682) (lf 109964048269376) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8929206034056095482002) (lf 9150566962934502342742) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 7231790284410349322248) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 13087752250) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 6863008536317934354460) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608357357961242) (lf 945832893937762316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 8707908112678497615880) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 95667175669776) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 8855337969871575646252) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 860285396771553322) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 7748515297854340235284) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 891813885987225656) (lf 11208351879)) (node (lf 15906218125) (lf 136350985551916) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 9298086860234290741312) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 990900776048754758) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 1515701) (lf 138551887888456) (lf 1515701) (lf 1515701)) (node (lf 48934106587159) (lf 630578720997998600) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896983) (lf 765686707470549000) (lf 7986896983) (lf 7986896983))) (node (node (lf 12550643867) (lf 1008892084880695324) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 9298023790048298139676) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 765693306889125908) (lf 1810525) (lf 1810525)) (node (lf 17249050861) (lf 7748434228663000907788) (lf 17249050861) (lf 17249050861))) (node (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 7084387489496965791790) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 860288695843356722) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 8707908119275567382548) (lf 3326221) (lf 3326221)))) (node (node (node (lf 109960827576454) (lf 3342667) (lf 8707755016679445807160) (lf 109960827576454)) (node (lf 12953444525) (lf 102266661453876) (lf 12953444525) (lf 12953444525)) (node (lf 16175079631) (lf 981894675970031688) (lf 16175079631) (lf 16175079631)) (node (lf 1974385) (lf 1004421478253002834) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 3473789) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1004410478170505224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259286072) (lf 7231952413996934955016) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127537679366701088780) (lf 963877534318641198) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 1116978477548601372) (lf 1564855) (lf 1564855)) (node (lf 139103322218715) (lf 909808494965243924) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 8117540246923703418892) (lf 2105583) (lf 2105583))) (node (node (lf 3691307015) (lf 7084387473004291375120) (lf 3691307015) (lf 3691307015)) (node (lf 119310502125765) (lf 8264979113515059462196) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454243913) (lf 1062954527366152242) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522845) (lf 990883183661121574) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 7305793452179133595690) (lf 1597579)) (node (lf 32438747504683) (lf 9298167898639304491024) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175328519692063694914) (lf 7379562422871689527354) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266891) (lf 115455096930364) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887652997286160605188) (lf 3178845) (lf 1044950569250865212) (lf 9887652997286160605188)) (node (lf 92484965266054652776169490) (lf 136351656640566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 63227757748243) (lf 1080981565829988436) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896947) (lf 5460866824533992112136) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981059645553156114) (lf 900827137522073616) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 136351858475188) (lf 9297933718055750565916) (lf 136351858475188) (lf 136351858475188)) (node (lf 1117015867454570696) (lf 1004400582834143244) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615707) (lf 8560172030501967134728) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 119859854393428) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 7084387488397454164012) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695256) (lf 1004403883113906214) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034753) (lf 7748461254658811691028) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 1044932977064640562) (lf 13221666949)) (node (lf 33538124898317) (lf 138548935098396) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906611403) (lf 9298167921729048674362) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314408036) (lf 1004421477313478724) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 3211625) (lf 8560280149878373056580) (lf 5301739535)) (node (lf 33538930286643) (lf 119859653066816) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995625029) (lf 8855446081551400173658) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980533429) (lf 8117233999950018412552) (lf 16980533429) (lf 16980533429))) (node (node (lf 14429642899) (lf 13826023502) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 837755298235498524) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733439131) (lf 1004421473555382284) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 7969660049559096819724) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1826959) (lf 105562780467216) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 9150512896649229615148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942115) (lf 882810541734133802) (lf 942115) (lf 942115)) (node (lf 3195139) (lf 8707745989688981749780) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 990893079265771576) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 102266258800686) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879339945998) (lf 1135012667535818816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 1062958370959122502) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784716) (lf 3375481) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407855654) (lf 123159127523406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1004384089891045384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 7969759126551875895304) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 878300894926897196) (lf 12550627467) (lf 12550627467)) (node (lf 33538661785629) (lf 8265042150715703230492) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605909) (lf 1004400583371014164) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 7453313345080875483148) (lf 1056891) (lf 1056891))) (node (node (lf 319523) (lf 9297861653864642740240) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 8855301942174068244526) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 882810542271004722) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 8560054953404329705510) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033385995) (lf 3490127) (lf 8560235107285029503032) (lf 5033385995)) (node (lf 16174817455) (lf 12080283700) (lf 16174817455) (lf 16174817455)) (node (lf 1974473) (lf 1135017065582329928) (lf 1974473) (lf 1974473)) (node (lf 13577380161132323242088) (lf 1062964968028889170) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 131956025983066) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 1004418174752014344) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130793) (lf 7969822176946659196936) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572230805) (lf 927848737836482614) (lf 121506572230805) (lf 121506572230805)) (node (lf 70922862567481) (lf 9298140883638609985564) (lf 70922862567481) (lf 70922862567481)) (node (lf 139103053766813) (lf 972882532805312532) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 8707908114877520871436) (lf 2056431) (lf 2056431))) (node (node (lf 127005338427527) (lf 9297996761853464100880) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512009) (lf 864790090139303988) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642313) (lf 1004410481391730744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 8117540261217354580006) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3260715) (lf 6789203553321033809962) (lf 155655)) (node (lf 126456052375686) (lf 8043645186436697161744) (lf 126456052375686) (lf 126456052375686)) (node (lf 15638012101) (lf 8855337974269622157364) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 990893079467360312) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3391829) (lf 8707908139066776682552) (lf 13624369291)) (node (lf 16174817425) (lf 136351522422836) (lf 16174817425) (lf 16174817425)) (node (lf 16175079625) (lf 981897974504915022) (lf 16175079625) (lf 16175079625)) (node (lf 132507192107241) (lf 1062968272133914712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013756563) (lf 117660831105059) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 136355548954736) (lf 8120639543) (lf 8120639543)) (node (lf 53332287332425) (lf 1004423672310235144) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018073) (lf 891787497708158984) (lf 17249018073) (lf 17249018073))) (node (node (lf 990879889489084564) (lf 105558753960000) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705568800) (lf 9298239962830412316700) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135030266232520860) (lf 1044940126843371540) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 7969741118750436147220) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 8560181056392919564330) (lf 1409359877)) (node (lf 96218878664843) (lf 100066027552796) (lf 96218878664843) (lf 96218878664843)) (node (lf 15772278987) (lf 9150449853951027707962) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 120952655151164) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537279629) (lf 3375457) (lf 1062970465587003452) (lf 10537279629)) (node (lf 133602945179827) (lf 12482936890) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361377491) (lf 1135026961187029076) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023667) (lf 7231754255613330292744) (lf 2023667) (lf 2023667))) (node (node (lf 99516339626117) (lf 13087637548) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550665754) (lf 7084360458003596869660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354476007624) (lf 882810539720867852) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599027) (lf 7969939270536971042824) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 1008926176385433690) (lf 1319055) (lf 1319055)) (node (lf 11953940565910847266882) (lf 7600923344060025405484) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15101305049) (lf 1004413778718703654) (lf 15101305049) (lf 15101305049)) (node (lf 17249050865) (lf 882786895388966932) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 7969939293626715226162) (lf 4764803079)) (node (lf 1417387) (lf 105564659515436) (lf 1417387) (lf 1417387)) (node (lf 1941725) (lf 7896107289032050409536) (lf 1941725) (lf 1941725)) (node (lf 139104396091627) (lf 1062957277017636932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956871) (lf 3342701) (lf 8560262136579375169606) (lf 9731956871)) (node (lf 1387141674337476628) (lf 113263120072776) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 48933972254741) (lf 9298240000213807661152) (lf 48933972254741) (lf 48933972254741)) (node (lf 16913416372) (lf 7231871349203642138632) (lf 16913416372) (lf 16913416372))) (node (node (lf 1946378259) (lf 15033983072) (lf 1946378259) (lf 1946378259)) (node (lf 33539064504349) (lf 7379562406379015110684) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407855771) (lf 1044957718492545036) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227553852) (lf 8560036924712169029644) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6509830173) (lf 119856431841296) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 8265105209906579554348) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1004418177033715754) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 8117513229723985657876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1140924421) (lf 3490121) (lf 7748515317645549535288) (lf 1140924421)) (node (lf 11745452199) (lf 117659421818926) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 9298167925027583557696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 972888576562495562) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187981) (lf 3506553) (lf 1187981) (lf 1187981)) (node (lf 135802102669491) (lf 14630469716) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 860288693024784392) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 7231925392399170682888) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 1135014320024813612) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8043708243428550230044) (lf 1564735) (lf 1564735)) (node (lf 68725987057693) (lf 81370236289044) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 8707691942095406694412) (lf 1007727) (lf 1007727))) (node (node (lf 1474732) (lf 8264916043329066860560) (lf 1474732) (lf 1474732)) (node (lf 48933166948361) (lf 9150593962542034059310) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1004418177570586674) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 828753594928267302) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 7969822195638356869162) (lf 1138821)) (node (lf 7046750217) (lf 9298023783451228373008) (lf 7046750217) (lf 7046750217)) (node (lf 14564270217) (lf 8265123228703135580212) (lf 14564270217) (lf 14564270217)) (node (lf 131957033582792) (lf 1062954527768805432) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 15944059559947) (lf 3424599) (lf 990899676335603772) (lf 15944059559947)) (node (lf 131954281660560) (lf 109963377180726) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 8265123242996786741326) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 1044956066809110620) (lf 16175177961) (lf 16175177961))) (node (node (lf 1220629) (lf 878287698908119056) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 6715389547731715719196) (lf 8120705081) (lf 8120705081)) (node (lf 12691792317210438565960) (lf 666609717040283660) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16711884985) (lf 990866690986704904) (lf 16711884985) (lf 16711884985))) (node (node (lf 270363) (lf 963880284506996808) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 7084360466799689891884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 778327) (lf 1062930883168428052) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 7969759133148945661972) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 8560262121186212380714) (lf 4630683653)) (node (lf 129205167055019) (lf 113260167282716) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 8855337977568157040698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 127558314950716) (lf 16846250155) (lf 16846250155))) (node (node (lf 11610988677) (lf 3490145) (lf 8560181070686570725444) (lf 11610988677)) (node (lf 133603213598867) (lf 131953878499386) (lf 133603213598867) (lf 133603213598867)) (node (lf 981902380672499858) (lf 1117024657037197396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 8559919828922833928200) (lf 16577880275) (lf 16577880275))) (node (node (lf 98966046916740) (lf 13087703092) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001260109979) (lf 8264952078723155656732) (lf 138001260109979) (lf 138001260109979)) (node (lf 50033349713947) (lf 1004411577950584844) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 8560262102494514708488) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 1117024662070427760) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 8265006130714777223212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101272225) (lf 1004423674323501094) (lf 15101272225) (lf 15101272225)) (node (lf 17249018081) (lf 1044916484390223892) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 8560262125584258891826) (lf 10134560903)) (node (lf 15906218155) (lf 117659287601196) (lf 15906218155) (lf 15906218155)) (node (lf 14832672909) (lf 927847081992372288) (lf 14832672909) (lf 14832672909)) (node (lf 16175177901) (lf 1004413780866187334) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222791) (lf 3441009) (lf 8560280157574954451026) (lf 11745222791)) (node (lf 1482931) (lf 123158724870216) (lf 1482931) (lf 1482931)) (node (lf 12544200349672429617172) (lf 107764958093380) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8121147495) (lf 8560036922513145774088) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 878296495806578716) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 8265006121918684200988) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675162) (lf 747678908379611156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025498287898684) (lf 7969759128750899150860) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10805813393) (lf 138548129792016) (lf 10805813393) (lf 10805813393)) (node (lf 7896134315035445444742) (lf 9150666019036560490540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315726437) (lf 1004423674591936554) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 8560262109091584475156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900799099506311300) (lf 3244363) (lf 8707746009480191049784) (lf 900799099506311300)) (node (lf 16040452263) (lf 136351119769646) (lf 16040452263) (lf 16040452263)) (node (lf 1695889) (lf 8043708267617806041160) (lf 1695889) (lf 1695889)) (node (lf 16040911023) (lf 1044946171204460618) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 16912449620) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 122604673794056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 8117369107938839773192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237020685) (lf 900827139535339566) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 981870486714220572) (lf 516143) (lf 516143)) (node (lf 12839492374438441861148) (lf 1004410478975811604) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138689183988937637950) (lf 7969876222341210996748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1368103) (lf 6862999522521609830416) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 7084387492795500675124) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9076870068535266164902) (lf 1004423675128807474) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 8707691956389057855526) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 909820588183748650) (lf 1204359)) (node (lf 1333122668064718856) (lf 8265105194513416765456) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1663051) (lf 864791189650931766) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 108864469516348) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 1044943972181000252) (lf 9887652990688889487364)) (node (lf 63225878454323) (lf 119858981978166) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026200147) (lf 9298167932724164952142) (lf 63228026200147) (lf 63228026200147)) (node (lf 2105585) (lf 1062977068226936936) (lf 2105585) (lf 2105585))) (node (node (lf 46732801187861) (lf 878301992559493136) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 8043555121041219354652) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930391) (lf 860280996711710732) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302006923448) (lf 7748515291257270468616) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 614467) (lf 9297969755648862617644) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 860285396503117862) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 828743699323617300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 7748461271151486107698) (lf 13221568645)) (node (lf 1053944578930204810) (lf 123155772080156) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1663117) (lf 8265105217603160948794) (lf 1663117) (lf 1663117)) (node (lf 68727060930667) (lf 909834889686761540) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973579) (lf 3195235) (lf 8707809066472044118084) (lf 1140973579)) (node (lf 1089973376486105234) (lf 113262583201856) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 51133264076883) (lf 8855446079352376918102) (lf 51133264076883) (lf 51133264076883)) (node (lf 16309182643) (lf 7305577260705321746440) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 12885426211) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078618) (lf 9297978754052024352796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608357357895706) (lf 1004418175020449804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 6272559594774731063308) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 98965710602256) (lf 1564823) (lf 1564823)) (node (lf 56630687948871) (lf 9150485875051465343020) (lf 56630687948871) (lf 56630687948871)) (node (lf 942181) (lf 1004400584847409194) (lf 942181) (lf 942181)) (node (lf 9482761497348356702400) (lf 7969876226739257507860) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 909828284765143096) (lf 13355835527)) (node (lf 1433647) (lf 138550008840236) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 981890277923520576) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211051) (lf 1004423676470984774) (lf 7584211051) (lf 7584211051))) (node (node (lf 9346855575561) (lf 3539313) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622741) (lf 13825114190) (lf 12416622741) (lf 12416622741)) (node (lf 65426781003847) (lf 1004379691844468744) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 7231889363602151653384) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 7600959364060951412764) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555817045) (lf 1004396185324437524) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050845) (lf 7969795157547918180364) (lf 17249050845) (lf 17249050845))) (node (node (lf 15100813457) (lf 7379400270195359711248) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 7379535394676855488558) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1004403883919212594) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 6789167522324991524902) (lf 3375377) (lf 3375377)))) (node (node (node (lf 109960827576452) (lf 3359055) (lf 7969903268128231079992) (lf 109960827576452)) (node (lf 11745468561) (lf 105565196386356) (lf 11745468561) (lf 11745468561)) (node (lf 15101190289) (lf 1008916274136907848) (lf 15101190289) (lf 15101190289)) (node (lf 62129856946281) (lf 990907373118521426) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422773267) (lf 3506557) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 136353804124246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 891817738707189768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543862660726840) (lf 7305739390291907379208) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85837127663781805736280084) (lf 1080971124630487086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 1134992876326518812) (lf 1564847) (lf 1564847)) (node (lf 123709890977949) (lf 1004413777510744084) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 8560262104693537964044) (lf 2105567) (lf 2105567))) (node (node (lf 6912663591) (lf 7379535378184181071888) (lf 6912663591) (lf 6912663591)) (node (lf 128106595147973) (lf 8855274923874838855732) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161895) (lf 105015708975160) (lf 7584161895) (lf 7584161895)) (node (lf 3359007) (lf 1044926379994873894) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597587) (lf 3227955) (lf 7453367404769078444074) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 9150666003643397701648) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 7600923351756606799930) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 122609640030268) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049483) (lf 3244381) (lf 990910671452045372) (lf 95118293049483)) (node (lf 92487031319406406334308386) (lf 138550679928886) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102157552558725185994768402) (lf 1117010363385823316) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332435) (lf 6124949611188743929864) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981059645083369476) (lf 1008913528579162128) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136352328261814) (lf 6641611578635998052380) (lf 136352328261814) (lf 136352328261814)) (node (lf 123159866687688) (lf 860288693293219852) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389615675) (lf 8707745983091911983112) (lf 8389615675) (lf 8389615675))) (node (node (lf 778255) (lf 123158389325908) (lf 778255) (lf 778255)) (node (lf 1663171) (lf 7379535393577343860780) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517664) (lf 105014501015590) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8657969249) (lf 7969822183543728963604) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1613957) (lf 3408193) (lf 7305793456577180106802) (lf 1613957)) (node (lf 59927477723179) (lf 95669054717996) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906463885) (lf 9298239979323086733370) (lf 15906463885) (lf 15906463885)) (node (lf 13429734148749317144620) (lf 990899676537126980) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301723147) (lf 3178861) (lf 8707908145663846449220) (lf 5301723147)) (node (lf 31339638579221) (lf 123158187999296) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995624981) (lf 9150593986731289870426) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980582581) (lf 8559955857719852957704) (lf 16980582581) (lf 16980582581))) (node (node (lf 12282159239) (lf 688163) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026797) (lf 8264979100320919928860) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003542139083) (lf 990868890211549196) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889492573) (lf 6272640659568023879692) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191210140627507527822) (lf 109960827043856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 1008900880974118956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 882798991828877354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 8117459186528457113620) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 1044936275599523896) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 105564793733166) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339913230) (lf 9298122889031309770816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 1062972120894373958) (lf 7449960527) (lf 7449960527))) (node (node (lf 1224996691971784712) (lf 3408249) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 131955220676686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 1004393985495842824) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130743) (lf 8560054936911655288840) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 900827139401121836) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 8855337961075482624028) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294557) (lf 860288693830090772) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 7748461250260765179916) (lf 1056887) (lf 1056887))) (node (node (lf 352291) (lf 6641602564839673528336) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 9298023799943902789678) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1004410480989077554) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 801731997163995174) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5033517067) (lf 3539279) (lf 8117540271112959230008) (lf 5033517067)) (node (lf 16174669969) (lf 117659824472116) (lf 16174669969) (lf 16174669969)) (node (lf 1646737) (lf 8265123239698251857992) (lf 1646737) (lf 1646737)) (node (lf 1657386792662171752) (lf 1062972121699680338) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 138553095848026) (lf 3825655861) (lf 3825655861)) (node (lf 66526426882133) (lf 972882532000006152) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130777) (lf 8117396129536604045320) (lf 16712130777) (lf 16712130777))) (node (node (lf 88521223348365) (lf 107214598209590) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806208975238779568160) (lf 8855446047466539712540) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980386013) (lf 972858889748545556) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 6567788569145960087572) (lf 2056415) (lf 2056415))) (node (node (lf 127005875298439) (lf 7379562399781945344016) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906183) (lf 7896071253637961613364) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121098345) (lf 1004411580903374904) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 8560262118987189125158) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155659) (lf 3309867) (lf 828755793951522858) (lf 155659)) (node (lf 1035927981531652230) (lf 8265006115321614434320) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 9298059832039456702516) (lf 13490495625) (lf 13490495625)) (node (lf 136904835915977) (lf 1004423675531460664) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624500363) (lf 3424597) (lf 891820483057057852) (lf 13624500363)) (node (lf 105564794618000) (lf 138550545711156) (lf 105564794618000) (lf 105564794618000)) (node (lf 15101141137) (lf 1008919572671791182) (lf 15101141137) (lf 15101141137)) (node (lf 16175194345) (lf 1062968266563772504) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161240211) (lf 9663963152) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 138554572243056) (lf 4362543157) (lf 4362543157)) (node (lf 66526963769429) (lf 1044940126038065160) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018041) (lf 909801896486076424) (lf 17249018041) (lf 17249018041))) (node (node (lf 990879889489084556) (lf 981890277923356707) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526433) (lf 9298275991627431346204) (lf 12953526433) (lf 12953526433)) (node (lf 1826911) (lf 1044916484390510612) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 6789167512429386874900) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 8560199070791429079082) (lf 4630585349)) (node (lf 129204361732267) (lf 102265050841116) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772377291) (lf 9298023806540972556346) (lf 15772377291) (lf 15772377291)) (node (lf 16040943819) (lf 122610311200828) (lf 16040943819) (lf 16040943819))) (node (node (lf 11611021453) (lf 3408225) (lf 1062977062656868412) (lf 11611021453)) (node (lf 102816485367955) (lf 117660227125306) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953375891) (lf 1080987063388209236) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056435) (lf 7305541231908302716936) (lf 2056435) (lf 2056435))) (node (node (lf 810733704834072708) (lf 11677319203) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550600218) (lf 7379508363183486566428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 882782499154460684) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 8117513223126915891208) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 1080983770423492698) (lf 1564833) (lf 1564833)) (node (lf 11953868501719538221060) (lf 864785692092792876) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123709890961569) (lf 1004418176765280294) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050849) (lf 891794094777925652) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 8117513246216660074546) (lf 4764917767)) (node (lf 11611234445) (lf 109962706092076) (lf 11611234445) (lf 11611234445)) (node (lf 1810573) (lf 8855337980866691924032) (lf 1810573) (lf 1810573)) (node (lf 16980484331) (lf 1062957271447494724) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892722831) (lf 3285391) (lf 8560280150977884684358) (lf 13892722831)) (node (lf 12416622771) (lf 13422461000) (lf 12416622771) (lf 12416622771)) (node (lf 51132995510293) (lf 9298276029010826690656) (lf 51132995510293) (lf 51132995510293)) (node (lf 16913465524) (lf 7305658325498614562824) (lf 16913465524) (lf 16913465524))) (node (node (lf 3959660571) (lf 16107724912) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 7600923335263932383260) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003407790235) (lf 1062926485121916940) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227422780) (lf 6789167508031340363788) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 4362346513) (lf 123154966773776) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 9150566939844758159404) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 972882534281707562) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 8560235087493820203028) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899086345) (lf 3539273) (lf 7969876246530466807864) (lf 4899086345)) (node (lf 11745452175) (lf 119858445107246) (lf 11745452175) (lf 11745452175)) (node (lf 1695945) (lf 9150666030031676768320) (lf 1695945) (lf 1695945)) (node (lf 16040943823) (lf 1004421477716131914) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187977) (lf 3539321) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 15033172052) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1004403881100640264) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 7305712368694143107080) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888187405) (lf 878300895061114926) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 8265069172313467502620) (lf 532543) (lf 532543)) (node (lf 68725718556701) (lf 122605479100436) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 972854491232043020) (lf 1007711) (lf 1007711))) (node (node (lf 1409156) (lf 9150359758868735950864) (lf 1409156) (lf 1409156)) (node (lf 57729259970569) (lf 9150666020136072118318) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 972882534818578482) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 7231952430489609371686) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 8117396148228301717546) (lf 1204357)) (node (lf 7046897673) (lf 900799095949033488) (lf 7046897673) (lf 7046897673)) (node (lf 15638012041) (lf 9298167918430513791028) (lf 15638012041) (lf 15638012041)) (node (lf 136355080093896) (lf 107764957872188) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 15944059559941) (lf 3490135) (lf 1044942872669356092) (lf 15944059559941)) (node (lf 131954281644176) (lf 113261912113206) (lf 131954281644176) (lf 131954281644176)) (node (lf 50033618231379) (lf 8855419053356566134862) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974509) (lf 1044957723861254236) (lf 1974509) (lf 1974509))) (node (node (lf 29139004465171) (lf 878296495001272336) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288719541) (lf 6862963500321660567580) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900407449987498068) (lf 1004384090159480844) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956185305) (lf 1044909887320457224) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 270359) (lf 1008916280780783688) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 810742496564248620) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 1062972117538930708) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 6789203541226405904404) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 8707836073776157229098) (lf 9463472261)) (node (lf 837765199746654346) (lf 10469670940) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663173) (lf 9298059835337991585850) (lf 1663173) (lf 1663173)) (node (lf 15772246187) (lf 129755190755388) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611119757) (lf 3514795) (lf 8707755023276515573828) (lf 11611119757)) (node (lf 837769598330101906) (lf 136351925076026) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1089988771729391762) (lf 1135043453861691476) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 6789068426640514777096) (lf 16577880243) (lf 16577880243))) (node (node (lf 810733704834072708) (lf 13087719478) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260044443) (lf 8855247889082935050268) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584825608357357961290) (lf 909804096918732812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 8707836055084459556872) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 85771570872336) (lf 1564827) (lf 1564827)) (node (lf 109964384813188) (lf 9150449846254446313516) (lf 109964384813188) (lf 109964384813188)) (node (lf 9445746397716005191840) (lf 1062954526560845862) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249018049) (lf 1062930883168141332) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 8560280139982768406578) (lf 11208302727)) (node (lf 1417357) (lf 123156845821996) (lf 1417357) (lf 1417357)) (node (lf 15906414733) (lf 8043708263219759530048) (lf 15906414733) (lf 15906414733)) (node (lf 16980484269) (lf 1004418178912763974) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892968591) (lf 3457393) (lf 8707908156658962727000) (lf 13892968591)) (node (lf 12148170901) (lf 131954818023496) (lf 12148170901) (lf 12148170901)) (node (lf 1761367) (lf 122608834625599) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8707610875103090622472) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 107212853379100) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977645) (lf 8855301932278463594524) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956933029609626) (lf 1004393986301149204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599021) (lf 8560054939110678544396) (lf 16980599021) (lf 16980599021))) (node (node (lf 12953329821) (lf 6641530507245635469328) (lf 12953329821) (lf 12953329821)) (node (lf 8486430125394151096454) (lf 9298276000423524368428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 1044940128319766570) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 8707836061681529323540) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900799099506311300) (lf 3260747) (lf 7969885253729721565240) (lf 900799099506311300)) (node (lf 16040452239) (lf 138550143057966) (lf 16040452239) (lf 16040452239)) (node (lf 16174932169) (lf 8265069196502723313736) (lf 16174932169) (lf 16174932169)) (node (lf 16040714415) (lf 1044957722653294666) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 119861129461846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 882810539452432392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259417176) (lf 8560090965708674318344) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 51131384569877) (lf 927848737299611694) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 1008892084881096732) (lf 1581247) (lf 1581247)) (node (lf 12839492374438441811996) (lf 891794096455729172) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105595) (lf 8560172032700990390284) (lf 2105595) (lf 2105595))) (node (node (lf 3691372583) (lf 7084360451406527102992) (lf 3691372583) (lf 3691372583)) (node (lf 12101532535098123517960) (lf 7379535397975390371892) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1908841) (lf 1044940128856637490) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 882796790993616934) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 972870983906459690) (lf 1597575)) (node (lf 162734700691464) (lf 8265123208911926280208) (lf 162734700691464) (lf 162734700691464)) (node (lf 58829979639883) (lf 8265042165009354391606) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 122608834625596) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997286160605194) (lf 3391835) (lf 1044946171204288572) (lf 9887652997286160605194)) (node (lf 63225878470707) (lf 123157516910646) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033483997203) (lf 981902372551442516) (lf 50033483997203) (lf 50033483997203)) (node (lf 1990771) (lf 1062977062656868447) (lf 1990771) (lf 1990771))) (node (node (lf 10182836931262867980292) (lf 864770297587589136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105565532897460) (lf 8264916049926136627228) (lf 105565532897460) (lf 105565532897460)) (node (lf 136903762043081) (lf 1004396184787566604) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 7969876220142187741192) (lf 2056315) (lf 2056315))) (node (node (lf 221199) (lf 1080977173353726030) (lf 221199) (lf 221199)) (node (lf 680003) (lf 6863008545114027376684) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 1004400584578973734) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 7231952420594004721684) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1155205) (lf 3326269) (lf 7969822200036403380274) (lf 1155205)) (node (lf 1053944579064422538) (lf 131951865233436) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14832722117) (lf 9298140900131284402234) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930661) (lf 909834883244310596) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973575) (lf 3309923) (lf 8560262135479863541828) (lf 1140973575)) (node (lf 1089973376620322962) (lf 12885590080) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48933972369477) (lf 9150593984532266614870) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980582643) (lf 7748299118475156291592) (lf 16980582643) (lf 16980582643))) (node (node (lf 5838921751) (lf 13087801408) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 7084387479601361141788) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733439179) (lf 972882532268441612) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 6789068428839538032652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826967) (lf 100065222246416) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768226848834) (lf 9298059827641410191404) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 827427) (lf 860288695306485802) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 8117450179329202356244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 945857082320977976) (lf 11208417415)) (node (lf 25841409253391) (lf 98967723868206) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 1008911876090396736) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 1044943978019749958) (lf 7584211047) (lf 7584211047))) (node (node (lf 18143082815497) (lf 3539315) (lf 18143082815497) (lf 18143082815497)) (node (lf 1482901) (lf 117661569302606) (lf 1482901) (lf 1482901)) (node (lf 47834326425623) (lf 860268901815189512) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 7305676339897124077576) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 1116999920441557020) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311917) (lf 900805693018800156) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057755) (lf 860285395295158292) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980484317) (lf 828739301277106188) (lf 16980484317) (lf 16980484317))) (node (node (lf 15101075617) (lf 702640712344371216) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964805) (lf 7379562416274619760686) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 105015306321970) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 765703200144965670) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2885787659) (lf 3440975) (lf 7969939296925250109496) (lf 2885787659)) (node (lf 16174669997) (lf 109963242962996) (lf 16174669997) (lf 16174669997)) (node (lf 16174932113) (lf 1080973869248577608) (lf 16174932113) (lf 16174932113)) (node (lf 70926084186217) (lf 1004423677276291154) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570453523) (lf 3539325) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 138552827412566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1004411577682149384) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 7453313342881852227592) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280076) (lf 900827139937992756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 8265105201110486532124) (lf 1581121) (lf 1581121)) (node (lf 16980353243) (lf 945837291984273428) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 8707836057283482812428) (lf 2105535) (lf 2105535))) (node (node (lf 100617059360903) (lf 837748701165731856) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270279) (lf 9297996781644673400884) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 122607895019576) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408159) (lf 1062940778772791334) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 873778601320824964) (lf 3277107) (lf 7748515309948968140842) (lf 873778601320824964)) (node (lf 90068884478223274941366282) (lf 94568469331996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328513094792527882) (lf 864793388674187322) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 118760074313788) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 3277149) (lf 1044953867785797692) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 105565599039546) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 1135024762163740756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 6272523563778688778248) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980840616371454885892) (lf 13087506460) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136352328261812) (lf 6862972507520915324956) (lf 136352328261812) (lf 136352328261812)) (node (lf 136354476007638) (lf 1004403881369075724) (lf 136354476007638) (lf 136354476007638)) (node (lf 8255332443) (lf 7969885227341442498568) (lf 8255332443) (lf 8255332443))) (node (node (lf 86441664369572614215221262) (lf 131954482479188) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 8264979109117012951084) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537184) (lf 122606687060006) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969217) (lf 8117396136133673811988) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3440961) (lf 7748515314347014651954) (lf 1105927)) (node (lf 59926403964941) (lf 98967589650476) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810629) (lf 9298276008120105762874) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314407980) (lf 1004423676336767044) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5301723143) (lf 3244397) (lf 8117513257211776352326) (lf 5301723143)) (node (lf 33538661834773) (lf 131954281152576) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 9298167939321234718810) (lf 46734814781461) (lf 46734814781461)) (node (lf 16913465586) (lf 6272640657369000624136) (lf 16913465586) (lf 16913465586))) (node (node (lf 14429642887) (lf 1597524) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 8855274910680699322396) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139035) (lf 1004423672578670604) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889492541) (lf 6789149493632830849036) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1318945) (lf 113259361976336) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1080958476085788716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 1004410480452206634) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 8560181044298291658772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3342663) (lf 1062950674377441336) (lf 1122313)) (node (lf 11142328850567594852366) (lf 109962840309806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893198023) (lf 8855419045659984740416) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 945866978798223434) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971768328) (lf 3424633) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 136353267253326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 860280996443275272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 8707628889501600137224) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 927848737165393964) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 9150485866255372320796) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605853) (lf 1004403881905946644) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 7969822179145682452492) (lf 1056879) (lf 1056879))) (node (node (lf 417827) (lf 7084324422609508073488) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 8265042160611307880494) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 891817741525762098) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 7748434242956652068902) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11476770955) (lf 3162451) (lf 8560262128882793775160) (lf 11476770955)) (node (lf 12953428113) (lf 119858847760436) (lf 12953428113) (lf 12953428113)) (node (lf 1974497) (lf 8855446071655795523656) (lf 1974497) (lf 1974497)) (node (lf 1657395039200723052) (lf 990910671653404760) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 131956428636256) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 972852292678778888) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130745) (lf 8560117987306438590472) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506840682645) (lf 1080971125167358006) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601592) (lf 9150593952646429409308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101304989) (lf 1004421474092253204) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 6789149498030877360148) (lf 2056383) (lf 2056383))) (node (node (lf 100067236438150) (lf 7600923328666862616592) (lf 100067236438150) (lf 100067236438150)) (node (lf 119310502125705) (lf 8265006135112823734324) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584161865) (lf 1004418177973239864) (lf 7584161865) (lf 7584161865)) (node (lf 3424553) (lf 8707836071577133973542) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p33499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2a1e6c39b079912c61cf84b089db165427644ef8b2a13ba2d7c5910b5d15462c985508a9b164c2a6454b8b26152a2a7c5930a9d487e1cd921ea3b70e7c8ed51198b2a446288ec373223948d687282050bc2104a8b8c5eb22e11fde3fb819ea46715846125231805a0eaa917c11f245b466c1d547ff91c21ffa447c8af111d209e4708826a457088c198522982a60602913c1ff244b002c0f4522384ce02041195221809e016c209521f80b617ac1e9521d8e561c9415b521b819a032400f43ab87220eaa90cc01103cd485e2e18017040548562c487a10b3d484619f9210a4270c0451244af873e12ba908c5631849483e2f0920d83ce002c102520b8f321634904848f112a225c47d88f1114a222c8c7818f09bd1fce42387f2984b072c6125209829a1c8c2478532a2b71cac19941738122456c0b945a3845a0cca1d7c5890b4500d601a83aea40f16542c8851aa40b178430752039f0a3fc40b58f42a403141c27e8af0a3ff3c2c754816b1d7147f633186610b9547ee45488df91c2237a8fcc589038a158c2cf51f7860a0c3454551f39e1e3ab40b58ebc9d3747cc8fb816f02e23a6a8fbcebb02d63aaa8fac5e10c1547ce7588ea302da3c328f8c25103cd2e861c8802d023a466c1d544af8d6a12ba5a8cba116a22d0419e8b18a3df054404e8180895f042425751ed8826117c1e94c258b121e842cf914f07052ebe0a4848f0a612e866128baf067e2e828f5c03704a6079a8f4c5c3002e081219ac3710669479e019804f00d5202641c8808996f2a6c1808ac099674384659848f196d4796008801700d5478e018812923c3005403551df8b2a164428f51dd809e08128edc5930b2a12aa8ecc5e90bca1e328ebc2230665475625c84bf1e2d30961a483551849474e1cf80ff095d426625f9098a3a31cac19a51cf8c32077411e912ca27f1e9489f438d8f520e328e6c39f095d472e54683011565441e2f08200901f441c40751c98172098219bc371066d471e1b8872b066d47160a98186a38718bc0438234a3831e3c3a351bf859a07aa10ec1dd00ee08728dec66d0cd2172a1d3c391074d46ee0ee8077044146de8db90b707c242a28d1c23f234546e686f8412a36f0f9c1ed90c4a36b28e44e5809114a546ce1f385cf075546c645d87cc824f00e409351af8ef21dbc38a51ad8f221d1a8d5c02b234946a61b886a70d560cca8d3c1dd00fa08828d2c5d10759468e2e886190722077403b802b044220041d64851914621428d0c03d03d11f9e45187e6a33f1a44343878ca33b00dc0f5519b90a61fa641c87e8a33300f40f351978b7e170439b50e58bd643928cac11502e9464e3bf877b0ef207e417b81b304e146463bf877b03f609c28c7c5070b3d46361b787b303ae0e328c5c7a90eb1462632d836d0172097a8c3c8ef11e2232a8c2c65b0c7219fa8c1c795070146062c4879d0b4145fe16b9174a2fb45843d1878ca2f70e6c2cb859507a545e603e821e903723a440d517785a245d601c81e88f97042425942dd86d60b72034c027075201a43e5884aa28f0d9c8a35173804e0ea28b8c05b04da080a8b7c4f915d90aae00f90eb05560bca8b6c3670f3a45248a9916b907645a647d880ea2cf229c3f6c8f10fd945163689144a2cb1e742c4865908ba458e340910710e9458639387250b95457e3138670a2bb0dbc1c6515b832e036a8acc7290af61d628abc1490a69455632d8680a2a7196c0f78260a2a316240e591470b42453e42188ad915e22b28a6c24f229700dc0f3514986d60c048a3c1cb070945161b581ef0cb609840cd82dea2871c8c0a68324a2830dc4399913f8cc21e3289ec59306e21cd43c6513b8d6a0424159418b8d4a172c36c86c2831306240d0818aa25b16f48968640a27303bc08f51378bb201241de47cb91d61f2a89ad1231ebd44ce395878ca2631ee4424512f8b7a44b645e88e9116544ae30b863ca253186411f863ca24f00cc892c0e700d5038e071806aa247090482c51218752190488fc84d117f236445f511b8ce60a2a400d11b10014476373814105e521a6434911b91d2212288cc6e7028213c23ebc74701ba23bc47887d68fcb231c3f2511790d223a43e651158df61c0c3c64131882201ca095c131001e04aa03ac07f016101ce03a800b00e51c3e20586090e031c04387878ca2271784173864380ae081231fc6430b6618fa888c0fb024d443e30b8640a21b1ccc19940fb81f603e40de510b8b2e19bc23250dd859e437242ec8a310b943de87b8800a2131db434088f9220f23ec464485591d221a23dcc7b910a922ee47488009103215c43547c38f8622023dec7bd1175441607f8128903f1f0c40f48578f7a215a881c4690a49440616881e2a1ff0e641d750fd87f2183287dc7c7100d43e643490f791d222f287ac7910d0121c6349860c8f8f1f1c43850f387320fdc1d7481d903a200e46c8802a1e3037c877c8ab0fb723443ed50ed827604fc00f50eb827a04e400f50e98e5205542a650e781720372872c05b04090e0e1b38382a1c703f415950e18a0e13e457a50df87a2119c1e950dd81fa436e35582b2a1b3068c0d58186a1af06940d681869e3f0f641f383e31e3d43563bb876f02a60cd265ec309129132ce659850709fa32c2659ccbd09f232ca7e2c4b709823f12869c391098a0e9a868c1cb0701) (ReplayFast.packedGroup 6 0x4ade1a692b690cf05540c347df8fbe219a97ac6a923a54bce2ff80670cfa45e406f52f183da0bd291cc5ff00ce48e2977c153238d4b5632d80b9114a22ac8b487db119e462496a80daa5db1dc43bc8758a5d71f4c46252e9815e4b9e8bf8188a5cb4b0491b52e38e561d62970c0ff02594b7e36f878ca5bb197c22d52db8e5e0cd4357c6af0f194b6632f825ea5af073c8e252d5847e19fa969c03903d54b4642188ad075d4b3e3e387faa59b00ac04c52cb8e660cda2b9c7290ae61d62964c6330eb14a161ac9284a52f0d3494b52c78172036a962c78104e14b0e2b287930b414b0645588cf0fb622948b480b90cb6455447c820d01b94afe327872b0f4e4af62be8758a5770d6494d52b98aa6462a95bc71d064d4ad63128230a5671e541c187492563231c41e486390c622aa957c72924eb055493a52ad839646ca955d2530cfd4aa620a845aa54f43bc1d752a5a2d21f52951c2270c614a8687582f4a53f030422e529d8aca498294dc1c30aca46ca94cc7350aa105160a28174a4c30714048923724c222ac0cb87db01b54a5e38e85650f264a5645388c70e8d497632c925ca52702ec22e83e10d014a461c1926701b54a3e32d926d251b495c33f47f38fe623da945c04f04054a26211854aa41348242d052878bc2080a942c79507054a0e0aa854ea503196422d527f80ce037293ec5eb07a149ee0a4855f24f31c6c29a527790ca23d293ac4230a9d49860e29260a4c7498c22d52698f2249a491b52738e3a434432d821b249f23248b4882f249e097a938c42324df057c39a854e8d071e04279467d8d061d7c33e526d838649aa934c8a71156231c4679268a4d71e7c1c152698e921d9433f52678fba210a932c7a10705498e20a8450a4c348dc92fd16702ed46ce3d091b2a4bb02ec22d525b919e1a0292cc6590766117292bc84511a9495601981e8a4a7490c1d7525187660fb2927c197064d49360a4871b2497123c29952498bfe491e32c8680a48b1684921c8ad11a5490643a87d4a47f039c039523d8bfe455291dc65f04c148e606e91790d0148ae38d8532a417461c3a452098e92231c45351eda46e475e87780dca393003c8e651b38706469642188ad0b41463e42887fa809b20243fe404b809601340de51858f8a1fea878d0f1246d22e60cf88b8a307036c33f91798fbe23528b9c01300d5455e1e084f2a2a302ec06e4835906a22c28a4c1090d6a0ad28a2c00b002a04ba0b9c1c102e544fe1ce91ec85570dcc155512187224482873c6cf241532ce9008cb280d30e4403450df860a45125d7c58b175d434e3cc918ea1a31e448c24cb786ce4542480c371245523fe2c592088b470dd42d148fd804e46ca47dc727227d23e61b691c891e30dd48eb48efa3ee32da475c367230523a61c891a491c30e448b948d98c3a45e246bc58b22ad23463d091488537077c14d438586ce0e1212fc36d04bd08860ee8220843f077410f48af838e439a2d0c5890b410ede1c983b6877b0e4c1de42df86d60b7a130c36d04c1096e1b6825a883f0e5420f42db86d60b6a131c36d04c509761b6825c853f077c14f429d83be0a72451c36721a10e061b3838086ff0d9c1bf437d86ce0df244cc39b21bd0ea61c883a8908f00b486943a587220e921d6c3910759127e1cb849e87730e4c1dc43bb87260eea1dfc393077d128e1cb84a2893b0e5c24e45318b1614c229ac58b0a69116e2c7845a8a5f162c29747f5908e1fd2422c847108920d64238834905b211c4164819908e2062406c84710191f7e42387de833f22bc0cf47f1915e1fc243dc8af10f5219645788988fbb22bc3ee4839915e2192004c839001120de41c88368fa720e43e947c591461f123e8c8a30fa1220e4518882919f2344467487991a221e2431c8d110c520564688814910f2384443482391c2208a446c8e1111921864708860918f23c4477489791e2225a442c8f1110920c64788830901723c440548b591f622d23e4c8fb0f91225647d8894911323ec444487591f621d2417c8fb105d209647d8824913f231c44f4893918e224a44ec8d9113921b646c886c8f9f23643e7489191d62242459c8e911651ede47487b690ff23a443f476d92021db245cc8ff0ed922de47e876c916b23e43b646a391ae1a8a2dec8b50b7922ce45985bc8ffb22e42de47fb916e16f20cfc7fb033d1fe63fc819e8feb1ff40cf47c98fea067a004c7c900111f163e280088f831f0400447bf8f7e00223ddc7bb00111ede3db8008864b0da4192432786d20c9a299c58b0a65136e2c684da89bf163426f44dd8b1a1372270c58d09c111662c7845888bb163c22e441d872a1072210c3950841106e1ca841a89430e5c250459f8b12167a2cdc5890b3516762c4859c9f8b13147e25215839648528adc37122b500d61cc8034871b0dbc1c651d186e2474291bc1c92301451e3d09146a34f18748d35191819a46423e5c6b50f95450e1b49142a26f0e4c89b510d86e24432874c57b21d1440601c910084e30dd413844658b2e11922a4c5930a9110b61ce842c85e30dcc17842f586e60bd217bc37305ed12ae1cf84aa86730dc419c433386e20cca198c371066112ce1cf84b2895b0e7c25643d187360f4227ac59509e913ce2ca84f289e3165427842ef86e60bba179c37305e50f4e1cd83d2879f0e6c1e743cb8736)) (q (ReplayFast.packedGroup 6 0xdcc0ff800b23e23a5471593af100e1f4421f93b102e23a2a103d3c3161a4f141d0938f0c06395c68383db040e4f9c47093c127ae08e4128824f1092373c6f78e951c56350445d93ae8c072c349c793c506e20dcc1ba836f0b9e4fac1d488530fa607fc10080130b7e08dc9f3914d0472180c339828d01a61ef49ea8cd1041e2c349f38375229a0ea442987d304720dbc339828d01a64f5468e93d916191ef62e783a910a61f4c68a8cdf1b72026c107816b1b6e45dc6a84603961a0dd41b981ff06e208042df8013046e4e3c3018cdf041e4f646db460386ea2c341b982010ba64f149c793eb0b9e0ea442587bd0c061ba49f68b0d27ce08e41ba8373229a07fc00591f127ae0ea442488bb27f24fec6ab91771ba637d49d78e0c9aaf362c6b193af1aad4fee68591771a394fe60ee8b0d27ce08e41ba837303fe00fc9eb83a910a61f4c1c893f901de002403b8d1d06e60dbc18e53f99a32375c0b593b0a7ef1aa48e653f5864636ea9f9c6a90b954f4e38486089c6b01dc03c8dbb27a638d29f8c6e90c11217642e87faa7df20041d453ed86e60dbc8fb53eb87b20f9c67a53e985ae07aa9f3c37306ea4f960ff93e38016079a9efc24f1a814f06122837106e60dd411893c1045d081e9ef8e410ba23a549ec82071b9e4f8612693b4a7b30dcc1ba82d3244d081e9ef8e0927c2081c6f793d91c554f86704837106e60dbc1668def1c560c8c544ca9f06022a229efc371034e06bc1b983750b9a173c72281ff040245fc9eb91eb002616fc6b48ddb1a4a060411b8e0f02d636ec1918a26a7b30aec9ec53dda71a203c47c53db8a6e12aa9ecc371064629ca9ebc37106e60dd40ff8015056e1704100420786e20dcc1ba82b1055e170400a8206a7ab01dc04a53d386e20dd49e8c62f010e08da9e7c61911654f0e9e18b0ca79b0dcc1b788eea7971f0c42d47bb90ae1eea9e4c9b7060626ea9e3c00b03fd4f161b983750bd6016c10353c386e60dd488353c18b7e004c10353bf86822a829dec6bd0a490ede2ea83b6a77701f430e8420a77301e404c53a989c636be2d2851c806b101c01a4d9d8d521afa6ccc1090d6a0ada6cac5a50a49364646486809a97196c12e8d1190321db2586d3b916192fa61b8837527512d461178b1b801a079a586cd111b5e36646ca8be906e2069c0d7837306de36746c882d71a9606040b58b0d161e2c44181834116a21af458d4d91848208ec6c84daf85a62fa26c8cdaf276a36429dccd9506ea0dbc9dbc0e5050d4ed61b88375256936568a693b51a9634445f481a7035e09146ce81811b2205ac6ca93b705a636626cacd9d17d20dc41b78d95166d4ede1808d9d17d20dc41b98b331b2b0c8c1668d94a76b0b5c5f4425384a646725fbc33f17ed4ece9758098a76301dc04c53af864618648dd53ad8d521d5c36253ab964a2c8c1a08b30a75301fc11753a787c2175402283bca74b1a8407b849ea7372a0453f8557150d10262048034a72f160c3ac4be9a7360dc41b993951b2a4e5c0f28be9048a36741918d90a7370dcc1b7831727354e8e0738286a7431a4c144539ba72e0dbc9cd8d98a73f0c045fd539d86ea0dbc073869305194e6e1808a74a7330dcc1b78316a72f4e546ca837306de45fc6a582bd062e36629cac37106e64e4e1579391801e07a29c7c37306ea013c0ff538d8cb619fa475c35311d54e2e1b4871d11694cd60d281ad26694e263cf9291838e4a429c3c8450ed94e162e083cf270712a427a46af8d661aba96ec0c125b94ce60e480bb26720eba9c0c0a5039a061a994c15f0e6a1532062c7932651030e06180c5003d4dfe3d69376a4cf499c1c2537d828e1c74192537b8c9e1d629bcc7930aae16829bbc1d10b5d4dd63d09372a5ff072497f537383920eba9b8c6d5026e0b7a9b7d0eb003e0a8c179536d8cb219fa9b5c55f0aba32aa92fd25f0b3d4d765808acd0a062bc29a9d35315d61414568535ba6b64d7279dc16f02e23cea9b4c6cf26b22394456888f075e4d9e0c784de962b155c2b28b14a48f17f492353658cb222d29b1c14109e94d862ab8a3aa6bf1c6c904535d95921404568535b8a1613fc57a53598d9e1bca081c107020606f29abc50114614d562ff83eca6a7142c2838ac6a6a30dc40a981bca69f054c19b534d82aa109c2a7526583964992957c577255d4d2e0a991d0a6931aac36153478f2207242b092e4a68b07043ce856325c94d0e05d81c125874b0c9a0d0ef01b54bee3ce81c925f54cfe0ca8326a67b0714961533b8e361d2299cc45b10f321e44555337815e471299ac0af03014cce1499142a6630a4c192532f81fa0aba996c14109e54cae4638810a6534a542cf5327905a1db2992c0bb01722f82904c79324114c8e10d918926460c9a214c42902ba153a43ec7f510f9490692080dca64720c440852698c7249a298fc043263d4c861078680a63f175c8c2531d829214ca967c45d08b617549678420842b07b410a531b812a4c663e98852a62f088402193158f8a201a0a2c10f02894c4e43687bea6231dfc3ac530f8e664c361158336a5b70dc496d406b809601aa985c1550aea061a984c5c50d854c1e44688a8a60b086419b5303912e229a980c38302ee1fc442152ff8176036a97ec67305194bee32c80bb23054ade0a392b6a5f3196c8a9880f0cfd4bde0a78151003d) (ReplayFast.packedGroup 6 0x100c87f4b7587e243fa57ec08b035206c42c9810d02da060c29484bd16d92bbe2e284b291d716442c98b75194a156465544d78b26165c26ac0870c5e10b21dac6ab0569094e39c8584817f135c26a845708aa22e2049c0931d0616442ca851d04a639bc05f83f71cb1094e2188252817f2bbc9fc8e79017e390c4758d450b2216540498e830a3a0f5412983b5088a3a621dac07900560e5c2e886170752212442888551bd610841da848f093224f43fd40bf887e094a049d411012616442c982530e7216140d481b1017e0604475c44704a502fe3c184f70eea32cc38a8aef11d6024c05f8e2c91d716442c98af909f22b9205fc2d505f21df42c881b1091e2b9c53d88eb068e2adc552831321ba0cd2049c253017e160c57e8d891c163a642a985910b2e10c4223843f1cde35147218617005201e42e89413075a2b9c5178ad510a621340b587d3117e443c31d92610cb2024a05fcafd1b12094c5769413087e390a05ec0bd017e1eda57ecaef0b264fac73c8e8f15fa123c5764e8fa7d639e465982530b061af40954cb395de16442ca85930a3e3a0c6598aeb0a022b9a705c44504a7094c74785931c163a3c2c8859328422be2705c5572845094e74785910b26094c57e941b160537c62c8859328491f2e2ca859327bd094e705877d0eea06a40d887590f96094c0c347cb8f96382c09547cb9c161df43ba94170eb238b47478595035206c42c985971b1206140b782bf1466247c6f887cb1cf2193c3238529237e39bc006842c9c17382c74781a903620b540c294269c173a3c2c885931c16505ca0e942726c34d849b58af90aca2bf29b5c55926d5509e2c885950b261af435d91db0a3e39e474184b5284b2b945738559145d507670594171d1e1df43ba85910b2a06a40d885931c5a45740c38185059e4fac19a8e7915521af43ac851f087a3a0c73784b50a522b92554c593283a2aec554834115f9508e2b08ae4a83b1644a0e8b032843156c573541d8aae506e2aa8aeca82f3a3c2c88593150229fc2aa8a7a9c17506ca0e82b9036e1e0ca0b8e0b05e6507e35586c49c17382c86e8df1057638b2a0dd41b283b382c71682b905820aec6c493ff1be1506e15c877d0eea06a40d8818704a61d62a0bc1a90362061296cc0c125b12bbea0b941b1d1e16442ca859315de1554578541ba82e16442ca8553087e390ca098d8927d639e425b8e830a3a11ec2ca859115e2165c56b8af30cb211f4a0589c2a83300e49f443ff87fe4f12a0bc59515c5024e3ce8093282b0714448d4090b41212e448884aa82712fca08d3f91cf1503e3cf8659038e503692d8384a8171e7491b9409a4861a02a03c7cf0f7d50160c783aea8071e7c1bf525ba4b62102475c1cb0f421c6c2ab835311d650069588746a7d716542c993eaa7ff03f409353fd84a24b4a9fdc4bf1a6a4fe635491daa7db0b4c9f353eb81fe12b29f3c25103c94f7e1cf87caa7b300cc8f84d2d9a5a487c68953c580a20f329bbc7a70b024dda9e1cb752783155c5b6538f8e6a057c19b536386b20d3454f4b0d8ba22c3293ec05b24f94d86519936114694d263d58714a2671e948995301820647328ddc7130c1d0a6603c8298a30b20c4192481d853e20746eb516d8b7212828b5c5df079d3a2e08f84a110fe1f8272bc7290a91025603c80949c63149436d851c9bd701e46f54df38baa0f8402283ba9bd7185c20f4dd78c3208fc8dd4dd185c208126e4c2e10565370e1eb83a89b831b9c9b142298452056c1984db9859e4d22668c7a10b4107d69ce8cd083e7076c0f981f5230936ce0e193009b17001c14f4d638c3219026abc70d0d85354638686c691cf21144734c37986e30ec2ac8b42966707bc5994d2191ce21141c24d198f360e1268ac5c50d7d342e3db87e099bf082c1034cd7858e4e52616c37106e60b2c9974c2987ce2e82609c37106e61aac16682b097ab186431e4b358b82183a586c3ad223e18f23dec05100d91dfe1238be88c0712fc1d642998a52108214bc55f221d08de03c841e840f4f0c58682070f7a08dc6a0938f0046341a11bcb0d271e081c3de8237004a008c6859177041e347211bc2070f7a3344014917f19ad081e1038b0d27ce0a64127837106ea2c341b982010b7e07fc00982371b764f9c128837106ea2c341b982010b7e07fc00982371b7234549eb8db303be4f146e083932786373c11c85d30efe1ddc0d381af1ba2173421f842f1b921d640c38dc302e21d0430b8b43166a0a5c8964299961a4e3c9e282990c062f5467783e11c612f5658683d506ea0dcc0ff800b21fd27d69d788070fa24ec214cc1dd161a4f9c11c837506e608042e981ff007e002c9eb93c50c061ef48f88c2d0ce60a0c23f847b08d6337c4fa83231c5e385469085cd0c320e4c03b863d053222f24fac37106e60dd41b789f51836304c5ea8c2b1852197c47c916b11a1337e3bf8777034e06bc68c4c2d961a4f5c3bf8777034e06bc1ba836f051a034c23e846d090230b466f8d199bb634646eb8df3087e1d640c38deb02e21d045b04cdf83ba0dd458683730402174c0ff803f278a0c8c7178e151a42173430c839300ee4f543e682998f6e0a644594c2d86e20dcc1ba836f1836304c5ea8c2b185a30a4060916c8f7b2c3412793e68c072c349f393c31c824f7c58693d7278637bc9f3823906ea))) (q (q (ReplayFast.packedGroup 6 0x23f42218d1291fb06a40d885ef0116336c086844b087e36b40c1816d145d21f621885ef086a344c66d8dad09ae364c05e83dd089610bc6d085cf005a0eac21a88531a261f4c03b8d551b3d113e0ff8265066d112e227844b021a02f40dd81b703621e0c9fc8e391b4e173c26383d91cee21f447e8033009e43c40f3810b05e647a40ff801f044a4534218808891fb37fc1078cfa90fb4fe42638e77098a39cc01685930b2e0b4c386881d0d8e07a40f285c50eae003401b82391cfa10b49fd8e61286e0ea2227c44b021a06a40d884bf01e212e46d08e3b089a113c169870d103a07a40f285c10d56384c00580370406377415f8d29030209dc542816b0bfa2cba40ec2d31aad113e679820f1bf5113624681b703621e0c019804f01c643c492a81e71c260bcc6ee810b057247a40ff86a1003e08948a693d91b7e34a440e8e48889710fc70593f90896130c25e8e72889739dc25c8e80887316440d481b10b261134a1740bd817a173c9b5803d0b9a39742f78c37089e2dd42258d2d0872395472693f915fa353a32ec019085902f62f78c37017a1974614936a8cbb30dc7278e8e87ff00f465240bd817a17bc1ff8c37021a06a40d8843f0886060c6f88e5487ff02f42f78d0f19ba4dac1f383ff27d102f62f78c371a1e33741f98e2d1a9e0e5c879865d007a02f232ec5ef186e43cc7168d4f072e343c66e83f316ea02f69b588fd1092214c3f480bd07ff0ffc8ef44d385a607a21ffcd0f19ba1c346fe40bd872e0ffc66e8025199e16442ca85870b26165ca088ae315ce2b54572893d0232126426980bd116605240e284170cba21f2879ce2d1a9e393c25f941126d600f48794e5d8b2a165c72e536b8b2a165ca0943ff81e203bc9b58d4f0d6a0ffa727c4b91c9d368e1f8848a9a1f343c6d1941781ce479a9b5c5950b2603ac07884b31a9d343e1fd8d0e895b03c425c811c81c70b4c92a402f805e038a1f9c5d70baa12b466e83f322f70ae492a44ad87e60ae42e985ef00be4dac27b84ad07d24684912917b27d3104c56353cf849e46721ffc5950b2e0ffa9b5c5d50bae50446ba85d50bae37f61078dfca3bb0b4c8d04e8f9c165042614c4bf1c9d0fce1f985d50bae30a4a08870d23be5042667c5950b2e333c90f8cca985317542eb8c291c9f4fe46a74c299c9e46846144e4f85a60fca614d41707c612b42f78c370b6203c45d044ad8baa175c9fc84ad1a9e12dca0b44ad8baa175c2f793f91a9e12e425a8cdb26d6113469643ff9bc2487c6cb43f387e617542eb94111bfa1e0c2f787750e2a1bb42c88b010b2a2bd427c8aea87e7175c2ea85b107e61f2c1ff8cdd095a353c6148e0b282d30a607884bf1851353e2ca85971b4e487c72744ad8bde30da1ffc3f31d1e353c20494170f9617541ff8e4f095a03c42d8942507aa2e82878c2cd24a912b625f8409282d0fce2eb85d51d1e353c1f98da3036e1e0c17985d323ba175c2ea8dfd041e33721f9c5d70b62174c2ca85930b2e487c1e5917b1b2e0f541f9801501de505c5d084bf095a369a66ec5950b2e33dc90f8cdc9d1f17bc0868c369bfb16542cb8dfd243e366a696c5950b2e34b26bac70d23bd343e2ca8597278930de61b84471a1d35c61ee83d91c75343e66d917f1a1d35260e490f09a4707742e693ce986f1df43ba8d710eb235d46b88cdb186e345c69f8d490e82348a68bc24f283130de6ba803919b64fa401c877d0b2206a40d88593049e091469f83371a2e061c6918c370646346c6c7c2cb03d135d666d8d0f006e079c66d824f1a1d35c666d942b23d6343a66dcd750866336a6aac23b02e2026266dcd750126363c8bf8d7109ae35542e684371ada00ac66d9433075135c60498d8f22fe35d426b8d551b0635c430c823f0b9a00ac66d8e8f224150f62af8565194150ce30c823f00ee00aca194d8fa2fe363a6b8c42f1ad9336e66d83d91ae150ee42987d327a950e61d69319013150de30b8079286716442c99432a86b0f9c4704d75a2fe35d2a19c853109a1f4c45f80990c82058c129481d8646207272ece5d243e36c2a18c239233150b63128234a85700e48f8542987c60ea2a13c1cb0f420e148a792149d074c641d44d759d0635d4a13843f1ada00ac04985cf07b20ea42228d8f00f2213445f85910b2650a40b185850e7250aaa14c4451b1e35b401580930b9e0f641d488530fa650a404c54279d06509c7418d751ae2024c0458591035206c42c985cf0056336c1d484451b1e50b439c942f83021612a16c84d117e173ca15d10f285309046b34cdb8b2a165c1ea83e7079a014466d5427887e35b26a7c5950b2e175c2ea8d4f243e35c2a12c5910b2a1472a11c40d247d21f643e845a87ff16542cb83fea843003411a541d81760724a0dd2a701b9505e2ca85970bae1754a09cda1243e38caa08c5950b2e36a490f8e50a7d703f415a4e439c8634129b5c5950b2e175c2ea91db9b5a487c72a4e83a2fe3a0a86ec6250ca13a6632794189d074fe404581a90362164c6c18d75030635e42948e8316da12ec25a8d6d1c1635fa741ce831b053a3e3a08d669d0705c46b34e798d5603f416782b49cdf0914a0c4e59a7624c6447448b791be22da721c40721fd382e2c885951c1538b62ca8593095a476c00a85c122f5382e201851c9b1347ec37b4d45847e4ec2659c03b194b) (ReplayFast.packedGroup 6 0x2ba278fcf2d1e3e3c5a431c863075d477e2858a46a3670ecc27050af87c20f9c85751aba42a453c45140b1803202c28b6c50b1b1336241d7409ba7aa46c46e240978da21bda000c09b0002025a8a9c40100a245aa89cc40f00e544ce8fd83aea243054c19a510f916e1bda879c8df119943a646786789a17342c08f50e7839a0602869c11f000e0262747c01304653a069fc930093eb09044fa4e7d8a024da2155c5c9055539862e891209a531b7c69444398aaa10e26aac0771aa9180e01686029cbb00aca144dc38056370a727c55726bd393632d93dc9c931e7c9474e2d869649ca705c50121cd2fae0e28bea927b480449e46238392188a225c559089501ee2e7807a9c0f0dc48994dfd80560eb26fdc5d1221d371611e93ae9b7f0d8494e4db1839246ca6d6c55d24992ebe2ae8bae9b5316248694da786da454a6d2c23f1a5936861aa926c9b371b7c9c14d97869a4df26c9c579269935d60e192849aaf07449854d4f8af249d22d1c7330b4535161c891aa91b3077446c48a38f42228a69dc03303cd34d62c990e89a63173ca1a4d2d80ee186410f4d298b9243b400f83c709e5348e373932c88231c2420892049a3f176c2ee878c9a271aac16486c285bb1b4416e4d0f84464e3a2a6c1550a9933762e18608999f1cb46674cdb80b20f32667c155094a15e42a64ccb802a04ec9c24cb78c4e10b2652c5790961328e2f183ce993b01540de4c9b937a14144e04c979606320e569850515d931c6188820098531abc15a40c78b2e031c0de4beb8ab2167a4a0c9410b952dd60e181c7135d02f628080bc96d728a455b811514e92bf65f280b914312aa619d833f1659284619d833f165124f68708b0091fb196405d884310821f7443d88cf2526037239ec6670b95188e05c9341246d16e63d08cb68b0f18e43c8867e8a5b02ec32c845c8a57075c3d985ae80ff01fc11a4499839e4572226c6592815112e0a483f2887313e447f93030b3910260e2817487e707140bb40bd8f324d6203dc3d92461011e03d804727f20fcc05e8d3b1ce610fc2f78cdb1d022bf42178e66817b011c9fc8409017a10fc73b40bd88120fcc02385ef017a043466d843f1a7d02f605e804709a210fc2f78c3708960fcc2048595035206c469f818316d605ac7134409817a0fcc02385ef087212d426885530b2a06a40d8844d16d6060c0868cdb081214a42178d30889b12d426885910b2a10242ac8c988873154c1f993f9035206c42f78d3519b6043422581831be110262ca859309a212d464b43f38886011e2f78c3707e6505c02343f380f602f41d885ef0826112c6b88ac6817f1aac360407b80f64fe4023877d035206c42f78c3722fe112c1f98e3901e21134679820f1bf60b4c8a680bf03ca06046948ddd066a0914709816b057e36fc1918b2287e745fc2f78c370efa1dd42c88595035206c420491a123ba0b348ae83350a3e1af421c818507e6083c6768aa91a090fce2c885931bee381c0b793c316dd01ee8a6807b0932083c05e83d90b9e17bc61b844b005a03c41d588530fd214ac296925521e20ae46ec83f31a3514b66768cd505820fca295c0f1057a2e8224ccd750931127e16981e4893301ec8a680bd07b2173c3be81b10bde347c66d8029089603c41d588530fd237dc0b5811f05720afc0f481e51baa003c35582b5089f091419b43f382d6047a03dd14d017a0f642e793f9008e17bc69a8cdb0052112c1d5884911760fcc6ff93f905a6079411c807b04a209146f28e7d1c3a4ebc6e243f38bde336c01480bd07b2173c22583ab10a61fa41078cfb24aa43c415c8e1d1bca05ac89c40bf859201ee3be81b10d560b8415982b1002a113a023c5ef186e02f4225852b11fa36842e783d900f61a5c5d082b9008e1ba436140478a5623f46d085cf089602f41ec8ba100f64fe46d380471b5216542c980bf193a126465140bf836e1e0c3868d9b05ea0bf4548407b889602f447e8da107b217bc24f85cf0756214c3f4852b008e36a40db87750b2206a43c18593017e047c0b1807b23be36b438685851b360bd435e915d02d34e7c5f540bf889602f447e8da107b217bc24f85cf075614ac42987e90b22164c08c816300f602fc2c28dac817f1ce422580bd11fa36841ec85ef093e173c1d58849109a22fc03d8dad017e1d5c6d28d9f1b620d6c88740bf817a0e4c1f984d70876364c6918db080f7112c05e88fd1b420f642f7849f0b9e0eac42688bf10a61f4c3f4884910fe21549fc8da70a56332c2c3852d0c463694294849d094216e434e8421083601ec2248db1023205a405f86770e7a18ea311c44b27f2369c47e85ef1b42127c05e83d90b9e0eac424885510fe214c3f487d3086a14b62a9852b0b26165c689816d023e0ae4296887d1b4a135c3118d93085a4ec4006823903d521f6294916d053114b66898db108a2135c6a28d92808f17bc61b8047017a0f742ca844b27f2369c2688c708a5716542c980f101de369c9ef8d96893f00b461b404791fa368443e8da5017a16542c980471a26111c6d684c127f2369c2688529192d011e47e8da10b9e02f42f7887d1b4a0f7466583f30b2216542c385930b2e336c0149429089621243dc887f008e4fe46d3404781e2134464c8c9719060ef424f847d08f614b4295845708aa011c34c8a11193607243ce88b891fb)) (q (ReplayFast.packedGroup 6 0x5312939c1411a46446490a9272aa130c7c88e55078c0a4582946c87b102d0486023809282371e7c946837e80070484001811aaa0b177c200860ca82b1e74a0a53d38bb64f4aa7dc39b29f5540e1808a96983b2d1c60e834d18a554063ce879318d12d2e2b18555169553fe2ff867c9cbb173c72e4dc38ba2370a705c5551c1552be16680be98c71e5c63153ff85964ffaa20c6e128813f263738fc8a53f197c94f4ccb8dbe332a890c72f22414a0e3949282a65b1b9c99652158bd648526cdc13b1b35364e3988d929a970db46a552f986da4be2974c58325d146e6a5791b8a98f176ca6354cda99a4e0a651c461194553f61868aeaa9f7178c2e5543ba8760ea249ec93d28d22baaa7cc4f9149953de2ed8670a9e353c465354f598ae2d242ac8c548ad30eb42b4889d913a2132801c0e70d12400aa79c30d1601400e240900304fe11f48d586bd277a530416994f504ea53caa7ac781059a0bc44779490a9e753542f2805729e517962f28200a9e71e0416682f2a9e32ba4a77c4f915e5013630e804d11b149163ce92450cfd53b60b589f4a9d70a848ad54e9887e104a801c2d329b2486480154e78c2e18648054ebf9dba082c75f4e9d9d5a082c74e54a98aa61d62801d4a905113b3e8018f3304163b3a801c20f0412400aa72cf011fda083484254e39de253867f2820d20b9537e2f184610ce151eea3e947aa97b52f493554dd9d420f9c7ac4ea79d4e0f647564cad8c0217fc65654db8c0217fc58254bda4ae52f2a6cc1d30719535e1068f7ea9ab179410154d381de03c477454d189ea147aa63c6bd0c1d22463ce8890a9233fac83f820d1df542de2e685d1216d4a3e651928f002a12c2a3cc6b529214a169429478a95b52b4a6354cf8ef61dcc3ac54cd8f3a50221f9c1c507e5496e3cf925b24d9532e8b492d8a99321e496e54b9a9722b02a63d47f157953169c185fb2811530e2fd8680a51f1e042f1944728e91e1e3c48787251d521ea438948a9834d4c5668ae70a122c02a5fc79f070952e6a5c8abca97b1e7c33f54bba6fa490e921867ca5a34b448a34f7187b63dc2a5cc507156d4aae3ce92aaa96f072ca5ac7a1075e453c93254b38f3e19eca58d25724d551a6a348ae6a8af456ca2b91d0a3bf477c52754af87360e6420954ada8fe070c51a54ab84464d3a3a4c71d028e1d223f9c71b0292157c29947498fe61d22a54c6bb237920d699e8835256d44ce2a991c48a031e6428091330179529e16e8195064952969428f1ea9470f0427a54a1868a0d1c5a9549f86a20cec4e8549d902a20a2a4dc35f187552662478fc2a92f155c5a5549583960ebaa49c8c70e8536263cc86cf0a023622a48c1090961523e4da89bb0612272aa32c2a128ca0cd29afc04926bd4f269e489caa91b072492649db93b60d4c1ac89ce93b7276c1a889f0a917068c17a5489824606021f9c14707e5521e49b8303125d5216837907f07b2419aa41c3451835218e150822887db218c1f6548186822ce2600c5e307a52cbe5978c0118460d145a74c638f321e6c6315471a8e228e2a3fc1cb038a28a2a3ed47d07c60fa4781547da11e0f94787547ba13e422c1f38f0aa8f32b1c56484fd15a14a169428aeb09f62bd2639c5590ac631caa3bcd2326b551d62f183caa8e707542d75471822a2baa9aecb530ab231829add35b26b91d76a22875c997b24dc65e892ca80b0cec1a8835316853fe62eb8ff897eb46a43604b2fa80a2cbc19f8bf4a80b0d4419d8b3e970b0d441a98b8490ef0ecc22e887710ea22344529405236546de005800d01a1138636783b3236e1382a37c629046551b604181bca8d7490c9be54698a022b8aa33ca35022a2a02a32c1ab05e5518e1f38ea8a8c3003411950f3a1e61bd203ac03700e944861549120a8bf1414523545d83de4dc2a2dc87b108546ae2ed860c97170c248d54b0f8b8217143384b0b961e2c2c19f8b8a961f0d4419d8b0ea8b30bcc178813d0405515e0ad8232a857159ca15545587ee13d237cc6f914a5514e1e084eca8a3187c328544f82a651361508334a897176c30554498bb6182239ec66b0e793f260a094491b813eee7e484b71f75512635a82f6a88f13c4276813f079d51161cf839b09d91be637c8a4aa88724942e5496192c2172aa20c2a505e550fe391814d0a6550de51f8a4b022a287a3aed0ed09e51be62838a4e8deb1be43ae86f4a86b05542585433860a025aa17c5770a9d0fce1f9859ca70b13cc9c284eca8571d1c3f9c7f302e950a620a92dca84b0d6458b541382aa15e42a752838af64a0aa03d40701314fee3ee8832a7d31e641d753dd8032005406853c3854244729d7c14105ed459e09b84de87e7459c1f9532786d61b549939370a73f1e4c2b0859e907320e49285385827612c28d2c54f0a9205648e648a38f42469445148dd918e23729c1c79d075d4df63ce859aa6d7209c16f51b78336117278fd1b71e3d4da608281bca3570d448d5535f8bb20efa9a6c15f02ae12c2996c14105e94c2e28a8714a603005403648399072234a864cf33217a0f6c864529d904a0b7a931c8ad10f6166c1d785530322498a949c89710794a3e08184b0a50b140c2848ae2a4eb421478083e720d949ce8a482f6a49b1e648b6480d901a23528f4d1e916090ce60af8338a42b016c10152018e1a0c7a8f4caff0a0e) (q (ReplayFast.packedGroup 6 0x2a9416d8829104a205446d95450dee2b54300846f158d0b6e0a982db05be0a44099833506624d4439992229a231ec424c82f915da1e3c13d8a63050a270405c82811496073c1b786e91c820c3c54886d103de34445528e458696086c38e825b102620444138831267e0b7a688c0b902a634443bc934f066a0864148825b1c87527416d4d1182a602e42ca91411a220864911825b037a204c099936a9a23054c89080b9269e4e3c1988717270a0a4468882db15aa20ac23983c1115a2b9ca6093729c830c6c3739273220246749144e3f8aa61ec499e855915da192e572864b0e521d6271ac30d228d383e0f780b90cb623e495280dc9bf32704548880f14c5376e187932c9b9b0c4c36e87149b77196c6b4c79d281254da692c79d25aa54da677c5390955335e2df85c5056a5162666d4791b81304698c800097a7419c83b84bf1f392f461868abe903f2bb427e8af6900b16fc305437b8b7e18221b2d11921c90a766919215265909661b9813926d2087636e82f281eb4bdc0c040f39826376c10e8ccd040e0dc41b2837306ea0dbc4b58df905b22ccc6928bd104a209145e98e0f1c8a36ec60882bb1b8a0de41bd825904ae201440f829b053a03d4079869f0d3622e25e8c96b1c7e37e2599c24f276d25ae1699398850f0a2424182868f8b081c1b88373166508765e8821d19ae376a10ec37506de087467793a31c1e45fc6b48371034e06bc1ba824f17a63734692421da2fe35a4077820703b60dc41ba836f00860094721896b041a39048a68d251c6a1f1440393a10472091410e8dba9c87081c1ba836f17a60a24349820d1c812f466fc8bd11826376c5e98e3f840e082469d8cee97a709149fa8e0e97a337e41b8837306ea0dbc5e8830117a5389e22f91529bdb00a40b580989b9b06040b58b1e8c1f1c243074d839a7e3f3c85c84bf219534fe7dd84c5097242d2682c1c7138d025e28587990c020c140f7809722da236c0c7929c8fc7077403b87b68f97566404944d78fc6135c9f38e9289af135c72187e30c6607a401b845089af390c71f87e324aa34140138e5523b60e4426b84350866373469f8e9303ba01dc2e888e110921edc3e591751b051f8e7218e3f2b3a37b473584d7086a373469f80770fc537b67218e3f2b3a453469f80790fc71f8c16b8d828fc739dc1c887cb05720b346f68e2703be05ac08f87e10fc61edc3e791db0132341411c8d3a9cef0b5c9fc8d83097e39daacece431c7e00ac8a68d3e9c8700f47218093080a43faacdc03d21fd390e01e8e430bde56661068120ab2f4c6c47051db8b2a165c021804523b554fe073828a9cab0f542ca859707ce0f6c049815d1ca91f2e07880ef1bda1f2c73b411b8f2a18e4a9f811aa94f0bfc149871d294e208416154a7904a20bca5340c58aca0714062514faa6e453ca5f531d8aba4c72acac6db09d9222e44b888aab270c548ae559186ea19b43c6558f839a028c0c3525f838a497a0aec5df079505660ae8158ab1b1ebc38a489d913a15aaac5ce251c22131c6b25589859a0cd2ac3c313093156162fe867aab070c3c8c6454d8d4e1aa42a6557f82be4a64257957eab03057cabfc735066923de47b8845070555f673d84bf1c8d55ee36d851722ad239e47386f082b3056400f5579894a1b7ca23529982be4a62398c72d0e62172aabbc03b21fd55d6a3c911caae7163c2c58c84aae3163c2c48c86aadf099490a556d84ea4852ab5c41d02da21bc44f856aaad300ac20e8869075132e62718e4a978b16342c48c35178a0d2c65c5567802a04a2ab2c58b0b1215e42bf8c7c883b163c2c5841caac700cc038441b8b1e162c30b841a876f163c2c683b68a1b224c286441d80f21072ab0c16d0ad512762c5858d01e21272aafc41d10aa226aaaec0450771556e30b8420aab300f40f555578cb2158ca0a552181825482026c1dd0099228e0e588a2809f00cc027806ea0431adc39e44eb86e61b743c640c789d6031a80dc05b2aad3b5680d902107c23b52aabc5eb079d555603389b4aaa71b8c27955518b7e183a356c6b10d5a1e32aa7c6df0f1a1ac427a554d8bc2081246ec8dd2381552e35386a50f1905de0e08361012205daaa4c357070549fe0e3927eaa8f048c092921aa52b1e4c2b0871d252a166a91dc0c12475380e3ba81a922b938067018e010379551632f81ef11f14b463d092d0aa8722b49b955418f3e4b460e592d08daf1b6436b85caaa7f1d943a2553d8f5e0c5424c5267838e499aa9dc095222e37aa933d26701b954e639487250ef2145c9c283c522c154de3ce93729a431e641848d210179203e2fe8797017245544078da6aa6b1e5c9b988a91156237c46786ef2a671da434055318db613caa97c65b017248e2a96c12501560622a95c3cb28ea54a62f3878c8a07347c30444e18a0613828e1d1c304e143ce2fd90f329854b1696282f680ab01541e65527838e1e7c47e8382aa4b196c130880f2985548e4078260a9871e5ca6155218cbe4b7494682609a23163c1b6865f1a220982270c6590f2e17ec34088cd11a62234270551fa4ce036a859d0bb097a42ca270c87b09c1547668a8650aa371aa425555198b821822a8bc659297954566358c79141e31dc62195138bfa503aa88c5bf0ca1543e0d68184aa1b06940d680a321ce522409280c2aa17188432854c58f2e) (ReplayFast.packedGroup 6 0x38b613d8a629bf31e6471f85a09a9720b43cb8d4b04e637e2701c5530ab22b94394937a9bf3090c4e08ae70bfa1e5c0528a2f0382298ca978dbb22aa2b1c27b94691bf2234c37381411a4621ec8ab83b10a5a2b526a5c2431382029451781c104e6298ca97883988f22b1a416c28115d12086395918a848720e413c882115d6090c10c80a5145e298c10d8aa5050a4e3c5748ae50f2e196c6888d4b15da20b41b08639267623cc2fe90e89a97090c10c81d322b60b241c64d118472079246dd5110c1520860e987af2b26203613f81e490171ebc161c1d322b9090e41c827914c60a14574865b10162bb43c882c303a6029451783610c7220348ae87af04852036189824395d617f4121480b84f20b0c0e9880b06260e32405caeb101a17f4405480d901609fc525880d200629ec57580a5145e0d6c3bd86530f2e090c319848115ce029451792b9282920365758a63014a28bc1428ae90cb617f440685930b222b9457385592829203657582c30f520a1457481d306de0e34187880d0e561e3437086c2901b09fc52582c314c6196c3cb85fd014a28bc0e9838d061e29ec1ad824309022b9c3198aa5028e1a04a0a88c90aa620bc8c58717064d090e121880d0cf50b0e161880b850a2ba2161c80b15da09fc52587a91522074c0528a2f06de236cac98a7b06b60bf47018d110d921da436a8ae30586352c0f78e448587165449f85ff158e54e43c686b720422b5416191bd1042532c5314e038f52074cac98a7b04fe0dbc1488293154a1cac8e8915b071a06c4041827928de1bfc3c64d1190162bb446d8a910f52074cac98a7b05fa34446a5c27914c5344632d81ef1c86097246dcaeb0f2e2a44368827914c6196c0f785fd060a097446d88129017202c41cc27f149520b6052882d145d202e1428ae90c7202945178361152209e453181ef0cb60974408880b048520b62b2848115cd096e2e086c4814b0294574825b15d654f472a42dd840207fc2df8e8e814b096c575882d06262a44a9e8a7b0f5e029457681cf1a222b546a58e0313820b7431c8a4b04e602bc99b8a63030e2a94aa281430e3a0d1c149918510210b7616e8ae725f6072404588389c07344456a825b15d620b41898a91014a2bb43c88e029a97344456a825b15d620b41898a91014a2bb43c885530afe2b9c6a589c11c0709fc13c8a4b14c618e406092f89a2334442a9857f15ce352c23689c09a97096c57580a515da1e44a9e8a7b039248dc9608a6304e6292c1ae92689a23096c575882d06262a44a9e8a7b0f5e029457681cf08da27046888639149609cc057933714c6061c0c48aa503de053c9978347052604b49e38fdc9a23344416e8ae69a2329ec0e4883901164bcc1334839a38a061c5528155068e393c572482d84b62bac2bdc7af09310b762bf847908d216bc5638ad509ee145403385ff29fe20e457142db83924bec9798ad504cf119c563425b814a2bb40e782db1496099c552834b04b609e44e0827b15d218e46888499231a1dbc57392690aae154c57281551a9e061c56a808b25f5096e1338aa505b6292c53180a515da390412d8a91061e12643d88e2d15d1096e1338aa505b6292c531821b014a2bb438e878f0da2096c24c918d0f622b9c574858903de352a133ce4105b6292c0528aed0f1e073c0a98d11093246343b787b115ce4d3ca278ae90b12086454886d104ce298c2bd89c1270215e40f78ae50e36352a133c2db149602945768e411a2212643d88ae90c721dbca278a9121aa0a449a781cf1c06099c9a883050bfa04cc33e82dd105a2352688ce41061e2a44688827b04b539ae92192369a23390416d8a4b15d217f40528aed0c720c3c54886d105f21e3c688867c9c830294414c6e90d8d0b6e37480a505b64634139825b15220c3c36342db85b609fc4e042db85b62b9a407c347294d0b6e0e481cf05022ba40528aed0f1e09cc53185fd0cb64b04a059379015e154c4338ae484b7298c40782f9014a2bb43c78a6304b62ba414282db08fe2704571946915ce07bc9b895431055096e52582f9014a2bb43c78a630c72196c0f785fd04b6548c33d457b8cb618e405c81c91c5a460c96a85a1154a022c89942df8f5e561a12dc6d103de066c05c82df138220a414288cf15d2196cac240a5839e0e3412d89c104fe160c0528e4084b7096c2bd8e55850207922bdc0d31caa073c12d838d04e6160c8ce8e40887b0554941857b22b210f40c34e55a5d20a2a12dc1cf071a0be4187953d15222bac368825b04f209ec4e08ae90f2e17f472a8ae726ee13dc37b88e3119e1a0432c846915a93956a468ac71caa119c56a4e558f2e19643408d11919a236e46f86f084b754f457581cf071a0c3c5488a6304b6203e13f82811382203c574425b9a22298c0e7838d11b62a94525821b061e2a440f7953d15d60be412d89c1050a2ba42fe865b1c8b097440987ff0421096e53188db154a292c10d81ef0da20be405c825b1026205c41388ad05be063c72085530b022b9c3cc85a09c8344040c44d1194c6073c1c688db154a292c10d830f152207bca9e8aeb0da20be404580e5138202e412d8813102e209c3ee82df031e036a040c22f010251b246dc2c926950b6e57686e91a221b1c27b87b109320be43c7827b14c60a144e080b90502292c0e78595061e2a4436881ef1c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x522e49f84fb127125c69348970a8db24fc27c8944a8d312e42629088a857141c49f540987360e7ca02cdc1125d4e66456886527314ff638d87950e8d36ce0488db2a7eb06c43c653f38d1e0a3a9f4c6dd05e14f8618891f4a413054c19844a38b1a162c2514bf7a4122fda9e8c4790b094f1e339845309154eae9d593b781ce257a9d5d1e512bf257c1cc85c307364eac4388f1e8fbf0a8417882ef0ef21f7a9d7cf4304823fc29d5c95f12710a0e1419218a63b1744470531b8ba208fc31e911f11c1257e23c895e92c7004498d81e892c3522c8ae495f87360e642098693128e25141cd8399082617bc349931d12be1e744b094952a6e24dc13f890a92c31e741cd8399082617bc45588cf0d021964233893a92bf17242e385c312c611e423e846712c2243c4af879d2a6e1964a04531d84720e6c1cc84130d2611f4147931d051514a629493baa74711f414753a184fe48629ccc8d70eb639529cbc0b90392036a9a0c1c9268216829c4c565038a1e4c27c8dad2606167a718c51d1c6213d28cac35b23294e060e49244a6f70c6c99753738b1e24ea9b5c943253224ca9b4c1a122b94d5600881e8a67f146429550c7a812166a860c39907360e7c86390ad097643024d6d31d126d26ae99f89ab0f3a26b299fc7970f3226a2997c1cf07194c761399218a6370c548c653198cb24aaa94bd29726794bce28b92df8db6511296ac11528554b2628594c4a57304d424984dea54b1b6c28a9444a53b0e741cf87290aee1522934c66f07360e740678464a4a306ac0d18184a17f06941384fbd87360e7c86683d9217e12fc7de50cda19a12fc7e85243815e114285dc4bd09763aca855c399073642ec78c83e12155442e067910aa4830a8410e522d829e048c0c252238d6212aa904c35905a12fde168940517ed47ae1868ac2a3b71ca425851a78f1a15046bd507b9f4241ac25f907a8b6716cc20f40978da2025a8c2c565038a48228b6c7a322af147438a4fbb810a10b2310c39b078a4fcc7dd461f8c3e18843c64e4f868e393a8a9c6a90d8944ce51b8115150544863d187148213042488c413b82763eea88dc6a909611dce3c087730e29440635b85ca9b9b1ebc6e650f795860d1c54f50e986be309a86ac2d70d8942d62f386db07a53f766a2802b26353eee36d84f09d270b5c169907f098a3e82747c02d075112a61cd83c5027613c425485ca9d17095490a4ab7814a2ada6c5c3231b160882742c02d098e48ba73bd149223939be981859a9cc7088c1384e55838a15642d04e45a70622a443093549c8707249f44e3fa45a000a716ca4700ce26c270fc6e7275d14de29b94789c070b4c166911c893701141cb87b90f6e126c9d3436586ca487a6f3c2452201371e22f901a9af71ab4258485b8a1a216a69bc6930c2133f622f83ce985b1aa429b84b0972f123c3b2931c9667158c2dc4b1f847a190487b91a68f8b1ea49cb477f8b8a1b12168d3ab280a528459b41a7834e0b448d080f2834f33f416b8b331af6387c69b816b034e06bc0c08207036a06e41b982d31c020b6451242d19826379c1688d7b1c06022c3bf8e8527c2371c1b881a7035e0dd470f818102d60c8c3e28b1e85a31dfc74293fd1c061dfc74293e11b8e387c11d8c2d1bce0c8c10381b506e206e40d381af06e60b4470082d904a22e5a701c77f1d0a47ac69b477f8efe33f66098de68eff1dfc599c37506de2cca3bfcd3700561dfc6e38cfd1c3e05ac8bf8d7a99fb27d470f477f99fa00ac3bf8d3699fb39bc70f837506e24f447318d7b01de1dfc2e88391040e076c69b824100f205ac04c87cd0fa61edc429803f00860ea467e83d52ac537e62e284b09a97165496f4aeb8d5e0ada442c26b040520e60e6818481bf16d474540d981b2064406f482d8f2e20fc42088df119e54cc37b47df83560cd2325c59f099a2214453453581764e22133c0bb248214b2121c5a1260614d2052c7df15d238b43258d4b048627044168a4b014a28bc048883915ce099c57587af038202e496387d50fb645a445585a10b3a1d7c27b82611b9a07bc548464b9bf220e457387df15d2099c57587af014a28bc2a985590c9537e612189c1105a292c0528a2f012220e457387df15d22bb49a1846b15a9352e3ef869315d120e63ef847f15d120b641687df9a962b9c3ef8a4b04ce2bac0528a2f048627040e0827314c646341898a911c1e019c41c4d4b848627040528a2f03821f7c5258d4b23021e7413992c114c5352e1338aeb0f5e029451785651c062bb23efc2430fbe08e488d47df848627040528a2f012207043ef8aed0c7236fc57392f310711f7e12189c1014a28bc048826715d607046a58ae70afa11e4234852b158e2b5427b85150bfe019c57180df0fbe49426a5c26715d61ebc0528a2f06de24fc6a585530ab22b942c987290d6e46f43c686db0dae109c8d24d4b848627040528a2f04ce2bac930835b05b71af453d4267848627040528a2f1a96292c0488df915d238fc57385fd05b611346a48ad500ce099a16dcdf915d2090c4e08d4b149602945178e3f15ce36fc57687a90122154c2ac8ae505b61ca49644e418176459271fc2431382352c5258df915d202945178091038211a423c8ad5158e02ec32c80db22f2530a6fcc243138202945178d4b149602440e0847f15ce37e445587db258e) (ReplayFast.packedGroup 6 0x11de038801b12f2246c23b827d131625b4060865f03de09844099169104e20ec9b888d1131a4a944c74713926e1c4c142891a8e2724dc4d680170b86081400d884b073200441cd8285122a01bc488895f0dd607bc3898ec71d9a0f64762490d921a24e44258011002e034c037895f00361c344828011002e034c03785c300e20e641cd8ef31dea0f644388efe926701c442592d0920b2414486c47b128d24164818483128d240e48189388507006c1418011062207a2141c9470506479423d89390dd6240e033890a8dd701c41cc839b1de63bd41ec86931dfd1b3611c921888eb3bd41ec8efe88730f6c1f39070873f1b54375407190964eac21c86cd07aa0e6c1cf8301125e370428e847f08ea212c9d5893f0d9a0f54008801700e20e642e1839f0c1a251c2ff85a51e363ca425d8f3088eb212c9d5893f0b8e170c2e4839b073e10e4180892f1b82250436683d5041e019c485847512760ecc141860d0b4a43023efc565282910e6482893700364e844b184388d9b006c36689390a324dca366c6cd127211ec21cc84b128a242c4a3953703921e7445592c1119e24ac934893b0872196499046cd85f2006c3ef892f06021b32457c7af22b91f7e3ef848712711f7e457893900360be44258471128a2434183827d125a485c35e87df127e252c4818932921b006c42585c90b8e170c4a2893b128e0c1c3d081cb0cb224b49c194b5114a22ac8b488cf0d02082c35e923b129624ac1ab8275288522be17c88ae92070d0491948af80361b3640589368a634bcc00d44df8346457221cc0bb28350e3e1f3902484c743bc457412989021472036c6dd05e900763c9859e803701b423e8439126600744a2896f0252160c4b4801b0b8e4bbc11989ad06ee1cac4258263290e509ca278cbc84c724fc21c855526d504a64b7929d003a04a4131899b129e15644ce426384c615542b1895084c725542ae89a4825325bc94e801d129204a4131894510961e646d491f903922432131c01d1292212c4cd894f17d62672094c93f04c604a421c848f26d5098e45488df129200744a28799109617242e385c307360e7c13141299152237c00e8949109617242e385c307360e7c09489450f32098e4a094051b8224bc18286f2825300744a289490f3204a44b7929d109622a44a486cf11be01b423d89a70bfa1bba094c06d07aa24fc42589490d9e22a446f8799111a136c37785d5114a225426f81950a661c7c3b285310c36066c458884522d2221c1c784cb099200b42e783a9109222cc0ed81dd04c61b34481406d80da0074292884b276d01b600e884b002e00442929432803b25bc21c801d002e004449f893326d625cc240857d08fe04a448f847919ba157403689391f7a42aa4b9c581269607440a98db9030925c632c94c292df172435f49438f32166a482c93705024862366ce35135910e62e486bf253a10e41b489430e461b3423f8479120925a61cc839d0c9e490a482c58b1292251ca0289390f2e19642fd91088d9b10e4234893a887352344a4884b07360e7c4d58439133e26a44d38e0b0aaa26846e0897f0d9a166c45488a51156209c46f9169119e24144d689750cbe265c2338990920b1b4442583030de51b361cd839f1c1626846e0897f0da21c8c2c4855506d2212c3664439928610e44a246eb891e459a21cc9ab1292212c21c890b08da1bac32c865b132625bc7058555135a25ec18194268dd724fc4d589490aaa17f442590c68d9b22d4452859a88730534391858b06d2252442581c92a6e229436686cf08721baa366c84b2a6e22942c5894907360e7c36689991b8225f436886eb916a196432d897113251b364259537114a22540e4858b0e7215541218533092a527448286cd0da222d432c865b132a49a44b946cd909654dc45588cf114a07241c794c5116a19fca0586cd0c2e17dc375912d229e34944d68968a93b212ca9b88b1114a07241cd839f293a531445a86c909ea04cc3fa80b90176529aa62c6590cb6529e4bd926912d152764259537114a072436888b50cb624ac4d68303229d524e36993a6a91b212c23d85252755521e49b94870b7134860e58d2097d71e645f5543380da257a65ec2f9265e32f2692c1c91a4950162e485c70b860e6c1cf86cf0da250144a051d78392475a4c8d4331322437c4bc5433909618048aa943312fd522e3d88498a6d70e741cf936a92f70e6c1cf897b1b822652a36c27f126d51160a5922a92d30e6c1cf89691b8225caa15c331066606843b7915ca6e7212c9d552df815e06224abd493114d212e49f884b09ee255c96f94c4909713dc1cd839f12ae13bc0d1884b288a1dc42d78944a6cb1eb42d750b185fa51727d9c4b92161255e2e485c70b86255c4a049a3896a3eca4abd37328d9212e4ab942b12ae13dc96f85990b92171c2e1946d12811446288884b074d255e4a2937309ee255c96f948c92af24fca4589a326ca255aa45c50908f224e2a04c79f0d014dce23c948aa6cb0e6c27b94450f020e741cf84ef036611940d587790aa250241b586c925be532ca4e94a7128a25244a1893b26e6252c49c87990e3611ec72a894726ca2292a4ec479293a24faa65c57d09ee4b7c4a2942ba8562522a62c5071291529e27b92df128a142c4a4549d89ee4b7c4a48509127152362e485c70b8625024abc57f12ad)) (q (ReplayFast.packedGroup 6 0x164c2ca87751baa4f7c6ff917f1abe06c40dd81b703523aec70084b90d561df42c88df715ce2b8c55b84ff06760d3c5638aa5134e4c344d24775a04a0ae43ba82bf0f1645fc6af478b986e1c2c14881b70f06079418d831f05ee0a048fa4775a04a0ae46b38df701c633b43e593f91c3a164438591a103ca07a4709800b097e165c70b8775081614923bac1e90016038c67693f91c3a1e2c3be87751c4642ac18f8d9f04e6267410150ab87be134283cc283087e135a6b3d0251bee45dc6b35025a2fe409415e82bb1acd409615c81e9001e1df40d881e5048a0cdc1da917f1bb20b046ad5021936e0bec4dd4fbd8572079272cc23f1cb121f642a887f10f9165e2ca85970bbe0f4a7dbc0e7227113462688d7927964e92565cacb159a155c5694ec7860e2aca742ce851a020f6c71d4e8587be0f5c6794e7d8bc2183271fc16d1d092bbe577842c9c7316542cb815c9ae335c42ca85971c7638cc1f493c519e537c60168e3e9af3134489b4d059a0a2d826b6c5cf005a0eb25bdc25123312de61058e0091d7002cab34283850639f46f842838efa0a0c3ba85530eb24fe44758e3905064fe447584c71d3235e2475c441097a12ec141864f283235b2141ce7d05063b1c47542838b22164c1418b790aaa156c5c04b798b2616441418b7b0ac22de271cc4411c713b1e73e85910b263b1c9e08b6e9d8f16442c9943c9d8b02ec32c863923053aee384840b240d39f62a981a9036206140c380af283136e628391f89a4b15fc9bf466b8cd6199c64e4d05a9022d12677d363144e0d0451444df861e1baca3282f30ede137a66ec7af09be087265ec00d22e5327635c85ca9807298c2838a6c97ef00b41d34beb81224b0a58fc7cd276126b67e58fc51f6d26ae3ce8680935302e44cb41778fda05da00dc65b003520e62bc81551071269e52594f9149d016602c8c9c934b181c2e547458f220c243a292b1280526860af87352899267e0489290810f021c3178232933b07b48ec85e10241266e224818893331aa49a691d0932f07248f6485d90ba0eea250c0f1094126562f085df00ba007a00ec71b0aae22d4452801c91f7172c47d8608807700ec97049938bc21c0c88a954b0c5a172a4c8c2cd131f4e441da498d8bc654a227ec4fd0d9e155424793671b51222e445839e80230044880473180221cc20acc01102b103d600880f49317004497b497f802254324bec0112a0d1b5e00886d692f70044aa3497980224a824bbc01120411cf6008873c81870044061497580224dba4b9c011237925be00891fc92db00448be418b8022062a4b4c01122c1259e00890ea92cb0044876401f8022007a2e5c0110b9520b62fe882c92c715843a3495f8ba201a2063c0c722d506be0d793f48e9b0c343a6495d8ab24e624adc65b281125661bb8bf692ab1704abc49518396453a4a7c0bb24fd2536188924092971e84a4a49498d6233ba4a3c729285d25160e58d0492831e84a80493f8022486a3a4c34d0e9124ee2c6932692731aa474049378f3239f2155c6e1055524ce19d94a0925f053ca44463b8ba218ea3afc1c70faa1f6c8b4884111f21d7c1c245738f4e15ca496c1c52301235e2ac88d6925705542bc958e924b187458f491f80564ec248ec0af10cf073c433491b8bfa1a0248ac507273d244e05d9266922311fc147490f838e52fa486c30d0bfa006a485c1b304e124160e395169117222c47f49038cb2072ca5e48fd815e355a468c2f105de1dc426f48898f2218e43a2484b8d26182a409c66904e11f7e28295408e9b17f42e3474b8e9a1d6c3a54713861e126233dc21b0cb6493c33d46eb8ef21dc49b483348d9b0ecc43a888908ba1da48d9426384c64dd22e3c1cb0b87196400d428984ca0a22298c6fd0e0a1e32243c4c7097e41e223bc6d90bd90e760d2950e86ff1e54a00837e873715942dc4399804e3982141c55d0ace158c65f427d869a300a038c1c503860704503406f8a4a348a00dc79f2819005e00b8f0307c2423a00bc3db07b23c3a008c0110902005a008c0111289005e13e80170f3e0a0c038801b24d201bc48d898b0176240c933406f803649a4485827d002e1e7c03881c7297e23f449d401b802e0ddc97e827c802f24dc008801b26aa0c548c6894480230a0c366848704fa006c008895b12ba01bc00b89590cb624cc49b83152a7a53644a689650bfe1f7a037c2830d9a00444ae8477002f24cc4d640118506166413e879d0d9a19cc038801b1096005c1cc85c300220e6c1ce8531126626b449b87af0c1a01bc375831522ba122c8f8824f120606fc2298f011d423bdc7798ef51dfe4e0c015953b07b2171a375c933135a14c4141848704fa212c4bb891312ce17fc6dd42838e261bac141471390964eac00d851912891bae42593ab003614644a28377156e0ddc4d686cd0036121c13e8925125a24aca9e827f123e4d1448545c9a1763aea2e3d2c112d914c6499946c89133be425f8eae890f0ae49aa447784fa1e744ac890f0cb602e40e49238850b0f848304283926624da13ec90d0506251c23b827d126e0a14485427d8a62122413e8487128a01c48a3883f104e24bc03885c90b8e170c4a0945d1255122600d884b23ca257c28c8933123911de4a3890d120a005c141801b109600443898477091201bc4af870d0dd5122624489331289) (q (ReplayFast.packedGroup 6 0x453e1b881b6a28332740f251398b32147a163c2f505ee0b1c18f51158b7e51840f34fd7841a3f5a888c23f2031440615c86c6a1df3d1c11e8f56984f170435f4b538c5a08c25a1cc2716862cdc1a58b52a1db18b40dd50eba9e62af279ece030dba0c448ab4e9f848208f47a78e9f041a3cf27a7c241047a3d3a869cff71e2208348535013a1a6090411d9012a1a7417c11f9006a1933a9c1c7823f1c25431e7538e130482005a5a1c33d06ae2d0a860ccef1475309e1aa83610692309a85cc05d131542be73382f2a157399c17b4d9b8a9e4d82694c6310b95020e0418234895334a42548d9aa12b1ccc39789a48def1e5c37b50938f321e3c66250799442045452b41098212447275dc5df2aa5135e1b881bb09ae3aea0dac785036a13ca7dfc7791f7d40962b29496a007187c3284fbf8c62399a19cc73506713ec688e927c9ee31ab48e64f6da2662ba273bce7722313dae3c186c081a300640684cf399e607fa76ace6703753a9e76a8ea707ce3dc2791cf2f21720f9c8674edd89ee51da76bc99d04093b567b58f6f07c23a92174c2e903753aee39785ca9a97352c37185ca9d6b06a455b46cd878a17b20c7c18f0d993a262aa856118c132be3568e8096e732a4657856516e52dfe5c3856116fd3a164c683ce9ce739cc7dc8ebd07b63efa739ce7307ce0f6475a4e739d660f847d84e678dca1b842e54e518da22a4a71dc62b037538e63cb879918fd38ce37f87070375388e1b08ac29c3b400ca284ceb81e633ac1f38e2a9c2f3f1484e84c71f55384e86490af1e3a0f64791438f9daa384c1c78ed69c270f641ed8edc99db33b482f4dff98ea31cc5ab4017802e37fc8434e079eea518c7b64e01a9ba3d8a676cced214d37967008de5168938061ab835516c137fe84a83e71e090ab615685ca9bef1d4c3c14de98f06172a6f2c361189521de0078dd489b71e6428586cf10ed065645488a5111a225426d84dd0ec606542994de1938226d408a89ae821706b40d9810a8c130ed415881390c1110ae21580889bbb02140db4dd9845618c23f3c0290fce1f44869460980da0bd42ee860889df25942774dd58b6e0aca2a3c547129d36d634391aa929f18ac21645458a8a06ba3afc75f129d153e398854e9aff1ca40b047e181e205b4014887d0fc2047a6bdd14924de4f7a6b8c15b1acf055c00f4d5f9e160f6c8494d5ba9924cf23afc30103de1d7a26fc2a109bd347e34595049a031e9c2be85ae8e97159c3a54cfb927e09c2043c265010d33ce02b8053036d33b61078f1099cf130c5174cd58572468261bc0190259031638e834d018930a605d865924712e860e7922896f31b6c28b87148d5f1afc02c86a50d4e1aba02cd5190d7d011e023805880d7011c0354993808e264a4c6c047131923ee02388fa8a63011c298461f808e187a575c047234d2b260238d7a8e03011c3804081808e020253fc04715d525b6023959084b3011c12c47cb808e553a3c6c0471851140e02385028d5b011c3564783808e552a3bec0472a5513ae02384ea8e1f011c68f46af808e467a301c0471c0d16de02386ae8b2f011c9a84103808e040a2cac04725b5012e023804a8b27011c4b64591808e445226bc04722810a0e023870e837b011c88840fb808e03ea0ddc0470f1906de02381bc83630c34283942683532af427c8ab88243011c02c83ce8127011c3a787530c8e47642e540478506011c0dd81b7035206c426b8591081e024c09080e316f1164626b840d008d135e91f804689431704306444f956e2bb41a08aa4853f1a8414f431989f22b2216cc6592829011e18c877d037606dc2c88595035206c49fc804701260b646ff844f05ae562475d8d5f1bee380425c893d156e2b8c5738aa50d7a0d048b7444f85b20c640dd81b7035206c422784a11c01113e0238ebb01250b6602380931d760b6414193f91ce6113c2ca859314f60e5e53f848f14f90b66141804701264fe418c81b70f060b5c1668ebb05e637a46808d7f1ce6009426b83d520f238ec25f839705b22a4226bc04701263aec9fc8e731afe38e4acd85971c7612fc56342838506135c2c88595035206c42c9893d22fe128435e85850b6b0604057914a8943113c2c8859514f610ee54083bb89f229f21cbc397089e0a0c26b8d7f282203c45d08045023a16dc2da85b10ba21f8474487b910fe1edc21d83bb0942106473340478632011c106820b19cd0c66301831901264774090820d19e5180e6ad8319186e024c3e58cd5005a113c67d80f1097e180c42987e9023e05ac6764cfba7f233ea3e5c3190f95356e141844709ad0c6616983189a37102c30843198efa06c40f281e90016003c12283370e160c6467bd28704ee47d218cc1b70f060ed417b831919c30a044c7c60b0eeb170436145979d0a39441ea8597012638e467b83e51c65165e1ea83e31ae1113e9fc844f0eea263c6f28dd901c633843e5844f22ee1dd46ad802501e20e5c15c91a103ca07a46ee8239001600dc2cb8d1b1bc205ac0228d67048a36d26cfc00f0769359e3f187cd123d263e3be81b11ace0cdc15c898e8c07173c3014d67857209140f2478b803208d2227d0250eea375435582b90f0606dc3c5812103da0bd4159800f0562113c0f5478ba04a06ec0db85910b2a06a40d88ebb1c021e2c49e444f8efa06c4227478ba04a) (ReplayFast.packedGroup 6 0x544423e81e700162264a448b78818f461c0f285ef294e2bfc581863920e62b9c3a4867b159a466427d8af10cfa23544228ec51b063fdca9e8abd2a060d5c935932d1a46447414e81bf128a07dc063815528f13fde31c867d1196231c51a83610e953b162f78ae703ca0434762812503cd3b1631c867d11a61f743f88a3506c2159c0b994b31016271a33dc74915ce41cca538b0315fe079420294c30c7228d433d8361098a424233dc6390bde28d41b08567296619ec55584df1e223b141048ff68e93529c8c394c48cf70d843c886390e3a19ec3a48a69038209e44e354b3957a52b495994b29d8b1e44a819107157a09e423389c715b602440e08ec4a0e7529c5818aff0c72461ca628f0120e62b9ca0c8fa3098a101483654c5aa1651442c85073959a0f7ca089072a98754f49d154b589f62b9aa53c6bd03c9528613c8471053a0f4aa4ed32f051d51be2838ab6a80b09a4a374a71a80a29d41808a70a92f1b6c4d35495a50e005466b4643a1ca190ca9848899082233c44454858e061beca42548d90160a1aa44c7af051d4ac6568830b14ed046e8a392b10235521e1f283d71de952162c994818f061b128c3c36f06ea0a1a444c6390cf90d761ae86391112461c33e5477853a07fc90a8201027e554aa36d46d07d20f948cc906aa8db3bfc8cc83e31de5518e048844a9f671ebc7d954118bbe1832a04ca990c722a727e2c105066d3ece3d5828e9db7040415a413b856644ec09d4d679d523c2c11d8eda98c70c2ca044c3f868a0d7c61f4c0fa97e0e146318cc297e72fcc1a08c0e90c7218c6b3833096c32d84625835f168926b636e941093473f144d684c3134526b67e28fb3135945be383878322dd51867da8fc309763f2a70bce172115517ea0e8ab4a82325cca084c498b8a1942623cc490bfa311a5b0c35306a22d82a17d42f07a15176634855718bd513e63a85b918853086610834718c9422625e9088a89b24fc409544389f22bdaa1ec03102fe05ec03554338a2e348a5d6cc650c722eb25decba70b722ef2a08d4110b2545be39b8e32993f32ac8b78c9ea85f465c4c64ed58ea61d3c76a4e59835639620acc1590aa13efe3c08fbe8f971f2c54252ef856a2c3c3c6522f805a48ba080c10125dd1b36366896881f703ec09650718f0a1ddc38a4bb5a0e252125d9cbb50bfa2ecaa12c61f0e9e19429d0d3a129e150460fc8476929f1d44394894f08a14c369868dc08a8b1514952540da1b61aac8a7c1050202453c1584c05950a18042fe8c04a8130bf454d5405860e0bf454552198f524862a00c6c51c772c3c3c146278c4e38ea6fccdf9085932de4a78cb709d54fe60e692289d8f3b1c53b53f589d63b5a9efc307156d1f2e1828a708d071a0c3e55071a7be41ac1eb9070a7bf0f741f1906098cf18042ff8c66a5671d949594b1396262e8a76ac3731da94f2e1808a9ca7834e1449e53b79ee605ac7e55249844e49229d5c6dd12e94e969d2937297a32f4458246e58b7e183218ccacd06322b1a212c6e50dce399c21283d2a74b3ad4a81830109f22a4a921d24314894e86a778afea733158c2b08b60a723170430553758aca28ba9b9d2a1156d4dbe1ac8c1aa6d71af4a8853698bfe18045c153678aca2c1a924c1f90b9547867338978a3b7003c8f050fb91b243ec9dd4e59834606024cfc355133d258e3c9896296471c948ed4b0b96160d3c5914e1d890638725fbc4c717ed1cbe3cf9248855300ac72c424b8e5e0aa203ac24b00e9424e3cb9092849b093486e4db98f3236e266ec31319b9467e359919e933b07b44ce46218c4254c298dc0272b2d4b561af92d48b77186498d449b8b76126a08dc3570235491e3cb92469b670d546d9404d872a013294ac347252949ce3739272855b055c15653279f363e5c25c90649f3712dc2628f9aa6434c84993835306b22cb29b1c50506314d564b382f2a6a316fc0098202a64f2ffc1af8b4ca6432e046328351181d4c3635a934d22914bf61ef9060a5ef2af4979ca8105f62a5a156c2ad066d4bbe08281b6a1d333bc87442a985520cca302c60519394a861808a9090ef21dc0f450e9a5422ac2554d0e915522ffc1a28c2095532aa41a88bf2a1d32d345548b3c854f0a9c19843358f1e1bc2156c22b055a0cd213ec27d17d924ce49990e8985f0cfc61752db92de34a2961c505156d301e5938bf906b2301a952c10315914a8619f90c092af1e4c4ab85a0a53b25bc0dd52918d5651626a5cd4b037549fe3d28758a40f481c5d6526997624b445d14bb7976e2912927c72b2859490e1808a40a483292ca2f8a4ea4670ec494f521b860e0c3454252198e5206ea90bd2d1149d481ea128bcaa3fb048c092801e976f29541ac8a1e96272edc1ac8b12a3f347e478782091fe947e6107820b1d8547c6529830d1489477e8ef8a52a3db19843318c9ca3cb07b4100899d840e26728ecce1f242a37025e1cba3284e2ec258acbbd162a2f0a8e6cab3061a2b428ded08f1e0608347f751b39fce08347794b4b969653d23f0c4bd0fc1469e0d5808912cd2c961a48b24a33f0cb408282b696470cf41aa8b229bab0cdc0ab8dd50665460e82c8f5f047640328bec56516ad45ce53481ef152d459e0f7923aa2c31e0c35f47cb8f96554c2e55157a2ae0c1c1858ac0a2af455c54246cd8dc61b328abc30d14e9)))) (q (q (ReplayFast.packedGroup 6 0x31c3758b1b0f561dcc8d7934909d61b6436d867b162a490a33dc4831df638b48cc867b03cd2c6e37584830ce608d406381e5162a47c477d8e2d07aa3a748cc914b045e419c7af900d0d1e16ec8404b158dd608d4063827b08f63a748cc88dba42a22be78f8a468dd708d406385a3292e4d2234ac20d1fd908d637581e5115e08d434a81a729e108d64578695034e1bac11a88af08fa184211ac60b289620148fa88db051e0a2c3d4838d0e1e06943958271163608d2457c68d0dd746644578695162a11b434a88af162a039434980c70bde1baa58ac6930c22031c0f28e2d051e0a2c2458f172a7a5044885843108463caca0c8eb90d7a131c58a48af88ce452c06385ef0d2a466434986eb949e2944524879d0cb21a0493188d28a8b15140db4695818e4904063918703ca168c30389a707f250cca9881a3036622bc1438c9d2966204a2d1c0c70df1046e38785ca818f168c08d80c703ca1a5437586bd21ba11246b346eb8d2a168c08d80c7034e53c40f2469583ca1a5411780c7229a1baa34ac0c71d92453434a4ec9a102453489a4ea99cce0bd22d1c1e51d9208bc75485a3018e359e6b39183041e3cfe7ba909f047640b266dd32d0796336c2f382f49d93031c2d18e9c9d5311240f280c70b46452c754822f0dd53aa606394911e863b249d7820d1d5209047854ec99eea090484f4e9da9222d4674e8b511d91168e08d80c7034e1844a2581e7001a47d430585a311b611f4145828f071a1ea40d2870f249e09c22d1c0c70236452c2d191f5018e1a5634a8f3f04823d0e79782091ffd3cfe78582091fe11a5675482091e85168e7af912321010f163378694823746642d1869303ca46bc8f687ab018e069c08d93e327e9046e2d1869326921b7436d86d903ca452c06381e700160f141e88f1f0d1e524437591cb04f6046a2d1c0c703ca452c2d1822f0d1e1baa2d1c68f0b453a7610582091e592d4610782091ff9168e8a58693018e079423d86eb233252442d18e071e460904a3d45a3890647343d8827b09322d4426f85a309ad1bae3758e9d205e08ec8504e9d848208fc80b46eb9e9a3ddc11e8f668d2b033c138467b80160f12302d2cb0b95168e2d191b48bbb445408d44d79e7e0cf674e820f04123d1208dcb510d2a1a24166833d09ad031e063811b046311eca60422f84ca0b7414384df04624d4411745a3860a2a3219ecb510dd60a1a08dc0c703ca1eac19e86bd2332079ca0c800f02364d248d786db0dba1b5c9fb93a52a7a45740d080a5134616142138550867b031c3d581e5230e466435c81e7229650644b7800b001e0cf49a491af28da1b6436d93f527ee0f145638f9b08df46cc83543c5882611bc1e9433d8f561bec302861f2966404a08dc693018f0794063811b0bba0cf4a60893d23d246641668e0308263fdc47783c5014a141c2d1951d217d168e35d94d9265e172c14589cb1472168c2b1926106922aba19ec5dd03ca46bc35e919903ce0b34005867b27d2373436e8e0328ca3ad419e947d0632104c2f591b88cf7079408d80c70cf654f49b985052986472a33dc0c70236177433d86db0e2a1ebc9b985052746472a33dc0c70236079435e93a5101619ea19ec357067a2ac285fd0bf1d9d36fe1c681a1238d0b7613282dc8bbb046c0f28dbf272247d430585dd059a0bc4477893d0d7e3aec0d1838ca17f18e4a048305161142d673382f08cf7029427c867a9b7f046c0f3800d03ca031c8c38dbf0df61ae416693e9217e25cc85a94b32282269411a85df2b024e149b180a5274942fea46828aa16b41cc3d7880b22ba42fc1454dbf83ca1784907860d059a33749d14749a8b2441a33dca3113862bcc6df8af68237452c33d87492832031c0f2946d02364664a6e948903ce0084006946d2026461c15c8413216a53bc8708f9b098213141e294051b3a13a47cf89690eaa06eaa44c5cf0ba2421285ac1e70016119c23e90b529121c5233dc749018e079433d946d02372b3ca6086bd158e2b4c9b1811b0db65634559467b83ca1d2422084130cf624f4a8e83c50d76191c2e554f5804e00b475754efa0260eac42987e92ade3cfca7794f38482538a3a4d419018e461c0f287492332079c8a582cd001a003c80994dd29e620149c8860b046a17742ef9581278153cea5986b90d7a1bec4d28c9d046a320c2ef958109624e147cd93a102362ada3a4d18703ca53c4402944b0e92236aa78c6fb0e061af480154ef9f46417c0b58002a9bb3d64828824120d9532e56785fd15a153269b180a4a98b2694a59c6290c5a1642a19d4330c8543be8088ed1041a3f5279fcf631d42083479f5013a02643bc7b254a7959e18e4569509182c2011a839c28f20e60a1a749d14d1ed1226631c8c80818f031c0f2889916020c1454b8e031279226644c80c703ca2bfc58085fd233241ac7498ae6a0e703841384ff7a98224f4209911d21c93b161478471243d226606381e50c22182c8fa85dd059a0bc444c8d3f9602238e1828a96913317bc57f8b01152e1e5c36886f111c6233c923846715b51d263a787531a9624f2063c1e5018e1af45818ae70e922b3427d8af10db61c543d78abd06ae4664a3e474983ca031c35e8b0315fe18e457386b90e9246640f39419059a002c0078d3f27ee12c488e9581246a2aac1a590d28e93110433dc4130d7a) (ReplayFast.packedGroup 6 0x274054801e97df38ec3614b2797de2fe419f8b2697f74264846412797f6307c1a28b4881f34ffc09380f905ed30860d681a5030125662318412865b30dc096896701fa0bda172c2e305ca0cb40d781b692673414610936f06420d3468242d1a1ee0cec1a98ab084fb09f4168895912653d1651a84ff146109f64ac827d05a13d0e0ff9107244108a619881ab04513c5e584856514713c4e84987930f3a332259cc33b16713b5613f831e9c2f268c70b4ecb86de09cc71d417f9daa0c720bdc17f02f606da762ce1f1996446261bc00d186d33d61f283d719e93a7e04489649d3b01dc98d4e2386820dfa704cac116120d6451c4e078e1e182a6f2c6b3269d0cb60db832d1db5363e5b88b4913ae24145b14d7f82d63de2366c77b0d99357e28c8515079933ce1e2828c985f33ec1464c21985e312a5f9cbf318420d4c19d8c3a97ff29cc543834114e92fce5f98bfe8d634e3ca3c833306621ac49a6488b95162a7c55d888b157133be2fe867c99d717f48aa4c65a7ae3192665d479271e4522632c20119e6467c4ce4c1997020d1c59e47858ef21e043c28d4a97cb453c1594afd98322f9457e8da6980f0c3451c4beb82821b9c2a28dc0977b363c31e4b4d8402267439581ed040e08040ff8cf3133a004c00a8d7e96270d04a5b439fa60e0e7a53fcb6f0122284a3c5c62d06561e2c53f48c39efa082c7c947cb8416083c76546638cc6481a39fd42f0026005484846638cc631941b08b4c8cc70d5c1aa8b808c0b07245f54595850e1a2413841218b2a357c30240cb808e06dc09080cb003d183e2ef860e845308a419881ad132918162ca86048163003c05846618db64c2a244c661091228a2330c3551c4519366658121079e004c0b04603a04226d22e4c6ab27d111d670384751d5a0f8c752447587ca0fa47b744399bca2c4a142c285087211d2063c47f018d12162e48eb688ef139457543b599de3bec6039066846352dc97940c79d3a08c436e93e9018e01b409c83b504c6507a118c231018e11dc1408a7088ef031c0f2426384c6180a118ce9d0d261cfc06393e70462121413181e50dfa093c0f4800d0a62164c23b83c3129d121634986890e7e031c74e87ab2901098e33086630021031e74e80c7059a4fa2063c6931d3a031c35e837506de121439f87cb0c9a11ec8e58ceb162a098c76747cba30e031a39fc2070bbb33941068e0887870f0c1e4851c818f1a3c063448986ae28ea063ce9d018e1af42448277059a177458a8693090a3b3c8fc82638e7e120c23d846b23961f2c03388c30602540c1318a589187517c55e47cb93760c044db45dd84721a4c339824f048a45fca72846f29c6135c87785d100ee44a445e88c311761f446e28ded1f1d122606386931d3a120c35c86bd03ce452c8bf800f09ae3a7c23787cb0bba54b423d8553194a38b42448bbc9d3f490c7678ad7848247e22eed4e30f962eda063c68f0d263a748f6953d0502031c13d86bd0a623a7c2ee8b5323f2453456b8a55143e0d345214e9f85021a4c241827b08f617745a994e508de538c877914d28320b34a7a8e9f09ae38b477094ed1d5d1776140827b059a1774a154c0787b641ba5b0cb61180d2fa65f490ed00fd2b5e19e91f904762b5a142d06b050a3bca586c02b16193afe30c8b0c9d3b1a4c23d84850a4a3a726c7d11f07512d460d991a695af3afc10782091fb52a4e01c8d8e8f97538ca72824109ad1df60e089c68ebf07240e289ae8b77318c3e544858d1e13dc118447385f62a4a118c5bb0d2608c43758277090a4854a3b828108e652948e645bb84621bac13b92150d2619cc5da875f048a093c2dd475f8d2608c43758277090a51dc2399284890b1eac3b991af09d64792239c2310d261bac20983a584ee4852118c3a504621eac34987150db61dcc8d784eb20e21bac140827709064dcc5a8848508e6472c3be8f1f09f6270c5328ab915261d7c56b4b5185021b6c9d28b50874b1a4c33983a484631a4c3398231074a1214375828104ee23bc8e6829d1d8a52921d2c6eb1d3a11bc1d2917f098a3e84a6b8eae84631a4c1188e9c9d8b11cc45743a584723a74762824507493b26054809d12f10e9623790ef29120e9442688bf17aa5392762cec520d60fa47794ec587c60f9477f4e41a7d229c26b3c9bb061a272a6afc22b0b9533bea4392fd1de5336e6af908a979b016c4bc45bba0ce3bec8408f5f0b7640325e1ccef21822b0c19f8ab0963717fc5e64b15a7962b0a375c0c709021baa457d01b19b51bae063918d122119ee7c48f39047e3eba2d1c3e91e2510ae0fb828680bb0f1c02e4235803e10ac2e540c78dd6079411a91af0ee6168c0d380c705723a748cc81e722960b34a0c800b27ea1ebc33d8b152486380c93e88ae962b3bec83f90671ebe40dc7ce85cf07ce03bc71f8bc28cf71bac2d182351d3a46bc0d3877303ca079c00593f50f5e466433d8413246a380c76246eb8b4619ec11a80c70dd647c48cc828f08fa2c5246dc66f2216033c8e146eb8b4619ec11a80c71d3a46643758a5116363cb4716827911b52c6e2ff8bb2962b3bec83f906707ce2eca375c2350b46466474e9221082617ac91a94a10cf6031c52889b10dd646e22d1c67b018e168c9d192408b4708d406385a30f5e525c38a46eb87620f0452985fd149e3904524467b846a)) (q (ReplayFast.packedGroup 6 0x3f62034d23d00d2402c90c8483247a39f41ea8c05203a034c13a8251250e40a401f895e80d3301480e80d304a240a42e88c7104ea409c90a83e720460114034523d893e017c241900b0dd6083c8139225881639f290cc20f204d485e0b58a1e9db3039c76c4c718906485c24182750bc2080c00581e918e247d290bc1e527c2483a903c611240a031a8f6c43f031147461fb901aa38f0fdc6e351c3900236928ddc311043946e61d487cf109946d6075812ea367489494351b188161baa438c5df10e10aae0f0822505564922098c0e70261469e1229198a33f13141f28df087fb177c1fe91ba90070f5491f47cf80ee200c3e788bf1bae02641a68d62a3071c2408d86be831706ec29893090315453e01c92e09d930fdc5c74e3b87ee14926f4c45f082533ee39392a2985f1b7476490d900d9266e7ff80da928b25141c249958eaa1d4435e8e068eef0914617411b8eaa1d443c1811a8b031ee41df414f835a053c4ca40ab88fe02aa273c7751bd106be7eb910a815711a423c80aa830f1d643ba89688157139c0c393770b5a1e9c2c08189030a4bb4a67814f13364b7c05581af0eee33ec1454777830e4ddc2d68581030a06b427394cf25da1ddc92887a7203638ec2a284f49c774ddc71d870d0a4138ee2c0818725be52724cdc1870b0203940c444e78b02266c0c3ce3b0866061a26ac4e7036d10f623484d4830f38ec9bb85ad0f4e160421e8759086a1c9c0c384691f7538eea0c93770b023a640578e3aa1a301e47414e3b996611426fbc70d1a25331e9d892eb1ac52f8632c865b17c12f9632d90d11c76331a172c2e517c91a160c48b11143d19163d2874f0c8a1a146fb811aa28b039c01987bc85ef165c17b51358292492a891cd3b0dd5448629c92a4a23f21d492e51158bfa54d2888c313053943de3ce9253248d43ce23e8520a1df0fe48b550ed85e21aac2e542218c320882871c9a3145d390672091569d0700ac74192cc94fb52c44ad447388e629f25e7c95b24ae499258ccbc7179e49ec58c50c584721baa7fcc0730dd533f62ef83f919f91abe384840b0d5d346e3498d1a845f08bc0f245d98bb23fe48624f2187ca3c82870cb5d13aa2d544828b449e430f5c7904f7b98de03045ef4f4f9e9e3dea818c52528aa147a7bdcf7b214e08ec8184ffda222429a577caef20313d9e2928f2c9783196c8794bbf977e17ec5e04f3ba1b2471404040c3839a061c091812501852c96515835915652c465888f3b276d2c467d58f6702da4272585c7692499153e4a395110a9d0d0e585834316222c9217bcedb05ed139e2738e808bb317542ec8ffc83d7003c0f5498f8e12263a061c0c302f531663b186f097a74c9c5e94c3fa2421b12602c47d2b352d7e5b091d1164d0f464c683d0967330fc5af811518092c9e5938c5906a22ce2867c0431de130568fd86f682d305a418382fd1829333691283cc995b01e4aad4b5fa6d22d7c2fe8b5c987f32b461f4b8f999a4472197c351171d06be0d7832f17d14226263908880b7016c00f5001a0d2121c7cf47cb8f963cc410490008aa31cd42a850b9a61a44722a8d32908621542174c26d05d1319e3c284f498b3520c5a24bb3a21a319a3bbc77726212e6e62c90dc96372ecc3008b1a96232e6c1a28b109faf49f413883c528e92bbe7eb8ed2810b041c04245438ef21dbca12434386862c92042c0850a862bba633c24b0b95311e6338c469fe3427c785820d1fe140964a290b89fff251485c8abc9e831e4c1d74a07940a281c2ab8a0c9ca340949ae4bcb8d9e39425cfcf411ed12c5e58b8bcb069a2e7a797cf2f1ffe083486750c1884e172a85fc5571d12315285cc1c91375400e8c390029e833a8c1068f4096eb2dd45145065897a4192645c5890b1a163c64550a19d3e54c284cc0110dae25b2849c6b91349424651a9357147142361a08aaaa1171eb428c8714a05f540c55e410b84e2042c67d5021984202224d1c4f71345405e18893aaa01f1e7491e4f138b323c4a330c7ad0cc13fde1b792189fe71e54aa44fed81464fe22a3c0850a8d3f6e3ce92c09e7b1dbc79e46098d56182200ec58b003921761c9885c90ef4e5443b474586a61d12310c5170c413f1611d900e9f3b195432b88b28f1750143c5490b854a399c17a897312153a7e0d581b31d3d3e6e157817102de3cda7c9c4450311087e03b93b12362087a59bc98b030d0d0e1ad8b0b06862cda7c7cf0d1fe6083485142b185663f1415842af9f2a416c0b68f5681fb03f41574de5a23a147a157d0e31bca0aba654cb5105e53166312945725692fb690b8a448f171e2c0dd4b8d98b24b44654410585660ac408291c6964b2c2c5f68b2517193df686b90d92172061a370c5c10dc251623c2c7710f093dde1fc84649eeb0acc15682b0837b00e40de4f45960e28dc1ac8abe97fb196432d8a60811305440444bf19e8a28aa57ecafd198528465f88a1117f93dbe1f884031a4537462b0864a9b93003c6e485c11ba13b9e36d875c98f3003c980454589ce13942a24c7780a20fec6514c3f98ee17f463c4b8787b23b9a281c74f0ea6140a4bdc97b184103d60e780f4968330fc5c383471681306660c834529352dfe0e283ae96e72dcc5bf85630ace331a71dc7970cfd341600681e88de71e6437940d1a28a06f4068812e97f307442bf93368153) (q (ReplayFast.packedGroup 6 0xabe03c8617263d081e04687b683eb026c2018405080e081c4b59071279a17720d3c2af16e903ce36886f28137026c12891868137461c04d80f30722081c0ed8239034e07d47158e951a0e17440138043049e09146098d411b9e37bc03b89f50f9e058c0b587bf1b0a03ac01c82d7025d07d60d3896b19be07d467241a7813603cc8bf8c1301c6091412781a71b9e35047158e951b0a37bc01594ec834f093c01982450472173c1b8802b06de0dcc0d38e2e86e7081c1b9820b1ba50dce66f8e0d29da35721b8c207041634721b7c207041636da0d3c0e70c32081c2eb802b0722076c1b8837306ea0dbc14686730c7a3f645de88bd0d2e0f541ec88bb18f21ef40d341f5841a081a04dc09b03731c2468d41a7856e38546e28dde813725ac07981f5034e461c1228251047200ac10381ed0f1206e41b9836f0d264e7451e80d3182611f430685df19ea472c6fa8e0d1b6e026c6e941f5a29a0dcc1b781f505a60c5a0fac2071a3a08240fa4c7f81de045a60bc7510eaa26723a4c5e10e912f96387871497c3138c9fb4bdf85a6367c2694b7f848a127a562c36b0da2443a400d31d10022b12492c5d112492b1611e832300fa08820b7cac502de05b47b44ac59afe428a551c029004a00b47524a3d851a20341384181839e0602412cdbb14412036122828e8b8f2ba456a8ab70b8e2b9a405cf130b41165e3f1803f224d13862e8912e89b700cc02891248453055c11442f784aa0802161c06f20e509e613b920e843708347c141d381ce32f2099c6330cf608f41208f3480df11f40374097919245a441290de80df01bc40640818b0e18e43c8920a80df202c2408279090601bc535806f09062c1403782c31a6e11b407080e704fe074c241836f14a22bfc56e8601012e162428587990cbe030454c84db15e61b9c0a081b70286020451b81c516fe04cc452830f22d22a0c91d835b03da14947f8408181c20dbc0e9806f090609fc5288d3704f2165c556808104361494816406f858611b469b80e101ca09e413f81d306de2b142fd8bdf0a162a8c32c84e1248e43dc46988c903220714456887b22d211749be83b10aa628f404b826103da01bc5208a4d143e1b9c0a08ddb1f920bda037c55317c228940378a30947b142c2fd827904fe288451e8be184f209fc0e9836f1e76149479f4aa394c2142c807865b1492234c46492c9115a45a40c881c526fa097c516855304364b5c5514bdf88da2b6c1618ac504f229a492388d310f613840609525253e0ec48b9806f15e12b16161846d04f22c042ff8be11356234c464887b22d229b456f80c1253e369c92c83b1153601bc57a42c3858609fc8148ad108da09e413f84831c723b7c8ef8ac518de31fc5ef8f7b17ca4be44698c1710f648cc76e4ac5890638e452f8ac5159e532c060916525f20ec476e8a8c9dbf2b4c2418acd159e33bc46988ad26fa15845634c5984763b7a161c7a904fe127c161491b8a4a1baa405c3151015067e3cb891a82cb1d6c62c40ed8b9625a430f8758808301dc2e883910c32059c0b280231cc22ef4470931b0f22212406a88bb1b4a196c34088d3033e03b402087e289531714254501d8c524072442c5d1225515762ae9134835f033c0d742a7893e448a029c0531109055e0ab82a6a04b1664812477d838a1df2200c401228905fe241817ea1bb07b410387a5253919362e0864ca0ef07247ed4c0fa28e303a7b8c4f727813756a4a9106935b0dcc4d6447788ee3dc25dec5d11779253e1b88dd48f271d3c4a7468386ee43a20dac1b50d0500763c9801c9d970a047654f9b934651825dbc489176d247638d85570a5d1fd62bc891c826722948b488b106da1fd4130813325e122de36d825b288d189645b86f0855f07040e189ba849312c483b42339f360abc7b0816b1f3d05fe07386250492437411990f324ca09a413c817ea4cb092487990dd0466344c5cd50f3a4ca092486e82330ea61d3c9da86251a9643cc3755265849243743a982c304d20a1a119c6bd0f4618943a79099173608cc00c90db24ca0c4c1435265a9b20a1a8bcc0dd22f226aa931c3150519266e0e492a71335194612886508c6346bc3b98630a4c300a41d488530fd23a0c0038118a4af0914117525390aa1614293955aa36346c473e4fd7880a566a5ffc43122151eee02287bb274d0b461688bfe98cf062450f4055a4fa0f1402a8fd692cb2594633521fa43e0bc2177c13d05dd493e8c6851e99f719a467d524da3ea201485a524b96120c1454e5249a5da533c2c940598e1201622cac595051d48f6122824f1e8d4866ac0827d233715e40c4512f805650e2890c0ef02de191626383ad805a047c8cd83ac8a07191428150cfa8921aa44b750298906529c52341d583aa4484a39408380fe020c0c05027a25601e49d940fd82a603f41985023ab36031a80ec26929ed40568678fe485cb16dc1724fd98c3244bc5ea4ddd86d60d9c5cc42eb899e12ba080c10105d6377400f46e1854a1b827c5c6931cf93d2e12a820286071e7c1b383030da24e1c4874ed98f32142c033941a98e346bc3b993f492bf17042df8d010b5e15c439b40699db201a48d0901d12be405406993cf22ea07947a58f8b047205ac12890290ba23044747495f87aa01a424191a1203a0f9c1ed90272822408a034c06905a6402a034c0690412) (ReplayFast.packedGroup 6 0x44c41db4b3587e2566a56bcdeb21f222124bfc02b094b17441d443b98b1e163402283db07710cf691c863e85bb554459a86bf0d86531c08d42cba44e0b0e13981e484b3039c12c82c304fe367c23e91cb0bfe0b0c12c827f1b3e4ba458a879104ea11b423e8481239640bc9b985050ac2166c45588cf201e1a0432c8a608587096407282cb05ba0cf41618ecf00de2b5c92142c3890605fc0f28e1d05850b7612c848300de29c447782dd26d6483216ec25905ba439416580e524864664864847d23950b2e12c920f09060be437581cd01ca01bc20586e5059650640f3922928410b2e8d5907284b301bc6b082cb04ea4854072848305f209644bf81e108fa120425290ff1cfa0f748e6917f059a396410e42599ac209441658275242a039424191572342038423e8e7d0dba24ac2368275039a0be412c847d09023b1c1ee8c2f266e563c2288cd71f7501a603b807900d1358616580e105f21bac236847d09024744252c1cd0a3a2e3c6e084a502aa1352617c5791ac10b2e17c932d05961bac23e8128859711b417c932d01ca120c617847d090222bc28e82cb0c22473460294a485970be403693e905963962617c46d05f24cb407281cd0906455c23e88af1d8e30bc21f8daf1b760f7227fc4ff15c536ee17c8dbb22ae201492681e1059647bc8f04dbb80da4fa45498e589b6f1c243054d9f89062afc241830115313646487945b0a5936160e3951e8b47463414643fd8efe0ff21eecf1f07ba0f8c79043dd8b460f7c1ee8f1a8b47168c8564d7f8886104a444c88914c535865c7851c911309d423e848315d22adc2408d651496358418394fd14f62b1c2ff86bd15da22247f94d6583962b9a6b0cab7297e2104467846d1ac11cbe467872e9ac32b1c3978ad49abb18b42984d4b95220bec53d4d41a6ea2bb268ec6392489341e13a86ea9a0311e4acd45eda5da17b40764cfd828e0c9267ad143064a051c5b64be5943e070c0e089de9223075c24089108137026c5f240ed813603b20eac09b03a903ee04d80fa8203026c0804ce581364922281c09b0a05139e04d84e68317026c0c5411b8136046a66fc09b2305265604d899498e3026c63840c38136030a357c09b0d5d0f4604d83d085cb026c17241bd813606f2174c09b05d11e2e04d878a8a8b026c2a24cdb8136381a5f5c09b17d505ee04d817a81a3026c0684477813611da39fc09b0e7d032e04d80ca997b026ca784cb781365212657c09b1db5304e04d943c8a87026c2a14bef81363a025ecc09b25dd189e04d8626977b026c6a54b9b813645825bac09b1ed52c7e04d8e84961f026c76b4b0b813638ca049c09b0125011e04d804680d7026c03549938136264a4c6c09b131923ee04d88fa8a63026c298461f8136187a575c09b15d52b2604d8ac88e03026c380478d81361e323c1c09b0f051c3e04d870e8b6f026c2db41038136040a025c09b0095164e04d85928b23026c2c8428381360a0a0ddc09b037506de04d81b692d70c64a5a8af09273026c65744d58136135246cc423221520f629c84508f67026ca6246ad81362c3c356464d801a1e4a0ebc7b303ae34042be864d0eb21a9c40e915c8c9b026c0eb8d010f66457423c88d908d215f4055847f0866193c16985431bee1b0c5f7818b107a1aa48d4826d1cae24e4326947492731ecc0eb915d0a423f2418d48d983ae34043d9870d22b90416082915a850f07e4143483d84d22e6a3f7c46d196d1fae96485fb16151f8e35d85ca8f931f8c58f47bf813650023dec0ef057a1912346c09b09c624e233dc42308c9175e0b6926089b31aa440e43fd813645bc363426199b609841ef83d71e05098684383e51e0904ce06b8fa5026619ec06b8fa523ba3e54130820f1d61098609980d7080e3e92099c0d72b363e9206bc0d71d62175c8f3813283e317449f788d88267035c7588fb71f023eb406b8eb10416038c7ca40d78742017c06b83d507b60f941f38fa71f563eb41fe8f8b018e1a3206bc5dd1f5e17448a68f3911c2213445f88530fa6212442a87b90266009c6b08d6503e23ea430b80791bd602544428dfb08423a0c05d865901ae1e442af81490e3605d43f587ef10ea22543e488b5119e14b491584d9274e1a020f8c5dd1f5e17448a68f3911c2213445f88530fa621243dc88bb0266009c20a81f11f02495c7c48da522524f546b182550172196ca908791242a09847d391691be636420f8c5dd1f5e17448a68f3911c2213445f88490f7222ec09983911ac235940ed820d1f5a08247ca849f05a609140f48f89001618646d291291bae358c67e81f10cb61c743c88fa7116644243699136826717747d787bd24ae453409947bd84723e0424f82091f291e2602f86ea8baf30147d2848301ce3ac434685dd1f5e30147d285d10bae08e4069824f048a3ce474e8f8887eb177c1fa860c8cf710147d645d78bae127c7ca45d7890630147d280e71d621a340728f3900de17747d785d101a61e2498d867b24ae175a3c4c48300ee3e2410482891f011a361ea83e707b63eb4a088fa68bbb17749ec8eb08bbb17747d68251093e083c7ca45dd84a21a347db8eb127da3e548d885d784123e021bac26d250d0dce143806f05150dc6543835914450dbe2af871b107a231c8e041f586ce0db45ec41098d12537a02dc10900b5026e0fa959b0135)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ac2c4841b16ce254c04089d882eb106c12683a102ea08e44fc927108ce108c23684510a86153c2148549035a50b4354873d08ca286c0cc84e92a3a400c3d78b430bb9066611c8767033216342c48c35178a285465a81af26462f8a50dc7530c8e26342e549f98836163c2c48b672ae2254c040824d0742562a0bac1750836020412683a10b1e16242368b6712a62766ac5957082eb276412683a113f2122c211845108361dac0c9819d0ec216242ee895302e91776040824d07420f7c70c85dd2b16342471249f98836163c2c483d508ce146c5dc82510be5254e040895307bd27661ef824d0c66106c04083a10b1e1624228842316ce55c4ac5895382d605c46c045f381020f7c6c6816d1d21106e0408f93083611ac2338163049a0e842c5858d0b1217cc21885790b0655946588cbb197e328444184c5097e200c35788c11d2e55f41ec84e31cb523061ef824d005618e44498e6d1cbe15a465c480387be09340158e8710063992441c08107be09340158d731b1a200e31c88928be7106c236846b08ce09341d0876b0b16064c0ce87610b1211442118dd318f913d636d870515d613d2253c081049a0e846c6957d098a129c7438be10d5e396c1ec8e968a9b02041268d8d098e3a4220dc58b0b12163c646808123350e8e2628e6482eb2d6c4ec923916f9020604086a921aa020435491d316aa2b642a6824d07421ca42bb84510ea6191c5de873d118102062a68b55049a0e84040854908a21a9c401408196aa153494c8ad907be0934015876b0ece163c2c48553088a15dc2bc817516de146c4a98b6717022cf42358b7d0746224c1a58080874709341d18b550a9a4a6473c83911cbe39c46f184b708361a8431a8e6511061fec35785f31cd905d65aa85770aa62b64086876b0ece163c0cc8193033a1d842c489f902ea1fc447a8747143527e656c876b0b1e064c0ce87610b12334c618846708da11ac61589f9247230e2669cad916aa16242bb876b0b1e064c0ce8761069a286e64a846708da11ac6408a1b247233125aacad916a930de2c7846719192b66234858f0b162b646ab82d702551536669846905ae04ac2188cd301561dfc61b842d0a9a4352669c58f0b12334c56d4cf19b82474488c4cd388462d562c5858915f123062c4858f15b5200e74c90d48ad30f7c126802b07b236ea287c94907a1128e6c68e911a1239c2126c24d0ad20cf61ea959a849b143c71e856907be1dac0c9819d0ec209347238e1102e21d0412084a31142227c3e988c1067a0002126c50f1c7a0f7c4018cf1004610cc71b841d10e621bc34787d3113e2d541268dbd1aaa384264cd4510a6254725aac58b0b121ce46cf856c9007200c2b448fb897a1272287c50f07be10c471b88fb22fe35aa47dc58f1bd621cc3e980791bde37b4708456991f6119c64c83df22fe15a447d8b550b1e162c2c4919b1919326623c88fa96ab35ac23c858f0b12119c5aa8b6698ef15d40aa81d1030523ee8bf85691ad60f7c47d8c771c7a05b428d4c778b1e162c63b84690ae231b263bc8fb0b1215a48bf8d6b07be2d6c5aac16b1c2123eeab2917f0b1e162c47d81d10306055459ac46918d923ee2c48acc8ad345fc21f81890ad1224e20e885ba22e4ee22b4c3df087e15a428d816d02d6389228dc58f0b12146c23c846716cd15a62b4842f1ae6107443588571c1a2cd46b745698ad200d466c4569887e10bc01a8d0319f205b4261851b080633fa28dc58f0b122d542348b5a8a1f1114723450d87e255da251c58b0b1205c43a0856c88371a8407b84a287bf0f7c8bf8d0c87570f8c2e783aa87bf146c69e83df0836350c20586af0e121ce42818d470a1a349c68085248a1b162c2c484c7005a17442b4441b8a3634f42868d2b0836349c2638e148837163c01a8cd3088210bc6f98d471a5e2164436841a8a1b0f7c28d8d3d07ee143425e84c71a66349c35484e3239243fa286c50d19a60f7c1fb850f2b36349a287c3e71be914361ef83f70a3634f42c68589006a349c2638d6d109221fc24e8d3309c64f142348c9887bf146c69e858d0b1234e4261850f1a4e00b41ef8d430b9e0f8c1d5850d109d0f7e28d8d3d1a72130c42d840f07f2334c1ef8d2a90b734e42878d27005a146c69e84c31126216c69583d71be9224e69c850f1a4e146c69e84c319a60f94563485b9c4e34bc4348d1f1a8d143e28d8d3d098616342c4803519a60f7c69583f1085e43fc6978441001637d46a383e90836350c43785df22d6224c23593f10a1d146e28d843f1a4d146e42d84bf005a13146998d390d52169463b8d4308161abc38487510eaa146c38784e511f531de2d285cf088a10c46a38d2f0836215442483a91a620f541ec8cd31a5631dc27189490a62146a70ac3d900f70edc03d485b887e349c01684311a5e11144348d4687bf16342c483df10b638362c7858d2ab9381e1fb808490d3106c43488e89beb163c2c48c7508d231aa027c40101ce013c7298ddf1b5532162348c849427329c91c8a129bdf09047084ddf8b1e16349af4dd3942e373e91c8cba9a1301e42c7858b2abe35821e6ce5b0b1e389c22f8d0907ca31aa042c4e308be0f3464580850b5a011a609cc1323c536ee1db84a489ab14ec26a4d9f82e238426b0c58b0b12558267cc58b0b1233e4ab58d0299af10744348dfc876f) (ReplayFast.packedGroup 6 0x80a00cc3df0f4a0e8c055858325da49fc20892e31cf249441ce80ed2726366490e82c900324ba43c591db0b2a1bac87294d081db160c1ef87a525c639e492886ab25da03b420883a30d860b2417a92e9050d10461d181cf0f52344c8ae43df87461aac1ef86c2880302e44cd43df85924cbc974828e879b11841e543bf8eae112474c818887730e8c36143b78c9e0a2a1d3ceb525ee352c27c847287471af497481e48607031c4ca4005800a2b12126c0050c4901060028040835f0014181419d800a22e20ccc0052715064e00287f682bb00143fc40d7800a1db2042c005116902064cf81971b6501ee03d8c8116b6159c63a407ba73245f463d40598f06172a002d14d0009014620587091b29013e2058709240900160278431009e0204126800500a235f402c83e307ae0f946c38d6f1c4e336202cc05900f6035c2c7858b16690166040805100b2013c12683df010a361c2198d8d1a8a21243dc815d1ade0ee47db8cd882bb020402880851b0e01ec002804f08be05742ef895521810216126808100a200146be807b00b20f8c6fa405180f6035c002852b00b2020412683df0ed6163c234847f00a231dc6fa8b63189a064c644405181ae11fc234807b00a20014295804f049a0f7c3b5858f0b1610f46368c4f191e02140c9c16b02da496c1f18e7e810b016412683df1a8a213c44f858b0b1215ac1548dca80f711e406b405180a201ec219804e80f7001402c83df049a00ac2c585891d223a1c74b85f3113a0eaa028c00500b2013c126858b0b1210cc7488e870be615ac44f884f108e0f5c1e6400580b2013c1ef824d0056162c2c4807b000a01440b6856b1136227c43f884f11f635141d383d50866013c72d80851cf5014602780811ade0fdc6e380511a9a3364106860f1b0d00161ef824d009e02040c980051b0e10cc6c68d45033a2122002c3df049a00ac2c7858b0b1a16240b6856b1136228444f87b90fd2213c6fe85b1077e001408c407b80b2013c040824d07be360403d80511ca6385474681af0f7210cc4248d451d21014620680d70b56013c22f80511946357c58f87832ae61ca435f407b8102360402c804f049a0f7c03d84d91cea12743e1884f1a8a10cc748407b9a0602046c08059009e093470281991d1a0f9c03d82091ca6471c6d54199849a0e840bac40b0e12481a02cc24d02ea131c02c8e7f097e39d40cc8e530746064c74643a3849a05d426380591cfe12fc73a81991ca6035c2d5804f07be00ac20587090d5e140c2a681af0f72212425283db1a06433c0738c7908ed06be1dc8ddf1a0610446d5417580b202041268d811afa12ec6bb81991ade064c6c38175113606763dc83b91bbe33642088d4c8333381c0274193849a173c1ef802b07b20edc1d44175810209346c080591afa0e842c585890d5e1ce42b689532b15016604081930499013e040824d02ea01640278193898a13046c0404f87be05d40c9841d10aa2124435885710de227c02c8081049a00ac0d783a707aa0f5c1f2804f1ade100466c404f9a12013c67c419380b213dc0ba8081049a0f7c2c585891cd235cc0cc816d0ad6227c42788471ada0f5c1f28e6d1c96100467c405982ea02041ef824d0056162c2c481931cd235cc732816d098e15ac44f884f1ada35141d38e6d1ce20f5402c419382ea02041ef824d005610744378855113e21240c9819d10d20e9c25183d5035e0166384868b0a0601620d7c24d07be335c2e780811d1a35846c3419d81ae16b41ef8175083a21544248081049a06bc6c084bb1aee0e8c6c385cf1a6255a466c83d507b206746b743a382ea09341d083a2835f05d412683a1098e12fc73a81af1d1a0e8e357840b0e12140c22841af81ae16b40ba824d0b9e34c47478d0307aa0f64729819d89c64f14231868c8327020412683df1cfe35f42638d6082eb035c2b8817501ae163c2c58c8482eb05d40c94199810209341d18d728327035c2c7858b08d215fc5b2417581ae1694040824d07be05d46b98d7d083a12dc42a8d7708d2111442486a90962363472e8dc3002a361c8778d6e82eb093421483de81af035c2c5858902ea31f42c78c8d08da285c0c9819d0ed61d842358dce82eb162c2c48c3701af1dac2c78193033a1d842c480d7190e119c236846b142631d206bc0d702ea15dc2228431010209340cc8d771b1a06bc25b8d7d0d5e361c2b483e71ade136c66c41998332035c12683df02d612fc70d419981ae05d42bb84450862106c1ef824d0056163c2c6858916ee2d9c28d8b6f1702129c2358b7d0c72220c44984bf1cbd035e0ba8577088a10c420d824d0b1e16342c4848d0332035c5bb8b670a362dbc5c084a708d62df444184c51006016446040d782ea15dc22284310aa60f7c126802b0ed61d9c3b0858901ae55c4655846b194e13a40b5874711e6233c70c886919ae173c33c44e981020f7c126802b1ae621a46c640d782ea14e429d86a90aee1114218841b010209341ef858909d235cc6c6841d10e6202436282cd2b12035c6ac82411b8a2c5c1228d5289d3163c2c48adb049a13141ef816b02ea14e435485770d7e1cf42988e20833305d42bb84450862106c12683df0b1e16241ea84670a36321c0cc81af085305ac2628e20835f020412683df1ae636342e895688333322c28b8d9c82eb09341d081750b1e)) (q (ReplayFast.packedGroup 6 0x65c0bb88a6900715dc3ac47f98ac24ab23fbd4db29951f96aaa8a768097012c89247c386c207142b286391a3a1d948c247c182a60a8448047b58f2e33aa3d2d2931ae91e6e01384c506f51e5601986ea8f1707442bf91c48f133ec49f4476d8c2e0e623b5c5bf03f242d2356c8ef0509191e28a8e768c3b14549bf40d1a36e034202cc68700b115be07391da883f170436c8c3e81f704ac0e680fa85635304773831880b74cb402d875c85571ab4258428384fe1baa081d3dd020508ee11c941906f6404c34785430882107c141843327b2191c11982ab098e08ec80381dd00ee15bc80a861d01e203bc82b90330d520b34158932d1af518761c880290f821f9408c456fa8320dec8d881e520ba0ae416685cf0eda40ca11dc23928320dec263861d0476402c3b5856f2362079480882b9059a173c802876d81de0eb23b5c079047608e4a0c837b098e0e4401481db00861d4c8028767859a07923a9c0ef057e342a323cfc520b51876768823b1de115be7ea823b1fc9107e22290128507404c7a384411eb21a3c3198239088a150c7b084331eb64f64a0c837b098e08cc7ab8189054e0a0c39c8753083e079465e8cda883f3a8430e807d1eb23d8c7008d311092213c42a889f0842107c2b785270b3237fc5b8847d25f6275a141d41906f611147b0854318925444a2882830a623d8ca5786c10b9e3d4415c9120864b1e5447b93fc85271c741498347064916ee2e082032155051e0a393308a9f019c56544d1821a154c0b68c66896b12d426843b78ee623ba157cfbf19510a2e38287551b3904be01185cd055d03fe07f86a9025d05760ae881504bd024e8c68093071a068c037864f0516191c75483b70f521d3c84c854f0f0225cc35486bb0b7640c4013454f8f520a2c323874f21322ef49ec854e876f13dc3279122812701bc3d483b704da1e0c04946af80da29c22c4c12b06f615262a48ac6894b14941fad4c1004d0e960958b6b06f50cf618c80268557414411d9008849341dca9b409983ee0aaa013c099004e34ec77d4099804e3bec7db833d2102009c77d84db229a3d7c1249067176a026219ec02727b23bea124c027006a3bea04cc5d1005612943b3884d04720e92013d14d00be4314013833d2101009e02f86eb1ebe008c013907f00be09141248099201a41642c49066804f0fd4013906687eb0fd43c4833d21020fc48378393008a110c1228f5f201a41648d0802303ba01dc8bf82cd06f640dc6e280ef26290fd6013959b20cd009e3c48239067a42042e680271a62213412782451ebe40341d2c7cf20b10cf6128878881331bac11c8efb0d260fd48378045080a110c2178e7d09423d7c21f844120ea3fac011907d2102185c0ed809884930cf41d2409980f20e54abb837b02da02643e688550f6e108414c80eb0a4e09221d2c3d50dd63bec83383db0d5e0e948374767848a4032357c3db07ce41bca08907e890f4004243906486eb27045748ab7281e2b52176c0572a9a015c1ba86af00ae0bb43818cf68ec302a472c42ed85da06ec2f080590c5a189c3578761049e2d423b0c7830bc20bb40dd89690d5e1b560f086c48d5f1a4c912911322451a3646c848a8d170ae48ba4679885e104a312c5151a49183e09581328be7465c38745e78f361e546644207805204441034183a3fa060a083c107286917761c487b48b633c4c1d745ab8e1e2634209459580520094751458f89e213b409f90ee808f14e429f84ed008e43ba2c6cbcb15361b5457a458b839245e220dc2b9047255621ecc02902da106a1bdc59506f610fc7cb437b8b2a0dec2228fa286f716541bd84471e6d0dee015837b1d5e3edc7d083d90b1634ea1bdcf95048200ac31983a10b2a017c2c6858f1f421a4c30685df1f320f6c2c5837b0dd5163e120802b0ba234c442687cf041a163a2cad14d1e6e16ac7cb802b0b623e8c2e88f95048216522d8c68f04a216c47d081e5224632f468d45b1a7b23abc8a68f370b563e5c0158f9f1a62214c3e9820d1efe495c7c38d551f2916ae5bd94310b55035e40c80d68b573e8c7eb8fa10b9a453479b80351d5e008c2cad14d1e6e3e7c7ca823303121d0450f8cc7048a3e1a1ecc3e707b23abc26d8f988b1f3dfc92b8f868b1b0f547cb94f50b163e548a583d51f2e53d47d184a5109a17442c586eb1d5e3cdc3e78f8724ae3dfc106840b1f41162e11c8251049e09147d18f951e6e3e1c2c4c5d1237115ae37d862700b115262a48a2a87a744741e985e7243d153e28f86ea8857222c55b42cf87460be499792e90a9e455c2c1932f2a5a15ac2158975013e43640c482cf05e515b6764851e8ad70efc97645698ea21d540dd442b8016004c21589788a9f0be499788ee819f0f04067866f17d51536111828e895f12bc996913a8a93045453b453b8a76475478a84c51e4914ee7598eb9096e3ada1dcc1c9038228d2097c03905ae43541dc812e8a372ffc2454503a8d626aa274c5db09061832253c0131799128eaca86a9270912760fb901688e71c341ee44638dba47921f4c2d3279d0f961f483e507c63cca1f4d0bd07d23c721d2c3a5018d10a61ea94c0883b0e441c990a8883721f43e693b886f71c249e9837b2a32337a208d47913310cbe1978ba687bf54fc375439d9e3242ec78a4287947228a41848a2281db1c3c30640ab933a) (ReplayFast.packedGroup 6 0x6e4153824504ea1c2c1398251047245348bf82550df61c0c37c83d50c0e1c240d48711035a06cc610826f024215ac1ba837b026a00945e1905520be401c0f8840520a10dd630385910e621c0c3c186fb03720a9c37c86af059a078408584ab07f2128a0d4c6fb0c0e1c240dc82a7048a09d4385827322fe1c0c37c954d04da4394321800b002a16443c1856b2216197439884b306ea4dcc0d484050a7506a68bf81b9054e094412281e906ea2c545449373059a10ac0998341080a0f546c1847903523f047c88fb510023e32215cb1515124dcc202842b09721314a34901f064640fa215ca8926e610ac1a084792112309481743758df206e42f78375080a2f4a388c6f9037217bc1e28271102625cc84986a90d56468440c8bd306e91c2e039941724aa00cc8ed944d21251c2635b89730b251be638582d3093e3384348c2d3063d176e49e878500b21f8c35d85df0bb63fdc7b84059984e345402c860a890f1d543634457890e0dea22ac65922c64a02216c0bb13350ed6236842c833b196c3cb868082eb0aa4768413588ae08e422a8ef3229a3a84015819d088a10c47808ef70ba201e430b813507aa11e44bf8e831cc221240b1873924a504d60ce84451e0205d422a914d1d420ed409a419d88ae06741288f00833b05d401384551de63bf4260914d1d4200ac22b82390c661744474845110921a4c0ce88bb0f720f541fc84671dea1a448fa8ec11af244dc77c84cf25ea175c1bd469188ae08e430387030ad61a1c8af8ed104aa34b20bac17508ab10fc202842f1dfa3bdc0dc845488af06e43754455804e55dc221844106f63a8478084c3005205b403c86eb04724ee41ec87cd1df22154aad90ff0a4e003c88d43b590e20ed20cec42f033a0ed42ef8dc7018e18320cec693033a10cc780419d9de625fc42487b91cfa3b049038db50c1a1c242c885df004e3bd46bc91371df2133c2a09222826b10c477b86931cfa3b040ed8ef312fe212442a80792ab637ac30b884d117e214c3e987b90ba200ac1c88ce3240e36d446c860d0b221bac2e985df0e2e08e44598ef51d0602544428dfb08ae11540249137029207043c887b7026a1b4c0ce43d981e20f62342c97d0b21169e2d383e685db0bb4179465da12a46ba324c2450209178623c8b568bbb13dc29545c7a7a24cfa2a6c2d32319075628e8026830704ac7b6837a827f222456a80c1158e120c57485ef12b6234c43d925915c623248b492d90432196c22e83b108b6105427480e501d203842a681d509ee35942e38ae71a4654c485088911a9606ac09f800d0aa61af40c18d408a9b13a40708889156e1a4c2f78ac715d22b544ad80c111a622b443d894b24b22b9c57181d58f5a1b6c28a858f03aa06ea29cc75b0eca1a02272c7110bb90f9e1c381d8860711dc2a0865c85bb1ce436342aba46e22ac3ed81c922a2083c22640598d22016213cc12b1bc20dea08bc54d0789006e2ff801a80a32b1c03389c0809f1be434240078f5e0aaa001c7e9000600b463f83e7098a01440278117000e1f4c69d8239229a1782028d423009f1fa4001802d18fe0f9c08b80eb000e12fc262899d0fa609e416e90451dd201440279049041e40d424f914d04724b347a940519dd23f7c106805120910b7601687e918fe267400184c5097e045c07583e704f2001c3e9911b0a7230b49fb86a90742139477582a704720c0c16e904d041e009c1f485e1a59a3d5216ec6a90bc2172c16e86430e16447216ec6a91b3a267c16e86490dce3d0a181ceeb07423f84106904d0e921afc36182d306051d263858209004d139688d853927ee1aa45f0828b09ca06ec4b788d907b61d2428b8ca514551d262bb8d9c84f3412c77690470d524fdc272881d20724474104820f1fc6413c3a4870904f247d24cfd0dd23e90f9e166899903ca4ba451143db87b62e1c77743db87b60f9c82144af859a12ba4cec4c700052666166941e932b301c51442e5870e0b92035c1ad034a01aa4c7c0bb0cb2162a4b1c8a7118e258a0bbc56502ed26360e1855919a1257e005801303ee25e24aad3fb01b9254e32c879d267123664c7899511b124e651a8aab069a2c0a47dc6f523f636a247bc77b0ede2e6a473ce8f10a61f4c0b58ded000e48ba46cc709184e36da460c93d004d22e616984d30016372245ac71d1c4506162ba818491431b6ca2942ab8dae1c52081c1030555227e83c8a62913b0c342fe890d070a1da44734185839e05544338d170309097e47c931704bd226e3a885848d2b08ec78092570d29224e477831d004d1abe357915688572adc55d855b0855222e135921491071ea48ac487f83960724505487d88be1142437d3e5223a493a434c241242d0d560958de1026621a41a789dd06aa273a1a7c351069e287a434c9ef13be0d6c4e9479583923b620a3c345028d134604584d08dbf1ccc6ec405d827e017204dc6d90135053e0d5814e89531b7c25445e785a61e521e6c79f0bcd0efe2f183cc80330efc00c44a78016129a343c687203919263248cfa90c742245fd46b3a69e054c35983308f770e4c3dd47cf847a1f3a2a8c15f0aa1213e1bb8c0e908f0a8443141518ede257a0a7c151029d206617c8e4081330b4c04c40c38186439a2a2c5451271205640a8fd11f7212ec7e34815a166131c8664605a56652f20bbc605267a))) (q (q (ReplayFast.packedGroup 6 0x30e7808ef302ea3a82051cb1506822a22034c0a305ae0624222843108fa4ba4061839b1fda039c11c8163180a1204069825900d2113c16992751c020a14000956d0fa611bc462824529121e6ca73851d0c7a138c2ff907a80d3028c16b8189018639640e6892f05620b4c12c8445086211f407080a3039a09d40b18481004e01a4ab68c2f1c6208042e0827880d308e460280e709ae11bc122948900d23a0a158c0a305ae06242a980e700de120423e8259289e030c0e691ef180a078427b82b12ada0b4c3cd846e8187028c16b8e5901850e6e05182d71cb20e6c061c47d01850e6e0518c0501ce08e40b180d304b20b4c0a7d05d1de23d5c8288c111a61030e24180e701460784061814f0c1903de19180f686eb0a1411d92688673039c12c869521090bee648863919290bd64578141217206da176c01b11110ab65698a2b15660e6c566429f83de0972141cc9f28862c0a13fc6db094509e626a84b081ef03dc14f426f8c2e17541c985cd116601141c988550f6e126ca22955a84c30bcc85791bb25da345211ac2e1070e0e24632422982c646d20f8c077262a36920d9d25d10f248da0d6c0dd0faa1f6c8b488ab10162bf20d4c1f9054608d20acc2ed05e105462c2843102b1046e93b93fc81db150c64c40ad84460ce2053d3df14f500c601888eb224901b65118a2905f62892017d17f005d016623e80a6805f02b40368693005e512c402811b00b101b637c80a700da1a4c017914d0466062451b8a29147211f43cf81a7113902b6036802f22ae01b416680ec80db01b40178059005e1a4c30581b9100a512c13981510df217bc99787a902361c3c1c6918d03463aec0d4800d014245fc0f485db162202b20d4c02f0d2618442028467229a1e4a0a8c6f90372039c14140ada12202b2076c693005e1be492688ee815b02b451a40a7805e34da036c6f90372448a017c693005d011e5618a450f8628a2017c6f90bde00bc0d4806d008e09fc8c680ed014e2a5c8b989c715fe29a417e865b150223e435e9169160623243c89154814f3edc0768703008e1be48ae81a3231a00bc0d4857b04fe01b488386fb0372029c0d981ad146e2a6453582fd03de2a0c76186bd0d722c1c05293a1069a05442788aad0f661ac20d6c5ef005e06a437c804704fe029c2bd81b3035a26bc0528c9b2aae119c4df41ad8bde00bc0d486f9008e09fc053806d0af603b40d9870322ba068c8c6898f036a298452c82fd14ae1af433580a503e2054431081ac836b196c05c858a836717bc05681b922fe45348ff40a781da1be401781a9008e15ec13f806d220e17bc05380ad037208248bf914d240502b64d78825146d029e37c8047231a00bc0d4827f0366029c0568607002202940d693a0815b011c0d994c8814f1c0c02386f922ba06940d081bf231a00bc0d4857b04fe1bec2f785bf0c3e1b94313930f036a02b467293a10aa6029a056c0ad0aa6366a0f8c6f9008e463401781a904fe1c0c8ae81a50dca1bec31381b503424c3c2df857b0bde16442c9873126c202b20dac6671eed06ce38180470df245740d186fb03723aec87e84f281db1c0c02386f922ba068c0d0918d005e06a42bd827f00da441c37d81b9004e03b435e80a502a2424c98781b307f213ca0d9d3a1035a28d45558b03069a45cc7f241ad89f2270c57b934714c905460dc860d1d760482076c1b90df2009c381804722ba068c8c680ed0c1a3aec0528121a6c625aa076c60703721be40138047231a00bc0d4857b04fe17bc09580a5196e09e40c1837b0ca6130ca059466815b1d7c0538a37160e4a5c55640a797fa2242023c02f03520944017828d08fa566c017828d035201b4056847d0c1a177c236870301da06e424080a701ce1bec37c80e9024211443a885f31256011c5e1826123960cf2090c703015a00bc14681a9014e11f430680ed08da151c218958f22fe048409fc6bd1a0a1e4a090c5df01ce1c0c0dc85f3178615041308e17027e2aca056c703015a1834076872b04b600bc0d48245015a1834017828d01ce06a409081e10451048605687031b6a01b413740ad805e0a3403681a90c0e42541568591015a0b3486d40ad866611c4343406d805e06a437d87030df202b430394590d5626940908151051a11c40d6930f035646cc03641ad97b2375409c82f482a31bec37c870302a225820d4c6f903720f7a0a8c6fb0e061be40dc928b1baa1bac8ae81a1261d048637d86f9015a00bc30382cd28b102b637c8e7d27d20b3437c8e7d0c1a4fa438180ed0c121cac12d402f8df61c0c37c81b9024202b42c88783005e48fc73e860d0dca1bac68393e905ea177c0d181b304e2088c30486bd0e6e0544346402f824200bc0d440ad92e609b42e4402f8df206e437d895f005e1bac30380ad014225e424e826d196d06a60908fb70c0e06a437c81b90dd606b412886ab134a25cc36f8990835b1be40dc86eb0c0e06a437d87090e060bc410e826d13262d443c186d483531bec38186f90ad6189c13690ec8243095438186f9037245fc8a682a70472091413a82730e1604848d58e7d0c1a03b43728a3d0bbe06b40d281b3184206d413783310352472c35781e10d7a43fc5e1826083531c0c37c81b903e2046c0d4853d0be509be166887683e3009c9b2823317e106a62f98bc30a4e415487d90068243) (ReplayFast.packedGroup 6 0x14a49dd909b0a4e51e488d903b01621ef411c829685c745fc8538445089204cc0b78f690866428c13a908f05c6427c17a885317ee4f64a3e42f5a2fe04cc13a908f212e00b43e993b904720a9a171d0a70d1e45fc0998275211e00b417c804709ee111421984492146425c7b4816f0312131c17182f5067a122c2299423002e0e0c3f4811901d603c45f0909a870701e442988730b6637f219ec04705f2429c347844522fe04cc224816f031209d484790a3098e11a48c68d8e85eb2d744ea867d11a622b4a9b8b5b08d2463487042e3888a45fc099844902de428c13a908f07aa09445fb88531f7a000a13ac3ff04e90a3603c80f126260a6213ad17f213e110c099843f214605bc0c48ce682eb2dfc80c415d8862425a0adc0471825053e03a8129806e058c057919d237e0b4c81d87bd20b90486a3c903a81f7455c53891af09d503a64b5812109fe0c62073c48701cb4c2427340e1859a332a06fc4bf01e2037c91740bf86da057203dc51f118101be0238deb278e44aa034c04705190166015943a808f011c07080fb02ea01bc023815b062e01ec07080e908fa11b409480e500d208e460280e701a601640b18fed107202fc168814e80b301bc023815b062e016403d80e101d211f4236812909ee120424183a503065504158415b80b201ec023806f01c203a423e846d24020bd2094c2f905ea29c205fc05900d2120c68d84a10dca13a439b870080f711f4094805980b202fc495817480b3056c0ba804700de09d41719477017e016407480e500d208e403d8c0501ce034c122917f24520b441cd42e388fa016460280e705c60f74034804704b611b41e542e382b601bc02384811d8e0cf20add17f08da05d402380bf04ea01a42418fed04b61dfc33883fc817f02fc023806f00d20b8c13e815f02b60164072807b180a120407381e9001611f45b083dd08da0f3c2df8585076a1142171c05902ea039411c807b180a039c06982e3048a45fc1cd42e3980a0164073947b02ea011cab68413055b45fc2a48132817f01640ba806900de011c602848101ce02fcab6841307ba3b1c15640bf81d203840db805902ea0394034823900de01ec0238c0501ce034c122917f070602fc13e839a817f0cc419b80bf05c646ba1cdc1331fe2434c8de8b9f098a3f7403b8aee870705d407480e1048a0164034806f008e039c18b940d14e20cc413e94e285db09f4099406982ea011c0348ed500d21e8c037807b008e0bb421887590e520c5c269800d0fdd0bb603486ff0d6e0bb42b4873d0746011c095848100de01a417c855306721bfc2b4870d0d6e1be439c8175047201ec60280e708fa15dc94784a31ce60c6475c8fb51f9e1db47e04339851216e45b542ed80f63014072845080d3011c037806922ae05d4974806f008e120415883a508fa05fea6092d080d31adc17689730f0205d4974806f008e120407080e900b205fc538897708fa01a2176c6b70f4605d4974806f008e301424080e701ca0384074827500b20bb40dd872b195e05fc538911d08fa45b20bfc7a30e2a13dc0bf82fba5a20ac2176c12b0d6e1e8c36e86fd0db629c45a68bef06f60ac41d28bd30b7228bc0b684d685b340c427842b182560dec144d46715cd09669ad8523004d073629283dc82ff0e8c1d240fb807203ea0bac04703c901ee02393e680d30bd428e841f252230fa023c2d3008e12040ba847d008e536435e8c050902039c24194c10c2201a403d889282eb11f49de408392fe2384750407ba39a0f7423688ae80d312041fa4047808e09d40418069039a01ec53792bb144101ee0bf81cd02ea196c034848100de52b4041847d08da01ec44892ad0bfe2c94569407b8602154c9b0807b0d0649bc4d0841524262c546ad8a8e80f72f3c2ff807a839b05fc034848100de52b40ba8083039a2b0c23e846d1452159432d879d0b422244452820b0bfe45a491d8c40839b01bc52e417f88fa01a4240806f295a05d4041817f00f607343ef82ec839b28a42b2856318b505fe04181750f3a01a4240806f295a168445588cf0b720ab48078a5c82eb020c241806f00d205d455f84831e8a4ab20bac48326ce28da041c06f09022af42408b03010601a42408a351aea11f42368841159a1cbc56d4083890605d2023c4830106011c0bac48115fd020e023806908fa01bc24084830cc611b4041817f0cb205d42ff8bad24b628d20bfc2fb1771020e23684810cc652b4041879f070652f44208659119e53fc637408389022af2023c06f04b205fc03480470f86020a023c483039a011c5a741cd890252b423680830c7207320bfc06902fe28ec034806f090252b412c8289090625041d788ab1162233c4228da108fa312c2ff89ab0cb211b4629428988fa320a12cca5500d2287c2418a51267a159445888451aea01bc23e846d17462e942ff82d8839b09640e68a1f06ae240c516425994aa12244818ae0839b15941ac860482ff120c583417591322ec2041c48109062edc51b8aff25362afa034c0e500d20964169806f02fe05d415880e70dd6020c205833909060a24a7984d6810701a416980e502ea039c37581cd0902120c292837304d20b5c29892290c5a020a158c0e70dd613dc12c848117d905d6034825905a6039403780e70dd613dc240817482ff039c37584f7090205fc0bac23b17d9)) (q (ReplayFast.packedGroup 6 0x3a8c01582d7026603bc0ba88530fd2047c74d85a500b7016c8a68ea300f205de0c584451e2105d601780030b9e45346fe8ea2816302c40b1814f005e000c2e783a1229a3a8c086818902ea12fc784817708624344783417582ba4ba40b18ef1005e000c2e789991dc603bc15e83ac82bb05d4a0c8133029e05fc8a68ea309a23c342d2802b005e000c2e783a102ba12fc7888f09051608a474788530fa610c478380792772058c0c5422987aa005c5f084e3002a143a0c5c6171092213442a88bf084237ec293825282ff053c525417787aa4ea400b4175a83204cc0a78f0b098a292a0b7c03f1da5053e8a68ea3029e3b4c11f8f1104723bc401780030b9e506409984451e1a3a6c3de87671dc5057626384451e19053e778802f24ae47e2094c43f1e0504761228cf2823309147694059808e0a3a01fc5cd047e18640ee82190bfe17d401f81211e0617342f7808b025100fe33b86750bfe17342f7823f0116186410c8ce900b21a6c34f808511da45fc099859501de046408e8f0323ba00f48d08ef1087e47e4217803e823b398471f8746823345fc09982b9057a0a548d08ef11e06010c8d140599dc617fc2e6823f00ee186408c91dd11723c0c761802b12fe3984741805910921c640e088bb1b4a375c12b895519f904662ff85cd0bde08fc03b861904323bc410591f9023a3c0c015811912fe39847418811109220c445d8d971bad04762e6808b23420ae408e4129a3ba468477882b923f20476217811c82430e448c7897e823b468401e843f007f3a8c7838ed30c663c3408e82551e0e0e547518ed322fe0b340998e9b1dc60abc2ca80ef03fe00fc3e4411d8c32369487d8807117622f4320855f0ab61f9c05841198b9a17fc33a897f00b223e48e141118f561bac9a491af04ee118a087c10f050209ec8cc81e51a760a9c06386bd059a21ba087c281093d03c618f831d23261f8a069c3db208240f41f08ee480e711fc078807305f2522c0698a471456011c4de810f02ee2b32087c0d3008e01cc17c8ff915a64ef40f240d3850203c2039c0d300e60a04559407381a62acc03987b10e260792039c0f10502043c0788047022227840398a1e82230c4c8a6823b0f620442039c0f1021e0c4c8a687b1008e01cc716823b022309ec34484eb16a60cac66e407381e2043c189804700e645347508091148d043e5668a2b01e20a0402389bd2982291c04881c501e22b4472188ab0fb64b1c13d8a5e81e32acc069c0d308fe2b32069c0f125a213dc06985990222043c18c411181e24d4c96840f181a60ddc17c91cd07461a4c36e93490d7a098c27b8b27296d034e2cc837701a647340bf40d395a616641bb86dd01a60be47638693269213dca5b851d06824f0c55040d38f422b4c2dc85610ce611ac0788c6b01a6244c2dc856100a1043e1d186930db64d2434482f9161616e43948c731bfe15545ac40f1959e120c50740e7805e1982058d17f0265006600c934a81430b3419840958d321a74042407584de1f3202dc4311e0d010e25f84c51e121364785400380064174071800320ba016c85193ed214e3a4c13a908f00563c3c021947b0b4a10c484b807500de1f4c033809480eb000c82e806385a63442021c00320ba0b4c6888e931e1e09d4847800320ba4fb4853897f00c63fd4050839103b6212401580430f6e0b4c2e88e2900ea3a0c020810f2032091451f40a19d26016c851807902b901d6001905d1d2604cc03a80771bce406203ac133007209d48478e93000641749f690a712fe21240318ff50086076c169802b0ba20e4474182290f6d018e001905d22ee018c7878e9324ae4064001905d27da3ff4169805b214609d484790a71c5204cc269800b00820f54a3d80170e1a328c073404180ee17440208e8280c7000c071905c80b7016c099800322ee417202dc00320ba4fb48538e9304ea423c263808b0aa605bc1548174801312f43f0841b07b1000e00182b900124f3c7b4400984ea423c171917f026600b4004909f098a23a4429805b1e1e08247fa947b0fa618cc714925720323ff4020891e80b745ec001d17f02660b8c13a908f005a002484f84c511d2214c3f4811d01de40ec001816301d612b484d863305f2011c16690db00c63da421a844700ea00dc8ce8d7b1f7e028402d4063a2fe04cc1718275211e00b4004909f098a23a442987e9023a03bc81d80eb095a426c35a82b50642000c04591a302de4064218911b0652251ca0f40098012428c13a908f22fe04cc26380b102de0624517400981623da427b82e322fe04cc13a908f005a011c2d28431212e01e430b800911d22124429884d10aa1fa445f955b0a4e018c08c811d02c6059c15c858511361d5439c818b0c7637ec32994cd14fd018e07880ef0242426a004c0b11ed20b8c319800904723ff492b8d3b23f100268bf813304ea423c0588f690862425c03c85a505c600b403787d32772025408880b11ed20b8c13a908f22fe04cc71480092032018c1ea840d00823c3a004d17f026609d4847802d0722091492b8d3b1fea3c3c0ed80430011018e0588f6905c645fc0998275211e00b41c88e2903ba002401f95631e1e018c020406f8ba2214c43988c512fe0f5403740b1888e428c1718275211e45fc099802d098e23a442688bf1092215421a90970ba2011c094814f2032) (q (ReplayFast.packedGroup 6 0x25bc574873d07460aa45a48b631b62549c2f08b6e83fb1adc4b78ae912e6298c16d80a5074607f41548b49038e0cec3cf834f25ca4afc5b741fd814a1adc4b9896f15d2298c35e82db07460d441ad8127052e102c95f814715cd056627581bb129e08ac36b4147a0ee24b2089c6bd14f61cac05286bd0746044c19d812682270e8c35e860f014a0e8c0ac94ad028e20bc41d8833115a1ca40898ae915ce49ac14b8b4b246d044e05283a30e56051c0ac883310f621943f889690ba61ca43a787510e7219cc8a6897d000607f44c18985052e307c62b8c5516962d244ae946308964294a1f8113082a185c03c8ba70b9a18fc2d18277225a11ac45e803f093612820fec0a50746051c417883b02b252b4183837c82b3051c417883b0e56029435e83a308fe069c15e8ae9067649aa0a3c9690e4e1ca439587510e2e1de405286bd07461e8c0fe8ae7057a0cec552814719ea0a4423f8a9105e21be40ac42f195d20bc438685af034607e485542f180061de484585ff158d07f639586bd074607f415ec12b0ad507f635e83a328fe16644b487290e561c5c3bc87a30f420cec0fe82f90702210c45682bd131a2b9215ec3a3145d07f60958133154a33d40a38a9105220af488e82f1016205640fe823118e10cee19d83511675051e0a3933316d9182e19d8351144d03460d280d08c131a3c96d40438072010a08ec11d0efd04d637c81348c0f024c3e246058126462a2f3c1e10bcd180e049888286df0d641b745f383be1d4a097c1db025d1346268805889eb13d4a9845d7898e175a2f6c90b216916ee2e285ba8bbf399c87644a194c64a7c62643df9aba3272153d077246d03b60e281c107bd024e049825101da0a9a049c64f0d1e4fb40498058881702945d34401891e05720fcc1f900d10cce8eb953685f7094425040ed8d1e03b2118c6fd0e0a146427b812b04620bec14185df0efe096c2c282ed08ce11ec338913c85f708c438683f70816146427b82fb025613dc2c284470d8a507c35492190aa20bb414494b716d508c6382870d07ee102c28c84f706660bec3bf86c50f061994328826d04610bee35b89ad14e20bec1d2433388f601a2141c48705122dac44f87a1296e4b4420082c102d6288a118c47b00d211e438283f7081608c43bd86a70bda1b12118c12b0dfa1c1438684030a2e13dc298896d0eb219a44b990ed283e1aa4134833304fa0bb4141823116d5177e37e86b708f615a42edc97300d10ce63d18758850709f4176828906722dac2a994b721c64aec14145c9a44e4684063416582ca47022d9c6a70e66172a2d3c57925bd168e01a8450866b0c2c2fe819f0ed20cd22cacb610559164e13680688b17533c2f642c985d22c3a078c2c90d7a03c403443c98792442a2b5cb6b024e04ca08ec3a32611011e023811c8033011c00c41ad808e06b2216c0470859151e02386028a87011c3f2406b808e01aa08bc047022d150602385a687cf011c1f3453d808e21fa1aac04706a9040e023810281a3011c0684529808e168a28dc0470a35148e023868c8803011c200450f808e2f9227fc0471f6501460238050834f011c0d344f1808e2032274c0471479139e0238da289ab011c93144d1808e1dda25ec047128912de0238ff88967011c7ff44ad808e281a251c0472049128602393f2893b011c3be448b808e1d7a244c0471acd121e0238de080e3011c0384483808e38b2240c0472a2911f6023949e88e3011c4ed446d808e523a231c0472791114e02391b6889f011c64d4449808e122a0ecc04703b1111602389c08857011c4e44421808e242220fc047120d106e0238918880b011c48b43ff808e27b21fcc04713e10fd602389b487c3011c4ee43df808e27921edc04713610f6602389de876b011c4f343ad808e27ca1d5c04713f50e6e02389b88707011c4f4433d808e27aa196c04713c50cae02389be8653011c4ff431d808e273218cc04714310bd602389fc85c7011c4de42b5808e2782154c04713ad0a5e0238a00851f011c4fb428b808e282213ac0471365098e02389ce84af011c4e34253808e270a114c047136d075602389ca8317011c4e9417f808e27420bbc047135d05d60238a1c82df011c4dd415d808e280a0a7c047141904b602389c48253011c502411f8dba0cb203fc07f0c522fa208cc003041e00fa058c0e903a9016e40f8b0880870b5c096403f807e3c0c02184411e21010e8bf803f1e0650c48a681330b2a010c74d803f1e0610bc7838ea31e1a00bc00185cd09a2409c122816e808704a401fc043229a3a8c02d93ed1e2200ac0178003093e08e41228ed3007e3afa021c05b008645dc09940438086016e0ae805b1e1600bc001914d1d4600ac05883ab109a22fc778820b1d86053c2e7925704a23b4c788803f17a902c625b84c502ed016e0a780b1023e04642d2817f00b605d20bfc5a5005e000c2e783a1229a3a8c8bf8133097e3c2414593ad045210c47888e8f1e0e01e40c541199e1a046426384bb02ef04cc07f8f08823345fc8a68ea3005e000c2e78dfd10a61f4c0ae814f00563a6c9d88118823f0b340ae81e10162053c771811f02fe3c24882914d1d46094c783807902fe3c2401780030b9e0e8409984c71e1a1694145822902ee3a3a129c2d70266131c2188f0c82ff12fc16b8132823f0ae4058814f229a) (ReplayFast.packedGroup 6 0x7b40ed810f06f600a4acd843f08060fc42178efd004e3bd477b816d09860e4c02480790c2e0a3477c84af1dc217cc01f410f887e3bf465980272b362a4c1ea83f11dc23bd425a80ff1df103ee29284b681b71e3c2fe80db0ed21d9446e86f081b71e3c34088cd1196237c46381648103105422a406d9ad24e0c3b48c14807b2a14008c02f0d7a00440f440378a2a145c22440118d7a4f9c008803d0072020400786b70f461d6439484b1102a003401b80fb0e1a115c1d1872b02c21af4a67878d00da036c228879308be119c2c5810502322cbc2ff8b5e820b337416540fb81b6004404086bd07461e8c9f3875916463e6c228879308be119c1ee854880db004435b87a30d1e45344b7868500da11ac3ac91af23ba193426940bf8222031a036c6bd23421adc4b7846b0a62453409f40118d6e1af43a8801112de1a14585853124aa044421f80c6802301b43a887570aa6020435b86bd074602fc00881b90a621c3428c8231081a000c4b9812b071a04cc67681bf090e44cc83c94670cee4b92008c0bf01f6004420780e30ee5004605f87510f460414008843f0b55041635b80fb12e602fc1ea806d0eae1af41d187390c26041408782390df2000c01f80690256373409985e5004a434c10691dd1cc23fba087c6b712e60dca082c02f0ee503ee06d87510f4606ec36b859116161d5c3758431048a18c206dc6bd24a902fe3a880bf12ee164421f806d0a621af41d182ad247e51ea05fc57d08910236200812880db03ec04686b700da25bc4b9873d0ca6154c04086bd07461ce405f848702ee09d4195842b068a03042be8257093a16743ce92ab114a192c8b4887525b2249422d40bf8afa023435b806d12de25cc2a983a3017e28d451b8a2103923f6c2ce40bf811a1adc036896f12e61cf405f8adb14c2092456e40bf838203ec1a28081022a1adc036896f011a1af41d1812b12e6194c3ab85530e7202ec05f8a6b15fe00bc2ce88a9114a22ac443916910ea1f6c26692d92476116c06e8925041a3f4a05fc0bb038203ec040811506a21adc036808d0d7a0e8c09589730ca6154c05f80db14d21e74a0e93412816022c08240db8aa61adc036897301f60d440e08345017e02ec3a88081268a2aac06d8e0f01ba2a5c3ea831322d20e348c481a12609036e040855300da194c04686b7268a25cc07d835103820d1405f8aab0176045439c810f01b61f643ea87dd110e45a443a88d3099a462491d845b124a083433e410f80ce2b3401786bd074604ac35b89730102022c2bb8af9082204147e68fc70a2e123c5784105841a083c1bd870d06261794901408d811a03ee35b806d0d7a25bc2be897301020e8c51183f515062a049a28a56817f2af40b78a5d012b1e74972408d811a1adc036896f0bb5023635b806d12de1cf401784f712e61af43c08c3f0f460e1c04685770205023635b806d12e61af43c084f7005e30fc4b78dcd0bca0dcc11c838707460234040857d017e04ec39e812b09da53ec30980fb057e12e483c8a2503de3f7a046c57d09ee1af41d1812b011a1af435b802f1b9a020408a835b00da25cc3c08c3f0bca25bc39e8387012a004430980fb8eae038c26991dd08a61ce4224857707aa1e1c29d8d830732086c7dc40958d6e1e042f18577270902361a2808106b600bc27b8dcd0d6e1af44d38649155613e4553406d8ea2020435e83a30f4606ec58585310db601b48c6812b011a009c1bd843b022a02fa046c5770ea22c2c036838d037e1e8c35e83a30256043c8c681bb0dae1b6c36c853109d61d5c2a980810d6e546c0468095087603ec0828c0d28ce52646054105872e0d2411c812b21963f0c11e8869090e44cc815862314e608b444f40fb96422ca45958b2d073e167204ac2c105760d6c04a80bf946a13e4518408d8d7a0e8c036812b0f461d44585918d03761b6c36c85910a6213ac35b808d05820aec04a89a71eea09cc10088c2812b3e441598f7503d50236a8d86bd074604ac0878081011a09cc100843b012a288ca33848720f24d1489940959f9a082c7c2408d82562e4ca1b89a729322e42036c7510f4606ec04a86d70d7a13ac35b8105045a0564046857d07461af41aa87510f4606ec36d8531161613ac2a9808100da009c1dd82b080db1af41d183a725ee01b40d3859d0506229c45587ed0fb605cc51f4095811a1d443d181bb0db616442988b0b01021af41d18a110afa2aa427c80fb004d02363a887a30d7a0e8c046834f02b2182a046c7510f462c2c27586bd074602340ac83a500da0d1454f408d8ea21e8c0dd86d70db62c2c27580810d6e1af41d18343020a0864317822d2afe02341ad806d0749023650f8b891bba0f642878b9917522eac05c81370292064c05f8897172d020635e83a30f46029408982db010202540468b49024e0d6c0ac832e812b04bc2a9809502261e8c04086bd014a2c2c27583a302d20e9445182b0825f029408982fb06710256052811305f61e8c95e408d867605641a740818d7a4f9c08987a329522adc0fe86bd0746020409584870265020611581fd0d6e25bc57480a512e6298c0fa873d0ca60b6c56a926d107645a48c481dd11f202e40e188430fe2051443d87dd108a1e7c482853522a24974296925b01021864047808d072a04bc3dd825f0da61c8414a80950d4508ae0fe80a50d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c600980f086b7004c2c941f9802607e201bc013006d0d560098ace808f004c02341ad802606b21a7c01309c90d160098ae8822f004c08b41838026060a081c01302050d0e0098a508677004c1e64339802614a2197c0131ed90c8600985b085f7004c28d42f18026148a177c0130f7d0b6e00984f08593004c27442c78026139a160c01309a90afe009924c857b004c26842bb8026311a159c01316350aa60098f448533004c3fb42958026213a148c01328b90a360098b848517004c240428580262502141c01323d10a0600993a084f7004c59742778026112212fc013085509660098b3e8493004c556423d80262f6a118c01314d508b60098c508457004c56e422180262c1210dc01316f908060098afe83fb004c14541f580262d3a0f5c0131505078e0098c2283bf004c57941db80262a620e6c013146d070e0098c5e8383004c5f34175802605d20ddc01315f5064e0098cc082db004c661416980262afa0b3c013170505960098b0682b3004c63441458026331209fc013187901a600980688277004c1b941139bca081202cc01300b1034e30287a90d4e162a020c23f0081031e4b48d28817f00442be87a7030d026e8d486bf0022026c166915a8163004c5e8409ba3521b0a039c4672205005e22f82ae802711ec3498017002611fc91f891b013601cc009828111dd026e00b801308fe1292039d23f00e6566c00b846b115e026a00bc2d30d26468491f801700e6026c058800b08d60f3c0f28017199a050480d86e300260a0416340b183c6005c235801308fe02c4666901b0a4a091476240b1802e01cc8d0923f0137004c23f81cc802f0794009831b247e09dc2e440138026005c04d831503c9026e1408012802f004c140801304f648fc8cc8113018d004e235923f0136566c063901b0d26005c91f809b2b36031c92b83a30276004c8e5899922fe034a009c13b0d261eac344923f0136566c0639257017e13dc23f914d06ea09dc8f28013016104ee00b809b0d2611fc8a686dd269230bc973409ba47e1a4c8ee82d3062e01cc2398689002e0b4c18b87ab074611ac80d8ccd1c3e16dc362401383fe002c87f8012802f1a4c09d9257247e11ac80d914d0d1e004409f823904ee026c8d0922700e6384c1c780171d4e01dc13e83211bae201c3e88ded22ea39ca04dc693027e09dc344813b08d6406c04d847f03c243fc2988f3d00261472069d14d0d1e384c1c780171d4e39cc0698aa329d904fe00886930276495c91f846b2036026c27b847f229a1a3c8cc81e505a60dd408c84391c263a9c43482d71ce504ee91f813b05a6408a09dd23f2342026c38680c681371a4c04d923f017e1eac34482d3025d04de8d29360813747743498689085e1eac8d787830136469c30440138f561e0c8a6868f040207fc2df800b0026005402b896509ea20f425841359f7e15a2097c78301ca049e00886c482274f940f28111859a3372087c2ef224903fe3cd8028816f02dc06e40e180ce0752061c2c904e1020e87286ac80df210c41d887b22d24a7c89b923a80930f4c872403180b2343c0344029a29a00240148f5900de020ca0b8fe7247e11ec23c840d012641b401383fb20c2103c83583d5006600c40e9856f0092134406184cf09de3b9c254913723d212c442c85fd0a4e21b45b98cad20d210c483140c3814a4fdc5e940498f021dcc0244083801248fc206801108f2024c01383fb006624f40e9856f09de12a43ae84b10ee21de4401406fa47e10340418431282e119c23d83fb006601bc0e9856f09de1d746fc878110ce1342041c09320da418c22886170af248fc207906b081a024c83685cd07f641842ea839307aa00cca0b8fe703b601bc267913710ae16f434b938503a615bc3b88781159213ba037d417247e11ec23c840d004e103c019893d0ee615ec2b784d080931d7449e4029806a00260378ef300121104780400980de3bcc04180e106f601bc77980ff1dee00a477c8009018500a60378ef301160124760843f005103fe037842f1de503860378ef301c2185c1ca8d171d4201bc77981350a1a0b5c54980ff1dfe3bd40878ee11df217342ea87c703be1a843fd410f80de3bcc21f803b085e3bf477c82991ded03862178ef6818710fc77e408388863a82037c06f01263c02037d17f0742020c8a6925700dd020e1bd8ef30ba2031c09a8eff229a3a84037808309e2091401f81e510d2090415c953d177e239a041c10d00de3a84779802b0ba212fc263879b1df23bf409a86a901060ea442487b910aa030c26784e31dea44dc92b8ec0818712ac9ed8527195a3bda041c3d5050a1694087406f9d423bcc2e88ed1026a01bc08680c3097e131c3cd8ef91dfa1694070808307aa0a14087c4e304b225241df853081c300ac2e880e0818701bc7798ea11da208fc30c81351dfe01dc2e886331a8a2c348d180c31fba2124426867702d6059c0b688bb117e36946b180b90e3a1f5a037ced11d423bcc01585d100de3514070c84d0f9e00fa037cef31d423b4411f81351dfe174407087cd109222f448f80831ac6159c1f1810f1dfa009c40484310b4a01bc77b40e186f63a847688077047e22ec070410f86f63b44750823f00ee038611083211cf23b846e2803e80533bf475080ff06f605b407f837b0052495c76880e1007e27d477040499d42) (ReplayFast.packedGroup 6 0x67c2aa81b5039a44540bb41b5836a06e6301812d222a06ea0dac2cf25a205bc0b48abb1c864a0c95788a5082a447c55a419f8dd20ae428381150f32166c45588a9110e132c24688df01ee233c2cc81b5059e1bcc9ac85b90ed2067c9bd8a8a833f1ba40b9819f03bd06d6246812b144a05cc28f8a311f96123c2bb8a3282e7446471d8dc0822b158c6dc88a70fda141c45488df01ee22ac3ed8799022a2e2c0b981b50dd206e4233829882e7071411481db151605cc52092e504e629620dcc5070ac6071418588fa836b1ba415c8163025604543638563038a141c2cc8277005e06d447d8fd11f9a0be42bb856c836b36e445587db114e1fb44529169022a141c2b18b8b0f3217f412f822b02d205cc1a182730462197c47c820d283903de17f80f2805b00b407b8a7500d6051e01986c681ef03dc1fa81c7005a07ac3cf846903d60fd453b8c2914f103de23c802c803b1b4400e403d862600a2016c02d14f500ee01791ae805b344451f8a81007a00ec53a802d22ae16e201ec03d007629d401680f7150200440da838307f24ab41a0814707fd06d607b8a57005a2a0401d8a751b6200f400882d1028f52ac3b7877b025d00f60168a8103d600ec53a81cb230222c4422803d04c636c4487921b00220dc201dc27301ee295a016c03d1502154c2b08555037200b40e981b5166100b60dc8147150215542b080f7007a07ac53a803b04c62c745988b2b296e25440088d0f005900ee54081eb14ea252c45888450396024c0eb83f9273602bc01d84150846254c60441d794ea004454282cf1a3106e654085550ac200f46888a1f172a2e4c301805881ef00f46888a8101ee154c2aa83750372074c50f86031725074e302872925d22caa0dcc375150203dc2b0803d1a222cc45ca81b58fea4e6a0a3ca810a0e2a142b08011150d03de1fa81eb054e2a0201ec3f51502158c01e814703d502de0e2816b1ba100f652b803d016e29d454081c503d6158c8c088b1108a058c07b83711b6103de53a8d7507f102de1398d11147d00f607b803c80c3018405b40f7836a2a040e281eb0ac6460445588cf037206c43da80f714e906e65408507222a07aa0daca810a0e07ac688911507c106be36883050bfa1bda0d6c6150e361c7c89641958a0e0d12087c46706a9042e2478194807715e40aa81890a9600ec22840298052002207fc05f001103de139838281df095409d406ba31a00cc18a806b1aa214aa035c0330ae215fc2e3831500d603bc234837d01e300cc36286a9116d03be01985710afe171c28a8dae80d700cc2b8857f0b8e48fc18a812b014a169421f80ef00d60ab401783dc80d748fc18a802f070201aa077c53b04fe546a05fc35f1455020e139810880d7150c515835f15a500ce2be803280bf00a491f404b88c2300201ac00306e604ca019c911049e2444680864f0ae600d4019801108f214840dc87a70eb21c9439394cf08d2075c22880bf247e20740f082d7059a380c1818069021623bc0418457051500ce488864f0ae634040198035887a091c22840338f4e244432787590e4a1c9c2e587a70b5e0694488864f25da533c3ac846908f2075c0088775006a0b34034876b0592406c01940358e4e03c2019c1a30b5a13cc9428892805b0a1c305833f14e500a61ea840d012634ec01a90f10066017c07180290472091492a802f22fe0ae4a4483a706f603fc42488531176206c41b802d00961ce48ad88e7068a093c11c923d1eca3d8c7a886190646362c33a80ef053630cc14783630d3e06ba025c37b005e52241278df102d6367491e8f5101ee3d72016c05f005200b41c8824f1eae40cc80380ef0b2d00ce01a8d3b01c600cc206805f24aa0b5c03580ff014a091401780690ee6505c138403581c643c401a8033282e043a01acd3b006a038c02f91f7231a09cc471804b0dda04de18281db045206d452c404b806a34ec92a80e323ee4634471879904e60b5c12781370312154c4a18305009607241144137a3ee4634471879909160ebc025c30503b608a49608a58806b43c469d824f01c600cc206805f22fe07a41db918d005e09cca0b84db03a604dc01a86bd009500d6206803301c634ec127917f03d20edc0178273282e234426d81d3026e463402f80350af62c040ea8467077500d6206803301c634ec127917f03d20edc0178273282e234426d81d3026e09148c6809300be00d41c58b010916075423381ac8717001c2188630806b103401980e31a76093c8bf81e9076e00bc139941709b6074c09b8245231a024c02f80350096001c213863080972c0411081d5135229b201ac40d0066038c69d824f22fe07a41db802f282e136c0e98035026e15bc122942b02c2012c1c583bf0d7e0f2e2338eca877f3b9c052951b134620541058ffa826f463404985530312034c9b0855316e61ae400391af1dce109c09b43bb839206b21dbcd3b081a00cc071806b03d2505c1228069005e0b2440985ed076d0e9e014948906f603fc91841ada64a06b21d2c62708ce3eea036c5fd039201b21cfc973182e09940634399815e01621cbc23900b10e5618e863904bd0e3e569863906a90e0621f83dc819b03340344227844e204a1bec25b07950dd612a8068806310742ec80110d861a5c39c824522fe3cbc85b91cf205a0dcc7c64013802600c21b9c0131671)) (q (ReplayFast.packedGroup 6 0x4cec47988cf00d633bc0ea401b800a05dc12f801b07b600f4019831d072a0d84234832b0cb2161c46588c70e96111201ec0bd000a05dc12b801b07b6097c3e1831c8037097c07b831d0f2201fc13a865b0a4e00140bb841f084200f412b801b005a025c0b781a706b235d47248a7d108620ec31b863510f645a441784690656030496c92dd043201f49c792cf07361c640cc869b19f9025e12f806b03aa560c3da80970451006e00280f7063a00f412b825f00fe09d406d816f034e0c1c00d847905c5036e002817706be097c03581d50f6a17f418588cd01b6237c2a985dd0de900f612f80f7063a1e4403f82750cb600140bb933d1152229445588df22d2233c0c6818f0736057c39a83370432067c0168191066a403c8aa825d045208340ea82e3041600f20cfc07f01ee0c7412f800502ee063c1cd873502be0cdc10c933d114a45a44d082290323097c13a865b053d063e99e88a7118e159438e834d235906360028177257605ba07bc033017b095c394857700221814222816f03aa00140bb850700da2ccc908802d08c626841cd407f80fe0c7439485770c0a05bc12f80330022075412b80bd08ce1d3419540bd80fe0c7401982570e5200140bb82e30aee004430281d502de142c68784450a4a0e6c2b1833f213901fe05e825708f2097c05e825708d20cac32c800502ee0b8c03f806b02de0d642ff925a80ff02f412b8469065600140bb825f03aa25c446a88451aea01fa05ec00502ee4aec03fc27302dd00160c78011063a001403f80f70889001600287f5017900160c78011000a096c08e9140817b063c05e811b80220c7205ec12d0e3601fc12b8445023612cc05e896326f1046e096818d0e720e541ed871b031e046c12f807f04ae1e74139857b05be09d417c82290cb607bc49d82530a2e09fc1d883c10656459c060928d08b90636096807f04ae155c38d818f0236097c3ce874312ae23d4479818d115a2194467859b245613dc246819104a622840da419180fe095c27c8444831f0014016807f031e095a08dc07f04ae0014016811b063a0e8c0c7c1d500da111208dc11b11a622b403f825f04ae1e740c7859b0ac211120c7c07f089e095a08dc73905c6097c08d83db072a53fa08dc11b05c601fc12b818584be09cc8078274823701fc12b8005005a05bc259811b063a0d4c22794b682370b8c03f825704be0b3c1d187eb03a901fe23c811b00d600cc0028445005a0c740ea807f04be0b8c28485fb06ba0f6c8c6827305f22f0413a411b888a00cc18e8005005a05bc1a9807f033e046c0c2812d0ab60dfc17c846d0c8e151a0c2c57500660c74002811b0c3a063a03fc033063a1c741cd871b025a06140c84005800a016403f92e9063901fe03f8445000a03da03fc0af088a00140b780330f16355c18e839b025a046c2ad8625091222d2002c019063a097ca9e81d50f2e01fc3fa8273025a09d4222871b0ab617f432d81b90afe560c8c6852b04520be427b80048373097c12b85070a05027e1e08b8e80ff00641ed8395063a54f40ea825f0bfa0b4c8c6825703aa097c22285070ac252ea00cc1cf0b06024c9748607265e1ea416a801925da48b40c4952d12d204ec03f809f2322007a0c8c19f0889063e0ea811b033e0e6c38e802d101e08a40c88ccf015e063a0c8c16f04be0f6c31c8744831f31dc9f595088237067c1cd80bd02de1ce4129818f072a0f6c057811b1aae04b208dc55b023623fa0c7c469065602f412f879108f2094c0b7825f05c613ec32c867f297a23240c8818e836b4db4195419f80b22fe407bc0bd02de1fe412b40bd82de097c3c8835306ae0d0401683db073602f412b84b30ac203dc19585a1114a45a408a821904464b6413a411582a6028207bc0bd04ae15840b7834107360d5c1ed8353005a01a43e0822908ce113c1809426817b05bc1a0839b06ae2fe41ed406d8dd2141c07b8115017a12340cf81b5037201b40ef41b9822a02f424686e9033e24da0dac93704a5067e15c82cf0d8d02f608a85070f3202f40cf81c9039654dc2cf8d350aaa06ea0cfc0f704a6067c690816e833f03dc12980bd022a1ba4283879905720c2c9ac88e5111e13f40dc86c6817b045437480f7057222a446f81c5036a094c05e82f9033e11b20e2c0f703be0c2c05e41b5822a1ba407b8507057207140e98ab90d9e06d436341d3822a141c37481eb033f0ae499786c6822b03dc08a848b14620c2c28040f7822a141c2cc86e903ae067c0bb81cd2a6e22a445288df10ea03dc51286e70282370488c83b10a4a14b4a518a2c833f1ba42cc819f021a074c0eb81b50d920b640d581a30b6906d616785070f321bcc47288ad036a15542cd41d783a6075c00c81d303ae12342838247050e4454131852703690a1e167850702d2509c2aa81b4848f180c13181c9048e06ec1248555287e4c0c6d442638a0e1e641cd812d029a15543918e6f0a65091e16785070f320724a9a95370fd617dc2f888a9114a22ac44388df112a233c37981b90ec61da436585550a6614bc33f84c9287e065c30b893102424d020ebc1d3033e045428382b902ee0734a9b81c511522dac46f80f7144a075c8a4911d03d70be42fe86f483af024c41085770821074e37491008397141c0e49537122a05920cfc2b90dd2067c36341c5861225420cfc1150a0e) (q (ReplayFast.packedGroup 6 0x36e0fe82f50bfe0bd4259814b07d901c608d8071072e0f6403480c5829e031406d407182360a14a0e80f100e20ebc45587db01ba02e406f815918a62f74211846722162b4c1d885ff07d9037e08d80df02930a140a4415f9a1e30720a4d41d027f119c55a40df81e201c408d8285075e22ac3ed80dd0172065c06c8061114e1fb44548861072e04fc06f81490bfe0fac11e814b87620bc20a4cba317ae343c0628c1a81bf046c2b2808f02c60e5c1c885cf01be17fc4c08ba317ae0ea46218849040e1024687893281bf046c94b80de827f046c2b2828501e201c41d788ab0fb6037405c941d027e09dc03883af11561f6c06e80b30cf60ec41f68ab2827f194ca05822d0cde08f209cc0f10cf609da096c01101f5046e0788abc822f00fc5f9815312020b8408b4113827204f43b040fb81e203ec55e4107891e155491b88ab0fb6018446788a5112a1e748a892ff03664db40328079035a1574299814b280d03ee0b480f129722b0407bd115000903c60788479156603ce033816e81e3044c23c80f301e248fc083816901f617fc07b8625156e131c25d802f1d7a4bd4794411381e2069c23c923f020e05a407d85ff01ee11a4089811b005e3cb208dc0f3034e05a407d80330a2a04b408d8004825b11a455a411b9852099c1d9879118b9044e1eb84c1052e099c62640f180b211e491f857f0ae205a407d85ff01e603dc1d087ad006601a401784690b4a111c2d483dd1e5a044c07380f105aa3af48f984c51691044e02a82230e7d041e0b480fb0bfe11e491f802f1e6103ee23c8ab281e72b0423c923f22fe11e415d8d371d7a03ec0798479057634dc2d28f31098e2ada07dc479057634dc7968ab30a122ada07bc4792b3603dc0b48479005e03ea082c0591cc601a207dcf1b0bfe2aca07bc479247d03ce23c8ab302d217fc27b80f307de2184466846921ea196455a40f380662b0a06fc01303c5036e68783ac81a30e2417240c181a206f205ec46715bd01ce68882d3229a00bc02f803d00e600fc04fc11929c101ce01e84d7048201ca031c40308a100de0318239006e12da04bc2d3005901f602f8ece806f00dc374807d0a4901fe43e8276806f08e424f959b006e08e48a54037847202f403f805f012e0e5c017809f0126431c035813b03ca09a41ef851d078600da05ec097072e1ebc8ae81a5047204ec01e823904e2204c3369140813f024c23a947b04820f94791409784720164031918d047203ea048d14b174101fe568801100c600bc03f4087878a09da03fc05f071e01ce049803d1d9e539201ec07d0472506411c813b04da00f42e081e503ce0b4c3c1800b0bce13fc04b8204807b024c8a68073047201fc8cc84510aa6016402f8d1105a61bac8098087007a027c0488111018202f451d40c18302126472c81070ee240c205ec093005e017c08c80bd06962cf412c817f1a9218e462c4091805e017c048836102310246017805f01220d2408c4091812600bc02f80bd0121027e0498451002215dc927957502e5024661d813f075602446a4403d9a22021c03f914d0126017c11c82d30dd6404c039919908a20164017813b013e0adc0f3839f001600f42bd80c102320d241b08ab08183030408c409f8472003c0f3408780fe4534049823905a60164039919908a24e3c5d08dbf0b0901fe11c822e80e710d411c849f04720164017807309fe01fc01687a900be1bac03e81e7059a002c01e4073847245fc218805f010e08ec2199199013e01fc0168119017a3a6c166818900be08e437580592856079c0068073018328ec1a58a2680e7462c0398792813f00444cc809e817b04641078f4e813f004402f82390dd6471c8cc80870866432402c917f047610c409d826d020a50ac15c878303ce14c4007802108ee02943158737102a149c1078e9b073a173c24280df29a619147934097854a379203fc2391f7901f611c80590a9a079201ecc270225007621182768037137c0164005800a05dc00d812d0292097c00e816f034e1e7c01e844500fe00cc3d6831d0e364b54016807d091a123c12984690db614542c782d30e2901f603f8033063a00740b7800500fa006c096817702921e94915407f84ae00f400e816f000a05dc95d811a807b007401e831d0066095c22281d5003a05bc03e81b0807b07540b78005003604b40bb836f1ae9007600d812d04be00f41ed844500fe0c743c8871b003a095c03581d505ba4634ac1827305f208a413a836b0da217f432d824c803b006c096844500fe0c7438d825f0f2200140bb814909164e2496a8253005a025c1cd827309be09d4114836d0cb6027c0ea85070039027e12f82750cb601f40028177005e1ebc1608b7905c617fca0a409780fe0c740028177031e097a03fc01b025a00140bb825f0066004412b849d03aa01b46dc8507005a22a445588df119e06bc114830f09be06141cd90f705c6382c195809f04a501f600d812d000a05dc2ac855f04ae00cc18e403d888a097c01e82570f3a00140bb801b025a395445588cf114a20bc3e1831d0ab2052400881d50a0e01f41cd872306920fcc193823f19dd01f601e825704be00140bb87c3063a1e7400d812d1caa229c3f68559029212748ca802d0022075428388a911be137c114830501e500f6019831d072a097c3c8800502ee0d8400d812d0abe) (ReplayFast.packedGroup 6 0x23bc17c83dd076222bc23490eb2982013200fc001060e00b41cb91f111de01d40918125003e05e404e817d0152259c06681b6803f02140008307005a01d4092839723e223bc17c801f21b2435c034825100be2a4c12282af05e64b1415f81f7084a19e200fc08500020c1c0168075072e47c4477801f05f2056c0348125024624fc0bd813d12ce08940448a930ed6212c21b913e810b0004183802d00ea23bc00f851f010a1694092806903a22cdc20681f707ee3df2042c397015e47c203ac39723e201860008307005a23bc17c811328820b3c35f401f85f20e5c8f888ef223a007c289817328f22a4c2d3401fa23a0a8c99691191a460a741e380a91526078404c8189003e14dc8104051889e000427b8599072e03a491f924100a253040088c9700c2154c03a8009010a0c5c16a92de810b0c440168353007d01d617c937325be348c549878880c300042dc8db105f2029c9b9834127862a92000cab700ea046c00280f101f60004096806102d2155491b88a5112a21d427b8eb51586021451484670fe62ad4246852d0762565203ac11b000a0004096806102d2155491b88ab119e1f6c452889510ea0724142839702c62b0c042893508ce2ad429681b3089a4bfc8a8807526d901860b4811b000a04b400084f701f603c40498397011a2b0c047840b18aa02bc2bc8d931d6a02140308467199e1f5455a89a510ea497420a941308a247748d7408f823604b4561800503920a142b0808f0b4102360968ac302360014046808f91561f6c030c00102360184042408da46e4cf42b08b48810b4b0c5594061823600142338ab50cb22adc2b09381023600140e4812d050a1684452887500c203c40008eb5099e0f542338ab524ba4bfc226852d195a17d444083bc800304b40008ac280e322ac3ed8061119e229444a855d175e042c29c871f0c3617e42fa85ff020e2172000c07100022aea026c0671c890006000804d145101d620c80650189013655b811b050a03c400094ad00e239442cf88a5112a49ec20a87f3000a22ac3ed88751b5a125c0b489352582013455c8ab514ba442c1d883c1156603cc722404da5fe5074226852d0832023c3dd4001815a058c038811b050a03c41cb81690176106c20283d9029e04a4256859b11522294455888710ea22544678085015e035423383290cb2106420b867f135617d40348255011a01d414b80d90ffa01343e9800105b63d2206cc495099101d6201843f080e0b1c7b98f2b218600040118074811b02ec1cb83d9015e03c407d811b050a058c0568169029e01c409484ad0b36229443a889501aa0a5c1ea84670652106445588cf010a3a0c32c89ab0bea095406c922b092a0234026851705b63d3206cc143029a0eb44cc890081ab49e40cb928108ce0ca205dcac300e2046c85f8071157605a408d8285015a046c1cb846701aa02ec55a40d5aa6e229444a88750392058c199934100ca24d455a8953263211342968419018b01d49dc40ad956603c40b1807102360e5c0568291095a3a24a9b85ff00ce22a4455833310c21f6c46780b507de02cc27094fe815b2acc0b1807102360a141cb859b115222ac430888d0fb6233c05681c318c204a44c389890bfe02140e480671852018405994cd066639141f787690cae02d4015912f259a501c3e692b90b0102b608d84a302360a142cd88ab119e1f6c5598163072e02b405981fd07b2403c057833d01e603c40fe85ff023639141d882fb1d563dcc0988f788167019c06c40ad82360a142cd88ab0fb622a44308397015a07f40ac80670e36454406e822d0166065c05c8243047a1054337846507620fac56b8956815b046c142859b1156233c4528895072e17fca7f94cd0cb202b420d8405029e000404287cd10aa3e746f5891d092a0a5a056c5ff299a195432c859b1156233c29c88a910c2019c19983ef032e02d412192cd222e08da042c5f90c6e19f2038c071010a02b40338ab2815b021403880f305e90216038811b01e20e5c04280ad158603141ec818b00d212cc68783ad03fa15e4057846706521964a66820f052e158494a80971ec1031608d8085050a03c4216813e815b2b0c034811b010a02b49a18565072e119c0b18285174a057c9a0819724bd02b60b180c500d10216034846701e20214a56825500e2149c08d8285072e0ebc4528875018a03545148ac302d2291455a92810aca4c64296841521f632b4226883510d62a7c42b80ad25320bac9d340c582360e5c1ec80c503150216038852702360a14078839702c6036c259841b080a07f41ec814f1a1e0eb41b4871d08ce000419487cd075e196498c87b910aa2294a6680850c6e18d465688750bea22cca49845881b7058c0118527050a05a409f81c90cb24ce498c885b195901c608d80db029201a408d828501b650740e48071075e22ac3ed80dd0166037c5a281f5168e391433783b10271037e0b480f104ee036c08d828503920ebc45587db0af2364c034815501ba066c05988a9111a19bc2118d4f251219ec396848d0762391426e8c450792172a06dc07102360a140a7818b00d20e5c1ec81fd080a046c07d80f10126343c1d680db07aa02bc2bc846709660ca41d7865926322294a6681990c6e18d42fa80df081a145c031829702ba15843698eab024210bc78c40df8236017c7958561052d)))) (q (q (ReplayFast.packedGroup 6 0x1bc03280050056032c3ce92c1246e154ca9b84f70b32024c0578a9b016a2084939893c815f00441898a9d267a02bc51240b5815e3c5a037c315061e2a6a032c06900ca00ac05a806f062a03f4016406f80de019489c40b580de01942cc851f027615ec082802f016a060a082c06f284600bc08c813b0af600440b281cd06be03fe05a802c80df01b4034822101fe01bc01682fd03b600bc6e6406f85f201bc09d40ff80da088403480650b3203fc01683150502009a07fc06900da088400881650f5e019401580fd01fe15ec0e6835f005e37348d791e529c103f6008816503be166418981db216220ac456828101964e7c1a240d5805a01be01780b480cb00ac00280b900da0884267813b0472032c08283550a2e035411580fd00021e84083838524ce361441d806f00ca45a442f801125b21f4c0b292bb2761041e17c8301053a076a07ec06d044204141aa80d50456145c09d802b01960044888816503b6459c40b88ad26f24cf407e81ba820b00ac00280b900da0884065806701ba1f6c455806906ee00440b292c31e81035603682210a2e55ec45081a300d200443d7915d062a454a036c02b01961e6407d810509ee0ebc45288b122d2211406a8e350002041c1a2806d005a042c233822a821748ec8b381ed1bb6076a083c00501961e6427b83af11561f6c05c80dd1152237c0ef86cf020e083c377410781961402082c0fb0dd216641418105000a00ac05c879501f6032c7218027114a22ac8b487db01ba082491d810f0455041600280fb0f3200ac06582f9020a08ac0838e43283a22948b488752476459c94f820d03b60ec46c48d2303bd041e07d8194820b03ec002802b01721e5408740fd8fea073207dc5fd0056196c06594cd121a51ba07bc2a1129a06ac19840f382a601a4a5589010ef600ec45c810522fe4cd2078c2730055036e9748058819b0bec79840b5849e00448c6857b04e609143d7915d0342028401580a5016a02de0e68a3514764d1c00240b5814a00ac05b893900060444015805f22fe02d40528553000a02e405b820112722c0c5558a970f221c743a3932b1b4d02de002934502ca4a5c12440b59d36083c119407987720012031c3411b6100ae066801114de01a4066806b14d200443d7802f06ee298c015806714be018c27c80f114ca2de418a82ee80c700ac0338a5f000a01941188069019a01ac5348a630ac248dc45587db114a225443a80db0c6e1e44493813b002208e404980b514c24bfc4a9844d0a5a022c20a807904de1f3442493b911c2058c0c780b714b609149c7858500c6427205ac02b00ce02d2015c231000a01a4066806b14d2298c2b0923711561f6c45488870196004401783771a92454453080f100560be42bd8a21031e296c02f803f02d6132c246846714be15442ff85851e6100ae0348377019a01ac53480cb046200145318561246e22ac3ed915114c203c44cb81971a92022c452882f01fe0c541c38313005a29641498a5b00560434914889e81e34b0c05ac46714bd00ae06680ff00d21c341898a5900d629a40658231000a158491b88ab0fb645445308997016a35244548887104e036c31b86350f2224a46e884cb005612340788a6526e2124424981f281e308c4066802f114248fc52f85ff1e5903a6088802c81b701a4066806b027629a406580db144215eca9e87f5062600b40708a671c9e296a06dc005046201a4066806b14d2032c2b28e6b248a17fc32c80db14bd0386127824501fa2e82066c0cd14d9037ea9e802c81b7119c53040cd819a29a43748c0301ee08c206cc13711c50356374808506a903360668033105103362a680688183477406089590379032e0e48004818b141402840bb88ce1144a148a8e816702e46d38a9a8163196c8b488c9033a26ac58040ad95ce2bb495d8a2e81530d642b38324814f2a7454b92bb144902761a18a4f14a643dc524407788de3a0c03b8079201502666da82451f1609c2047c31f023e0c5a046d2b10af63b1a044c35f0231021e16b802c810b019c02680850a9a021c026803300020cec0028221038e30a42348ade810f0f5491f804d0066021c17c918d007e000403091eb06b22652043c08507aa48fc1698008810b051c026c04d0c020f54042806780ce0012042cd37247e01d6a608f66809b10a40268069027601d42ff83d51a6e48fc0708f6680eb024c0b681c102ea02e403381c901ba1f6c45583210b3a1ea42a987590e52064c2ac92e902cd01361ea8037009a05b41a18273000202c4968404d87aa00dc042808900ea0134139808721d607b42ff938311521ffc0028067042501362ff83d5006e2f241da879d299a4e0c026806718521d9445488a511560ec41998bbb10c222543ed88cf22160bc40cb80b507de02cca7f8415178e174446b82430aaa44ba044c3d5006e0214049826504ee0b6c1398bc9076a4e0c02688a507620222042c08504e614f45804089912a442c17888db05f6105421a882125ae2c62042cbc903920ed203ac5ff010a03ec1398bc9076a1e749c18067185222a45dd87ff00e902163cf838525a2170c41f831919261ffc0338075842a0f12030c05900c2007c0008307005a0be4091812511de01d4292852103a223f4373932d02822e3c25385eb1316032a03ac01f2b36007c69b8001247e47340588489038e) (ReplayFast.packedGroup 6 0x13c02d83c50096135a02dc413003201a4122826d04d6488491a85eb108e2f0c01986bb03b2031c6f481010091013e7ab90070006417c8288da50b9a4fba01cc0190012093c0348245000200e41e284d729c245fc025c37b02d6001451c81cd2a2628b201cc2d700d2091401c81f703c2211c0fc826d04aa00dc5e186bb085e031a01cc1ed03c2439416b8019004e069c1278069048a09540008479052a20fc3ff8211006e012c39c843f00724bb42178e9f09e5012e15485fd1c1100de00c800906f6009412782391eae401c82f843f0c3208cc10f4035867e3824a758aae80630c1c000401981c6006401a8097057207940258019010a0c4c03591dd07d200c40068097057203848bf8473030209dc230815507f900c600c8031006b004404240318032012c006809705720be401b808500d60c4c033803f001e17fc799821707d20b2c3ff8ead1d9a233401892d310d23af2018c273005607bc8078a96801f003c1a1827300c90066006803700620064019801125d2120c1598074803300c400680370096025c15c8ad300324b4c2418091007e0d1c5ce4019801a012c1398019009609cc04b82b900620c6c0f4917f0d8252bc00581130b7500c604b82b903ca013c0088033001a149404b82b9025609140258273012e0ae41c4804f00220c6c01991dd001a016c01a81e90ea2002c05594c11d8a0f44018405b8022061a01ac0110069013e006809715a602fc04b82b9001a0ab200cc06b00322b32025c09705724804025800d012e0ae417c804f07d24774348800100d2016418b80db00ce349403f82770aa616e408b404f8096003404b82f906aa1a441d18ad307d200041a99403107e208c69282c5021a06242a980808097025c34880110002012c033803f06a20d4c51d404b8d220044006809705721652010d0e50591003602f809705720034010804b22fe0fa45d08e59009e1c3408e8bdf21560c6a027c00d012e0ae4025917f00420fa40c08155031230841c48387059622e42d282df0a3e013c13680cf0a8a33c2027d1d908ce040a025c0210712003404b82b923ba104c08e812f0106127a023c3a508a100f609386c28043025c15c9201001a0e640104039927a00cc02d4021801a025c15c80210d22016418b80f3007a00e4047403d80d20b6c6108e5917be4b12010d1dd08ce025c15c800d082601641ad8365063e036c079914f0572169c1fe400d801a025c15c8021093e1c346a884d904e60c6c6fb803323b2147a010c097057200348bf84f705f2000423c869100224b440109321026500861448487065e25445b5400d808e0e1c0068097057200f2007c14506be086a006d1dd012e0ae4023800d07aa003c374806b0022127c0f482730042012c00c805280970064027400fa3ba104c0238389001e003404b82b90636127c0f482450016022c762804a81172dd4218813480a72c0c1af8a34808f45fc000800f0aa60be48ee85b908260ec402c800d008e025c15c83d50d221ba400881e90042014c027c1331fe246f42628510801f025c15c808b070e003c01ed2d304e60302007d1dd0826025c15c93cf01160e2400683d5009e0c4c00881e5047209cc122803d03d2003c86d8093221a042409740938a56006460c404f812e00340458389057247741ea818705724f3c2958fbd047209cc122803d17ea013a045c00d012e0ae4045831f062e1b7407c408b872e0164000800d07aa025c15c82f9063e00449e791dd008e104c1d8803d00a70d4c1a8828d08e236445b4403d800604cc8698f8f173e46f42e685d6801b025c15c800d0116024c01e83890a821c34363877500661d44029809b05d2147c10191d9002a1aa413c409b8e1a0c6a049c54105720d6c034831704d611e413282e703ee06dc3488011069e161429f80c28117025c15c91dd0826485416191dd082645c404b82b90d221c1c097400d812e0ae4006838905960c4c0f4849f001609cca6a80e4801b495c04b800d0e1a11e400082b923ba45fc27b82f909b2026c045847d1552254413d408b88f2000427b808b0125013e60c806d168100f611a826b04da0342006c03d012e0ae49e791dd0826439490a800d0a560c4c13992d3009d00368ee841321ca0b9c8b8888b0bd61a4404b82b908f20f9c0db81e91616003400785b30e62058203fc3d500fe0f72024d221009102be341803e81270d14a568295105a2e32045c8630265020655992ad159901be124834102c900767fb911a803301a401580650cb61e74036809301960014a9780b9258248dc2a9801911a623243ee887b22d24e5c06e88f91b4e022c10691dd003a0c4c05a401d88a20204057401980ca001401580cb0f3a4b0491b8553017254bc32d806d012601bc40b87dd10f64e5c045801d0032114495480ae803301b4032879d0056032c002952f003a2b44960953700d20ddc2cc893d1ede2adc18d9347268a2c2400c8a38803b01a4032800500561e7406592c1246e154c2cc8093002201bc40b87dd272e02e406e808b10f64774228841524ba02ec00e854e81770014015801108ce2b849a380a4816b02ec546406f80ca0014015879d22aa4e3406592c1246e154c05c952f00d2196c036809311f2369c10680dd02761f5443a806f00be477401f874108a2105492e80af00220c4c54e40af817a2b42037c06d00d2)) (q (ReplayFast.packedGroup 6 0xbc003805f00160034004806700320004566801115a60d543c884bd108622b41ba8245049e094499e8a2b020e566c9df8038801b017c0058007001e003405e808d002200bc515808915a50036003800f001a2b4c0198011239a004c078400d80d2003c122805f0016001c006918d01ba00048e691cb0dba03dc55080e10682022c08c807f013100360078245000e0034078801900272b341aa80fb15a1003600091cd05c6472c56680f7001a2a8458980630ac20142007c05f001608e40428067002200fc00980310af601ac078800f000a014c03c879d2a5d004e02f8085048a093c005800700320dd400980e700aa005406181d12b36026404883dd1b5e010c0c44015810a00641ba805f00ce005401f401980160352009c05f00ce00fc0428011048a093c003800106ea0c0400981070186028c00c81ed009e03144a588a90ffe084c2ff806e803309140058105018d005e0e89209152648a200ac00106f20c040088bc3006a026c07b8a95162a484c05492a0802700445e180a7006a03da006c001257628aa005d3ed005e0062003c02f22fe017c0068013000e15ec9979101000e004c0e791ef001a12643b880f10af64cbc8c6824f00d2308407a808126aa007c00581192496309c17b805d0041002e6108c2700f60bdc02e4007800e003400980f10016037401e85c10b8a177c00a87af07950056631837b01ca01b4a38400b802603c4003810100163d2c2e0803c800f017c0068013231a094411c80f1000e093c122806901fe135c04088d1003e007400a851f002e0e3436681bf2316154c218802d07aa00a41bd846f29c205aca448076802f147c35f8d9d0d4a005c08c807d24961d043e584311d3e40c200bc4d707aa00a41bd846f29c205aca448df1097e41ec1068fe8802b0204468801f09ae0ddc2098015071a06fc01380170aa600b600280951a7d005e08c918b0f961b340b8893d002d009e014837b08de009ca70816b00b5005647b8d9d002a00b408c807d24960f1c3a081510f9500760068013000e020446880ff049e03c48c6837704a200741f8843f01a5007626b8015023201f49258741087e1f2a00ac02906f6538455b816b016d001e00980f11d16001c209801501d2004c07880071d16104c00a800d231a02d428f4015801a004c8c6809300c20bdc00a805701fe17a42e086bf003a40c2003c01301e200341288007080603446e686bf071a020421f81a301c5001e00980f1001a463420182f70b7e3a2c0038d7f017e53a449e8b11002d00b600f802d0232492c010c0050f220084105820901b202c4059402d80520dec01394e102d64242010c65b06da393447c873b0b1a035a00fc06504010036128800c802f001451a8a39222a0732009d17f0026091400f8011002e008435980aa8043007c128824f048a004c01b80170042146427b81890aa6004400c800106ea00c401640219cb2308402f801100321dcc2098999043a008200bc013048a007c008803b09ee146400b91a9015500ee01b8013048a007c128801100321dcc05581030d5246a43d680c101f2005c0479469015900de66a8012802f030407c808f296e03ca009c08706ea000403482510032007c122824f00be004400981070186062472c85530092005c27b8479005a046405186dd01020bca016c3d5005200e4a13804e802f017c00c87730102005c164401386ea00041288019003e0914127805f00220f54016803708f200ec00980a10b0a1bf43828046807702bc5e18119007100de1ba800100d20914127805f003e09440088019007602040418017015e2f0c04f402d86ea01a4128801f048a00440128bc30176028406780db1ae20af403a808101910096122805f023200da00fc02d003e0914127825100320094014802d25d20f5423c84b308ce0064000837519aa0a5401c884106a6233c5708165248e2c22016c251004a00c40d38001005a13dc23c804a805b0944012800100320f54122824f00be002466a837500720d440d3805f08260ec42338479052a210c43d8005039a14b45164025804a00b201ec2b90079019612a80648057033401540d984aa036204cc099005503de07b802c811b0ae4046406d84aa01b207dc25501f5041e08a802c820b089c0154103857204ba080c2b903d10286050802c81fb0ae42c440f985720bb2079c2b90511039615c82b081c7098401640e192be00aa06ec2550671036e4b9802a81a30954370802c80ab015401540cf82ae00b2064cbb30059031e01585ed0059030e015897b0059030615c827c817f0954a3b40bd85724ac205dc24b005902e649f802a816b380c01640ab85721b1204dcd0f0055024e12a85e4812324bc016408f85722daa045c9750059020e478802a81030b34016407f819200aa03ac1fb005501a60f0802c80c309540ff4035844600aa012c05f000209140128061006900960128479096613dc000804b80960a52027d08d1605012e9688b01105a0802012c01900d20914012804b05ae0184013800902c60ae41bd804f08de016ea44919e809f093c72c897b03c2488491a8017131651040d4404b85ae0094024c24f23d900961228001004a00d64ca88ef061a00d408c402585ae009200bc413244248d400b804880733d5c011804e804b00e400c800903c2093c034824504aa00041ea837b004a) (q (ReplayFast.packedGroup 4 0x4634039802f0002017c013400189ee002c0008011009a001c06580028003002c27b8001009a0014004802d002a032c87b8467001d001602684f70392001c001c46700650006002805f0016000401084f701be00a4018802d2a6e229441788a9104e1e7400b8019001a15940128517014a000c0388467003e196499c844d283a0aac87d820d26e24adc00e801b002500960168025000e17fc72283b10055000600080ee8067000404e4031800203b2016c001068500a60008a1e804f000437540258002120a011c0011f7900860008058803f0004524401d8002290200cc0011241005e0008922802b00041da40138002290a007c001065900360008a5480170004527400980020ad2003c001148d000e526800180be002c0068009048a093c128800700ce000c008800f15a600042bd80fc8003335402f800900020dd41b383531eae417c803803920a217bc345804106f5000e02f800900ce0d5469b8ad10bfa000c8428f632022004c06e80fb1599004e02f80090046369440387d110a225fc835843f1aaa420a007c06900be002c006800900ce09141278251000e004400c8ad300020dd400780e700aa004c7ab905f200e414c01181dd1b4a0e4c022880703e22144075897f0172414404c80870049004e0338359068228ac00b8aa0801f) (ReplayFast.packedGroup 0 0x1180970042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33499 : (runProg 6 (evenMask 217) (s33499,get4 s33499 0) p33499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h12 h20 h76 h82 h84 h88 h94 h102 h104 h106 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33499 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z7392,(R u1 Z4 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4852 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1854,Z5539,Z1854,Z1854⟩,⟨(R u20 Z2667 20),Z6474,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3703,Z7680,(R u65 Z232 65)⟩,⟨(R u88 Z1223 88),(R (R Z4975 u12 12) u76 76),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5785,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6676,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),(R (R Z5052 u12 12) u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2248,Z6012,Z2248,Z2248⟩,⟨Z3105,Z6827,Z3105,Z3105⟩⟩,⟨⟨(R Z718 u94 94),Z4513,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1629,Z5189,Z1629,Z1629⟩,⟨Z2390,Z6155,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z7057 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7450,Z35⟩,⟨Z1048,(R (R Z4906 u12 12) u76 76),Z1048,Z1048⟩,⟨(R Z1896 u38 38),Z5659,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6515 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3749,(R Z7725 u94 94),(R u102 Z283 102)⟩,⟨Z1262,(R (R Z4992 u12 12) u76 76),Z1262,Z1262⟩,⟨Z2108,(R Z5843 u106 106),Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z6719,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4057 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1447,Z5102,Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6058 u94 94),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),Z6853,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4684,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z5361,Z1712,Z1712⟩,⟨(R Z2478 u40 40),Z6256,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3274 63),Z7115,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,Z7594,(R u1 Z90 1)⟩,⟨Z1096,(R (R Z4939 u12 12) u76 76),Z1096,Z1096⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5709,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2778 u38 38),Z6558,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3814,Z7784,(R u15 Z320 15)⟩,⟨Z1300,(R (R Z5010 u12 12) u76 76),Z1300,Z1300⟩,⟨Z2147,Z5866,Z2147,Z2147⟩,⟨(R u122 (R Z3013 u114 114) 122),Z6767,(R u122 (R Z3013 u114 114) 122),(R u122 (R Z3013 u114 114) 122)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4100 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,Z5136,Z1504,Z1504⟩,⟨Z2338,Z6090,Z2338,Z2338⟩,⟨Z3197,(R Z6921 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1796,(R Z5401 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2531 113),Z6314,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,Z7147,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3654,Z7643,(R u20 Z147 20)⟩,⟨(R Z1154 u24 24),(R (R Z4958 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2009 104),Z5746,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2834 127),Z6608,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3861,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1369,(R (R Z5035 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2214,Z5980,Z2214,Z2214⟩,⟨(R u127 Z3057 127),Z6806,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,Z4300,Z669,Z669⟩,⟨Z1520,Z5156,Z1520,Z1520⟩,⟨Z2360,(R Z6125 u94 94),Z2360,Z2360⟩,⟨(R u63 Z3235 63),Z6978,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u82 Z907 82),Z4789,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1828,Z5486,Z1828,Z1828⟩,⟨(R u113 Z2624 113),Z6416,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,Z7327,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z7424,(R u1 Z18 1)⟩,⟨(R u20 Z978 20),Z4856,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1859,Z5565,Z1859,Z1859⟩,⟨(R Z2694 u114 114),Z6482,(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨Z244,Z3716,(R Z7691 u94 94),Z244⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z4979 u12 12) u76 76),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u104 Z2076 104),(R Z5820 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6684,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3975 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R (R Z5056 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2256,Z6023,Z2256,Z2256⟩,⟨(R u122 Z3111 122),(R Z6833 u94 94),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R Z722 u94 94),Z4535,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u88 Z1650 88),Z5316,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6160,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7071 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,Z7466,(R u1 Z40 1)⟩,⟨Z1057,(R (R Z4910 u12 12) u76 76),Z1057,Z1057⟩,⟨(R u102 Z1906 102),Z5664,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2739 113),(R Z6521 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z290,Z3760,Z7736,Z290⟩,⟨Z1268,(R (R Z4997 u12 12) u76 76),Z1268,Z1268⟩,⟨Z2125,(R Z5848 u106 106),Z2125,Z2125⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6726,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4063 u12 12) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1490,Z5109,Z1490,Z1490⟩,⟨Z2300,Z6064,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6871,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4712,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1735 u38 38),Z5367,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u104 Z2495 104),Z6276,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3294 127),(R Z7120 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z7620,(R u1 Z104 1)⟩,⟨(R u88 Z1106 88),(R (R Z4944 u12 12) u76 76),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5715,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2788,Z6564,Z2788,Z2788⟩⟩,⟨⟨(R u79 Z340 79),Z3826,Z7794,(R u79 Z340 79)⟩,⟨(R u122 Z1318 122),(R (R Z5015 u12 12) u76 76),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R Z2157 u58 58),Z5872,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3018,Z6774,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4116 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,(R Z5141 u106 106),Z1508,Z1508⟩,⟨Z2342,Z6096,Z2342,Z2342⟩,⟨Z3201,Z6936,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4748 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z5413,Z1808,Z1808⟩,⟨(R u113 Z2537 113),Z6334,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z7161,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3661,Z7648,(R Z163 u12 12)⟩,⟨(R u88 Z1159 88),(R (R Z4962 u12 12) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5751,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2847 127),Z6615,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3866,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1376,(R (R (R Z5039 u12 12) u76 76) u106 106),Z1376,Z1376⟩,⟨Z2229,(R Z5985 u94 94),Z2229,Z2229⟩,⟨Z3071,Z6812,Z3071,Z3071⟩⟩,⟨⟨Z684,Z4320,Z684,Z684⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5171,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2369 u38 38),Z6130,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3241 63),(R Z6989 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114),Z4799,(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114)⟩,⟨Z1838,Z5509,Z1838,Z1838⟩,⟨(R u113 Z2635 113),Z6432,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,Z7337,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,Z7431,(R u65 Z23 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4883 u106 106),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1864,Z5587,Z1864,Z1864⟩,⟨(R (R Z2699 u84 84) u114 114),(R Z6495 u94 94),(R (R Z2699 u84 84) u114 114),(R (R Z2699 u84 84) u114 114)⟩⟩,⟨⟨Z261,Z3726,(R Z7695 u94 94),Z261⟩,⟨Z1235,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1235,Z1235⟩,⟨Z2086,Z5832,Z2086,Z2086⟩,⟨(R u88 Z2903 88),Z6695,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z466,Z3992,Z466,Z466⟩,⟨Z1424,Z5077,Z1424,Z1424⟩,⟨(R Z2268 u12 12),Z6038,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3116,(R Z6837 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z728 15),Z4580,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5334,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6234,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),Z7102,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z7486,(R u65 Z63 65)⟩,⟨(R Z1071 u81 81),(R (R Z4915 u12 12) u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5683,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2750,Z6534,Z2750,Z2750⟩⟩,⟨⟨Z294,Z3764,Z7755,Z294⟩,⟨(R Z1283 u81 81),(R (R Z5001 u12 12) u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2134 u106 106),Z5853,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),(R Z6737 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4073 u12 12) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),Z5114,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2317,Z6072,Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6878,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4735 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z5378,Z1765,Z1765⟩,⟨(R u49 Z2509 49),Z6288,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z7128,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R Z7633 u94 94),(R u65 Z118 65)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R Z4949 u12 12) u76 76),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u102 Z1975 102),Z5729,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2801 u114 114),Z6584,(R Z2801 u114 114),(R Z2801 u114 114)⟩⟩,⟨⟨Z349,Z3830,Z349,Z349⟩,⟨(R u82 Z1328 82),(R (R Z5019 u12 12) u76 76),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2191,Z5954,Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6781,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4172,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,Z5146,Z1512,Z1512⟩,⟨Z2347,Z6110,Z2347,Z2347⟩,⟨(R u122 Z3209 122),Z6959,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z788 79),Z4756,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1815,Z5431,Z1815,Z1815⟩,⟨(R u49 Z2547 49),Z6342,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,Z7167,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3668,Z7657,(R (R Z191 u76 76) u84 84)⟩,⟨Z1181,(R (R Z4966 u12 12) u76 76),Z1181,Z1181⟩,⟨(R u104 Z2063 104),(R Z5768 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2855,Z6623,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R (R Z5043 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2238,Z5991,Z2238,Z2238⟩,⟨(R Z3093 u58 58),(R Z6818 u94 94),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z691,(R Z4344 u106 106),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2376 102),Z6136,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3249 127),Z7006,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u20 Z924 20),Z4825,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 Z1845 104),Z5526,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2652,Z6440,Z2652,Z2652⟩,⟨Z3456,(R Z7348 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3543,(R Z7441 u94 94),(R u65 Z28 65)⟩,⟨Z1023,Z4899,Z1023,Z1023⟩,⟨Z1886,Z5648,Z1886,Z1886⟩,⟨(R u49 Z2707 49),(R Z6503 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3739,(R Z7719 u94 94),(R Z272 u38 38)⟩,⟨Z1254,(R (R Z4988 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2095,(R Z5839 u106 106),Z2095,Z2095⟩,⟨(R u49 Z2926 49),Z6704,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4007,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1442 u84 84),Z5086,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2285,Z6050,Z2285,Z2285⟩,⟨(R u63 Z3125 63),Z6844,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4652 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5341,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,Z6246,Z2454,Z2454⟩,⟨(R u63 Z3270 63),Z7109,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3613,Z7574,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1076,(R (R Z4919 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u102 Z1956 102),Z5702,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2768,Z6548,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z308 15),Z3774,Z7761,(R u15 Z308 15)⟩,⟨Z1288,(R (R Z5006 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2140,Z5859,Z2140,Z2140⟩,⟨(R u122 Z2995 122),Z6743,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4084 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,Z5128,Z1499,Z1499⟩,⟨Z2327,Z6083,Z2327,Z2327⟩,⟨Z3177,(R Z6890 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4739 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,Z5393,Z1787,Z1787⟩,⟨(R u49 Z2518 49),(R Z6306 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,Z7134,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R Z7638 u94 94),(R u65 Z129 65)⟩,⟨Z1142,(R (R Z4953 u12 12) u76 76),Z1142,Z1142⟩,⟨(R Z1998 u40 40),(R Z5736 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2814 63),Z6592,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3854,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,(R (R Z5031 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2205,Z5959,Z2205,Z2205⟩,⟨(R u127 Z3049 127),Z6785,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4256,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,Z5152,Z1516,Z1516⟩,⟨Z2352,Z6119,Z2352,Z2352⟩,⟨(R Z3227 u94 94),Z6972,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z810 u76 76),Z4764,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1821,(R Z5457 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2610 49),(R Z6408 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,Z7299,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3684,Z7674,(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R (R Z4971 u12 12) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5772 u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2880 u40 40),Z6664,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5047 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2243,Z5999,Z2243,Z2243⟩,⟨(R Z3097 u58 58),Z6823,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z702,Z4432,Z702,Z702⟩,⟨Z1618,Z5183,Z1618,Z1618⟩,⟨(R u102 Z2383 102),Z6148,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),Z7031,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z961,Z4845,Z961,Z961⟩,⟨(R u104 Z1850 104),Z5532,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u20 Z2660 20),Z6454,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3464,Z7365,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,Z7395,(R u1 Z5 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z4853,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z1855 104),Z5541,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2668,Z6476,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z237 65),Z3704,Z7682,(R u65 Z237 65)⟩,⟨(R u88 Z1224 88),(R (R Z4976 u12 12) u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5817 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6680,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3914,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5053 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2250,Z6015,Z2250,Z2250⟩,⟨(R u122 Z3108 122),(R Z6829 u94 94),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z719,(R Z4525 u106 106),Z719,Z719⟩,⟨(R Z1630 u24 24),Z5190,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u102 Z2394 102),Z6156,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3258 127),Z7058,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7453,(R u1 Z36 1)⟩,⟨Z1051,(R (R Z4907 u12 12) u76 76),Z1051,Z1051⟩,⟨(R u102 Z1899 102),Z5660,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2732 113),(R Z6516 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z287,Z3756,(R Z7727 u94 94),Z287⟩,⟨Z1264,(R (R Z4994 u12 12) u76 76),Z1264,Z1264⟩,⟨Z2109,(R Z5845 u106 106),Z2109,Z2109⟩,⟨(R Z2935 u58 58),(R Z6720 u94 94),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨Z491,(R (R Z4059 u12 12) u76 76),Z491,Z491⟩,⟨Z1452,Z5103,Z1452,Z1452⟩,⟨(R Z2293 u76 76),(R Z6060 u94 94),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3140 63),Z6854,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4688,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1726,Z5363,Z1726,Z1726⟩,⟨(R Z2479 u40 40),Z6260,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3291 127),Z7116,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z7602,(R u1 Z91 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z4940 u12 12) u76 76),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5710 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2779 u38 38),Z6560,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3816,Z7787,(R u79 Z328 79)⟩,⟨(R (R Z1310 u18 18) u58 58),(R (R Z5011 u12 12) u76 76),(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,⟨Z2149,Z5869,Z2149,Z2149⟩,⟨(R u122 (R (R Z3015 u106 106) u114 114) 122),(R Z6768 u94 94),(R u122 (R (R Z3015 u106 106) u114 114) 122),(R u122 (R (R Z3015 u106 106) u114 114) 122)⟩⟩,⟨⟨Z618,(R (R Z4104 u12 12) u76 76),Z618,Z618⟩,⟨Z1505,Z5137,Z1505,Z1505⟩,⟨Z2339,Z6091,Z2339,Z2339⟩,⟨(R Z3198 u58 58),Z6927,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4745 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1797,(R Z5402 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2532 113),Z6318,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7158,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z148,Z3656,Z7644,Z148⟩,⟨Z1155,(R (R (R Z4959 u12 12) u76 76) u106 106),Z1155,Z1155⟩,⟨(R u104 Z2010 104),Z5747,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2837 127),Z6610,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3862,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1370,(R (R (R Z5036 u12 12) u76 76) u106 106),Z1370,Z1370⟩,⟨Z2217,Z5981,Z2217,Z2217⟩,⟨(R u127 Z3061 127),(R Z6807 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,Z4304,Z671,Z671⟩,⟨Z1522,(R Z5165 u106 106),Z1522,Z1522⟩,⟨Z2361,(R Z6126 u94 94),Z2361,Z2361⟩,⟨(R u63 Z3237 63),Z6979,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u84 84),Z4791,(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1832,Z5495,Z1832,Z1832⟩,⟨(R u113 Z2632 113),Z6419,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,Z7328,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z7426,(R u65 Z19 65)⟩,⟨(R u20 Z979 20),Z4857,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z1861 104),Z5573,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6484,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩⟩,⟨⟨Z247,Z3718,(R Z7692 u94 94),Z247⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4980 u12 12) u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u104 Z2081 104),Z5824,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2897 104),Z6690,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z455,(R (R Z3976 u12 12) u76 76),Z455,Z455⟩,⟨(R u20 Z1409 20),Z5074,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2259,Z6030,Z2259,Z2259⟩,⟨(R u122 Z3112 122),(R Z6834 u94 94),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R Z723 u94 94),Z4560,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u88 Z1652 88),Z5328,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6162,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),Z7074,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,Z7474,(R u1 Z42 1)⟩,⟨Z1058,(R (R Z4911 u12 12) u76 76),Z1058,Z1058⟩,⟨(R u102 Z1907 102),Z5668,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2743 113),(R Z6522 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3761,Z7737,(R u102 Z291 102)⟩,⟨Z1277,(R (R Z4998 u12 12) u76 76),Z1277,Z1277⟩,⟨(R Z2130 u106 106),(R Z5849 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6727,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4064 u12 12) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1491,Z5110,Z1491,Z1491⟩,⟨Z2312,Z6067,Z2312,Z2312⟩,⟨(R u127 Z3154 127),Z6874,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1736,Z5368,Z1736,Z1736⟩,⟨(R u104 Z2497 104),Z6279,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3295 127),(R Z7123 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z7623,(R u65 Z115 65)⟩,⟨(R u82 Z1108 82),(R (R (R Z4945 u12 12) u76 76) u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u102 Z1967 102),Z5716,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2793 102),Z6571,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3827,Z7835,(R u79 Z341 79)⟩,⟨(R u82 Z1322 82),(R (R Z5016 u12 12) u76 76),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2159 u58 58),Z5890,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3019 63),Z6775,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4120 u12 12) u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1509,Z5143,Z1509,Z1509⟩,⟨Z2343,Z6106,Z2343,Z2343⟩,⟨(R Z3202 u58 58),Z6938,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4749 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1812,Z5414,Z1812,Z1812⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6335,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3352,Z7163,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3663,Z7649,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z4963 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5761 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2849 127),Z6616,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨Z1381,(R (R (R Z5040 u12 12) u76 76) u106 106),Z1381,Z1381⟩,⟨Z2230,(R Z5986 u94 94),Z2230,Z2230⟩,⟨Z3080,Z6813,Z3080,Z3080⟩⟩,⟨⟨Z688,Z4323,Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5172 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2370 u38 38),Z6131,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3244 63),Z6992,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u114 114),Z4802,(R (R u82 (R Z915 u81 81) 82) u114 114),(R (R u82 (R Z915 u81 81) 82) u114 114)⟩,⟨(R Z1840 u40 40),(R Z5514 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2636 113),Z6434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7338,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,Z7432,(R u65 Z24 65)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R Z4885 u106 106),(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨Z1868,Z5588,Z1868,Z1868⟩,⟨Z2700,(R Z6496 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R Z269 u38 38),Z3729,(R Z7700 u94 94),(R Z269 u38 38)⟩,⟨Z1236,(R (R Z4985 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2087,Z5833,Z2087,Z2087⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6696,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z476,Z3996,Z476,Z476⟩,⟨Z1427,Z5078,Z1427,Z1427⟩,⟨Z2273,Z6040,Z2273,Z2273⟩,⟨Z3117,Z6839,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z730 15),(R Z4624 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5335,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6236,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z7104,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3595,(R Z7567 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1072 u81 81),(R (R Z4916 u12 12) u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5691 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2753,Z6536,Z2753,Z2753⟩⟩,⟨⟨Z300,Z3765,Z7756,Z300⟩,⟨(R Z1285 u81 81),(R (R Z5002 u12 12) u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2135,Z5855,Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6738,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R (R Z4076 u12 12) u76 76),Z512,Z512⟩,⟨(R Z1495 u94 94),Z5115,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2318,Z6079,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6881,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4736 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,Z5379,Z1770,Z1770⟩,⟨(R u49 Z2510 49),Z6298,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),Z7131,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R Z7634 u94 94),(R u65 Z126 65)⟩,⟨(R u82 Z1121 82),(R (R Z4950 u12 12) u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨Z2806,Z6587,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨(R u122 (R u82 Z1329 82) 122),(R (R Z5020 u12 12) u76 76),(R u122 (R u82 Z1329 82) 122),(R u122 (R u82 Z1329 82) 122)⟩,⟨Z2193,Z5955,Z2193,Z2193⟩,⟨(R u63 Z3030 63),(R Z6782 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4173,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,Z5147,Z1513,Z1513⟩,⟨Z2348,Z6111,Z2348,Z2348⟩,⟨(R u122 Z3214 122),Z6965,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z5443,Z1817,Z1817⟩,⟨Z2594,Z6402,Z2594,Z2594⟩,⟨Z3380,Z7170,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3670,Z7658,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1210 88),(R (R Z4967 u12 12) u76 76),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u104 Z2064 104),(R Z5769 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2859,Z6656,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z420 1),Z3877,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,(R (R Z5044 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2240,Z5992,Z2240,Z2240⟩,⟨(R Z3094 u58 58),Z6819,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z693,Z4348,Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5176 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2377,Z6139,Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z7027,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u20 Z925 20),Z4838,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1846,Z5528,Z1846,Z1846⟩,⟨Z2653,Z6442,Z2653,Z2653⟩,⟨Z3458,(R Z7349 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,Z7444,(R u65 Z30 65)⟩,⟨Z1025,Z4900,Z1025,Z1025⟩,⟨(R Z1892 u38 38),Z5653,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2717 49),(R Z6511 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3742,(R Z7720 u94 94),(R Z273 u38 38)⟩,⟨Z1256,(R (R Z4989 u12 12) u76 76),Z1256,Z1256⟩,⟨Z2099,(R Z5840 u106 106),Z2099,Z2099⟩,⟨(R u49 Z2927 49),Z6713,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z482 u12 12),Z4012,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5087,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2289 u106 106),Z6052,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3127 63),Z6845,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4656 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5352,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2475 u40 40),Z6248,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3271 63),Z7112,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z7585 u94 94),(R u65 Z70 65)⟩,⟨Z1084,(R (R Z4920 u12 12) u76 76),Z1084,Z1084⟩,⟨(R u102 Z1958 102),Z5704,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2774 u38 38),Z6552,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7763,(R u15 Z309 15)⟩,⟨Z1289,(R (R Z5007 u12 12) u76 76),Z1289,Z1289⟩,⟨Z2141,Z5863,Z2141,Z2141⟩,⟨(R u122 Z2998 122),Z6744,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4092 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1501,(R Z5131 u106 106),Z1501,Z1501⟩,⟨Z2328,Z6084,Z2328,Z2328⟩,⟨Z3186,Z6896,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4740 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,Z5395,Z1788,Z1788⟩,⟨(R u49 Z2522 49),Z6310,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R Z7639 u94 94),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),(R (R Z4954 u12 12) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2001 u40 40),(R Z5737 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),Z6595,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3858,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1363,(R (R Z5032 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2210,Z5960,Z2210,Z2210⟩,⟨(R u127 Z3050 127),Z6788,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4260,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1517,Z5153,Z1517,Z1517⟩,⟨Z2354,Z6120,Z2354,Z2354⟩,⟨(R u63 Z3232 63),Z6974,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4767,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,Z5461,Z1822,Z1822⟩,⟨(R u113 Z2621 113),Z6410,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,Z7304,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3686,Z7675,(R u1 Z212 1)⟩,⟨(R u88 Z1217 88),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5773 u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2881 u24 24),Z6667,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,(R (R Z5048 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2244,Z6008,Z2244,Z2244⟩,⟨(R u122 Z3099 122),Z6824,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z704,Z4440,Z704,Z704⟩,⟨Z1619,Z5186,Z1619,Z1619⟩,⟨Z2384,Z6150,Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z7034,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z962,Z4848,Z962,Z962⟩,⟨(R u104 Z1851 104),(R Z5535 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2664,Z6456,Z2664,Z2664⟩,⟨Z3465,Z7388,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3522,Z7411,(R u1 Z9 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z4854,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z1856 104),Z5548,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2678,Z6479,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3708,Z7685,(R u65 Z238 65)⟩,⟨(R u88 Z1228 88),(R (R Z4977 u12 12) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z2073 104),(R Z5818 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2886,Z6682,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z449 65),Z3950,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1403 20),(R (R Z5054 u12 12) u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2253,Z6016,Z2253,Z2253⟩,⟨(R u122 Z3109 122),(R Z6830 u94 94),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4527 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1631 u24 24),Z5191,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2397 u106 106),Z6158,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3259 127),Z7063,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7458,(R u1 Z37 1)⟩,⟨Z1052,(R (R Z4908 u12 12) u76 76),Z1052,Z1052⟩,⟨(R u102 Z1900 102),Z5661,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2733 113),(R Z6519 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3758,(R Z7728 u94 94),(R u102 Z288 102)⟩,⟨Z1265,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1265,Z1265⟩,⟨Z2121,(R Z5846 u106 106),Z2121,Z2121⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6721,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z502,(R (R Z4060 u12 12) u76 76),Z502,Z502⟩,⟨Z1470,Z5104,Z1470,Z1470⟩,⟨(R (R Z2294 u76 76) u106 106),Z6062,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),Z6869,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4696,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1733 u38 38),Z5365,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u104 Z2491 104),Z6264,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3292 127),(R Z7118 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,Z7618,(R u1 Z92 1)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z4941 u12 12) u76 76),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5711,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2781,Z6562,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z331 79),Z3817,Z7788,(R u79 Z331 79)⟩,⟨(R (R Z1314 u18 18) u58 58),(R (R Z5013 u12 12) u76 76),(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,⟨Z2151,Z5870,Z2151,Z2151⟩,⟨(R u122 (R (R Z3016 u106 106) u114 114) 122),Z6769,(R u122 (R (R Z3016 u106 106) u114 114) 122),(R u122 (R (R Z3016 u106 106) u114 114) 122)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4108 u12 12) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1506,Z5138,Z1506,Z1506⟩,⟨Z2340,Z6092,Z2340,Z2340⟩,⟨(R Z3199 u58 58),Z6929,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4746 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1799,Z5404,Z1799,Z1799⟩,⟨(R u113 Z2534 113),Z6328,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7159,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3658,Z7646,(R u20 Z153 20)⟩,⟨(R u88 Z1156 88),(R (R Z4960 u12 12) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z6611,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3863,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1371,(R (R (R Z5037 u12 12) u76 76) u106 106),Z1371,Z1371⟩,⟨Z2218,Z5982,Z2218,Z2218⟩,⟨(R u127 Z3062 127),Z6808,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z676,Z4312,Z676,Z676⟩,⟨Z1553,Z5167,Z1553,Z1553⟩,⟨Z2364,(R Z6127 u94 94),Z2364,Z2364⟩,⟨(R u63 Z3238 63),Z6980,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u114 114),Z4795,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u114 114)⟩,⟨Z1833,Z5504,Z1833,Z1833⟩,⟨(R u113 Z2633 113),Z6428,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R Z7332 u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,Z7429,(R u65 Z20 65)⟩,⟨(R u20 Z980 20),Z4858,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z1862 104),Z5577,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2696 u84 84) u114 114),Z6486,(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩⟩,⟨⟨Z249,Z3719,(R Z7693 u94 94),Z249⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4981 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R u88 Z2898 88),Z6691,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,⟨(R u20 Z1412 20),Z5075,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2264 u12 12),Z6031,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u122 Z3113 122),(R Z6835 u94 94),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u15 Z726 15),Z4568,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),Z5329,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6163,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z7077,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z7480,(R u1 Z44 1)⟩,⟨Z1064,(R (R Z4913 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1923,Z5669,Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6524 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3762,Z7738,(R u102 Z292 102)⟩,⟨Z1280,(R (R Z4999 u12 12) u76 76),Z1280,Z1280⟩,⟨(R Z2131 u106 106),(R Z5850 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),Z6728,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4068 u12 12) u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1492,Z5111,Z1492,Z1492⟩,⟨Z2313,Z6068,Z2313,Z2313⟩,⟨(R u127 Z3162 127),Z6875,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4724,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),Z5369,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u104 Z2498 104),Z6280,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3296 127),(R Z7125 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,Z7624,(R u65 Z116 65)⟩,⟨(R u82 Z1109 82),(R (R Z4946 u12 12) u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u102 Z1968 102),(R Z5725 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2795 102),Z6572,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3828,Z7837,(R u79 Z343 79)⟩,⟨(R u122 (R u82 Z1323 82) 122),(R (R Z5017 u12 12) u76 76),(R u122 (R u82 Z1323 82) 122),(R u122 (R u82 Z1323 82) 122)⟩,⟨(R Z2162 u58 58),Z5915,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u63 Z3023 63),Z6776,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4128,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5144,Z1510,Z1510⟩,⟨Z2344,Z6107,Z2344,Z2344⟩,⟨(R Z3203 u58 58),Z6941,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4750 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1813,Z5415,Z1813,Z1813⟩,⟨(R u49 Z2542 49),Z6336,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z7164,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3665,Z7650,(R Z189 u76 76)⟩,⟨(R u88 Z1162 88),(R (R Z4964 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5763,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2850 127),Z6619,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1387,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1387,Z1387⟩,⟨Z2236,(R Z5988 u94 94),Z2236,Z2236⟩,⟨Z3091,Z6814,Z3091,Z3091⟩⟩,⟨⟨Z689,Z4332,Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2372 u38 38),Z6132,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3247 63),Z6996,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z917,Z4814,Z917,Z917⟩,⟨(R Z1843 u40 40),Z5521,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2645,Z6436,Z2645,Z2645⟩,⟨Z3452,Z7341,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7436 u94 94),(R u65 Z25 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4890,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1871,(R Z5601 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2705 49),(R Z6498 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3733,(R Z7702 u94 94),(R Z270 u38 38)⟩,⟨Z1242,(R (R Z4986 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2089,Z5834,Z2089,Z2089⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6702,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z478,Z4000,Z478,Z478⟩,⟨Z1433,Z5083,Z1433,Z1433⟩,⟨Z2274,Z6042,Z2274,Z2274⟩,⟨Z3122,Z6842,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5339,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6242,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7107 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,Z7572,(R u65 Z65 65)⟩,⟨(R Z1074 u81 81),(R (R Z4917 u12 12) u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5694,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2755,Z6538,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z302 15),Z3767,Z7757,(R u15 Z302 15)⟩,⟨(R Z1286 u81 81),(R (R Z5004 u12 12) u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2137,Z5857,Z2137,Z2137⟩,⟨(R u113 Z2958 113),Z6739,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4077 u12 12) u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1496 u94 94),Z5126,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2319,Z6080,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6886,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4737 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,Z5380,Z1782,Z1782⟩,⟨(R u49 Z2511 49),Z6300,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3316,Z7132,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z7635 u94 94),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z4951 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1989,(R Z5733 u106 106),Z1989,Z1989⟩,⟨(R u63 Z2808 63),Z6588,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z354,Z3832,Z354,Z354⟩,⟨(R u122 Z1330 122),(R (R (R Z5029 u12 12) u76 76) u106 106),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2203,Z5956,Z2203,Z2203⟩,⟨(R u63 Z3037 63),Z6783,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4176,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,Z5149,Z1514,Z1514⟩,⟨Z2349,Z6112,Z2349,Z2349⟩,⟨(R u122 Z3215 122),Z6966,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z793 79),Z4758,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1818,Z5444,Z1818,Z1818⟩,⟨(R u49 Z2597 49),Z6404,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,Z7295,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3680,Z7662,(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1211 88),(R (R Z4968 u12 12) u76 76),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u104 Z2065 104),(R Z5770 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2860,Z6659,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z423 1),Z3878,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1392,(R (R Z5045 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2241,Z5994,Z2241,Z2241⟩,⟨(R Z3095 u58 58),Z6820,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z694,Z4360,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5177 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2378,Z6140,Z2378,Z2378⟩,⟨(R u127 Z3251 127),Z7028,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u20 Z926 20),Z4839,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1847,Z5529,Z1847,Z1847⟩,⟨(R u20 Z2654 20),(R Z6450 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3460,(R Z7350 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3557,Z7445,(R u65 Z32 65)⟩,⟨Z1044,Z4901,Z1044,Z1044⟩,⟨(R Z1893 u38 38),Z5655,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6512 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z281,Z3745,(R Z7723 u94 94),Z281⟩,⟨Z1257,(R (R Z4990 u12 12) u76 76),Z1257,Z1257⟩,⟨Z2105,(R Z5841 u106 106),Z2105,Z2105⟩,⟨(R u49 Z2929 49),Z6715,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4036,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5088,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6054,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),Z6846,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4660 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5353,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2476 u40 40),(R Z6250 u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3272 63),Z7113,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3615,Z7588,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1085,(R (R Z4937 u12 12) u76 76),Z1085,Z1085⟩,⟨(R u102 Z1960 102),Z5706,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2776 u38 38),Z6555,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3810,Z7766,(R u15 Z315 15)⟩,⟨Z1291,(R (R Z5008 u12 12) u76 76),Z1291,Z1291⟩,⟨Z2143,Z5864,Z2143,Z2143⟩,⟨(R u122 Z3004 122),Z6745,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4093 u12 12) u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1502,Z5134,Z1502,Z1502⟩,⟨Z2329,Z6087,Z2329,Z2329⟩,⟨Z3191,Z6917,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4741 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,(R Z5399 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6311,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z7141,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3649,(R Z7640 u94 94),Z139⟩,⟨(R Z1151 u24 24),(R (R Z4955 u12 12) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2002 u40 40),Z5742,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),Z6596,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3859,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,(R (R Z5033 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2211,Z5968,Z2211,Z2211⟩,⟨(R u127 Z3051 127),Z6790,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4276,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1518,Z5154,Z1518,Z1518⟩,⟨Z2355,Z6122,Z2355,Z2355⟩,⟨(R u63 Z3233 63),Z6976,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4785,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1826,Z5463,Z1826,Z1826⟩,⟨(R u113 Z2622 113),Z6412,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z7321 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3688,Z7678,(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R (R Z4973 u12 12) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5779,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6668,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1396 20),(R (R Z5050 u12 12) u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2245,Z6010,Z2245,Z2245⟩,⟨(R u122 Z3100 122),Z6825,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z708,(R Z4444 u106 106),Z708,Z708⟩,⟨(R Z1627 u24 24),Z5187,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u102 Z2388 102),Z6151,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3255 127),Z7055,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z963,Z4849,Z963,Z963⟩,⟨Z1852,Z5536,Z1852,Z1852⟩,⟨(R u20 Z2665 20),Z6460,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3467,Z7389,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R Z7423 u94 94),(R u1 Z12 1)⟩,⟨(R Z969 u81 81),Z4855,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z1857 104),Z5550,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2681,Z6480,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R Z7688 u94 94),(R u65 Z239 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z4978 u12 12) u76 76),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u104 Z2074 104),(R Z5819 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u88 Z2892 88),Z6683,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3973 u12 12) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1405 20),(R (R Z5055 u12 12) u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2254,Z6018,Z2254,Z2254⟩,⟨(R u122 Z3110 122),(R Z6831 u94 94),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R Z721 u94 94),Z4533,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u88 Z1649 88),Z5192,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2401,Z6159,Z2401,Z2401⟩,⟨(R u127 Z3260 127),Z7070,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7465,(R u1 Z39 1)⟩,⟨Z1053,(R (R Z4909 u12 12) u76 76),Z1053,Z1053⟩,⟨(R u102 Z1905 102),Z5662,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2738 113),(R Z6520 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3759,(R Z7730 u94 94),(R u102 Z289 102)⟩,⟨Z1267,(R (R Z4996 u12 12) u76 76),Z1267,Z1267⟩,⟨Z2122,(R Z5847 u106 106),Z2122,Z2122⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6722,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4061 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1471,Z5105,Z1471,Z1471⟩,⟨Z2295,Z6063,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6870,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4700,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1734 u38 38),(R Z5366 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2493,Z6272,Z2493,Z2493⟩,⟨(R u127 Z3293 127),(R Z7119 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z7619,(R u1 Z103 1)⟩,⟨(R u88 Z1105 88),(R (R Z4942 u12 12) u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5714,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2787 102),Z6563,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,Z7791,(R u79 Z335 79)⟩,⟨(R u82 Z1316 82),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2154,Z5871,Z2154,Z2154⟩,⟨(R u122 (R (R Z3017 u106 106) u114 114) 122),Z6770,(R u122 (R (R Z3017 u106 106) u114 114) 122),(R u122 (R (R Z3017 u106 106) u114 114) 122)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4112 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,Z5140,Z1507,Z1507⟩,⟨Z2341,Z6095,Z2341,Z2341⟩,⟨(R Z3200 u58 58),Z6934,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4747 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,Z5410,Z1800,Z1800⟩,⟨(R u113 Z2535 113),Z6330,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z7160,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3660,Z7647,(R u20 Z160 20)⟩,⟨(R u88 Z1158 88),(R (R Z4961 u12 12) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5750,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2846 127),Z6612,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3864,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1375,(R (R (R Z5038 u12 12) u76 76) u106 106),Z1375,Z1375⟩,⟨Z2219,Z5984,Z2219,Z2219⟩,⟨(R u127 Z3063 127),Z6809,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z682,Z4316,Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2367,(R Z6128 u94 94),Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z6987 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u114 114),Z4797,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u114 114),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u114 114)⟩,⟨Z1834,Z5506,Z1834,Z1834⟩,⟨(R u113 Z2634 113),Z6430,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,Z7333,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7430,(R u65 Z21 65)⟩,⟨(R u20 Z990 20),(R Z4861 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z1863 104),Z5583,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2697 u84 84) u114 114),(R Z6494 u94 94),(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩⟩,⟨⟨Z258,Z3722,(R Z7694 u94 94),Z258⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z4983 u12 12) u76 76),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2084,Z5829,Z2084,Z2084⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6692,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z465,Z3988,Z465,Z465⟩,⟨Z1421,Z5076,Z1421,Z1421⟩,⟨(R Z2265 u12 12),Z6032,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3114,(R Z6836 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z727 15),Z4576,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R Z5333 u106 106),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6164,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z7095,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z7481,(R u65 Z62 65)⟩,⟨(R Z1070 u81 81),(R (R (R Z4914 u12 12) u76 76) u106 106),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5671,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2745 113),(R Z6526 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3763,Z7739,(R u102 Z293 102)⟩,⟨(R Z1282 u81 81),(R (R Z5000 u12 12) u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2133 u106 106),(R Z5852 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),Z6736,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4072 u12 12) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1493,Z5112,Z1493,Z1493⟩,⟨Z2316,Z6071,Z2316,Z2316⟩,⟨(R u127 Z3163 127),Z6876,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4733 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5371,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2503,Z6286,Z2503,Z2503⟩,⟨(R u127 Z3297 127),(R Z7126 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,Z7627,(R u65 Z117 65)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R Z4948 u12 12) u76 76),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u102 Z1969 102),Z5727,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2799 102),Z6580,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,Z7846,(R u79 Z346 79)⟩,⟨(R u122 Z1324 122),(R (R Z5018 u12 12) u76 76),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2189,Z5918,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6777,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4164 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1511,Z5145,Z1511,Z1511⟩,⟨Z2345,Z6108,Z2345,Z2345⟩,⟨(R u122 Z3208 122),Z6943,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z787 79),Z4754,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨(R u49 Z2544 49),Z6338,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3666,Z7655,(R Z190 u84 84)⟩,⟨(R u88 Z1165 88),(R (R Z4965 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2062 104),Z5764,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2852 127),Z6620,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R (R Z5042 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R Z3092 u58 58),Z6815,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z690,Z4340,Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5174 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2374 u38 38),Z6135,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3248 127),Z6998,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u20 Z922 20),Z4815,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1844 u40 40),Z5522,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2647,Z6438,Z2647,Z2647⟩,⟨Z3455,(R Z7343 u94 94),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,(R Z7439 u94 94),(R u65 Z27 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z4894,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1885,Z5613,Z1885,Z1885⟩,⟨(R u49 Z2706 49),(R Z6500 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3735,(R Z7709 u94 94),(R Z271 u38 38)⟩,⟨Z1248,(R (R Z4987 u12 12) u76 76),Z1248,Z1248⟩,⟨Z2090,(R Z5838 u106 106),Z2090,Z2090⟩,⟨Z2912,Z6703,Z2912,Z2912⟩⟩,⟨⟨(R Z480 u12 12),Z4005,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5084,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2276,Z6044,Z2276,Z2276⟩,⟨Z3124,Z6843,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z732 15),Z4640,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5340,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6244,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z7108,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3604,Z7573,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1075 u81 81),(R (R Z4918 u12 12) u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z1955 102),Z5701,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2764,Z6539,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z305 15),Z3773,Z7760,(R u15 Z305 15)⟩,⟨(R Z1287 u81 81),(R (R (R Z5005 u12 12) u76 76) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2138,Z5858,Z2138,Z2138⟩,⟨(R u122 Z2992 122),Z6742,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4080 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),Z5127,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2326,Z6082,Z2326,Z2326⟩,⟨Z3175,Z6889,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4738 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1786,Z5381,Z1786,Z1786⟩,⟨(R u49 Z2513 49),Z6302,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R Z7637 u94 94),(R u65 Z128 65)⟩,⟨Z1141,(R (R Z4952 u12 12) u76 76),Z1141,Z1141⟩,⟨Z1990,(R Z5734 u106 106),Z1990,Z1990⟩,⟨(R u63 Z2811 63),Z6590,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z364,Z3841,Z364,Z364⟩,⟨(R u122 (R u82 Z1334 82) 122),(R (R Z5030 u12 12) u76 76),(R u122 (R u82 Z1334 82) 122),(R u122 (R u82 Z1334 82) 122)⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z6784,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4184,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1515,(R Z5150 u106 106),Z1515,Z1515⟩,⟨Z2351,Z6118,Z2351,Z2351⟩,⟨(R u122 Z3220 122),(R Z6971 u94 94),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4761 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1820,Z5454,Z1820,Z1820⟩,⟨(R u49 Z2598 49),(R Z6406 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R Z7296 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3683,Z7673,(R u1 Z200 1)⟩,⟨(R u88 Z1212 88),(R (R Z4969 u12 12) u76 76),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u104 Z2066 104),(R Z5771 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2870,Z6660,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R (R Z5046 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2242,Z5996,Z2242,Z2242⟩,⟨Z3096,Z6821,Z3096,Z3096⟩⟩,⟨⟨Z695,Z4384,Z695,Z695⟩,⟨Z1606,Z5179,Z1606,Z1606⟩,⟨(R u102 Z2382 102),Z6147,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),Z7029,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z960,(R Z4842 u106 106),Z960,Z960⟩,⟨(R u104 Z1849 104),Z5531,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2658,(R Z6452 u94 94),Z2658,Z2658⟩,⟨Z3462,(R Z7351 u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3559,Z7447,(R (R u65 Z34 65) u81 81)⟩,⟨Z1046,(R (R Z4905 u12 12) u76 76),Z1046,Z1046⟩,⟨(R Z1894 u38 38),(R Z5656 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),(R Z6514 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3746,(R Z7724 u94 94),(R u102 Z282 102)⟩,⟨Z1260,(R (R Z4991 u12 12) u76 76),Z1260,Z1260⟩,⟨Z2107,(R Z5842 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2930 49),Z6716,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z484,(R (R Z4052 u12 12) u76 76),Z484,Z484⟩,⟨(R (R Z1446 u76 76) u84 84),Z5090,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6056,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3136 63),Z6851,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4664 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5359,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2477,(R Z6252 u94 94),Z2477,Z2477⟩,⟨(R u63 Z3273 63),Z7114,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7591,Z88⟩,⟨Z1086,(R (R Z4938 u12 12) u76 76),Z1086,Z1086⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5707,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2777 u38 38),Z6556,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3813,Z7783,(R u15 Z318 15)⟩,⟨Z1294,(R (R Z5009 u12 12) u76 76),Z1294,Z1294⟩,⟨Z2145,Z5865,Z2145,Z2145⟩,⟨(R u122 (R (R Z3012 u106 106) u114 114) 122),Z6764,(R u122 (R (R Z3012 u106 106) u114 114) 122),(R u122 (R (R Z3012 u106 106) u114 114) 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4096 u12 12) u76 76) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,Z5135,Z1503,Z1503⟩,⟨Z2331,Z6088,Z2331,Z2331⟩,⟨Z3192,Z6920,Z3192,Z3192⟩⟩,⟨⟨Z758,(R (R Z4743 u12 12) u76 76),Z758,Z758⟩,⟨Z1791,(R Z5400 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2530 113),Z6312,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,Z7142,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7641 u94 94),Z141⟩,⟨(R Z1153 u24 24),(R (R Z4956 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2004 104),Z5744,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),Z6607,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3860,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,(R (R Z5034 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2212,Z5970,Z2212,Z2212⟩,⟨(R u127 Z3056 127),Z6791,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4284,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,Z5155,Z1519,Z1519⟩,⟨Z2358,Z6124,Z2358,Z2358⟩,⟨(R u63 Z3234 63),Z6977,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4788,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1827,Z5469,Z1827,Z1827⟩,⟨(R u113 Z2623 113),Z6414,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,Z7326,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3697,Z7679,(R u65 Z226 65)⟩,⟨(R u88 Z1222 88),(R (R Z4974 u12 12) u76 76),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5783,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6675,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,(R (R Z5051 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2247,Z6011,Z2247,Z2247⟩,⟨(R u122 Z3101 122),Z6826,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z710,Z4460,Z710,Z710⟩,⟨(R Z1628 u24 24),Z5188,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u102 Z2389 102),Z6152,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3256 127),Z7056,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4851,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1853,Z5538,Z1853,Z1853⟩,⟨(R u20 Z2666 20),Z6472,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3510,Z7390,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33499 ok33499)

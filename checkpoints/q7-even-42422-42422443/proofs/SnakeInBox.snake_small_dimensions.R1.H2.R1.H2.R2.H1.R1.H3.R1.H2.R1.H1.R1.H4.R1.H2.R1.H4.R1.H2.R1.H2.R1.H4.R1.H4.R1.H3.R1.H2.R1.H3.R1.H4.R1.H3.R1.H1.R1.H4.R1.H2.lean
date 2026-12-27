import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s39285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 972885277557686280) (lf 57349)) (node (lf 1826971) (lf 123156241842240) (lf 8560172056890246201400) (lf 1826971)) (node (lf 129207314800843) (lf 109963377180726) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425608) (lf 860285396503117862) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5033517067) (lf 3342661) (lf 7969885229540465754124) (lf 5033517067)) (node (lf 7717969971) (lf 963853888912556048) (lf 8707836089169320017990) (lf 7717969971)) (node (lf 8929206034056095482002) (lf 1135043453861691456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1099000916571226162) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946329107) (lf 3309933) (lf 8560181044298291658772) (lf 1946329107)) (node (lf 12416639129) (lf 819738699360550936) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 1135030259722092640) (lf 121510733439131) (lf 121510733439131)) (node (lf 136904835801273) (lf 945864779774967878) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3959644179) (lf 83567380529176) (lf 7969876238833885413418) (lf 3959644179)) (node (lf 1459221259681833026) (lf 1008892084880932892) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1892581) (lf 860288693293219852) (lf 1892581) (lf 1892581)) (node (lf 909407) (lf 828739301008310280) (lf 909407) (lf 909407)))) (node (node (node (lf 1204363) (lf 3195173) (lf 1044953867785797640) (lf 1204363)) (node (lf 6510092321) (lf 981897979403911246) (lf 9003056044246666379320) (lf 6510092321)) (node (lf 1810573) (lf 12482773050) (lf 1810573) (lf 1810573)) (node (lf 15772246187) (lf 1004421475300212774) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094371930122) (lf 3490127) (lf 7748380189865518874644) (lf 1206980094371930122)) (node (lf 7852204083) (lf 12214255632) (lf 9003056061838852423768) (lf 7852204083)) (node (lf 9076798002144061571270) (lf 8265123239698251857992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136355885498596) (lf 1044936275599810616) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5838675991) (lf 3424633) (lf 9003074038853966594068) (lf 5838675991)) (node (lf 138001394393243) (lf 1116976278525181976) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567305453124927516) (lf 76972189384712) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237069837) (lf 819744752848519196) (lf 7305739413381651562546) (lf 51129237069837)) (node (lf 98531217821732469624815622) (lf 138548935098396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 860261) (lf 1004421473555382284) (lf 860261) (lf 860261)) (node (lf 1827007) (lf 909808493555515400) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 7969660049559096819724) (lf 13221601413)) (node (lf 1035927981061849222) (lf 16644333688) (lf 9002920938456868274236) (lf 1035927981061849222)) (node (lf 16040714443) (lf 9298167921729048674362) (lf 16040714443) (lf 16040714443)) (node (lf 2072813) (lf 909820589593149482) (lf 2072813) (lf 2072813))) (node (node (lf 5301723143) (lf 3359067) (lf 7453286327881157722132) (lf 5301723143)) (node (lf 31339772796967) (lf 1117002666804314128) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900407449987498056) (lf 8265123242996786741326) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 1004423675799896124) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 3473791) (lf 9002857875967457067046) (lf 48929945346069)) (node (lf 4362575901) (lf 123155503644696) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 103360468844552) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 1044950569250971730) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682645) (lf 548910) (lf 7969876243231931924530) (lf 121506840682645)) (node (lf 40136939708425) (lf 524334) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 801722103908155412) (lf 7986815079) (lf 7986815079)) (node (lf 141304157634784) (lf 1098971775351734280) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 8560090967907697573900) (lf 13356032135)) (node (lf 1400973) (lf 123158389456992) (lf 7969939303522319876164) (lf 1400973)) (node (lf 50033618214931) (lf 1135020364117164096) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 891817741525762098) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 3162467) (lf 7453331363877431509012) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1135043453861691408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570648) (lf 136354475212896) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643491687329514818043960) (lf 1004421477313478724) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 119307280507029) (lf 100066497314832) (lf 9003056034351061729318) (lf 119307280507029)) (node (lf 1564855) (lf 837755296490569756) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450662432) (lf 120952655151112) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139104664395965) (lf 1044956066809110620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778273) (lf 1135007172595253302) (lf 9002983983354093436978) (lf 778273)) (node (lf 128107668906181) (lf 15033172014) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1004418175557320724) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 972878680487821320) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3522841) (lf 1098986069003108360) (lf 155655)) (node (lf 1564815) (lf 136352529055808) (lf 8560181064089500958776) (lf 1564815)) (node (lf 1941707) (lf 9298059833138968330294) (lf 1941707) (lf 1941707)) (node (lf 7315742763) (lf 860290894061338662) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3260743) (lf 8117540246923703418892) (lf 13624254603)) (node (lf 63225878437907) (lf 1134990677302771728) (lf 9003002008747719229510) (lf 63225878437907)) (node (lf 48934106587159) (lf 8265069196502723313736) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 1004410481391730744) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 3408241) (lf 8560199058696801173524) (lf 86321931657363)) (node (lf 136351858475160) (lf 8264961083723387158552) (lf 136351858475160) (lf 136351858475160)) (node (lf 138003407790235) (lf 122605479125012) (lf 138003407790235) (lf 138003407790235)) (node (lf 9187586568371679461560) (lf 990900782491205702) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361555) (lf 927848735823216664) (lf 7453376411968333201450) (lf 10537361555)) (node (lf 1459221259480481796) (lf 109961632350236) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876131) (lf 1004406080392364044) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 972854491231649800) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1062970465587003400) (lf 1089541)) (node (lf 123156108116120) (lf 1117005970372755534) (lf 7969876248729490063420) (lf 123156108116120)) (node (lf 15906414733) (lf 1116994970222854202) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930661) (lf 1062954526560845862) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537246859) (lf 3227987) (lf 8707610881700160389140) (lf 10537246859)) (node (lf 7852154901) (lf 113254932676624) (lf 9003074085033454960744) (lf 7852154901)) (node (lf 9076798001593970114710) (lf 9298167929425630068808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 1099000916973879352) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893331) (lf 3187075) (lf 7231925408891845099558) (lf 10268893331)) (node (lf 7010609527555859234970) (lf 7896107267041817853976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305051) (lf 122605478772744) (lf 15101305051) (lf 15101305051)) (node (lf 16846315739) (lf 990902975072010314) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 927831143905607708) (lf 8707691962986127622194) (lf 51131384569877)) (node (lf 127008023060679) (lf 1008892085954936860) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 1044912086343999500) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 1044916484389896200) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 9002677717688710758412) (lf 1006706695)) (node (lf 1908921) (lf 981902377450422358) (lf 8707854098070271393852) (lf 1908921)) (node (lf 16040714383) (lf 13422362688) (lf 16040714383) (lf 16040714383)) (node (lf 7584210991) (lf 1044940128319766570) (lf 7584210991) (lf 7584210991))) (node (node (lf 113259295359110) (lf 3244381) (lf 8560090972305744085012) (lf 113259295359110)) (node (lf 93694038668630720082395158) (lf 14362001424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509769) (lf 1135020364117442638) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 1098983325056270396) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 89620667195420) (lf 8117450189224807006246) (lf 31337759285257)) (node (lf 11658900736126696767516) (lf 8265105198911463276568) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1843423) (lf 122608700391432) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658288700) (lf 1099000918718709842) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572181645) (lf 136352529055790) (lf 7969885250431186681906) (lf 121506572181645)) (node (lf 57730333745221) (lf 136347495432238) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 860290892853379092) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 891810587452260360) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 3375425) (lf 7969822179145682452492) (lf 40133852274697)) (node (lf 1548429) (lf 136350381572208) (lf 8560262135479863541828) (lf 1548429)) (node (lf 12470404365078690807826) (lf 917568) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896979) (lf 1004413779524010034) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570453523) (lf 3342691) (lf 8560136008302017871892) (lf 5570453523)) (node (lf 1515577) (lf 85772107743256) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 138555109113976) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 1044942878508122180) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119309428007061) (lf 1335312) (lf 7231925411090868355114) (lf 119309428007061)) (node (lf 11806492703664705601568) (lf 819740898383806492) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 17248821465) (lf 127558314950664) (lf 17248821465) (lf 17248821465)) (node (lf 9445872513900345000124) (lf 1098999268176199772) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 188431) (lf 13087752250) (lf 9003056040948131495986) (lf 188431)) (node (lf 58829979639883) (lf 117655261069358) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738633) (lf 990896931314827284) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244301) (lf 1098979471933243400) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 1044943972181000200) (lf 1106053)) (node (lf 2214830097) (lf 13423370312) (lf 9002920936257845018680) (lf 2214830097)) (node (lf 13624713357) (lf 12214730806) (lf 13624713357) (lf 13624713357)) (node (lf 109412288176133265261412394) (lf 1004410480183771174) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624369291) (lf 3195211) (lf 9003001976861882023948) (lf 13624369291)) (node (lf 133603213598867) (lf 10469212176) (lf 8560262138778398425162) (lf 133603213598867)) (node (lf 47834326425623) (lf 123158724870216) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131109) (lf 1004413779926663224) (lf 8121131109) (lf 8121131109))) (node (node (lf 85772108734610) (lf 3506545) (lf 8560262109091584475156) (lf 85772108734610)) (node (lf 67623924949035) (lf 102264782405656) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 107764958093380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 1044943972181205062) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 981891931351760920) (lf 8707773023381373927466) (lf 12550627475)) (node (lf 1026930679425286276) (lf 9298059818845317169180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 891817738975625228) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 1098955282677071880) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 1099008059235991560) (lf 4630585349)) (node (lf 19596607492) (lf 14631067738) (lf 9002893916859104002108) (lf 19596607492)) (node (lf 61028197556295) (lf 9298059835337991585850) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441399517284) (lf 1099000915765919782) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155205) (lf 3424599) (lf 7969759133148945661972) (lf 1155205)) (node (lf 466965) (lf 123151745286160) (lf 466965) (lf 466965)) (node (lf 53332287348761) (lf 117661569302606) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986896951) (lf 891817742196850748) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 3416479) (lf 8560090982201348735014) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 9298059816646293913624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 93464864047112) (lf 14832853149) (lf 14832853149)) (node (lf 16846119099) (lf 1044957722653294666) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 981874339434151964) (lf 7453331380370105925682) (lf 85837127663781805736280076)) (node (lf 8486466157489772093634) (lf 9298275991627431346204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443580645) (lf 1098955282677751820) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 882796790993436680) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 9002758782482003574796) (lf 4764852231)) (node (lf 58827831894059) (lf 1135024764781297750) (lf 9003074060844199149628) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 109958679560256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 1062972119015325738) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224988445433233416) (lf 3318163) (lf 7231952420594004721684) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 16643981328) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441666201) (lf 14362214486) (lf 119311441666201) (lf 119311441666201)) (node (lf 66528306077785) (lf 891820484734795844) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846089) (lf 113260637044803) (lf 7969885243834116915238) (lf 48932092846089)) (node (lf 16980091037) (lf 8265123213309972791320) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 111063492804616) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 1044953867785855064) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117288054694580748428) (lf 12215148598) (lf 7969903264829696196658) (lf 8117288054694580748428)) (node (lf 13490512069) (lf 1117002666804314158) (lf 13490512069) (lf 13490512069)) (node (lf 15638257863) (lf 1004410478975811604) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 990889780730806280) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 3506497) (lf 8560136003903971360780) (lf 1138699)) (node (lf 61026049810471) (lf 1135043458626453624) (lf 9003002007648207601732) (lf 61026049810471)) (node (lf 133605361377491) (lf 117655261069376) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1004421476105519154) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 3260777) (lf 7748515297854340235284) (lf 14161191059)) (node (lf 35737953558553) (lf 83567179055128) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978123) (lf 9150593984532266614870) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283625) (lf 1062957271447494724) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7969822190145161576596) (lf 119859854393360) (lf 7231952432688632627242) (lf 7969822190145161576596)) (node (lf 581699) (lf 7379535384781250838556) (lf 581699) (lf 581699)) (node (lf 876645) (lf 134155384815624) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 1062977062656868447) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 109962102112320) (lf 7969840217733447778360) (lf 1319067)) (node (lf 12175328513094792527882) (lf 138546787516462) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196226605860044872) (lf 1044916484390510612) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440913) (lf 972880879511109640) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1098989367538040840) (lf 1597573)) (node (lf 4362346521) (lf 1117002669690388552) (lf 8707836081472738623544) (lf 4362346521)) (node (lf 1810629) (lf 8265123229802647207990) (lf 1810629) (lf 1810629)) (node (lf 16040943819) (lf 909818390569893926) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3342667) (lf 6567788569145960087572) (lf 15944059559947)) (node (lf 1089973376418857106) (lf 376848) (lf 8560280160873489334360) (lf 1089973376418857106)) (node (lf 135804250415303) (lf 8265105225299742343240) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028069) (lf 972878680957845560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 3277173) (lf 8707854076080038838292) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 963853888912883736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 122610042732607) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255332411) (lf 1062972120894373958) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698373275) (lf 1116982327987077144) (lf 9003001993354556440618) (lf 14698373275)) (node (lf 47834057990151) (lf 119857237147676) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 1004413776973873164) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 828743699054886920) (lf 2023647) (lf 2023647)))) (node (node (node (lf 172037) (lf 3244331) (lf 6936642381429482881036) (lf 172037)) (node (lf 1324114368627269638) (lf 15033983072) (lf 8560181066288524214332) (lf 1324114368627269638)) (node (lf 12322920488879339945998) (lf 123157785346106) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941739) (lf 882810541734133802) (lf 1941739) (lf 1941739))) (node (node (lf 1140973575) (lf 3178841) (lf 6789203541226405904404) (lf 1140973575)) (node (lf 7852236821) (lf 927851479636181008) (lf 7852236821) (lf 7852236821)) (node (lf 66526963769417) (lf 136353267253326) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 1004418178241675324) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 3359103) (lf 9002839861568947552294) (lf 14429905047)) (node (lf 68723839311931) (lf 8265069170114444247064) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 122607492284424) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019293) (lf 1098989367538212938) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506572230797) (lf 1116999920441557020) (lf 8560136024794692288562) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 1116992771199516718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 1004393986301149204) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 891806189405683720) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 7231925394598193938444) (lf 11208351879)) (node (lf 15772115115) (lf 1117012565295038554) (lf 8707755023276515573828) (lf 15772115115)) (node (lf 1843401) (lf 963883575726948416) (lf 1843401) (lf 1843401)) (node (lf 62129856946281) (lf 1004406082942500914) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 3473761) (lf 8707691946493453205524) (lf 1204243)) (node (lf 100617327796375) (lf 1135024762163740688) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930329) (lf 14630649946) (lf 136904298930329) (lf 136904298930329)) (node (lf 66527500640313) (lf 1004413780731969604) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252196339615170568) (lf 136350381572163) (lf 9002920926362240368678) (lf 84628054252196339615170568)) (node (lf 516155) (lf 9150593950447406153752) (lf 516155) (lf 516155)) (node (lf 12987084341976450695256) (lf 122609640030216) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224719037) (lf 1062972122102333528) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615890572) (lf 981891933365026870) (lf 9002956961756329164850) (lf 8117414157133615890572)) (node (lf 15638012103) (lf 1117005965339246638) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 909808494965243924) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 846777889042399240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885804043) (lf 3195205) (lf 7969876222341210996748) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 83567178874896) (lf 7969903275824812474438) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 1117015860944044096) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 1044932977064927282) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 3178861) (lf 8707745989688981749780) (lf 14161240211)) (node (lf 8120705081) (lf 963853888912736280) (lf 8120705081) (lf 8120705081)) (node (lf 67626072694811) (lf 9150593986731289870426) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641238713) (lf 1099000917779185732) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 138549404860432) (lf 7453331375972059414570) (lf 1269787)) (node (lf 1630403) (lf 9297996768450533867548) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 860278797688422412) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 1099008059235991647) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 548928) (lf 7305793459875714990136) (lf 1826977)) (node (lf 15772278987) (lf 963870381587300406) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 1062972117538930708) (lf 15638257865) (lf 15638257865)) (node (lf 3227925) (lf 1098981670956531720) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 990899676335603720) (lf 90117)) (node (lf 1237135) (lf 123151745310784) (lf 8707746009480191049784) (lf 1237135)) (node (lf 8634058124478159274122) (lf 7896107283534492270646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 1004400584578973734) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3162439) (lf 8560181039900245147660) (lf 9597722763)) (node (lf 3959840787) (lf 981868287690473488) (lf 9002983994349209714758) (lf 3959840787)) (node (lf 1761367) (lf 113263120072776) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 1004406083345154104) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946361877) (lf 3342701) (lf 8707754996888236507156) (lf 1946361877)) (node (lf 16711622839) (lf 7379517368183718068248) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139035) (lf 9298276029010826690656) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360920) (lf 1004418178912763974) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959644171) (lf 107212584779800) (lf 8117450191423830261802) (lf 3959644171)) (node (lf 1459205866317692932) (lf 85769423683612) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1925349) (lf 828739303625916428) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 846753699786227720) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335443) (lf 3227941) (lf 1062968266563715080) (lf 1335443)) (node (lf 10805813401) (lf 1008919577168183374) (lf 9003074058645175894072) (lf 10805813401)) (node (lf 1941645) (lf 963872580610555962) (lf 1941645) (lf 1941645)) (node (lf 9224444023324234301610) (lf 1004423674323501094) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206980094170578948) (lf 3539279) (lf 7969741118750436147220) (lf 1206980094170578948)) (node (lf 499763) (lf 1116992771199516688) (lf 9003074076237361938520) (lf 499763)) (node (lf 8191327264458147414166) (lf 9150566955237920948296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908754148) (lf 1044957721445335096) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3691175955) (lf 3449251) (lf 7231889380094826070054) (lf 3691175955)) (node (lf 102816351084699) (lf 1134990677303099416) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861148) (lf 122604941836296) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 972888583004946506) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521677) (lf 837759151358033948) (lf 7969822200036403380274) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 8265105201110486532124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 990868890211549196) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 945837291111350280) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 8117234002149041668108) (lf 13221666949)) (node (lf 1515687) (lf 16644595832) (lf 8560262131081817030716) (lf 1515687)) (node (lf 13893197967) (lf 1135009369001164858) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 972882534281707562) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3391835) (lf 7748434233061047418900) (lf 5301985295)) (node (lf 30239992635415) (lf 13825064976) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438467608) (lf 981897975981359182) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781943) (lf 1044940129527726140) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 3506559) (lf 7305793449980110340134) (lf 31337759301641)) (node (lf 8389140541) (lf 10201464856) (lf 8389140541) (lf 8389140541)) (node (lf 778331) (lf 122608163454984) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 1044957723190165586) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506840682637) (lf 1597486) (lf 8117450195821876772914) (lf 121506840682637)) (node (lf 57730333745223) (lf 117653516058670) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1004400583371014164) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 828760191729549320) (lf 3162371) (lf 3162371)))) (node (node (node (lf 891803995751956615) (lf 3522875) (lf 9002812825677532119052) (lf 891803995751956615)) (node (lf 1941675) (lf 1117015865977405536) (lf 8560235113882099269700) (lf 1941675)) (node (lf 63227757748243) (lf 14362001472) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255348851) (lf 891810589130145842) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570224147) (lf 3195235) (lf 7748479269057321205780) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 702645107840745496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117012018962432152) (lf 138553498501216) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 113643749955258445145505848) (lf 990899682979577924) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119309428007063) (lf 102265520603152) (lf 9003074048749571244070) (lf 119309428007063)) (node (lf 11806208975238779568160) (lf 85766202310684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101305049) (lf 122610311200776) (lf 15101305049) (lf 15101305049)) (node (lf 139104127525053) (lf 1044957723861254236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221207) (lf 102265520652346) (lf 8560280139982768406578) (lf 221207)) (node (lf 15638143177) (lf 917550) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 972882532805312532) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326217) (lf 990893079265738760) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3391773) (lf 945864778902454280) (lf 548871)) (node (lf 1826959) (lf 138549404860480) (lf 9002902921859335503928) (lf 1826959)) (node (lf 1663117) (lf 117659958689846) (lf 1663117) (lf 1663117)) (node (lf 7449960523) (lf 1004406082137194534) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3293511) (lf 8560262104693537964044) (lf 11476787339)) (node (lf 102816619585683) (lf 85764994203664) (lf 8707908146763358076998) (lf 102816619585683)) (node (lf 65426915254343) (lf 9150512912042392404040) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121131123) (lf 1004411580903374904) (lf 8121131123) (lf 8121131123))) (node (node (lf 86321931657349) (lf 3441009) (lf 9002920916466635718676) (lf 86321931657349)) (node (lf 1531963) (lf 819738702581776408) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 122606687084582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302006923448) (lf 990900776048754758) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361547) (lf 10939990040) (lf 8560181056392919564330) (lf 10537361547)) (node (lf 15369576645) (lf 8043681221830785957916) (lf 15369576645) (lf 15369576645)) (node (lf 1925351) (lf 882810539720867852) (lf 1925351) (lf 1925351)) (node (lf 2105567) (lf 990868890009567240) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3162407) (lf 1098999263142838280) (lf 872488965)) (node (lf 1368227) (lf 14362632278) (lf 8117450201319434911804) (lf 1368227)) (node (lf 15906611341) (lf 109963645616186) (lf 15906611341) (lf 15906611341)) (node (lf 13429788193594314408036) (lf 1062972118746890278) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155211) (lf 3277139) (lf 6567806583544469602324) (lf 1155211)) (node (lf 499769) (lf 524304) (lf 499769) (lf 499769)) (node (lf 1777753) (lf 1117002666804641864) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 882810542942093372) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893319) (lf 3219847) (lf 7305712385186817523750) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 8043681219631762702360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 105014500835336) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315707) (lf 1004423676739420234) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 10940022812) (lf 9002839868166017318962) (lf 51131384569869)) (node (lf 118210990497927) (lf 9150593952646429409308) (lf 118210990497927) (lf 118210990497927)) (node (lf 958565) (lf 1044957718492545036) (lf 958565) (lf 958565)) (node (lf 8658067553) (lf 1062930883167813640) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3375413) (lf 6567788564747913576460) (lf 1543577607)) (node (lf 15570763942) (lf 981902379597906006) (lf 9003002003250161090620) (lf 15570763942)) (node (lf 131405532717255) (lf 963880277192015936) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 1044928579018416170) (lf 7449960527) (lf 7449960527))) (node (node (lf 9346855575561) (lf 3277149) (lf 8707664924895688933396) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 14630469648) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930391) (lf 9298276019115222040654) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 1098981670956818492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 48929945329673) (lf 100066497421366) (lf 8560172046994641551398) (lf 48929945329673)) (node (lf 12685107357) (lf 963853890657894424) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 108864469516296) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 990910678095855704) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730837) (lf 837769597188259894) (lf 8117459203021131530290) (lf 121508719730837)) (node (lf 48933166948361) (lf 927851479636181038) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1004406080929234964) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 909824986230177800) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205138888510980100) (lf 3408193) (lf 9002839847275296391180) (lf 9740205138888510980100)) (node (lf 1941693) (lf 136352529055856) (lf 8707836088069808390212) (lf 1941693)) (node (lf 12470512451469747699730) (lf 16643981376) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896947) (lf 1004418177570586674) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 3178857) (lf 8707709960891962720276) (lf 10134659219)) (node (lf 4362543159) (lf 8043483061248158040088) (lf 4362543159) (lf 4362543159)) (node (lf 51133398278219) (lf 8265123247394833252438) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 1044942872669577284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 119309428072601) (lf 1597456) (lf 7969795174040592597034) (lf 119309428072601)) (node (lf 11806492703664705568800) (lf 100066027552796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15101272225) (lf 129755190755336) (lf 15101272225) (lf 15101272225)) (node (lf 9445872513899808129212) (lf 1098999263142862940) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778263) (lf 102265521045562) (lf 9003074055346641010738) (lf 778263)) (node (lf 50033081278475) (lf 1135024762163740718) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642313) (lf 990873288258060308) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 882808885621522440) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1062958370958917640) (lf 1138821)) (node (lf 4362346525) (lf 981894680869027912) (lf 7969939296925250109496) (lf 4362346525)) (node (lf 15906611403) (lf 136351656640566) (lf 15906611403) (lf 15906611403)) (node (lf 16040960235) (lf 891817740720455718) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3244363) (lf 8707908114877520871436) (lf 13624500363)) (node (lf 837769598262853778) (lf 1008892084880637968) (lf 9002983996548232970314) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 13422690376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 1004418177973239864) (lf 8389566565) (lf 8389566565))) (node (node (lf 83572884127876) (lf 3539313) (lf 8707836061681529323540) (lf 83572884127876)) (node (lf 94902964506261946789871642) (lf 900803493190172696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956382669815962) (lf 122608834625599) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 1044957722384859206) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 1008913529116033048) (lf 9002920928561263624234) (lf 14698111123)) (node (lf 1630279) (lf 113260167282716) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 891789698409218060) (lf 1990851) (lf 1990851)) (node (lf 2056415) (lf 747678904554258440) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 6124985642184786214924) (lf 1409392645)) (node (lf 1368103) (lf 14631329882) (lf 7453376421863937851452) (lf 1368103)) (node (lf 43435743043599) (lf 113262180548666) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441600868452) (lf 860285396771553322) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1286285) (lf 3473751) (lf 8117333085738890510356) (lf 1286285)) (node (lf 958521) (lf 7516717072) (lf 958521) (lf 958521)) (node (lf 66526426882121) (lf 119860592590926) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 891816086688284732) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 3441021) (lf 8707664934791293583398) (lf 14429642899)) (node (lf 1548349) (lf 113259898847256) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 122606955347976) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298289549712696230074) (lf 1062960569982378058) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 1008895937198424092) (lf 7748479285549995622450) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 100059853537326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241477) (lf 1099000914021089292) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 972868784883023880) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 7453250294686092181516) (lf 2617434119)) (node (lf 1342130966160039946) (lf 1008926174237950042) (lf 7969885260326791331908) (lf 1342130966160039946)) (node (lf 1695945) (lf 1117002666804314176) (lf 1695945) (lf 1695945)) (node (lf 16040943823) (lf 1099000916034355242) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784716) (lf 3375457) (lf 7453313349478921994260) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 16912449552) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043033) (lf 136353804124246) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528306077753) (lf 1004411581708681284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84626873552489231146975240) (lf 119857706909763) (lf 8707755006783841157158) (lf 84626873552489231146975240)) (node (lf 138551150198940) (lf 981868289167409176) (lf 138551150198940) (lf 138551150198940)) (node (lf 70925010313305) (lf 111057050353672) (lf 70925010313305) (lf 70925010313305)) (node (lf 139105067180221) (lf 1044957723592818776) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615939732) (lf 13087719478) (lf 8560199075189475590194) (lf 8117414157133615939732)) (node (lf 119310502125765) (lf 1135017065582231598) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 891794096455729172) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 1044932977064558600) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1812045835) (lf 3522881) (lf 8707709956493916209164) (lf 1812045835)) (node (lf 11142112669538808283150) (lf 702645106632753168) (lf 8707908145663846449220) (lf 11142112669538808283150)) (node (lf 120410953375891) (lf 1135024762163740736) (lf 120410953375891) (lf 120410953375891)) (node (lf 111830139851395719213236274) (lf 990896933328093234) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013723795) (lf 3309929) (lf 7969876226739257507860) (lf 12013723795)) (node (lf 66524816023607) (lf 900803493190025240) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398212635) (lf 9298167937122211463254) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283609) (lf 1062972120760156228) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 972878684850667668) (lf 123156241842192) (lf 7969822195638356869162) (lf 972878684850667668)) (node (lf 614467) (lf 102265050841116) (lf 614467) (lf 614467)) (node (lf 942181) (lf 860268902083624972) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 1062977070374420584) (lf 1056887) (lf 1056887))) (node (node (lf 1319063) (lf 109955995164736) (lf 8117414170323392626744) (lf 1319063)) (node (lf 12175328519691862294538) (lf 1135043453861691438) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196226605860028488) (lf 1044957719029415956) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457297) (lf 990895278289027080) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 972892974139195400) (lf 1138823)) (node (lf 6509830169) (lf 1135017068199903304) (lf 9002983986652628320312) (lf 6509830169)) (node (lf 1941701) (lf 9150593966940080570422) (lf 1941701) (lf 1941701)) (node (lf 16040943787) (lf 1004413778718703654) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3359055) (lf 6936723450620822208532) (lf 15944059559941)) (node (lf 8929061901273685835922) (lf 123151745138704) (lf 8707854113463434182744) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 963880278936961096) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863588) (lf 1004421476508172344) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910035) (lf 3309941) (lf 9003001981259928535060) (lf 1677910035)) (node (lf 103916399648939) (lf 981868287690801176) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 127558314950719) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255266907) (lf 1098987173548294214) (lf 8255266907) (lf 8255266907))) (node (node (lf 8043618171440365453450) (lf 1116999920173121560) (lf 9003056036550084984874) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 123155772080156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 1004418175020449804) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 846758097832804360) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 7231790286609372577804) (lf 4630683653)) (node (lf 1324114369164140550) (lf 1335408) (lf 8707755018878469062716) (lf 1324114369164140550)) (node (lf 12322920488879339913230) (lf 12483166266) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980484325) (lf 882798991828877354) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154255887) (lf 3211609) (lf 6936777493816350752788) (lf 3154255887)) (node (lf 958485) (lf 13422362640) (lf 958485) (lf 958485)) (node (lf 53332287234073) (lf 138552290541646) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130743) (lf 972882535489667132) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 7231970444888118886438) (lf 7896026202252887867526)) (node (lf 4094124061) (lf 9298086838244058185752) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 101161445556232) (lf 16980353181) (lf 16980353181)) (node (lf 68727732019261) (lf 1099000918181838922) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719730843) (lf 1134996726765027356) (lf 9002857882564526833714) (lf 121508719730843)) (node (lf 1646665) (lf 12482723886) (lf 1646665) (lf 1646665)) (node (lf 1099008067021611204) (lf 860280997248581652) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050873) (lf 909820588183601160) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 7453286323483111211020) (lf 13355835527)) (node (lf 15771984011) (lf 1117012567442522202) (lf 9002902928456405270596) (lf 15771984011)) (node (lf 15034073288) (lf 981897974504865856) (lf 15034073288) (lf 15034073288)) (node (lf 70926084186217) (lf 882810542271004722) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1543675923) (lf 3490145) (lf 9002839851673342902292) (lf 1543675923)) (node (lf 135801968418983) (lf 1008926169741606928) (lf 135801968418983) (lf 135801968418983)) (node (lf 136903761928345) (lf 136354072559706) (lf 136903761928345) (lf 136903761928345)) (node (lf 113643749955258445950943320) (lf 945863680263340100) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107210760) (lf 89620398407696) (lf 8707836071577133973542) (lf 84628054252200188107210760)) (node (lf 516151) (lf 9298167903037351002136) (lf 516151) (lf 516151)) (node (lf 12986944728738600517664) (lf 118753631862792) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224653501) (lf 1098997069152944216) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270363) (lf 100066497790006) (lf 8117540267814424346674) (lf 270363)) (node (lf 128107668906183) (lf 1135020364117164078) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 1004413777510744084) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 882806686598234120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 5033287691) (lf 3227973) (lf 8117450174931155845132) (lf 5033287691)) (node (lf 1466419) (lf 900803493189845008) (lf 7969939304621831503942) (lf 1466419)) (node (lf 981902380672499858) (lf 1135030259721961536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 1044957721042681906) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 3195245) (lf 9002893894868871446548) (lf 14161436819)) (node (lf 8120639513) (lf 1008889885857529880) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961242) (lf 1135026961187209306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641107641) (lf 909835989198389318) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1946378259) (lf 878287699444989976) (lf 9002857878166480322602) (lf 1946378259)) (node (lf 1663171) (lf 900805692213428252) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 1004393985764278284) (lf 843843) (lf 843843)) (node (lf 1007711) (lf 1099008066416705644) (lf 1007711) (lf 1007711))) (node (node (lf 1269911) (lf 1597504) (lf 7453367412465659838520) (lf 1269911)) (node (lf 13893197963) (lf 1008906378532094006) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 1099000914557960212) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277077) (lf 891820483057057800) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3473689) (lf 1044942872669356040) (lf 155653)) (node (lf 1564823) (lf 10939662400) (lf 9002893914660080746552) (lf 1564823)) (node (lf 1663173) (lf 8043681236124437119030) (lf 1663173) (lf 1663173)) (node (lf 8255283307) (lf 860288695038050342) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403029131) (lf 3211591) (lf 8707754992490189996044) (lf 10403029131)) (node (lf 7718002739) (lf 1008889885857349648) (lf 8560280150977884684358) (lf 7718002739)) (node (lf 48934106587207) (lf 7896134315027861192776) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 882810542673657912) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893637) (lf 3285391) (lf 9002902902068126203924) (lf 1677893637)) (node (lf 136901614297241) (lf 100065759117336) (lf 136901614297241) (lf 136901614297241)) (node (lf 138003407855819) (lf 1135043453861691504) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 972886377539240006) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107127819) (lf 900809545872900120) (lf 8560172049193664806954) (lf 6107127819)) (node (lf 11953940559313576148996) (lf 1134992876326354972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990885) (lf 1004403881369075724) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 882782497342062600) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3260709) (lf 1098997064119549960) (lf 1597587)) (node (lf 15100813469) (lf 1008919579315667022) (lf 7305793462074738245692) (lf 15100813469)) (node (lf 15906611397) (lf 1008908577555349562) (lf 15906611397) (lf 15906611397)) (node (lf 1941613) (lf 1044940128051331110) (lf 1941613) (lf 1941613))) (node (node (lf 1206980094371930116) (lf 3162451) (lf 8117315071340380995604) (lf 1206980094371930116)) (node (lf 417813) (lf 12482723856) (lf 9003056064037875679324) (lf 417813)) (node (lf 9076798002144061571222) (lf 9298140907827865796680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138555110105316) (lf 1062954527768805432) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5838659603) (lf 3506553) (lf 9002776811174164250662) (lf 5838659603)) (node (lf 138001260109995) (lf 7600959361861928157208) (lf 138001260109995) (lf 138001260109995)) (node (lf 1567320846287716380) (lf 105013292728328) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599003) (lf 972888576562495562) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 89620667170844) (lf 8117396152626348228658) (lf 33537050976269)) (node (lf 118211393167559) (lf 981870488190664732) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693637) (lf 1004423672578670604) (lf 7315693637) (lf 7315693637)) (node (lf 2105473) (lf 972858889278226440) (lf 2105473) (lf 2105473)))) (node (node (node (lf 107762072780933) (lf 3457327) (lf 8559955859918876213260) (lf 107762072780933)) (node (lf 1908903) (lf 16912769148) (lf 9002983988851651575868) (lf 1908903)) (node (lf 16040714439) (lf 9298276008120105762874) (lf 16040714439) (lf 16040714439)) (node (lf 7584211051) (lf 990885382885965866) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 3490139) (lf 7969795161945964691476) (lf 13892706443)) (node (lf 65424633258023) (lf 963883575726948368) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900407449987498008) (lf 9150593980134220103758) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577650871) (lf 1044957721713770556) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346057) (lf 3539327) (lf 7453367402570055188518) (lf 48929945346057)) (node (lf 68723839311901) (lf 136349643374616) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 107764957872136) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 1062964968028889170) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719763613) (lf 119859854393390) (lf 8560172053591711318066) (lf 121508719763613)) (node (lf 48933166964745) (lf 123151745286190) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 828743701672427540) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 846774590507466760) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3277117) (lf 6936804511016068513804) (lf 13745036271623)) (node (lf 12684976269) (lf 1135030262339436640) (lf 9002956971651933814852) (lf 12684976269)) (node (lf 63228026183699) (lf 14630469696) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 1004411580500721714) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 3228003) (lf 7969840197942238478356) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 6715317487938654404632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150593986187843141784) (lf 16643981424) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 113643749955257345633878072) (lf 990899676537126980) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101715631349909) (lf 10939269136) (lf 6789203553321033809962) (lf 101715631349909)) (node (lf 11806492703664705601592) (lf 10469359644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709890961569) (lf 127556167467016) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445872513900345131228) (lf 1062970465587028060) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 900822190994817082) (lf 9003001997752602951730) (lf 221199)) (node (lf 1044953874296258756) (lf 16643981358) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66527500755017) (lf 972858889748545556) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178765) (lf 1044936275599491080) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 972886377069330440) (lf 155659)) (node (lf 8191210140627507527822) (lf 927851485340483656) (lf 7969903268128231079992) (lf 8191210140627507527822)) (node (lf 14832722117) (lf 119858981978166) (lf 14832722117) (lf 14832722117)) (node (lf 8255266891) (lf 882810541465698342) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624270987) (lf 3342663) (lf 9002983962463372509196) (lf 13624270987)) (node (lf 133603213631667) (lf 837755296490422288) (lf 9003056051943247773766) (lf 133603213631667)) (node (lf 48934106488855) (lf 117661166649416) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566579) (lf 909832140437930040) (lf 8389566579) (lf 8389566579))) (node (node (lf 702645114753925252) (lf 3457393) (lf 8560235087493820203028) (lf 702645114753925252)) (node (lf 33539064487979) (lf 9150404799263056248856) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 122607492390962) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854496202495295672) (lf 1004423676470984774) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550643867) (lf 13087473688) (lf 7748542331546732412970) (lf 12550643867)) (node (lf 13490495621) (lf 8265042150715703230492) (lf 13490495621) (lf 13490495621)) (node (lf 1990887) (lf 882782499154460684) (lf 1990887) (lf 1990887)) (node (lf 2105535) (lf 1044912086343319560) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1062977062656868360) (lf 1409359877)) (node (lf 1400995) (lf 14362001475) (lf 8560172059089269456956) (lf 1400995)) (node (lf 1062970471896088716) (lf 7896107285733515526202) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1639371844329750628) (lf 1098983323579875366) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10537246853) (lf 3342675) (lf 7231889370199221420052) (lf 10537246853)) (node (lf 4094107669) (lf 117653516058640) (lf 4094107669) (lf 4094107669)) (node (lf 53332287348809) (lf 1135017065582559304) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 882808887433527356) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 3375485) (lf 7453286337776762372134) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 8265042148516679974936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977949) (lf 91265840758792) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250203) (lf 1044946177043005514) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 10469531676) (lf 7231970451485188653106) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 9298167905236374257692) (lf 127008023109831) (lf 127008023109831)) (node (lf 827461) (lf 1062926485121916940) (lf 827461) (lf 827461)) (node (lf 8658067521) (lf 1098959680723648520) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 7231871351402665394188) (lf 2617319431)) (node (lf 1400875) (lf 117658683834454) (lf 8707908141265799938108) (lf 1400875)) (node (lf 113813078204559) (lf 981894675969933376) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960495) (lf 1044957720505810986) (lf 7449960495) (lf 7449960495))) (node (node (lf 18143082815497) (lf 3293533) (lf 9002812830075578630164) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 15033171984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 119861129461846) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440295513) (lf 1099000917242314812) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 48932092846101) (lf 10939293760) (lf 8707745999584586399782) (lf 48932092846101)) (node (lf 16980091067) (lf 9150548914451132366872) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 108858027065352) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 990910671653404760) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730829) (lf 100066497396790) (lf 8560181060790966075442) (lf 121508719730829)) (node (lf 57729259970569) (lf 13422362670) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 882810540257738772) (lf 16040927463) (lf 16040927463)) (node (lf 3252619) (lf 945853783786012680) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143286557491204) (lf 3440961) (lf 7231970430594467725324) (lf 9740205143286557491204)) (node (lf 1941645) (lf 138549404860528) (lf 9002983993249698086980) (lf 1941645)) (node (lf 12470512453668770955282) (lf 16912449600) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332435) (lf 972882534818578482) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403094675) (lf 3211625) (lf 9002857866071852417044) (lf 10403094675)) (node (lf 3825655833) (lf 8264843990133075312664) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978131) (lf 9150566962934502342742) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775456473) (lf 1044957722250641476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 828750302635278484) (lf 117658683621392) (lf 8560090984400371990570) (lf 828750302635278484)) (node (lf 1597507) (lf 8264961085922410414108) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 129749620613128) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9335178535360133824700) (lf 1099000919389798492) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778255) (lf 1116994973108994106) (lf 7231970454783723536440) (lf 778255)) (node (lf 12175328519692063694914) (lf 123152819290158) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282160193960349040712) (lf 1004423673115541524) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326221) (lf 891816085010481160) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1098987168514752520) (lf 1204357)) (node (lf 6509830173) (lf 1008916278633300040) (lf 8117540271112959230008) (lf 6509830173)) (node (lf 14832722061) (lf 138550679928886) (lf 14832722061) (lf 14832722061)) (node (lf 16846266603) (lf 1004411579695415334) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3260747) (lf 9003056020057410568204) (lf 7453250302387237781643)) (node (lf 1089973376620322978) (lf 85769423388688) (lf 8560262143176444936274) (lf 1089973376620322978)) (node (lf 103367511432038939215052822) (lf 136352864600136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681444) (lf 972878680487878712) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771907383428) (lf 3539315) (lf 9002983966861419020308) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 927825091357048856) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 122609103093823) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1062958376529264710) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 89620399128600) (lf 8560262121186212380714) (lf 12550627467)) (node (lf 47834058006599) (lf 8265069172313467502620) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 1004411577950584844) (lf 1990819) (lf 1990819)) (node (lf 2056383) (lf 765693303332175880) (lf 2056383) (lf 2056383)))) (node (node (node (lf 106501) (lf 3162411) (lf 6567707499954620760076) (lf 106501)) (node (lf 30239724199943) (lf 15033720928) (lf 7969885255928744820796) (lf 30239724199943)) (node (lf 12322920488879339946054) (lf 9298086856935755857978) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980484331) (lf 1004400584847409194) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 3490135) (lf 8560054943508725055508) (lf 1171471)) (node (lf 499733) (lf 136347495432208) (lf 499733) (lf 499733)) (node (lf 48934106505241) (lf 123159127523406) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130803) (lf 1004411581171810364) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 3506557) (lf 9002812839971183280166) (lf 12282159239)) (node (lf 4362575931) (lf 7896134288639582126104) (lf 4362575931) (lf 4362575931)) (node (lf 16980386013) (lf 105015306240008) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1062972121162809418) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 89620667564060) (lf 7969840214434912895026) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 900819985864507438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 860278798225293332) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 1098969576328445960) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 6789203536828359393292) (lf 4764917767)) (node (lf 1342130966965346314) (lf 1008926169741606979) (lf 8117459212916736180292) (lf 1342130966965346314)) (node (lf 1843407) (lf 1135017065582231616) (lf 1843407) (lf 1843407)) (node (lf 16040911055) (lf 860288695843356722) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784712) (lf 3408225) (lf 8117396136133673811988) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 1008923970718318608) (lf 135802102669491) (lf 135802102669491)) (node (lf 136904298930377) (lf 138552827412566) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528305946681) (lf 909834889686761540) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054144109948558278664) (lf 123156241842243) (lf 9002902911963730853926) (lf 84628054144109948558278664)) (node (lf 1564735) (lf 9298140881439586730008) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 122609103093768) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105067049149) (lf 1062968272133914712) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939724) (lf 963870386754863158) (lf 9002920932959310135346) (lf 8117414157133615939724)) (node (lf 128106595147973) (lf 13825065006) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1004411578487455764) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 1062947375842476040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 9002857861673805905932) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 83565970915344) (lf 9003056050843736145988) (lf 11142328850567594852390)) (node (lf 133605092909203) (lf 1008926169741606976) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 1004423675128807474) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 3342697) (lf 8117450179329202356244) (lf 14161207443)) (node (lf 66524279136281) (lf 927825091356901400) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626072694859) (lf 1135024762163953750) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283577) (lf 1098986074036666436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 972878685320454294) (lf 10939662352) (lf 8560118005998136262698) (lf 972878685320454294)) (node (lf 680003) (lf 8264979100320919928860) (lf 680003) (lf 680003)) (node (lf 827459) (lf 666609717040283660) (lf 827459) (lf 827459)) (node (lf 1056863) (lf 1099005867393450088) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 113260637044800) (lf 8560136028093227171896) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 900819985864589366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 1062954525352886292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490065) (lf 1044938474622779400) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1098993765584617480) (lf 1204359)) (node (lf 4362346513) (lf 13826023502) (lf 9003002001051137835064) (lf 4362346513)) (node (lf 1613965) (lf 900822184887844922) (lf 1613965) (lf 1613965)) (node (lf 16846250187) (lf 1004418176765280294) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 3408207) (lf 7231871355800711905300) (lf 9887580933094851559428)) (node (lf 466995) (lf 7516569616) (lf 9003002018643323879512) (lf 466995)) (node (lf 135804116164807) (lf 9150548940839411433544) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 990896933730746424) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910023) (lf 3252619) (lf 8707908119275567382548) (lf 1677910023)) (node (lf 103916399648923) (lf 1008889885857677336) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 134155384815679) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255266875) (lf 1099000917913403462) (lf 8255266875) (lf 8255266875))) (node (node (lf 1286173) (lf 1134996726496591896) (lf 6936804531906789441586) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 10469900316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852597349) (lf 972882532268441612) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 882786895388639240) (lf 1958111) (lf 1958111)))) (node (node (node (lf 565253) (lf 3326251) (lf 7305577262904345001996) (lf 565253)) (node (lf 12282290311) (lf 917571) (lf 8560199080687033729084) (lf 12282290311)) (node (lf 100949364644899552838074382) (lf 138550948364346) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484325) (lf 1004410480452206634) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301739535) (lf 3277145) (lf 7231925398996240449556) (lf 5301739535)) (node (lf 11363716799950966112276) (lf 963880277192015888) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526963769369) (lf 8043744299713359953998) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577880279) (lf 972880879981101116) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 3408255) (lf 7305757421183091310630) (lf 1253401)) (node (lf 8389107771) (lf 117657945423896) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232520860) (lf 122607894986760) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889558109) (lf 1004421478253002834) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 88521223348365) (lf 113262784528430) (lf 7305793456577180106802) (lf 88521223348365)) (node (lf 48933166964805) (lf 109955995140142) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 1004396185324437524) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 972870983906312200) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 7969795157547918180364) (lf 11208417415)) (node (lf 1053944578863022218) (lf 1135026963804553306) (lf 7969903274725300846660) (lf 1053944578863022218)) (node (lf 1728595) (lf 1008919572671742016) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723052) (lf 882803389875388466) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1812111379) (lf 3514795) (lf 7231970434992514236436) (lf 1812111379)) (node (lf 135801968320663) (lf 1117015860944044048) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570696) (lf 138553095848026) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643749955258445950943288) (lf 1004418178778546244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107194376) (lf 89620666875920) (lf 9002983976757023670310) (lf 84628054252200188107194376)) (node (lf 516143) (lf 1116976278525575192) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537184) (lf 122610042732552) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224522429) (lf 1099000919121363032) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270359) (lf 1116992774085738550) (lf 8560262125584258891826) (lf 270359)) (node (lf 14564270277) (lf 14362001454) (lf 14564270277) (lf 14564270277)) (node (lf 15503777959) (lf 945860935041040404) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 891813885987192840) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2885902347) (lf 3260741) (lf 8560172032700990390284) (lf 2885902347)) (node (lf 3959873587) (lf 927825091356721168) (lf 8117540278809540624454) (lf 3959873587)) (node (lf 1089988771729391762) (lf 136347495825472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 1062954527366152242) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 3244397) (lf 7969885233938512265236) (lf 1220629)) (node (lf 66524816023577) (lf 1116976278525034520) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357895706) (lf 9298276025712291807322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185305) (lf 909835982755938374) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3959660571) (lf 878301993096364056) (lf 7305793452179133595690) (lf 3959660571)) (node (lf 1728707) (lf 10469507100) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 860285394758287372) (lf 942187) (lf 942187)) (node (lf 974959) (lf 666609712007053320) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 117658683621440) (lf 7969876246530466807864) (lf 1269903)) (node (lf 15772377291) (lf 100063074844726) (lf 15772377291) (lf 15772377291)) (node (lf 16712016101) (lf 860280998456541222) (lf 16712016101) (lf 16712016101)) (node (lf 3293461) (lf 909834881834975240) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 1062957271447273480) (lf 90119)) (node (lf 1826967) (lf 136350381572160) (lf 7969885253729721565240) (lf 1826967)) (node (lf 1810635) (lf 9150485880549023481910) (lf 1810635) (lf 1810635)) (node (lf 7315742795) (lf 1004403883113906214) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3227975) (lf 9002902897670079692812) (lf 11476770955)) (node (lf 7717937171) (lf 1116976278524854288) (lf 8707854103567829532742) (lf 7717937171)) (node (lf 65426915254355) (lf 8043708267617806041160) (lf 65426915254355) (lf 65426915254355)) (node (lf 9224480056519836713138) (lf 882806688410271800) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182728842672787832836) (lf 3375473) (lf 7969903248337021779988) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 7896026202248525037592) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 14965792776) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812229816) (lf 1004421477447696454) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 927831143637172248) (lf 9002893906963499352106) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 7600959364060951412764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876163) (lf 846753702135431180) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 891789696731021320) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 1044956066809085960) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 113260637323342) (lf 7453367414664683094076) (lf 15100813465)) (node (lf 14832672909) (lf 102262098100282) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930667) (lf 1044957720237375526) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537246859) (lf 3195219) (lf 8560036929110215540756) (lf 10537246859)) (node (lf 958515) (lf 109955995140112) (lf 9003074078436385194076) (lf 958515)) (node (lf 9076798002144061472918) (lf 9150593976835685220424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1062972119954849848) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 3539321) (lf 6936777503711955402790) (lf 5838921751)) (node (lf 138001260109979) (lf 109961363914776) (lf 138001260109979) (lf 138001260109979)) (node (lf 1567320846489067548) (lf 81370235961352) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16980598971) (lf 1004421477716131914) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 900809546141335580) (lf 8560118010396182773810) (lf 51129237020685)) (node (lf 113812943986823) (lf 9150566931048665137180) (lf 113812943986823) (lf 113812943986823)) (node (lf 893029) (lf 1044940126306500620) (lf 893029) (lf 893029)) (node (lf 8658067577) (lf 990873288056143880) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3506479) (lf 8707529812508821061644) (lf 1105927)) (node (lf 15637880999) (lf 16913031292) (lf 8560280145480326545468) (lf 15637880999)) (node (lf 13893165199) (lf 927851479636181056) (lf 13893165199) (lf 13893165199)) (node (lf 7584211023) (lf 1004423674591936554) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3178845) (lf 8117369114535909539860) (lf 13892706439)) (node (lf 65424633159703) (lf 1008919572671741968) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900403601495359512) (lf 9298167932724164952142) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9150697582724241866934) (lf 1062952873400983612) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143619751945) (lf 10939293712) (lf 7969876236634862157862) (lf 18143619751945)) (node (lf 8389107741) (lf 138548666662936) (lf 8389107741) (lf 8389107741)) (node (lf 778319) (lf 107758515421192) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 1062972121699680338) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386137229) (lf 123158389325870) (lf 9002893911361545863218) (lf 103914386137229)) (node (lf 57729259986953) (lf 7516717102) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1004403881905946644) (lf 7986798663) (lf 7986798663)) (node (lf 3195139) (lf 882803388063301640) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133315338245) (lf 3350935) (lf 7231952416195958210572) (lf 40133315338245)) (node (lf 15906349227) (lf 1135030264486920288) (lf 8117540277710028996676) (lf 15906349227)) (node (lf 12470512453668972421186) (lf 15033172032) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679219) (lf 909832140035276850) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570256915) (lf 3309923) (lf 8117414150532183326740) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 702645109048705048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454455960) (lf 16912449648) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775554793) (lf 1004423676336767044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 119307817394325) (lf 113260637044752) (lf 6936777505910978658346) (lf 119307817394325)) (node (lf 96718788228421268288241696) (lf 6863008536317934354460) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248821469) (lf 127550328922120) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131196) (lf 1062972122370768988) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 12483584058) (lf 8707908135768241799218) (lf 778267)) (node (lf 1663051) (lf 16912449582) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1004421474092253204) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195149) (lf 1062950674377408520) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490077) (lf 990900775847247880) (lf 9518817189505810874372)) (node (lf 2214830105) (lf 13422362691) (lf 8117477220718175928376) (lf 2214830105)) (node (lf 15906463941) (lf 123157516910646) (lf 15906463941) (lf 15906463941)) (node (lf 7181262891) (lf 882796792805621798) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3162443) (lf 8707854071681992327180) (lf 11476885643)) (node (lf 133602945163411) (lf 85766202163216) (lf 8117540281008563880010) (lf 133602945163411)) (node (lf 65426781003847) (lf 119860189937736) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389599349) (lf 909828286174543928) (lf 8389599349) (lf 8389599349))) (node (node (lf 702645114753925252) (lf 3482023) (lf 8117540251321749930004) (lf 702645114753925252)) (node (lf 32439015923739) (lf 837753097870065688) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 122608700391487) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 1044943978019749958) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 981874339165716504) (lf 7969903260431649685546) (lf 14698127515)) (node (lf 15369543813) (lf 9150485866255372320796) (lf 15369543813) (lf 15369543813)) (node (lf 1892515) (lf 1004410478438940684) (lf 1892515) (lf 1892515)) (node (lf 2056439) (lf 1062926485121237000) (lf 2056439) (lf 2056439)))) (node (node (node (lf 73733) (lf 3227943) (lf 1099005860212703240) (lf 73733)) (node (lf 1466531) (lf 14362894422) (lf 8707746011679214305340) (lf 1466531)) (node (lf 1695823) (lf 9150485882748046737466) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868458) (lf 1098969576328912934) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537246853) (lf 3359063) (lf 7453250299084138692628) (lf 10537246853)) (node (lf 7852236857) (lf 119852807749648) (lf 7852236857) (lf 7852236857)) (node (lf 66526963769431) (lf 9298276015816687157320) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896983) (lf 1004410481660166204) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429659287) (lf 3391869) (lf 7969795171841569341478) (lf 14429659287)) (node (lf 9224227824150619963546) (lf 9150485864056349065240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 122606686879752) (lf 16980353243) (lf 16980353243)) (node (lf 16846250171) (lf 1044946171204460618) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 13087506460) (lf 7305757427780161077298) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 1134992876326748188) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906709733) (lf 1098983321835044876) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 801731996492808200) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 7969741114352389636108) (lf 4764803079)) (node (lf 32438747488267) (lf 1117010366271782998) (lf 9003056046445689634876) (lf 32438747488267)) (node (lf 131405532684431) (lf 1008916274136809536) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927727) (lf 1062942977796333610) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035172900632860393480) (lf 3342685) (lf 6936804515414115024916) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 917520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043081) (lf 123159664394326) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926621122665) (lf 891820491177246788) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 48930482233353) (lf 109962102112323) (lf 9002893904764476096550) (lf 48930482233353)) (node (lf 139100906021021) (lf 9298122867041077215256) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 122608834625544) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 1004423677678944344) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6936696433977169445004) (lf 107214598045750) (lf 9002902918560800620594) (lf 6936696433977169445004)) (node (lf 57730333745161) (lf 963880277192015918) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 882786897200971796) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 972875381952888840) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205143287027277828) (lf 3473729) (lf 7305757406889440149516) (lf 9740205143287027277828)) (node (lf 129754989936780) (lf 1135043456478969976) (lf 8560280149878373056580) (lf 129754989936780)) (node (lf 102158438020456222074355730) (lf 1008923970718318656) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 972875382422962226) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 3228009) (lf 7305793440084505690132) (lf 12013707411)) (node (lf 8120639543) (lf 9297861658262689251352) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278171) (lf 1008923971792142422) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775325369) (lf 1062957277017636932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 972865490711134356) (lf 119857706909712) (lf 9002812842170206535722) (lf 972865490711134356)) (node (lf 565315) (lf 837755296893321244) (lf 565315) (lf 565315)) (node (lf 843877) (lf 129757338238984) (lf 843877) (lf 843877)) (node (lf 9445872510601273245884) (lf 1062977068226936936) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86441664369572614215221262) (lf 1135009371618508858) (lf 7305757431078695960632) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 1117015860944044078) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196222757368004680) (lf 1044940126843371540) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375377) (lf 909830483788398600) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 972888576092618760) (lf 1335429)) (node (lf 2214797329) (lf 109962102440008) (lf 8560262128882793775160) (lf 2214797329)) (node (lf 15906463885) (lf 963870383332311094) (lf 15906463885) (lf 15906463885)) (node (lf 15906726091) (lf 909832139229970470) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3293515) (lf 6272640663966070390804) (lf 1155085)) (node (lf 1089971177395601554) (lf 4295344144) (lf 8707908153360427843666) (lf 1089971177395601554)) (node (lf 119311441748167) (lf 138551887888456) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028083) (lf 972882535221231672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85772108734596) (lf 3195253) (lf 8560280123490093989908) (lf 85772108734596)) (node (lf 94905178124558541550665754) (lf 10201071640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 122609640030271) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332443) (lf 1062958370959122502) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 107212585173016) (lf 9002983978956046925866) (lf 14698111115)) (node (lf 56630687948871) (lf 117658213859356) (lf 56630687948871) (lf 56630687948871)) (node (lf 8929278100447367282850) (lf 909804096918732812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 801722100888010760) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 6789068428839538032652) (lf 4630618117)) (node (lf 56628540203047) (lf 15033172035) (lf 8117459208518689669180) (lf 56628540203047)) (node (lf 12322848423038629232654) (lf 119859250413626) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980484331) (lf 1004403883382341674) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973579) (lf 3539287) (lf 9002776801278559600660) (lf 1140973579)) (node (lf 958525) (lf 138546787123216) (lf 958525) (lf 958525)) (node (lf 66526426882073) (lf 13825343566) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 909830485197799484) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 3539325) (lf 7969822193439333613606) (lf 14429642887)) (node (lf 35738222026781) (lf 8043708241229526974488) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304989) (lf 97862910623752) (lf 15101304989) (lf 15101304989)) (node (lf 68727732084829) (lf 1098989372571549770) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572230805) (lf 1116982328255512604) (lf 8117414167024857743410) (lf 121506572230805)) (node (lf 8486466154191170060422) (lf 12214255662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 747678908379611156) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 882798990016725000) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 6936777489418304241676) (lf 4765048839)) (node (lf 12550758539) (lf 1008926176385433690) (lf 8560181070686570725444) (lf 12550758539)) (node (lf 15101190345) (lf 13825065024) (lf 15101190345) (lf 15101190345)) (node (lf 131407344877774) (lf 1004403883919212594) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1224996691971768328) (lf 3440993) (lf 8560117993903508357140) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 117655261069328) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622395033) (lf 123159932829786) (lf 123709622395033) (lf 123709622395033)) (node (lf 70926621024345) (lf 909834883244310596) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84628054252200188107210772) (lf 10939662403) (lf 7969903258232626429990) (lf 84628054252200188107210772)) (node (lf 532543) (lf 1008889886931681304) (lf 532543) (lf 532543)) (node (lf 70925010313249) (lf 115455096930312) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719069) (lf 1062968266563772504) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414155484147122316) (lf 981884785264377910) (lf 8560235103986494619698) (lf 8117414155484147122316)) (node (lf 14564270279) (lf 1008919572671741998) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 909832138022010900) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 1098976173398310920) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033271307) (lf 3178821) (lf 7305793435686459179020) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 819738698689216528) (lf 9003074065242245660740) (lf 11142328850567594852366)) (node (lf 133605361344659) (lf 123152819290176) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 1044940128856637490) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 3506539) (lf 8560172037099036901396) (lf 12013756563)) (node (lf 4362543129) (lf 10200924184) (lf 4362543129) (lf 4362543129)) (node (lf 50033349713947) (lf 1008926170815397978) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238745) (lf 1098986069003329604) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972878685320454292) (lf 136350381572112) (lf 9002839863767970807850) (lf 972878685320454292)) (node (lf 1614019) (lf 837755300114546716) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1004384090159480844) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 1099008064269221996) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 1335360) (lf 9002857885863061717048) (lf 1564833)) (node (lf 14698537163) (lf 12214337590) (lf 14698537163) (lf 14698537163)) (node (lf 16712016103) (lf 1062930883168428052) (lf 16712016103) (lf 16712016103)) (node (lf 3522833) (lf 1062952873400696840) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 990910671452045320) (lf 1335431)) (node (lf 6509830161) (lf 963883583041880142) (lf 8707908139066776682552) (lf 6509830161)) (node (lf 1941725) (lf 927843783054721082) (lf 1941725) (lf 1941725)) (node (lf 16846250155) (lf 972882534013272102) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206973497100812292) (lf 3457359) (lf 7305658332095684329492) (lf 1206973497100812292)) (node (lf 3825623061) (lf 100059853537296) (lf 8707908156658962727000) (lf 3825623061)) (node (lf 118211661586583) (lf 9298122893429356281928) (lf 118211661586583) (lf 118211661586583)) (node (lf 138555110105330) (lf 990893079467360312) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3691192343) (lf 3375481) (lf 9003056024455457079316) (lf 3691192343)) (node (lf 138001394393267) (lf 83570400428056) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567320846489067610) (lf 105012755791880) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255135803) (lf 945866978798223434) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025421) (lf 1135014318682636312) (lf 7231952437086679138354) (lf 33537051025421)) (node (lf 98531217785703672605851654) (lf 136349911810076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 972854491702034444) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 891794094777597960) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 7453151215494289850380) (lf 10000375941)) (node (lf 15503646887) (lf 1597552) (lf 8707773033276978577468) (lf 15503646887)) (node (lf 13893198023) (lf 9298122885732774887482) (lf 13893198023) (lf 13893198023)) (node (lf 1941733) (lf 891806191083634730) (lf 1941733) (lf 1941733))) (node (node (lf 5301723147) (lf 3293529) (lf 7305712375291212873748) (lf 5301723147)) (node (lf 1499191) (lf 1008916274136809488) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 8265105228598277226574) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577880247) (lf 1004421476776607804) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 3441023) (lf 7969840207837843128358) (lf 13745439023113)) (node (lf 68723570860061) (lf 119856968712216) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 105015977410568) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 1004423677276291154) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914654638229) (lf 1335342) (lf 7748515314347014651954) (lf 103914654638229)) (node (lf 57729259987013) (lf 113254932676654) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 860285395295158292) (lf 7449944167) (lf 7449944167)) (node (lf 17249018081) (lf 1044928579017981960) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 8117369110137863028748) (lf 13355901063)) (node (lf 1548459) (lf 123156241973344) (lf 8560199085085080240196) (lf 1548459)) (node (lf 63228026216531) (lf 113257214492736) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657395039200723048) (lf 1004410480989077554) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422724115) (lf 3539297) (lf 7305757411287486660628) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1135030259721961488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905540248) (lf 15033303136) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 113643749955258445950812216) (lf 972885278027612228) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101715094462613) (lf 107212852920336) (lf 9003001991155533185062) (lf 101715094462613)) (node (lf 1564859) (lf 1134990677303492632) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695200) (lf 120959097602056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527037) (lf 1044956072647655516) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270351) (lf 1116999922186387510) (lf 8707836078174203740210) (lf 270351)) (node (lf 15638012101) (lf 14630469678) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 945837291984273428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227913) (lf 909828284765110280) (lf 3227913) (lf 3227913)))) (node (node (node (lf 5033385995) (lf 3293509) (lf 9002893890470824935436) (lf 5033385995)) (node (lf 3691405331) (lf 10200743952) (lf 8560262136579375169606) (lf 3691405331)) (node (lf 1089990970752647314) (lf 138546787516480) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 1062972119552196658) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893651) (lf 3260781) (lf 8117459186528457113620) (lf 1677893651)) (node (lf 11511308769138242404376) (lf 1134990677302951960) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 138003542139091) (lf 1117015860944175200) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956054201) (lf 1004413780866187334) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107144219) (lf 89620398735384) (lf 7748515309948968140842) (lf 6107144219)) (node (lf 1613893) (lf 963856087936139292) (lf 1613893) (lf 1613893)) (node (lf 13060808272824844976194) (lf 1004400582834143244) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 974943) (lf 801717702841434120) (lf 974943) (lf 974943))) (node (node (lf 1564827) (lf 119857706909760) (lf 8117450199120411656248) (lf 1564827)) (node (lf 14698504331) (lf 1116992771199598646) (lf 14698504331) (lf 14698504331)) (node (lf 16712016073) (lf 1004396186532397094) (lf 16712016073) (lf 16712016073)) (node (lf 3326229) (lf 945863679390810120) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p39285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237445a48539246214a9f1c18d039d4f8603083e4a7bf01842ee83b8870f0dbc1c353dd86c21aec09682e2a7b715043dc855c88fb0df423e53d9825e4f1a9ebc213066e05f40d753d5842a237c0d7881190ea20429e9c727065515862a08560a7a315342a484dca79f0d8409682dea79b235c490c92312413e2e9e68f8b035206ac7be4f8b9f4e06947c553cd9f363e0c0d38ff2a7971e1c3c7876488fb1a1423e53c98316029c0e753c78a9a1b041d484a688fb03ec23e53c587ca10fc1dc53c38a92135c11387bd0ad90cb61af832ca78307c40fd816c907b219c41e53bf83f2081c0b653bda76a088c0fd81d2a77703c423f53b98a9a152427053b78a96153423c45db8bb6175c3d153b5844605b29d9c37d01e211f29d8c72706594ebe304933aa75b0df423e53ab8b86013c2f7806d275323cc3f0c8d10fc14c1632f883fa60a20fa9d3c0bb04f14e962e4866b058a15fc11d87d911d10cbe1af832ea7470d7c393832ea74306340ea539f8f4e1a3c3a4539d8b3e17ba263c485098d4e6e03a8254a7330f9422283b8a4ff49fc93483c724a54e5e96683e4a4ff0f341e0927ea72b12fc64c5393896e12c425a8ca6a7234e440a8814b206d4e46834814920814e3e1e6859f070d4e362208402a7171e3c3c2870aa7131ea43a45387825e1292976c3730c1e4bb49bf5385806e0e229c1c1f103f605ba9c0c35f0cee19ec195537f810209521c4c5a507111f162d2860906de01d401b87c490ff234443f48e583e207ec0ba47fd91a21ff2459c7610d3d1ffe43387fe9073160c2c28732905f151444d889f1276243c3f788b301a6077424a47f3843e1ed42a0864906ba02ec18588d311b224ec4878813107e24e43f9890d26fa09e406980d50cba197c12685c5009a01d401586090b36095441d883911a224743e988e5105e003c2bf823b02461ac40f7878302f21c3c197537d8c920d7405d8276a6f71974484c92f126224229bcc7ad06cd4dde2a087b50abd4dd697e881ea6e74d7c3dd87a2a6e30de42a7854d07714dbe0a8814b21a105de2d585a724ed05ce0b981f302ed4db607d8480859b0d6c166536b8f9a21e29a6c35726990e160188384851f009c098828f05c54da64349367927620fa9b2c8d526c724c44055361825e05d29afc7230e42165a9aec6190cad4d6e39285330ed54d660bf84fca6af192432f53558a664d4e1a8876ca6a31504110934d0abe4d3e43888db91ba236a9a6c22106d54d2e38f8187062d4d262a5835f0e621e8a9a1c68501f60a5a0ecc6750b2e1adc35041d783ae07c40ec533b8afe4cec31853298b96015c1d0532384621f7603587d590421f3649587dc8e1b1c3441387d510fe1f3490b85b3264523f60778835807e071c08a47cd9fc200bc9a1920d0b3220d42db92190c0e08c441187cd11fa18c441a85b724324ca490d873f0832485241acfe123fa0f340179343241a0dcc2cc870d104e1f5443f83868e1b3f8401788348e131c343c38708a6874d0c9a3c40523f94d169978822a6874ca41bf85e1081216ea9a0c73f0c614cfe4418876a67b15fc99dc8f91252238299cc6070c594cde1b78388a66b18243165333856e486a998c3850c6221ec997c91d11f94ca62dc91fd007a16649948230a65b21fc3ea932b904e08c2994c8270faa21fc2dc9323a3fa00f499148358b3208c23e2c255106a1f1443b8388a64f1b1409c82e2a64b207c118532386de16641c4488f911e24a443b5321834e028a98fc88f1252207a98ec0370b5a08c21c0c36f07014c6e2d4803b07114c66341873105314c5e362813909494c5610a81ef0aba204c49d88d28ff724143fd531389fa07bc461893110294c46051930f911e24a43f2530d8dce1bc43d1530b8dc64c2640388dd1249045e392850e8223045c00a81108c671bb437e87a28c5f18cc2b8862ea5ff181c318439186ee0f841c852cb8b2e195c33b87a2905703b4075820c8edf17bc97f882a8edb1db43c2876e906708bc96547d98fb220ca445c8d111154c1e3c1865f12724c1649d8906a60724a444748838f8a220a980c88325ff24a447552fd925220d297dc7450c614be60108114a5ef221444852ef8c124bba455c12f04191f463e888aaa5eb170c1cf48ed8bde1f263e488ec910b1f2444252f39126247445452f186ee0e42977c8f90c614bb61f8889710754bae1bb83df07214ba631892e7911e24a447c52e58f52197a416c92b10594b8e0778114912f1f5444b4837905a24ac41b52e182d2043296fc92910554b7648e8838a5b717142f752d981e2045296bc8d925ab243c3f952d3826604dc0134131826a04c401352d1825604a40134bff8e4a063c2874b21817603521b4c35706d11a9607782968d3f1a942c2869e961b2c3459082fb05de2c02590cb0d17fe0bb45904b0d85f20bac17b8b0ca59f2b4456684af15914b361db845307714b2e077867b052d4b260f981fb03a94b1e0c6828d06514b1611192c3825a05d2960c78d0f1606dc0e0820ca57f07d40fe81d4a57b0adc90e52b9877e0f341e4900ca56f08ac2c6828d04814ad695b92b925694aee82b82a720e94ae6159829d23754ade15592b6a56b4ad495bc2b7054646aa95ad19d054e47da959c05900ba0832958c78b0f0a066428752af807e04521c1c36f07054ab60178039006a3df2955c22106cd) (ReplayFast.packedGroup 6 0x529e3de87270ed5529635e87a2a947194421c54a18e560cb4a4fc67f0f4552763288276a93717bca4cc7c91041525e43888db0ac1525644b881aa92700dc05154918c3e0972a47c72f065d5236392852b0ed5522e05d8649266150f61a2943ca913500c06954878176034aa42c51d0f56157aa29c34528a5520e9a1832ca90316e497848ab8a9a22aaa3fc3690e9651f648c886aa8f7042c0848026a8f32284474547791ce22c424a5475899a4d82a39c06901a91f9e05185ef0f921f9aa38c72528df063ca19546d84425062a35c22106665062a04d4090cb951a610f8069097615849f5815aa8cf1924a2254658f9223eaa22c7b728891fc640187f0a8c720a44405461a5ae1582a2fd3670fdd5176101816ca8b7089c2b6545986ce201c0ad545782620b92a2ac0c30875514e109851d28315146398851282f705ec0d7544f825a0b8aa26c3e7282b191ca0a544b817a10ec1e3865ea89302eca23c3692842034aa22d42528161972408c811126d510e0c3871f06314ffe0d893ff01a551060fa820302dd50fe09682e4a78b4f142af543d8f5a0da221ac647086950ee0c78510a873191c21c54378bba0edaa1ac17f0a361c4c27e543387ee14429a2d3450c6150c61fd8094a85f4d9c13b542d9222197aa15c3f7285306643988510a84f1e5c25354258426508e3db8368a8431fd4438541f8f720da2a0ec3e70859506e46d8846a8331ee41b49417a69e157aa0ac0bd0871504e96a80d4a823243432f540f8e4a1442a06c647072a10eaa05c87312255026a028560900f201c43854078abe501646d8910a6474c8c06a540391361fbaa00c65104f14ffe96a880ca7fb1f4443e53fb8e2613ea9fcc20302e94f163a593ab923223529d3d3f5271f4b5c06a538d907a20729bcc8e311a54d663eb88d2a6a31f4c40d534183de23a2998c0d30cba4c8e3fb8912a62b0e9425352f5817a0352976c90d0cb94b3607d868505314b1e008801d02294aae3a485a30e951fce1af87f296430dec9e2494586f64e32147c361051d250e2a0931492830dbc998493f878e4eaa49ec02f264524ee2d1934092730d5c9a8493180624e3a497c08125d924ae1ae93a692530d5c9bc438986de0e221c2c36f0709248e2a19358923b0dc497a436b86ae0daa13bc35d04ed0fd61b983f4921f0874590455f8a82157a46ec361258d0e6e1b8839a87430dc41d042cf86b60b3a13cc35d04f109ce1ae827287e30dcc1f842cb86b60b2a164c35b05910c561ac831484eb0d7413a48d186ae4aaa1b3c35706cd0d961ab836486c70d5c1b148c586f24b3243ac03b070511ae1ba846a873b0dc41ce439f86e20e7a1d1c3710745119e1ba846688df0dd4237446986ea11a227ec54309f910e62a38438902f21d440b487390ea21ca431c87510c5215e43a8856909321d4424480990ea20223fbc8750fed07be46e81ee901f237440748a191ba2282433c8dd11891fd646e87f4900f2374403400f90ce003a414c86710511fb643387ec8fc7219c3f147d391a21f4a466c8d1119922fe46888be8fd723443f5490d921e243244fc90f113d21164878844909b248c42648b1924622c248cc931125d230e49888c290bb24c442e48e39276238a3ebc93b0fad230649d88c0915f24ec457489b9276226a42dc93b10b5213e49d884e920b241448c48cb920a232a45ec90511792196482886490b3241442c48c9923a2322449c91d11251fa648e87e8917724ac45d48e1925223823e1c9290f85229649488a48f0725043c14915928a1e0a47bc93d0f0523a64a1878291cf24fc3c148e392721e0a339c9150ce5184647b86108aff238c2bf48e191c215fa40ec8e90afd206e473857e83df206c0f74819903207ba40bc81d03dd204e40b81ee8faf204c0f7400f8fae003a3e9c7d3001d1f3e3e7800e8f971f2c00747c78f8e003a3e1c7c3001d202e10a85410abe2354498880b02fa06bc49787150e92234c49d885b05520c5a9fbc43f08050c4e1ac8312862f0d6418b431986b20c6227dc54309f5124e2a28492892b151424a44378a8e10da21ec547087910d62a384348877151c21d43ef86e60fba1f9c37307e50fb61b983ec88db0dd4236455d8a8215722acc5410ab1156e2a0855aa7b708849ed53d386be4f4a08bc54b022d4e1e2a69386a7630d7c9d853bb86fa4eea9fac21f26ed4d363dc934ca6ff183c9bf536d8d0a4db298dc36f26354c661179318a6970d649a5532986e24ca29f9c5b307212ffe2998bfe88a3153c228450b8a96142a201c37b08051a9611786a485c30d8417042e586c20b92173c36105cd11e61be847886630d7c198432b86be0caa194c35f065109061158240852708bc1494297845e0a5a240c37d090111ee1be847a876f0de41db44a98a9a12a2253c54d094d12962a684a485bf0d8416f42e386c20b8a14dc22f05350a561178294853308bc14c425d845a09721dcc37907710ed61bc83b487630de41d843b386f20eca23fc37d08fd12862a684a089471534251456d8a9215b2289c54b0a25143e2a5850e8a1b152c28645118a9614429efc37927bd4f7618293dca7b313449ec53b786fa4eda98bc54d262d4d0e1179342a64f0d8499353f18b621a729f7c1cb02214fb60ab93eb91ae200e4918802902b20540f753e9836a08329f3c03b070d4f962c6869c916b)) (q (ReplayFast.packedGroup 6 0x1f8c3e4806d05ea4e72aecc5a10b5a3ba2aebc853102557561e6939caba703a43e155cf824254dc984d30902ad3c6eabc883f12553bd6027806c9d0b164434e4e55ab9a395472d95cf05460a9414e8ef51d56373474285b50ebe574a758c13d2b1d395672a8f1b054609ac75855d386c21a8c34f858d04820c1cae8c011003a044a758c03d2b3e3b0c75883bf070e570469f54638ebe1a8a78dd5cd2b3e3c6c73b803d04620efca314e55ab9a0a9c15982431ca9573e1538e5aab87570c11855cd86be0d84ae5c29505261634ae4c01d0481571e1af83611dea37f472d4f1b86be0d847308dfd1e35352e1df83cd1a95571603a809eab870f1c413887f07095706017932cab7f20a411855bd805e170c1e3804f06c21f6c475806d0bde04f417d86c906123a92addc35f123b1884049825c8cd7170c02786090462207c4138821110623843f087c9123a0e84338866f0cd601b42f685ef0c8e550c3d795b9916a23a2adbc60911c156d61228d2aab67183c1f855b1897a33aaad7c3a10af211aaad6c4b119f156ae3ea806cab531f5411855a78b3a1b4449f55a58a8e030c0f755a3910a1f1aad0c7d3104d567e1b0959d8bba0184120553180ee54c4051559ba99206baacbc15100d955fe03b93f3904e1fac0514e2d890a334a714c5c307353896040860f07e5387e03b80a29c2f19e434d4e1386be0d84704c0fb0d0a0a6a702c04327e509d632482751c03212448a4dfd8cf60a526dac075014535e6304939a9a5755fc70082a5053a0a8c1538db51c0a38247168d2b060e1be471285a10222071c6bc8035046237f4706c7e9104537f61af819d038e35e4051807100ea01dc6fe8e170c420972695d57f1c020a9c71682a31c1234ac0178e0d104e08c42d395971c513836abf8e01054a36d414e8e051a5600bc1538e2d2b36387c3f0887f1c2638342d695949c2755fc70082a51b6a0a747028361061234ac017813d054e38b402185b91c264bc2acdc36102d2566637d8308ab2f1d7c34f559587960e1aac9c679299956460e492ae9c270eec036804f07a2384aac7c6c9061156361e385c3009e0e82ac5c3bf0b864e72ac4c4972765561e01e8382ab0b17441db55838ce203a4235558181e2044aabfc35f06c20a54a7b867b1b6a0aec716557d833a0d4aabdc679277555e6324865caa8712dcaa15577868624a2abac3590e2a238aab9c33d06863072ab8c339024e1acc13e82eb059a24a44278868aadf1edca23c21d288d55b601e932d070155ae2c683b52ad311d4254549f8d06527aab3c227025e15b4ab2c787094d558e35584b30db555862f083e4a947030ca515485825e05ba9d5c5170e261eac10a9485068e4eaaaafc04d006201b49b58382aabb04843d8821b02ae200c46b8560aab70664398850eaab31efc38355578f7e552aa10d42106d555560be95538e2a0c5aaa8c5350f7a19041a6876aaa9f1b0c173554d8f56145c2af554b844a15b2aa4c7b91146226c43988d3269a05442b054c7843e531aaa3c21f0ac155163598127059d550e09086ab09255506429885e91ef217447b553f8c8e1972406c90d101954ce28d8ce2a72b12dc667539399e22d6459684b3169133c69c9939519e13276a998b44969b327425d8b4caa7b191c471553b827212a2a9cc51715dd4f1638993c4993b54e464e84bd165154e625784b1165d2d3625c84ad169954de35586de81eb03e407a820caa6b12ec64a553389722c9aa98c51b07e554be10c83430f5a0bdc1b3552d86be0634106552b831a0cbaa94c4d725e1549e0c783fd0a2152f603494bca863062c0629430a9db049ca765525a9ee4ad2a91c0430225548618c951f90ba21aa9d1c34f2745507e110941ea8e314bca38551d831a4ec2551c2eb1545546e33d86a0aa3305a412555178a7208949d05515843a4df43db936710d20daaa5ac8e329694b5e96b80d2aa271f4423652b18f0a4ac2a5bd4b701a552ce108810300d252cc0ae53598a8212c409093590ac1541ea838193052554462da869caa1f013411d5507a686541c14a550d8206083c0d7550b842a5212a84c29926321a1428755078d06143aa82c78f26320b8aa81c89f11b15406059834b274153fe16f86bf053153f605981cea9f709f49a554f984fa0c5aa7bc0ef052553d609c84a6a9e704bc25353aba7561d22a78c2cd10ae24525ecc0bd01762f62a62c21729894f163d593c4a9df0df41bd850ca9db1acc16642a185424d2a1ffc3ff032e1442067d2d50342033aa5dc6470fde1fd444d8911297553ae40b88a29083217442054e99006204aa73c1690221539602685c526a1202e28e880aa9c704bc98a5483887610e42e1949507e54ac60cc9483256153860c08316a9bf1fb444054dd84aa0134a6dc7d3107505ee080817aa8d30bb4a3447cb91261f2aa6cc7c910f1535e3ca876aa9430d7ca5054d5900621b41b554338e4a50caa69c12d02e153460c7852d03a9533e2c185910d41530e12b94c2a99b16c435054cb91862352a64c80f10e1531e05e80d2a8c7518c1c354c58c8e02f499854c38516009aa60c83f0cb952fe0c4818b004d52f608f815aa97710ec1e1865ea97319e49d954b7a5aa206244ec8c3113952d6483865ca9671fc406a53a3831a4e8aa58c5b90d4152be3c3878f0ed552b631894ab8fda240aa54c25d04dd) (q (ReplayFast.packedGroup 6 0x348c99893df1b2a531477a53319a4636ac36b8d7b0b8a013411c85ed00da01ac05d8649029e4cc2b26d64d1b5559760788480ac9b592c2cf964d11e621fc1c05651aca236aab2dc54d0a96595ab2cc679276d595e078847aacab0df49b656538ec6072c29e5651ac9600f42cf838710f21f24b2686c911021f8c2a4854d2ca21382a62c8790f9222043f188771106170cb0e804f0bda5314035564fac9e3652b28c54d0a9e04f46918ef500da3654026964fa7be35eab26c59f0a9a153cac58d9527be35ec2e285ef2c970f3469156478f7a14e4aa556459742590628b8b98aa731cc40cc832ea8ff1eb4389947ea86f0184a1b4aeb95d654e4576563f86020b92b1dd4d90bd953c602b82388c9b08e411d864d0d5a53c2767c0771d9d217642e8316ac6f0a9c15d8f969f4315f4236440fac6e3e8401480152c7e19843388fd7056a3fe4b229019081e1034818902b2c761f9497e829906160c6cb205645ac6e3e84b2381a72c8959262e883b4ac8f01dcb1b80292c7e15f405187e526060fcc2759645883240aab20cd791f8158feb1b963f203201dc7d080e10052106481581a709d65904051564381c2069c2758db52c8311b445287e4ac7f58dc7d08029081e1034818902b0b4e0ad47fc963b2c7b1fac995563b834e36d412f8fc0ac6f0aec7d0c0431f5a106c7d580430cca16ac0088375080a10647d08fa700ee181c39f893b09d64cec47c85bd2c6d58e62358009074158de1ba9303114a23841fa8467085e0e5c24183b91f3d58d61a58298ac671c9428556318b4208c2b17c13d09c158b603b809eac570dd407380730f8558a60b581630419589e27386b909bd58962e2804d0471588e18d8298ac434c5c14b561f80ee181c1f8561d8b860f1c027839eac370f1c94056198b8a543ab0bc5c3078e17bab0ad60f04614dd615282b51fae3fe414c830b06363f04304823126ea4e6aa9dc6c52a754ba603b860725d20fc2a8bc34f2a2d584e01a802f1f0937362d68dccac234ff499b560f905a2082afdc35f039657eab06c03d0b5a4cdab05c7b90abd58263d983672b8e1b7ab03d43d2c0b1f5c43456038df622cab00c8292bf957fe43e9336abf303a4afc55fd8b5a00f411855fb8ec20d4aafcc67108d957c62da86a2abdf052c03655e1879a01b2ae6c6fb0d3d571e4398926ab87241447f55c18f661b7c493887306d556f63d9836a9d0b160c74255bb89d611b2adac33f184154c61ec8600a60b4b7c11c462d84f618b42d685ab2b8d3d2e2c685850c013c562e886009e1f16bc3004f0986be0d846fe4efb86be0d84a7b4ee99cc20d52771c04d00d93986119824a8c5b18b46e6c03d1acb08c46a2c8271a5721fc99b462d84f60d7c1b094f72b8e0aec6e643559a8a359401783550c5a1684695959f1dc63984ae18e5a9a8b359401783550c5a168420d841d080a10647718e7d1afa399c739860700ee08c440f882710464c0c3f5932f1a893b8eae68d2a9dab182449d4d659a5657346b24ecf89d60fca6c8c1a71b6935961aa8d349a970f341c34d11878e3bd21aacd11083a0d525dad5bf12050d565da8d111aca18b42d08d2b2b3e101420c823106aa207c41388231b223bec78493030fd619ae997866a9a8b0fcc051851b25fd0d565da8d650c5a168411883551a3e208c99788270fd6207c9818d11083210146b2862d0b42357c6a8866ba5fe181ca9843559aca18b42d0823110421f24411932f104e1f8440f88830b860dc46888419080a2ed41aa83c7009e3bd42f783a1027a12dc36484830a8a19ac6a28f4b1e46390c97f825f0e8a3aea6a2cd1107ba138a5dacd451a22359431685a11a56567c1b08f150b8635ac1e3804f2b7a08c4441882710420e841cf87e10f923bd403585ef0bda12dc3d786471eaa3c6c1ee8243176a2ef41798ea49a8b106c688ced51aca18b42d08d2b2b3e0d546a28231103e209c41088830fc221fc3e48f0f1a223b3c6c595f12bde0dc42e18ef52bc20e8403585ef042e04843e180cb01ca03a440b88b72a8535166b2862d0b4208c46b2862d0b4234acacf882710fe352c6a24ed59aca3ba46a2862d1a56567c76785c31a22025c2d08355078e013c118881f104e220c98187e107420e7c77a806b042e048405e8423081610847778ed51dc652dc30384f300fe0fca774cd650c5a1684118862d0b4234acacf882710fe352e6a583869acb00bc01a803d1a8a107468f462dab6a359431693052b763ba4ae08f0eab7710743165305ab6a57642d384291edd18b6ada862d1ede4c14ada841b2bb14c16ada862d1ede359401782312b6a209c43f8f0f08363ba2787c02f1e1d18b6ada8da71aca00bc2d395f90c5a3cb403b8e49103e209c41193030fd621fc99783f3014618c428d8f5f08323ba4787cf0f070d39262d3802f046118b6ada95f91b4e169c6b2802f2b7639241188075103e209c41192fd0fd64cbc129809f0c5a18c432487a9260a24aaafcc6090c0e3924add8f2cabef0f7497855f58b8617b2af9c0a329564bfaaf8cd45009e3b3aaf7cd45078e3b3aaf6c01125e157ae41d87eb1b693c3eada8d2b2b3e0f341e08f0eabd319e49d643918b620e42af3c30d1c7157962c8825cabc71bdc30055e180ea01dc71c95bb1da9577e3648600abbb00c41c3936b00d54e36307938d26fd576e018888110f2) (ReplayFast.packedGroup 6 0x1f5c6d580bd01390ae6b4a8f310572181c3fc8eed145a3d8cb418f4309d65a9c97d8f750cca11b4006800507e65aa64478388ad4f181c45487d1112621f41f9800307114beeb538df30ff23bb45168f632d063d0cb4a8f3109d60ae42d28607007a0e2443b887b2606229499783f32bf2020473d8e4d0cf603bc14c831b25f63b12b53c7f91dda28b47b196831e865a5479884eb0572181c01d80e1071221dc44093030ffe3b3c1f981071b5602040d48e4d04ca3b12988d31107e528b62a4854b145a14f40ce87f91dda10846d580372d2a3cc403b82b907125a3e44087ed014528b62108a2d1b555a36b478df2945b1cd43fc8eed006e5a54798968d05711fe620c87f91e8628b47ba82b90c4a5a5479887930f16152c7b1876509d6599639f8cdc8ff3596c3fc82070a9a07e42a5847b276e00542c292f107ba05ba516d6650ff228b47a996a32d4b4efc37d83dd27a15a8e2dc9677808657da516c5b90ff228b410381f909561214789816f00864c861e892f085730ae46d584231ee50ae67b996951e621fe4103854d0f32152c2a782b90b6a107c7b1841b1dda00dcb2c8f4309d61fec6f9932102d23a8c6b4967707823c4c9ef8e2705ca20cc60682c11cf559deb2c8f430a960e0c647887709b62294a8d95f91cf54c862a7854b1966152466b8a2d0f161e647a984af19b61c2c1748cd91596597c63247fb812e07e4100854b01fa069c0e884eb17310ae6b4a8f3100ee3dcc3fc8f7526423d8c15c965b1e8659dc2128eed006e16a499b82b310ee3a8c0b487fb1ea55a8629e969f833a028ab3bd65b1e863dd43fc8a2d08c259e40b49676acf315242a58cd70f161e647a98703263712bc66d47fb8a9e153451684851e264f7c71396951e620dcc3e1804d1ad10ae67ba8df32cf23d0c15c87fb10fa4c6c2128eec8573038401985490a96041c15c819d1d8a1d8c29e56798a9a59e2990cf7326423934b4f96951e623dd403b841b1dda16a499b88810fda028c0d582671d895a7e01b841b1dd94c867ba96951e6200d499088230b5608c2990c60f00ee1fa44498ecf1e86596c6f9803326415a762c88480ad2b15342a596951e86153cb4e8403004211eab4ed6951e8616449db5695ad2a102c6d5569b8a92152c5d08cdd0a32338ab4cc33106a55a56b4b8409012e09bc01a84091ee6169cb4b8e4d00ea5a540ce963d01455a56b4b96951c995a5e2a5854f0c43024c3108402ad2b10247b9969106ea18242d393850f8a21ec185932f0c621cd41a956938cf60a62b48c4051dd959be3b0853c96ab1cd429e44918922123c219843126811fe65aa8f530a92153426f87f91e6259bc1eb8f128ff3101c3fc566f945a5a0c7a196911dda59bc6d585490a9a2d547a984df07761fe4b49841f1ee55a4e03b803706ea1694303838710ee21fc981961f07e60e5c22f881aad2310643fc5683a76e1534b2d8df30cf23dd4b3cc47d055239eab37c4210ff12d563cc84ab0f1659e43858b552d0659bc17486890a922d049988b16ad0712acb41568facb63d0ab44c3cb1ad159be3fc96891be659bc7b98407084210647988dab1dda00ccb46c5a5266e21ec99792fe817f02fc06087c2ad17241434a5689968e1fe429d8110acf328b42a4854d09c259e47a95683945a1e2c2a487991ea61c0cb3ccb45095e2d02b37c41f0ff31fe47b1854b2cde59e2b3fd47d0e8d59be28b8b3e8ff32d1cb418df32cfe1cd47b18a2d00725a240ce834f2d160a9473d867b0532036408387f9119259bcb468526acdf5a0c6f9968b054a39ecb3f9689069e19ec14a966f06062d12b46c6c9095e59eab45d6831be60aec7ba5689acea3d8ab43c54d0a965952b42c54d0a96153c1d883b30b16006c201568382220d44b3f568181de044ab3fc7930f1659f6320876aacf74ee47a956798a922d02b37d66f1eea59de1598ea296ab152c59f4aeb95d659dc5a8851d16a959de28c851b16b559d62a4854b167e2d0428c8ae8ace72d0428b8b46acdf3a8cb3782ab05620a747628df31cf658d633d80ef2c6959c633d86a2acdf3a8c15881111be559ae1588df2a93b030ca4e4a2dacd628b477684192cd7152c2a68ccd0a92333c3c9878b03f208047b1966b0a32599c5cb966f1e6213ac7a193b72cb619e40e884230ec959be7b1854d0a9633342a48ccf0a322e5cb35966703f20804205835103a928b651684071e6128b628a854b0a9a33342a48ccf0a9e32c451683eb19a2191c20f84211ee636ac9c2803711021fb4b2687b5013a0854a02855eacdb318ca368cceacd715342a596698a2e3332b33c54d19a922ee26188bb10f15996b2c8f42acc71fa43ef566186a21daab2fc7b70c8e0874b28d41106d559363da93f5280b501432f48f78e3e23dca7d564b8f6e0d92a08d41110dd53162a4854f00da0eec22d533184421ee43898517068655dc3ecd47d0e9117a6ad4806e8bcb15242a685e5096612e466745e5877615342a5854f1ea635742f285e9079a0f1c7708f0727be0ecc1d88e21008e006c00e858b0b1a100c2408f271e7a106420d841d06e63d3c7ac8da109d6181c015807707e6226444b87d9001e206cb0c80e101d2199415f8de71ce220cc7ae4cf18d9215242a684bd19e136566d5859f2c9659446d0964d007a0e1c312888110f21f243f1887725be36ac36b854d0a9e)))) (q (q (ReplayFast.packedGroup 6 0x153c65a854d199e345429f8489090a10dc4518acd1aaa033440b4555acb23c8479584ef0b6a0dd468a854d0a7e153c28b864119aa32ec23080bf0d461a7c33d8e69053a3a4437d8f27091212142aa8817114610da44fc0970c4a10b2335d65900a21e4c3c585490a9a152c2dc804325e20eec20d83dd07a219ac7908f271e563bfc2428ccf199a145c28c96672cc22e5a335d65919da227c7a38f3d1ab23c0c2cd802b009e170c335888711de0e82335c8930cd523be3ef88ef298a12dc2f7466b8fd219aa44fc0770a92153429f854b0a9e13ac66b8cb3199a2b2c66c821f017a191c3da8d1b1a263c64783843b0c0e122424388a3113e3b3c40b8783112a039c33695129a370dcc29f8485091e34647ac85610b36181c469889b11c619b4a414ced80ee0dccb2c8f4f1e7e3d9c6b18f0d0b36181c015804f0b8612141d0888d110e222c44983f31036119400748018a92152c66b851d0c8233723fcd659012e07e41008ded1bb6074420b8de08e835a94726441789d6105c6fc859b0c0e3b3c44c862b9052154e01a8230882f105c0d5826b1b95105e2a58b98882b13acafc43978cf60ae60778298830b00d40a1c5a1265905066da94df071101e610d8079092101eeb31806a80a3105c0288eed0b7201ec6f9804325e205041ee8f52828305047b1807b1be6105c0288eed0b72010c97896591e86050c24283d11e25050e20b96591e860144776854d0a9633342758cec80f70ae403d85531ea505060288f7280f7105c15c813d0a9215342708d690df6052475140518b5a00f47ba84172cb23d0c15c813d070e2204414805101b203846f98113007e4c746d5405182823dd41c388770e824bec78984170a9a59647a183750a96153c0288cb3199a02fc1cc87c300f601f403f87f880f7152c2a68ccd0572086c68d93590f6a3362028c1411eea0e1c43b92fb1e26105cb2c8f4300a201ec15c87410436105c2a4854d027a138437d8ea3095659647a18d1b0a7e061427584330ab6234c6b481430fad061615c821b114a220c20b96591e860dd468d853f1e625a5c05f818508d615e43308671074239ec1cb866d00aa4c4a1cbc54d0a2e146466a8b9727460a64077966a830b0dd422f839680a3050415c84170a92153409e84e10df63a8c0288df3029235a203cc7b50f5618aa028c4172cb23d0c2a7854d19620ae409081411eea0e1c43b874125f63c4c10d84ab1a3614fc07e807900a2013c0aa88010fae01ee27784151ec501e607e82b90a9e1534658812102823dd41c388770e82086c20b84ab2cb23d0c1ba8d1b0a7e1f0c0c2939502aa20043eb807b00f21fe63fc8f30a72b153c2a68cb10572086c7ba8d1b2bba02dc9ac87b5196d0e7e02b85cb073d4bee7ba83d725f51d0620b85490a9a0ae409e84e10df659647a183750a96153c66b8ccf196a118422f83971e264f7c12543978a96153c1cc83970f86238403883eb0c06100c79841419eea0e1c15c8f53028237cc2a9c14b1ad105060a085490a9a0ae47a9854f196a105cb2c8f4306ea21dc2a58cd7199e118405f848510fa232c44087ed027a04440ce85530e6a149c29d8f628aa7152420b82b9027a04442a78cb50a96335cb2c8f4319c6154c7b184eb17c2194421e88a310e654bc6334553833a07243a095b082833d4c43b88a5082e59647a182b91a361e2c2a6853f0f32152c2a784b1097a32c46668cd30e16154c66a85171ec610540a08df3272a59ec73d867108d5050610d837501c2050405f881711be55322a9c2e9057212c42a684bd19a6152c666854f1962086c45284172cb23d0c1ba8d1b0a7e59ec23580bf0ce239ec9ca8df30282040c5cb968306661d847b18c6309de154cb028366ad0707e4100853b03a54e569ca8416acf7105cb2c8f4301c203a46f98e7b272b0c0c41952fb857204f42a4854d09be323464884b11ea53dd615c813d0a9215341dd968909be3d4a676c4051e61105e6768f31082e5a42676cd69082e3bb415c813d1eea3d8c7268cec8f9f1f443e74ced85723d4c676814b09d65a32726c5490a9a39327bac4171ee710647764ec58a9a152c23d93b7003a16349b84e4d87ba137a20bc03d1eea0aec20b4741ad2e1d0220ac4f7030e3cc4b4b8413082a39347b987c51b551fe6b4b8e4c8e8310547268db51b55105e15c813d0a92153420b86c927723d4c215c4bd2729105e6f98f7525f619943fc85a9266e21f448288810fda0ae409e8695082e3d8c2158f730e824fbc762442b9be63d8c15c813d085659e60ce8110885710ac20995b19b56387c79844178a96153c275851b0e7e3cc47b984170c2e100c6d5807101454bee7ba854d0a964bea3fccf750a9a152c3fc92fba5f63d0aad6c8b1102533b615c878b0a9215343cc854b1ea61c0cad895ad19d956c62a4854d0a9612dcad852fb86fa4db473d965b055237ca3fccf750b524cdc43e890510ee229415c813d0cca119c23680e10ff259e497d86950d9212dcb3d5679857204f43c5879905d21c14b3c84b12cf559e62a4854b19ad4bee15c85490a96335c516c121043612c43d593ed0ab91fe67ba85a9266e21dc452866508da03846f980e701b2003415c8467024221f448288810fda04f468d878b0a9214fc3cc854b0a9e335c6599679043612c49dc86c90e0a1a54174851d02ae04440898801015e) (q (ReplayFast.packedGroup 6 0x182c3068d59006e167c99b88790f9222043f188771106596c68b85490a7e153c1e6845b07ae3c0c02780e7874217bc03686cb0d9e56e4aa140e3879a167c0248d0680f715f424481850902124401b80510b3e14fc99b88771102220c45287ed00f6345479d8d55079a1184236800d0012038c07386110c96027438d8d078196577238dd4eb0871027601b81a3019a0272308c54b0a9e58746b48c8688c30f3468a80370b3e4cdc43c87c910ee4b7c44185770a9a14fc2a7871b09de1184b0e8eff27be386c02696190472557c2f795dd0bda1ab4324811f0d9e032c066934088c31c6c1e68d15006e167c99b8877114a220c440836f095614fc6998d1d08c2341c05f80750c2134762a4854d1a3a32646b4c3d71dfd341e2a6854f08c2341c0078eff009a4f7c70d4611812e1842699c64b0e3600dc2cf933710fa24142be85170d2a1b2c36788e311d2234c69981df0ac11846325842d0c4a1842699c8a10871202640489149a3b15f42bb96389a0f11841cc87c280f712240c28481092200dc028859f266e21dc452857d0aee12ac03b84eb08ce11b40048d071ae221e43e488810fc600dc2cf83cd2baa17b403d806d0f5e0becae74d078afa06142448481092200dc028859f266e21dc45284eb08da039c233812500124c0c03b83ef0c1e181c43c87c910fa24142bb8d070d2a1d0caea8d431a66099c6b74d078b3e4cdc43e88cb11021f8c3698d07027a05a4af08d3c9a0f1b3c36986c9095615242a684e51a0e1a3c28f4d07877614fc2a5955d150602f410f856100da234c68387d69a1b02f410f8737a8c20352248d65b095601442a4854d1db23be476e859d0cca1cdc36486d31d1205a427287cf0922245e1b994951d9d1f3e2a6854f0b8a170c39ece1127be3b4a248c53f1a1e182c02886cb0d9e18343c1890d0c0e15dc01a83bb0cca16746a48491114e1f2432e85ec8923182c29f860d11d222d446d83bb09d601dc2a4854b0a9e119c2368009024a039c24a807b0ac21244660407b8346033403d809c8e6f3be4b2d8edd0cca01442ce8d0f095614fc3e787370aee181c3078ef31c7a1cf447689168e7b1a543a182671d5d1cde27586650b3a0dcc7678895112e24143e8881b0d2a119c23685bf0b82170c39b873d024a51da3e7d65b1dba13ac028878b0f320eec40e87050f9e3b4c1e38d488f9f596c76e80770a9a153c1d883b30b1a011c6a4802b0f9e397c18186a48f9f0dcc20a80e90f9d1206244818500a21e2c3cc870309023b6477c8ee10da22074275965b1db920762a58cda8ff313cc278934089031e640c2878b0e06122402885490a9e167c01b933710ee220443c92df0fc61f2440e84810da61b443678d0d0b8a357402696190472116c6ae803700a2167c04b83bb0bda01b4aee811f042e055c21686490ff134362a6854f1c424f7c678c3e50a92153c22d44819a1a1202477c54d0a9e38849ef8f06903b014440e85c50b8633b240ec0511eba0f2401b859f266e21dc9818f3b103a21e43e488810fc60dbc3cc878b0e06120436b86cd1ad223bc2c68d1d07260f946788ef51ae1347668e92df00a214fc6768f1d11c2183c305860d122a21249b880471ae217b4035937d047135a67ae85490a9a152c68dcf4909d6335c2578ccc9a1b00dc2cf85490a9615e42e285c319da4cdc66d8ce110fa145cb454ced8a9a153c71893df1e3912062408f3b2cb6152c7a484eb19b523be2a6854b2cb920762a6854b0afa1984767965d1e91120601b859f0f261e2c2a4854b266e21dc43e89050902336c67085170a321a546748b9f0cc2199c3328769069e0ae473544818b3e0dbc2a6854b06fa4db407884810cc21a5439f8743054e238473f8e691cb2183c1338e348913061424447f9900a18949764489806a3db4b2d8f3f0cca0144335859d1e5601dc1b980970f1615343cc854b0ff210b47b38607113e1c0c7a786d119a6336c2308485103a1224007489f8f161e641ee8e4d27a220060b487048ff31fe420d8ee68ff3596c79f86650cd61674795807706e64cdc43b88810fda238430787f91c8e152c3208267014633741a38ec08ff3596c79f83730a9a153c40083e9196119ae2a6854f0b8a170c2aace2327be3c32244c5551e19061602887f90cd6122477380370b3e061499b480188c21f0c2aa8f0d009e358a2aac54d0a9e4f7c711804d1ac5122604b842d091201dcb2c855509d63b742cf8037266e22043f680a3033a06ac28d8eb90ebe5a6a2aac48900ee59644008edd0b3e00dc99b88810fda15540514801812e10b424481f90402152c400889f03aa3abc0d58b98913f152c2a68ccd0a9e32cc2da807706e61d7c35180350b1a19ec72f841501d222b4007804707324dc476948018a9e152c659854919ae025c21685b50c4a122403b868903f2080429f859f006e4cdc43b888110fa4c0c45287ed11963b3c20a857d0c1a11b407180e70aaa2e64292809d03aa1cd43d580bd043e0ccc3a386a3126a19ec68681ee8aab025c400842c891359647908ed90b3e00dc99b8877114a227c79a85b5091257e4734867b0c821a8a244cf2b2cb23c8479a80370b3e4cdc43b83750a9215342a784ef09da15546678cb508be118405f84891e4e23bc77f85c3073223843e1864b00ea184621c88a10c2123be2a483d719220f346aa44898a92) (ReplayFast.packedGroup 6 0x376c6f9c2431c29376e2a6854f27be20d47054dbd8a9a153c74593df1c0d36ae2a6854f2c9d365609e81129aef00bc0268d69ab5201b268ec03f0225206e2da9462885301ec21484231035124637d84909a13342414e82ab1cb1342674182a31cad29563f1888c903736546c7442980f610a468440e380f601446bb881b1bf2168407184292ada3742071c0e30852374240dc07b1aee35a4028807b1aee206c0718daa903736f452a8dfb1a3a01443fc85a106e6206c43f8ddb070237426edc07b083a35da52ac07b1aee014452a80e31be616e46e84a559b7a01442d08a550b72374401e8143070d36f630386091bb65a5c6de4df38776038c6e88d3380824bc252aca5500f635dc0288d331b5710746e84d698816376a699c5a10ff20dd401e838710ee238433088790f924e7436486a09a3b15342a586650cce3784b2a8dc29a3720741c04d178b3656da68ac2f719f7055c4038366975f33ec5d74d099b2a106c6c74d078356028a52ad6591bc12076a6c939c90131cfc34a46cb805624fa03dc07b00a21b2c404881c8c1715342a785c50b86182a40ec5a1103a00d4118882710fe0e1c2028ef2913f0084086481d87765a1478c83c71add202603d8051101216842028dd101c655b2404c81d006a01442d088092c7a36d2404c07b103a182401a80510b4215242a5854f080e101444f86311012207c41392fd10fe35e4185845b07760e1c77387cf1daa146c28e8ef914aa0e5c47082851cbd33ee67d85191a012d5628d89178a3a335a44fc0350b422ed240ec07b0d965a5c02884051ca200d42d08e3d1a8a2022365c40900f5192e2da875f2ce118362a4854b2d41105e077810c813b4c0cb0f407b80f6027420b860d00a2166c01a86cb00ee181c40e85490a96209c41187eb0c952076028860d101300d42cd82308d9700d4028860d0b3608c4b2d8f21104e21fc36584191db11b2e1ba93848c9b0f341c2464ba65e028c318819d16a9183601a8051028635bc79a80510c96183403b83730b421f0c11880d9104e1fac32680431a963bca326d69f0229192e40f96308c1b15342a7804f009a182e78c93df1c55155e0e585490a9659ba232c3cd2bb510962a4854b2ca5105e20f807a87331684adf41a3806a58c20c2c3c9070d0496b3c80a281cb08843dc836b269e4f6a04ec07b1bb6027420c8dd1006e01442cf83bf070e107c6fc807710f64cbc2a4854b01ca067429e873525fd03966e8803700a2167c1df80c1ad1e0e1a04ecddb00f601446ea809d0182374407284251bf103962a7854d27be36e4694804d00563b146f0807706e61fe42cd8607264a1f0c23288e0818301ec6ed841f1bf2181c03d8ddb013a01443fc80370b3e4cdc43f837310361c5c06080e3879a34a2060c7f9006e167c99b887f06e6206c43b930300ee0fc443c87c90bda153c2a68dd527be36e43fc8d090a7e196432d88790f9221dc96f85ef0d5223a4450843b0182030c11c409d883237440288d29006e167c2a7854d1baa4f7c6dc807706e61fe4684853f009a0f3404e83871bf621dc43c965925be4c0c3e187c91bc208ec1f9812301d217bc2f695db0c1a1ebc326409d8b3a01340158077079a0e1c43b887925be4c0c3e4823b04720fcc1f785ef0bda1ab406186490c1a1b3ca3c843a80f7025c028854d03f2080429f854f030a01ec6f68ddb1a1207446fd837300ee16740718dd1006e4cdc43b888110f24b7c98187e30fda1f2432584ab0ff220741f9860b0c1a03946ea93df1b7234a402683cd013a1f0c9ce806d0476048c36586d30d9e20240ab40e59bf637b46e8859d006e4cdc43b930300ee12ac40e83f30c1a182c1f787f911060dcc1df8433024a03941d0804f1a5103961df859d006e4cdc43b839901ca1f0a092cded012e07e410081d1082d039609287f90b3a00dc99b88790f9221f44658d090a9a14fc2a58de106fa4db46e180e503461aac9ce41a3892622dc458881711ce068c2ab8520903b15342a584eb1bc20df49b68801854e370a3fcc54d0a9e17142e18db927be3752325cdfb1bda01443c585490f32192a071cdfb00a21e2c2a4879901c6192e6f387030da2122640e8ce10a322e7a240cb8f0a32329a071c59d01c6378433283dd091237542e18480891315342a783b10b7a120648b841b0c0e37e2071c54d0a964edc23d8585002a57da03dc185091201ec071889f090118463c585490a9a1e649e8880109bd12063c587990e061e4c3c585490a96336c670851719d2106c3b240e38912061403d80e32cb6227c2a4854d0a96120468d8f5c890301443c9878b0a961b4479e84eb08361d94b328f5881c7014479d848101c61b4c3688e911e4e12460b493b889031e2c3cc889f0e05038e02880e3113e3c9a071d65b1e42038c64a83cf1aa9038e2a683d11c5a3bfa03dc489030a0144240965b09220dbc2cf803700f6038c7908f3b0cca4cdc43b88e101cf15342a785c50b86386c9ef8efe81c700dc028859f06de596c2a6853f0a9e01dc3258d171e9218441e6893101c621dc440887911064b7c98187e30fda1f241f983f1013a13c40738f0327be38742e2804d2c3208e4aaf85ef0bda1ab4324811f0d9e1fe2073c5c3009e10c4073464b806e3b3c44793368c23596c6ac44618d92562a03dc489030a120424880512cb615dc03d8f211e92))) (q (ReplayFast.packedGroup 6 0x194c2cb48b781764b5c9fa47f98f7224e23e7c0bd0c8e10ea39ec7890f221d92335c7bb0e051846323964c8c1b4b440b6460b842a06ba0d8c215036113e63d8953688c30efc9f3407980f21184b2c84f90c16368479e84190bc201ec7a787fb080a3c9a305c4612cb2182c30684191e7d183630584f908c2178430680fd00f610646d2460d81ce118424284190bc2038c03c860b040e15340fc816f1ac6052c59e460b81ce13e423085e10c1a121428a854d03f208043088b9703a203f403d860b09d610146cc4611890a15242a6860b0a32333a306c51509f2596403c81f9040217846cd807b01fa074407e820703f205bc6ac814b2ce9182e2a6854b090a333227cc41d08c113de07095ba89df1214ac1446180f2039c1c985e119e1117e64684b1192101e62f0846109ee01e4779842909ee118403c8ef30b6a0ad4757875f05620a947448e5f0df601fe33d869c80f3118427b85a12cb23b74073837100f2038401c8231103e01fc71e84ef1b1e102c76c808108bd13be23084f701ce0dc42d0807900fe38f401c96591dba08c440f80e100ea117e3e1804f1a9101fe01c96591dba08c4411932f104e1fac40f88a526060384b4b8ed90c0e01fc6c784ef00ee18c477387350c1901fe13282b51d5d01e62d096591dba343c2f0807b1b1e102c76c8d49005e58c402783c70c0e0dc402385490a7e152c40f88271046220c47087e1265e58741d0866d08c6117c77a87d319ae01fc03c44f79d2216e42f0967701c513d6b228b9a88c3039c219c3bf0b3e55b202ac0551c42178421980e300f635ec01f84611c620a9c15b82b31c06382c70380ef038e4b82230c2070f32124470382e5053a3a8a219c0e7086638442cf83bf007a0e1c44087e309ea039c2198e11077e00f42cf838710f21f2402a8e21027a11849dc44f59dea34ba277c4eb1f423b3a219c0fd00aa38843a080551c421e2c2a4854d0f32178472683dd09ba0c1c38244318d9258ba209c585002a4bc20c2c001070d01562098e1b01ce15342a580551af6108471181851c3a12142758ccc830b15342a585e106fa4db4b2d96591c0610c4071405589de38442cf80e70bc2104c70d83c31a16011c2a4854d0a7e152c2a7807b0066061443b8883114a015470e837d26da59647018431855238c202ac0e1090a333c6668cb1074211ac27b84f5086610c402a86691592334410f87b5268113be277841d1af513be255820703f208042f0809700f603f420c8e2303a2069c697816f02962ba2209c4070bc2102c6bd807b1c465a5c6ff80e707861014708859f00760e1c20588811af61fb46c84143ac5e3bd2073c5e101ce038c0a1965b1c69050e1ba80e70bc201ec6d58143083a104a0a1ce2b005e050c49844138a9a153c39e4147abda0eca09fc02f2c61039e1588dbd1c5600bc1528e692d0e38d41ba82431c2a15242a79631104e21fc4988e11017f0f4422d406f873223d2023c5c50b8638ac2e285c3008e39a403783cf0ade1784152807b1b561074ab687ce808f01bc25585c30b8a081c3c581f90f3217840238dbd02ea1c2c0a88e50808f170c2e280bf008e0aec6764047817e19ec15a85c50b865a1c71a80bf01c201bc0a5802d0af616f42a6854f1be64f7c9b88e2d01ce382c023801d0fb636ac3e1829900ea0c6c6ff40e78b8a170cb438e3501c201bc0a5802d0af616f42a6854f27be4dc47168e0b008e00743ed87e30f860a64440831b126237fc3e780810822039a05fc5c30b8a15bc2f0807b01c636ac077803f005e02fc676883305a2385499585bd0fc2365471640bf8bc217142e182b71bf101be2e185c50bc223bc05f87f919da01bc03d80e31b5605a401f82a7056e39a4077810d038e376c75a406f8b8617143fc8ced11de18443e783cd0062344c2e0856f0af214fc154838710ee220445287ff0fc639a4b438e35027e0384037413f8b8a170c3fc8ced055239a4b438e3511de18443e783cd006215bc1c38877114a15e407f846d028e170c2e288ef0c221f3c3fc8ced01fe39fc689813f0a7e17042bc83cd006215bc1c38877114a0aa473496871c6a11ac24a88b7102e22c443c87c90b7e13bc27b84f90cd6039c47384130d9e182c32d85f29cd315342a78e689cff0f34018856f070e21dc2bd80490f8602dcaee47f98b86171447780bf09221fe437d86110f9e0f340188d130b8215bc2bc85490a9a14fcb2c84e11c6a04f4070838710ee220445287ff0fc601be235846d020e05fc037806d0422012c02495ad092902fe2e185c5040e15343cc854f0bc236f41598ced017e038c14e8e7f27be0b94751c8331c0502fe2e185c51b7a03f49df81490b8617141598ced11de18443e783cd0062344c2b7857b0a92152c2a79659277238d436480e1070e2d045998b3f10ee220443c80bf0ffe1f8c3e4810700da17cc0bf851900961ed44a146118b8617142de8e7b0c2236f41598ced1cfe3a4607e87409cff170c2e285e100f6038c6d5829d0556399447e8eb48c23178473f80e307ba12443084e7f8b7a39ec2e185c5057633b437d85b90d4219ec1528e649cf715342a783d30761344e2a6854f1a264f7c6854e699cca4f7c7014e518db22d1271ac54d0a9e38749ef8f029c5b15342a783b126e20eec023806c9c5715342a78d4f27be34ba6fcc0e301de01ec6d582b31b7a) (q (ReplayFast.packedGroup 6 0x1ab460b5495a92a408ab3cc5452cf15b3693682a723815b2eb6583c9079e3faab65d22d07963fd2b64d24324520f347f856c7896e3232a31d463096a12fc6695463a8c62d12b62c61b04b95b0e28c8c8ead8316c447756b98baa0ec2ad4c5812d714e4ead48b44969b2d349c956bfa4fa4a641e3901e9807048408f8c02851f37fc1475639ac9e58e25bcc33506820d0c5bc4cfb824233eab5ec3c721f9301e17c8c06ad77318c63584b318914e669cc85d507c916be2d788eead73160c32b531386864c4ab56c21306825a14a6481ac96cf0d0419a8b6696c30d0419a8b6096ef0d0419a8b768f3b1e7c3c8879d0f125ab2b5bd285078249bab5ac08501060832b59c01100260322b58c0f7063a0a4a93fc05b07691256355839524fe1252b57c27d29d95ab62ed8240ad5712bc59e4f539ea63382b52c1392c8a0b9ab50c3cd1f115a7e25e8c66ad2b08b411789ff2896278ab48c17f03dd2046389851b02fe2042b47d31d0dc1273e0818b6a9307260c17a89cead1b228443853958baa4e52b45c01f07695a260779590ad0b084c1a08366aaab0be4aaa539f8b1a164432b4811835e20449cf5683823e1ab49845475aa360b8a409d475102559ee1eb84a8acf31aacaba5677845608bc17048ef8b9a180232ac65511dd59be42682bca7d74fac0aa56678272599ca9d566b85ee33ee10c8cfaaccf1a1417356658a7a10b267dc103068233eab30c03f021d597618387890f2e17fc26d870aaca7129425081370769593e1be837909415916117837d0d0a165ab1fc5ff0e1558f6024806aac77169c1185639a5a6129a372c6790d411b8637287730dc158de0c7847eac5f063c0e8561381920832b02c215151d156e2978510836306c42ad55a5894e569425055f7a75a144a18ac715062956c649089190d1e56c2af6c853059957860c785310a2150ee299943aa6134c2436f55db8d5a23de2a188f6abb31ec42b055cf8042007406453eda7da156aaddc13905cd56e66c88d95078e3eb29eac103173923de1ad88f6a6cb4f542af41b1a6ca06c2ad8c7470eee1b7aad6c2a71fa556a60818b9ea6b314741a29358ab4b04cc23f4d998042062c6cc559583f60b9aac5c11f1cfd1f1e3e687c6ab07144428581932759505e3dc941711a155ae3da8560859f214c167527f83d210ea810d27f204155a62588cd0aacf0c8c10645e9805e17a2aaec3a50cad53a6a748156aaab0d049ac460d8b12161c30646638cc62382aa8c5cb074555260cc819108fd1f76017813f078e013c3ee554382720b92a9ac4cb0e154c16982881e8cdf19bc4705533a05a49cc1e0928aaa4f1e443c49513869e1daaa78c5cb29e1540e85182a5225d53d688882a523b9506607b9418a9d7084c1a28928a9bf230c43554d9880a106428854d1806a58f405054c59f560a947ea54bda92a408c80983bd200d5256a4a9259078a49aaa4ac3c107964a027d7c2a51f5d521e08181529f5b58dc7d682a51fad05760ae8fa8a63f4c7c1f95477807208c20aec2a51fa505660ae81dd02b151d64298e7e90171eac4054a9f85de2a7aa37cce518d20bcc6085469963e0bec63e546389662cf2a2cc21928b151862978764a8935124672544b83320cc2985c6ad26163e82a24cb43097a337a95cc68f19cd408681092b9200150f680a902f077e4022a19c05f09360edaa0cc31d053132767a98c9ca7cf047ca3453db8f4e1a3c36f53cd8d5a047c9a053c5914224929dfc7e1107520de38988e2847320dc11c488b9062222c994532d84424cb29cac44500c20ed29c6c86d10a655129c2c4cd29e54dc644183a0a6db0e5424a536b878e0f3492c5359a7b64d3c468532d8f72525c46840a58df6139a050c0a500060282995d36b07094c969e68560a63b248448553138d1e0be48fb52fbac760e1a976c37327194b8625b95ce928b18644a2428f8b260a3a4a0c5a512813ae635e8eb89b3708746cd52d780ea341a404c5a310111fee28a87fa9cab576472a511f8a2e4f12882c2192a913c6e3248f1a9f43085ca5e4f75843a5122405c33d1015382e2e68e0a9af703dc6bd48b7843e22da230c59f08c13dce01b93369ecf169497f4f6386ba56927acc5192a653d4e25e95349e9f0874a434f47843e50626ffc1351bfd3d0e096963e9e7700f4b094f358d7a55a2798c4cd2acd3c8619f95549e331c9caa84f138a62549a781c21328793bfe11294d09ddb14bca194ed9844e51d2762c53128dd389e1b7938491a31ee44684bff8a962ffa02ac0551c4d19362cf864c9d8316a4aca4eb98b2a164c96980270756129a75ac82b02293a8e36294f49d2317342e787a29cff1ab41664e518abe540c21d4e4d831e143a71ed27d24f613ac93c4e238e52388a716c05f076538ae0fd81f303a1388e0c784710a62143a710c01d026655aa70dc6190805382e30985af0b2d381e2ea83b49c07016c1064dff847a0b926fccabb097629fa6f9c0bd086d376e6718c9709762d1a21ec0c30ca210f26d5c2b5054643126cdc36326d224aa6ccc11303a136566ca82a7054a44126cad0bf0576473a6c8cd9123d20aec8644d91854e0a9488f4d7b840207fc689d49f0531343e10c815694e7084c10e821914e513e625784f89a1723244544cf196fa040c58b493984fa0af2498c647017a21c443787f511422434a2580d491df) (ReplayFast.packedGroup 6 0x7541998e0097a71a7c5e88109027a07ec0da818f02ea0ba4180824904860a4c5e98bdb17e230a47004bf18d1e2fc45f9c33d068630825f8d24f248a0f3c7fc4bdb95c2339c5698c6d17b632ea5e9cbf115c232b46188bd3194a302466586492bb52fc6ab992bb0d961a3c8a0924f1ff200d409f804d2b552f6e2f5965e97a34e0c0e846e1816614dc11286e10f7a545c1a886410ed60754391818b29512f0e10e8368958300d4ba58aa99c1a36d2370c4d7099a136425580b3027a14dc11284552a022fc41998ad90dc23804365cc531956322c5e88ac10f5a192410e8f752e720da4314887110de1fd4450890d121e5154365865e8dc312ac26c84cd09ae2b643d3868f17b62a7417c836510da2484a9b93db0dc21a9c3be86ad0bd6305c5f48ad71e8608cc6cd4a9d8d1e2aa46118a9d17e62f0a611c7a70176309c6388c59184617ac324883f0a8e1c549ab823310ae241c5fc95750d4e3d0a613c35d0f4e15143558bf318be309c32883950e2a51e4a2a4bdb8956136426684d715b2312434787a705f20d9443689212a6e323256ccbdb15c2325c56c8cc918fe33d495c86510f660be49e24ad98f5e19245f5891310e62b6463082f906c92b662f5849515b231cc61ac2f92cbd2fc626b84cd09b212ac0eb81690d3e2fc45708c45199630d419a8c80986b310c61f84951869332e62a83351861311664b8c45190331a4630849518e531163d982f923ee41947ec836525725bac066893119752b866228ae1190232bc6658d05066a307e10e8c1e97e32fc46148e011929307e3db8c1e9c0333946358ad119721ea410e8c1f92620da25f8c69f17e24c4c6348c6317e717ac3d38495183e2efc324956297e31a7c9898c48907f192413c883f17d52a765e38a9d2df62fa25f5c7af2d8d2f6e5f88bf317a62f6c24a8bea92171944a51974704f122c62a3835d0ca2380413c44958c8e1ebc2f5865f121624444588494add350840694ab58bd65d32556c12d02d92aa65548aa715662ab455a86470d565ba42f586db124a22d424ac8a109295d6e2c68600ad17163cb4557598c8e5ce2babc0bd2add5d36ba6865e90bb0d440eec6410ed9076e0ee81db10b95c2e436886910a6216cb8582ccaeab090c1735753a93a528cba3c8a1108d01e603c8050a5074a841e39282adb30de4ba34c4198825b62ba8c7b50f5631faba7ccf71a02146c5d4574da63a1b6ab9dc61b2e755b863d896e0adf3085cb7c56d38f5e5b4aac5c2f52b15599e3629666a8ab1944a2a4e218d7a3882760c0311d815d2e2d38552a8771c94a1d55438d8a550a79ac1331e693c4e3968f12aa3b0d3ca8e5375806a4dd238dc5470e3509d61ae8274a72f5c3c9cb5399ae1e4e62b90d7212ad55d262228e06ae8f17542cb53eb84364faab89c42b2e263382ba2cc91192a12bc64656a5ad4a4c5a2e6c5cd0cad55a6ab48cdeae87319c5be851918c95d060ad8807900e0d8ab9fc8c910f551663db9458ae7b12cc6685569aad22d0aa03c7b5280e1972b99d7332e355cee2eb8656ad9717542228656a7db086c9f656c9ad965b22b9cd73328455cde7c383bf1f195cd61e683c125195ccea059710ab670204ad9573180ae4d42b97c5a125515cb62d085a70b5a49cab95c4e709ba04bc254572988964d72b93d0f3029247f2b92d2d102e95c8e027804d22a55bce34296f2a95b00e47ce409f8c1201d4a56809e9ea7518c7a957218f6a50120d8c215036150463db941128495c7e1f1824a89a313449b056cf8f665b3c36f568385ea5a0ab8ec0f508f55b1e2f5865e9ea72c9cb638c9493bf1e5c2ea96532d7125f64be89de8c1705fc28c860a993b32747a98b40ae371edc1b549838b5a55b24bec97d05fa260aa4bd49726995c661e09082a8131ed4a04569f98d65a7c58b571784425c563dc8561269e507ab89ccd309622d12b55d40b284510ae21596ab16815c463db865cae1f0de41bb83e49883310419c834516e9310662083371759277e4ef899aaabb16d403f53258baa557248ac84d127113e63d884af264a13e2431c1fb04060254968485d90ba39fa42bc3590d5a0bbc13e891510ae218cb86ce7f2e17078c18b53c5872a12cc9e29536ae0b12fcb8253c5a78a5152b84d2cd2a755c1e02b823aae0b01a40ac567d86a21e443c4853b2cf933ee25b8cfa90bb2174428570383e615b29e3d3c70b2d2e1619d833d17092a361a08335151930a61a1833d18515c063ff88f4adc31eccb7056ff817a02ec5eb4811868e2042b7ed39f2b521a82b7dc68f0f4e087417c95772b8f571ca9b56f98432083c547519da19e0a948ce56f784421582b7ac63d0b2d538e26894e2ade703ec23f56f18a561d925dccfe907824812543ca87156a0bec53c4a8785ee0be45434aa385d62ee254fcaa3153e2ad2551c2f915455bbe93f84a8aaa3015caa856ed8f563942b75c68f15a55ba63d987af15655b9e1d78062aac71514ab156e587824a0a7a9c13d193a3d4c25f8c90874f0e9c03156e3a1020f1c84541b182fa06c24bec98305e625f2b70c7a718f528269039217077e47f24efca0905e2277ab6fc33b18395b7688b82a523c5558e355868f2aea247cab156db84ae0252b6ccb81184a0cfc63d56d781e2043ab6ac67b052d0c36186892eada71ec43d98c76a1970a9c86556d1809e01348a856cf8d56))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc18b4f6d8b0216343514123867a048a79fc18f0a664d6c13681d49e571aec3854f0d89761582777c6490f6a501461f4ee7ade654ea755c21929a939fe2fb85fd0b2d39d69c291c7054a43ea72dc5ad0b424802723c58b0b06180271cc2f906861a3c15e4d8b8d760b8a6b1c4d702e518b63168d6305463aaa6b1cd6304be09a41358e391b163bbc6d2cd7925fa207cba54d638c5a0d7c6b18d8b05463aac12f826b1c723bbc2d3974b104e208c3f5932f1b4a0d4c39a88569b4b097c71c8035033a36d26b1c26104d2358a316c62d1cb5358eaf38eaa925b086410e8a8490af1824318455580ea1f0a06fc5551dce107406f484b8a9a153c1ea97868aab215c6b140df9ac6369401a892d1eda16ac06f8f2b0462209c43f84051dce212c1c340df925a3db42d58da500ee0dcc2aa80350a92153c1188857103e3b9c3e180df1cfe01ea496c92d0aab15342a7804d009e15526f6c4852b1924b66d28793040224b479596971c8e01d442b8ee70b72596479f83751e1a036406f80e91cea37b2496cda506e601dc42b8ee71e1a037c4964e759cea010c1cb867b022a0cbc1a786a29e1b00d42a4854f0fa6209c09f80511cff0f7c22d492d8b7236946f6807b00864baa42bc5ad2ada212e1dd854d0a9e0f341e080512f0e3c3206fc0e101be39d4b438f3e8ffb1eb417c892910da56c443542398b5a0f2cab641db83b615c42b7823904a5076e11881db103e15dc97e82528597168409f94992c2d076e982823082470bbc13e86ad0e2a1e9c347970d1096247c496893927b61b743a3859b0246217c790831703ce060442b86590b7e00e4118882710421ff43e48107097e17b2091c68f0e2a1e9c13e82ef2e1a24b43a387490d5a247c36e859b109624e49ed84ab007203f4b8581db1252214c165958b1cfe171408c81eb0246215c32c970118ce2c7c113816eae03147425c81072e0217b20edc2ef04fa076ab86c84f10b65c32bc5c91510bd4d3e61f934f2e355e2635c84a0af0f17441d856538cf24e1a0cbc1972ca55e16097822302dd185ebbc86170a211006bbc859708021442bc1c6770cf23932bc0c35307ee5142bbfc1990e620cb2bbec93710e60da298ac6b9099e4c5230bc37b0b6a185ab29c193004d4c2e23886bd2ca50bd617a930aa99353241b3545183325142bbdc5430a82335abbcc7290e5a165abbbc4cf19895dd602192f0913f004c44f57738a8e150465a57618a8e150cbb05771add6069c44a88cb0a41185e30b8596aedf2214714460f8a8e150c040860f07e90e962a385430a8a150467583a519815db61358eacad1f5d34b47975caed71ae43815769ab123d12bb3c8292e955d963049344aec715dc2f75761910e220c449887707de000c1c356eb8a8e150cb75575f8a86151433284669a17150c2a286652eba342c233575d8a86150439f851eae9b151c2a1860707d938a62a385451c515bd645e84c2add701dc1f753fda7fa5b3ab72c1a70a415b3e2a1854501c211a2b63c3ef2d1f4c0c46353c786ee0e2c9e355db91065632ae3c04f073956ae97e807d04aa06043e155738db20f3c2f9485d8a762172ab1c01d047a0a4aa4bc60707e551e64469417905204fa232c5c5009a21dc23292df2a1d242e2698c2c9027030c48540dd8442505a06dc0dd01b6037c40954218d2e1a6432a540186c21aec3d1530b897e4c2a39dc73b0cb941960309064a78b1ae438252b3a56609029c2c2bb054e42f2989d17d230a0f1c7db505f854e417a95dc1692b7141962ee83b49f431b042534e9ba93e0a5274bcc970d1e3252706cfcf1f920ef47e34e01948e1a3c521467d8d0219f43d14cf58d7a1e8c34084a8999719dc33a87a299931be44594cad843a1eccae3836a99571c9c1984ca58186500264dce9b1d2e0832645c7b90442525a640c6b70d6a165a63fc21d05e253547d04c738c9224aa630c6372de917ee10e85fa98b30c14a1f4c458a2a1fe22fdd42101a917d62fa85fa98871c94390878f099e19ac34c95a507524d7a61fc7b52a8d17ee2fd935e986b1eec3b24c318efa197a616c6b9094d30a623b8512984f0104611c5b325e1305e2c085852ca6569423f801d076930261d896b917b717643d14bd39d2218025e7d573199516de2db92f0977349b4b72902495c32ee49054ad989661252564c7bf09b215b2560c24302d92af610e9738953b17acb478bea8dc3160497846cb844a14dc05986e117a2540422c84550ada1efc3d29647027a067434f8bd303aa0ccc12f826b15922a7464b86cb0d1e2af4846919715824a8a55ed6bb05f20d944348ad9190a2af46168bcf0a8e1944aba86cd2cbe326a56cc5450d56320c6158bcd0ca255d254ec5370dc2591c112856d0f7e115422c950101661e945e981d506662f445648a9d15c22b642598cd49593089429b845908aa15b43c687850f0e30244554a9d8dc214dc1128bf10166591c2b687a50f0e1efc22a84592a022f4c0ea83330d3e2f443c687850a922f6c56482e902be09241068a9d18134e149c3927f00b6163406483ff27752a763478c092d762a72604c36510da21bc490890d18124a842f596ce981312ccb9e8bdd0c922faa564d361181212ccb9e96bb159232c42f58c3498131a3c90d82f915392fc618092c497b714dc11286e10ada1efc22a80b32c8e1e9422c950117a6) (ReplayFast.packedGroup 6 0x5d945179253148640343519267131a430c14b830522a1430e86182bb239d46fe2558593004a0de411394d308b20a5c50891bf077a3652933ca2f2f7612d451c926188b2284292ec6bb0e0d403628a853514720ccc806896aa4a728bc36484b7095e263451c92530a6a3802929c5870b261a842558025239e3d5414b51d98e261eb43a451cf86f20df48ec8485239d430e1bc837d2186121485f51bf86ee0de41be91bf090a46f290dc37906fa5f228a8c515095604b40b88227222b25ac51c900d9e8e27ea7d9c2010f45105601e85ad2c221052767c6bb05c138f60c683289c1b48d41df92429a57209c43f8f7288df15142a1846e937b0adc15a9114912f09a4216446da3460a9c90d43f3885e116a160c593004a0ddc1bc89bd2042092412283f3057e11b4903915105820a5c8e4446d87e60afc1bb8379137a408412282490b26009423683c123fa451c1608297238111b61bb8379137a40841f982bf048a09242c980251fc23ecc16082971c190fce1f9837906ee26f4810824506f60df423694951a560f0492e9261228e107cb839267106213ac44b8e2504c64602695c379137a0ddc1f99021048a40047d9803d0b5a34aa236c3f306ee0de44de9021048a169c23690011f6600f4695d7071a5620c2236c5a706ee00bc1e091472c2a5c1a1f9c37706f226f48108245201a494c8a880310b5a3b3c94097e5210210841bc837b24f2181c1bb925300620df493d8e3d2d4e4cdc43b92df2606543c1f98579001a11b2bf2c5ad1a8b3514ba54ecf86f245441be927b06ee494c1bd9279083e108c93e90811ee621dc96f93032a1e15dc76757e38482092abf0c5c310391196232864caecb009400c9764945b145c51657df8f7e516a4dec9bd14215f762d28384afb719244e457d9a67e0e1a995d32b00d95f5e3c787850e0d26f622c89fb06f20ddc1f289bd14c21ee4b7b88df10e64d342ff82f914d526f651c87b5137a5bdc4fd49bd8f6a0de41bb83e50bc22364486865f0c8e192422989bcae0f172cb8357d58e0a5f4e3c78766a87314bca1c57d18176087c0694487890e13eabe6c12f2f994b9e26f9627095142ee85d92e6af9f087ca03570f8bfe5c3a50fc37906fa15042a28547144a262450f84cd2f915f361bc837d099a128abe5d7cb14c61ed453557cb8f5e1ec4530505fa0be4242a1cc37b06fa58ca491c9af0a3a28e244ed439113a248abe4c12f09455f1e35c964e9593089c56457c58d72132cb2757c1816610b2bdcc6f7299949561e39254af6b5ee451c97b52f8e085c4b557b592d65ee451c97b502f206344f48359031e28cc2a180b303fa28fcbe197c10c4a5efcbe297bd2f8f1b2c4c657c583de2444b8889faaf735ee44fd57c386f20dec321864708a22872bdcd7b501665f040c78a33031a27a4bdc8641148d5f061bb837b08595ee611083392f71517ea63945f29395efe05d89c2af7712f425897bb14861ae451757bd86f20df408f81212f6d5eee25584b12c9e28babdcc37706f610b4312911eaf6f274ca9d8a2eaf6b009400c80b303ae5ed40ea551faa3e4d2abdac22302255ece1818d8aaf635a4c96680f7022d534e18294d2aa5b088ca96562f844658babd7c6f30f815eb600a80130376066abd5d697259a4f72928d0eb05764942ad8c7a30a0a56c2bd4c34b27c55b6e22396b2832b0654b6d5365842a14649b257a78f76137c38557a58122100abd1c6130c2a1e8ab09d6b52c255a961d486c52d495e862da94a4af3f445415390c4af3b0acc1559244af3718fc31c8596aacf0b64ab35799973a31a466f935919cd5e5e3dd870aaf2b03ec98b4bfd8a5e045a585cb0b05da2ff2bc9c1332e115e4633c847eaf1f1e5c3c4870aaf1b1a5c34c859697fb0bac58f4b0b96160bdc5fe576583960452b86c5d90d720ee2b84c6b9094911d61bc83a90266129423a8596a5f7167c2e292fa870316941c05701814e227ab7ad2cd264d5a5e09786b909a61292b48c2150a32157aaecc21f2bb156ee36295ba903b0f3440e864cabd757ac6bc5541867a09f4a7d954129d9565e026959688c7013c1ba88830f86118cac656878bba090c9938240abcf4ea42f755d7887e4192ad8c67d08fd55b6b7a8888aa7f10fc1da54798b721a8a9f9d4792c3942ee15382b7057642ea973d2e7054a0ad48dd52e7a1da0a8c8664f5b89b605ca75dc0bd04260d5c2a3971b2cbe21c4b488eba9eab089c096830102e9316635d8c589d7721bc486887111421fd43db821d2a7e191c05e859b0872034c30380990c624b9ca4b4e6d823e575cac54e43866e5092178c2f12e65378eb8493269b3b160c2c886a2970b378c75d8d9d170a00d47ad8e4300ea4fcc736974b1ea93d6e6f1825f1d752e166f18ebb1eb6378c75d8b851b3b09a46ce4b858b4e0d7c6f18ebb033a0d4c5c287352a4318c4791d76712052e161af86090c0e390c48e8f2296df2de45c28b6ea9ab02cc0ea54cb80ee341a736c26b1cd9529633c86a29cdb3aec6f1cde3054639b27adc26b1ea9378e1af83611e123d6c15d94f71bc552661af8352a80b5d9411853e98a9a5292189c17d062530c64158113022a05849f441dfaa3a0cb439586a281af16b47b940d181a2077c06b46e38f5e21b44378921121a30c437153db86b6047c40b44fd8abe532c27e5385866e50940be9520a60b)) (q (ReplayFast.packedGroup 6 0x14743a5480586860d045d0455994e60d8a1adc7b72ca10bd617a8feb078e48b217ac3c1077e3fd2160c9312e35055e03485fa819f16a41c3402589b227a200cc35b0582289417a84d90ac6135400c8a11147e15641ad898d2f7a5ed44b5833300d251644fd401980320bd401284d90226158c4d78a33131a0bd4be2855906b6257c08189c3145e5ef44b5854502ae01a4bdf88051f4e033ca744a3385ea13545084a25947228944fd4a29878e47e2512c55906b6322a50fcfdd077e3f9250ec3c1079a48222acc35b0ab227ec11082ab2e2915661ad82c105ea156426c8a388ab315644c649e98a6a5f7a4e9c45108b5271e12689c5812e09ba1bec64906f91cde05e873690a31e443b447a7879a462a2acc2f713f512563df84d52c7d0df6119827886f70d5c0bf960686ef1aec172436d8f56157217ac36d06ee0db4a1c82f506f628cc4d7851914710dee17a8a4306b626bc51c955513f50de6018932a86ef14ec1bb42f586f65f3422c837906fa54ec4c682f514210dee1bd845514390dee521835b08b228fc5088495145d0db61b68a4306f60df442889e9148e51443d38a330a861c4c4e18559143a274c4e34559948e0df41bd836d13d25144519871314861e9c2ac89c306fa0dec1b689e928a228cc2a188511486116451f89c5142115664e18a4706fa0dec1b689e928a228cc389854314861e9c428835b1472145c2ac88d322a2238a4e1c35d138515663d88558937354ec26e42f38d5a0bcc36f49238f1e1da21b6c36d13720de41be89230d9654ec4c682f524c10db61b689ae9373290c4dc87a70e2a0d644288a390a82274e1ad89c312d628fc61f864926f1248e365845913a50db61b68923148d24ce294850a924706741ac8a4306f20dec1be87150f4e24cc28a89230a3628cc428896b147e53bc285845503f607f43c78a1d2f7e5f0c254854711d228bc22c88a1281a2842499c33f14861e9c38a836d06b6214470087491266248436f82f913f527662b1842c938f115451c49b9948e0db6a1c836c8f8f1f1c036436d86b2290c1b68a330a861c7c4dc845910a228444e38a3e93a70d6c27182c085eb290c4b58a3f13a61ebc2f582f486ef0ddc1bd86412f81271e3d789c58c8e17ac98349b9943a11541b6497184325c6a428ca4306f20df44e3436d947e5f2c39a835914860d6c1b689b914ae21442a089c512e2192410f8c3f1dde234ca0485e30bce272647187190e3a4cea4dcca392f9626e44b549c78d561ab4bdb49b98e3e150c1ac8a4306b630fc46989c70d5626e24e3c35b187e234c2a18a4306f20df4517953b13a61ab44dcc8e30c92270a428c37906fa1aac3568850933f4c04b0b499ba006403c1df9026932f040c305495f841e085c4af4993a1560a9c85b498986860be4468497d8242343a4bdc21f271d2146525953b13b10d6e2558851243625f4255837906fa214425181f306b6593c3c3856d243626e44c9485189560d6c42889892fbe25ea4c8c7bf0ad92626517898908b225ee51c8a2f095e25ec5214855abda217a428ca2f10aa21424c4ca110966290a4bed7bb131925ee4be897b145d25f6255970e91cf0c1c7ad45938f5a17ea1adc59306b6239a4bdc4ad1421161e1ca9454890f1edc32f435b88b2164c42a85870a6a09ec50884b30a2a290c52385370a524f744d78a3313a611540bf871306b6049c4b58a3f143a08443d480bd0c8e121a42ac459131a12d45084593895628bcbe3921b10aa27244bd859290ab0de4255964f0f2e0dec1be84a3040611440fd878f0a26430c1ad86a724365f1c42a897d13125f2c4c88a6314b629c453597db0a821c4c47488db2d212646107837906f611441ad84bd14ae28945308a670a8605fc3238713279a030c4e349899326266c4c88989143e267c3d887132d22265ca9e88d292fb12ac90d898d09565f1c22c897c90ab14d442a49c9931a26e6bdd8a3892fb284425f8a4290ab12ac90d898d10aa12f451c485589565f1c521458790aa161c5174851947212c44c645878b0e2144473c515147212b450884ab147e0ddc1bc89c312d61924ab0964c90a314dc4d745938a6e26e22c3c5870b2612cc50884590b0e164c2578a388b272154517458790aa28bc473897d10a20674012801906f20df452185350b0e04548df898d0206437c24290e28b0f164c2c386a292fb145488a88e7868227ea461c17f26c92056acd8bc2890f150c0f7881511d2230c243485589560de41bd837d2a76593c25197c724361a9c3c78797023207ec101851308a225f486182cd10aa239c4cd8a5b145240344dc820f02fe3d8c4e4500d89565f1c90d899b2f7614dc53148e78956593c353837906fa54ecbe3921b094625f408c90c3059a214c1ad900d06f212ac1be84a304060decb27879708a207ec3c785130d4e28cc50e8a470a861c4c3d388e722a3191c51f497b8956486c8a8853712f5454625f9260a1870de41be953b13a54036255837906fa128c0fd837b2c9e1e3c289921b2f8e54ec4e98a43131a28cc1ad97bb0a8628e4b2389af12d6083c0bf97bf1cd9214628a84ab06f20dec1be8333201a54ecb2784a32f8e486c3c781fb0a2621444e98a43131a28ccac597bb10aa28e44079647135e05fca86485193a6290c4c68a33148e3804ac587130f4e1d2448c8850a01b0ccc2c980250b0e) (q (ReplayFast.packedGroup 6 0xccc1ae895f061e259c4b789650a8e030c0bf87130a3651fc1b4889d0c5221c4434886711424d9c47193fb28aa52742e38950861f25ac0ce8271066620ec187851b13fe288460f8459142520ee185883b13ed254633492ec907726fc05d87a90c9209c41998abd2ade2f0c3138099013621c4434880f0fea22849b3817b121e4df413c804d273620ec3e983710f9e25429d5c2710666278c4b58a6713fe282c0bf87ab275529764b58a6714b94eae9d582bb26c9543ea519455293a32941e28e25113222443f188851dea12c499454ef86a209c2a6fc0691f59530e940816ea98316c43514e0380be380aa5fc7a90d1e0be43a3947d2c9552560cc87312ab611f4196500d85f24032a46d34f03a151ee11193c1039d516611985db0ba601e2a2bd78b29f550e60638026a843152c297930d27961e8aa06c17f27f6537ca7553d382fe085427e53a7843e4e9a9e6c4a11d461af414b432186420d4a9c7cde320ca550a1b6c7130a2e238c469836ca6f31e5c3c48704a6470354069804f005601dc036966301452fae10b806926462faa9bac35103ad222e02195808be7222cb8345f18be615bc2f85373805a57ba5edc5d517b5006600c978ca6db0064bcd4c618032318273fc0191cfd185e00c861688030064200535f80325de20cbc019032d4d3e00c94be8beb00642fa4c438032310a640c01919014d0600c9456a6570064a10530b80325c92431c01910c54c1600c94c28cab006432a4e0b8032382a980c01928f54b4e00c937283b300640ec52d180324d7a965c019259504c600c8130a5030064968526780324b4a013c019004d165e00c8596949721b4434885310b6292a49dc57d1275202676a95c31011297e117822b14be2732930c11706a5494e10c97409f6707fc7d9521b843a0daa538c7ad14e1121e32484869e1b086c78651cf80c25a1a8bdc58d2615459e110934e92af1ecc4ab428f8b2a0a3a521c19114853d563dc96f699f7135c7aa455b8e4a156a614c5a91ee524b6110892c93d7064c61449cb8f725d423a0d6a30e8127162d0937492af0bf467d428f8d7e0a3a1d3c0c7074d0b3e167886c84e325a44fb8a3b043a09c44ab4963a6ce24aa138c9f7066a27dc117822d04e24f4c4df896313d6087432489c52e360be417589caa22b0bf425e8c8aa18719241ad50998046005c08a4fc58f7a52324abd42312ae26fa765c2a32131297e9e7897e942f507c9b4827892ef278c0be89a492eb1924b9c496d842a4dda4a3c6490f6a53049be430f928e147418749479362145c4d9430f8a36294a138c9bf22ce0ba41388a0b14da25e432487b7043a25b2138d16713ee09c4109821d043225744ad8a5b06020c1c4b18961024625da138c9f70f5a459c174822f045a0dac138870f0ef21c5419589eb138a258a138c9f70f5a459c174836b10d226fc1ae85950b120c3c180830706861a744a38271142e25d44bb4271937e08ac116864914d21a3c8bd82712281285e43487ad137e0d744e28a6912eb1ab43478ecb11c5251e43487ad137e251c4ed89578c922712187c9f70f5a459c174836b10d226fc187894712ae1924174896d938a0daa4abc9951f8a276a4a3c9bf045e08ac4ba89610c9256ec86190e312da258cb3c8976861f27dc3d6916705d20dac187887112ae285c4ad894710d2216c438880f13ee459c1248343222a258c4b58a5b12de2574513c51b2a19285e1b589c5137e02ec1b5887106ba265408f81ef1ec615045138a5f0bf6115c0348a1692af26fc1ae87810c9225d44ca80bb023e07ba187c86910b627dc8b38249137e08bc116817906520c3c32489eb12ea255c4ca83391f8a44544ed4fc5845e08acadd90e3149a29a425b96fa861f08bc11681790652079c0f2886b123221a49b389f70f5a459c12489bf06ba09e413b88e30b92473c90d86b30d560d0c4e5830f1f8a543cb0792529397272c87189eca4a71eb401782310686169c3498746a43725b44e28a4ca39f21a4117822d02f20ca442d822b2b76486c4a38963239e258290dc22f045656ec434822d02f20ca442d89c513b627ac4ab91cf867244524e2c86f121a21c43fa89bf045a5c444e28f4ea37f1c3c38987152d29462e42d86490e2a0c5caba82510e8e18a49d251678b2a08bc2c486a325694546434936710e20d7405d821d12560b1c0f750b7862e42dc18c5115937e08bc115822d04fa459c89391b9062e3f141288235027e00bcad5881ea1c708bc11583031d9d430e117822b045a0cac194878f2b29271631289c4a16f09449d2490b825e242a188c3e7086d0b1632f85e104950b0e18882c3058a4d02855c333288d403610e835a9feb02f42fd4fe5946a26ac28c8a30858308743db82c09eb70874b8d4e01ab76138a5d0c21d2eb129c619c8bc294d7492c15391b694cf08bc116834d27a5298e49b88731e0529862ca85890d45296e117822d069638f252bc45925e1292e98282cc92d706644b54a478f6617ea457c395113622bc21d877d26d9290e1458330947f125ca1b497d896225f251cc6e90de61e8a519cca9171a146c6504a2f8b8a16842f74a258f2e1e243814a118d6e177a4fdcc8f1856325c646954118011f663d687d906c927a628e87f89387097c19849af8b965cc24c6c21504260844558496b845e08b4398833092bf084c10889648e97) (ReplayFast.packedGroup 6 0x8e2558271066608bc011822b002e03f40b4810d06120d44add8a0b14a229b44ce821d0f6e1aa60908d148cbb1a44347822f045a0a9c32e86a9113a45b4368916a8d534184368905c8cbb479c36891de8c230c3c138822f0c22197434786910e2e09ac354471784d209c2354c2a72352227482a465d861e184402b842f04e208bc11591ab227209ac134922320d65d2c40f92fd25be4c0c6bc961f04fa4844b83843f24151846117822d22ca0a9c8bb44fb82fe289a279d5bb0611123650389f10bd62812187c27104d6015c2c48017061e1234530876125e209a41a8842d07ee3f9451a8271066651b44fb44f18f6a197a246c45300ad122e05d93a688c7146ca06430f88aa015a161ca450d1e29020d0c6f92999015e1388333137e0d7451d8649061e15043da80570d5202ec10f83e903422af4ab79717283e285c438886910de1fd49b3890d121e4df4243802b009a18242cd85c5079e18c447c890111f64bf496f87e10fd61f246bc961900da36d42f7817d058639b21f4c21f01761ed42a086491146226c42487f711a6241c9be827901aa034c61f95790cbe013401586090b360f3c31888f912024bf496f87e10fd635e4b0c806d1b6a05f49ed41a19476015c35489f5061e087c4df87b50a821924a0a87cf03420fa4a03940909e213cc32e43e9937e1f9c1f483eb06e602ec24593f5274e22dc30888d30056013c2cd85c3118218c499d88f90e2e56ac23184fa891726fc3f3821f0a3213c4279848b298e123496a88d92ad5122e1b9821f137e02ec3da85410c9209c4199835d09163bbcab587370b36234c015804f26ce216c47195eb216e09e2245c3930f6a15044df864906ba08bc11584ab1076197c9838911120e1a9c2458f6326ce046439c82789077166c2e183c325fe23e448088fb11061fac3e48db50bde000425783a08fcf0fac10f80bb0f6a19249be945f108e4d9c46d87f5120e5a4406a95790cbe00ac2cd95f28cbb12ac1c989bf0c920d74117822b1e361974a5a89110d4e122c7b181190e730b1c17384a713a9123610f89bf01761ed42a0864906ba531ca5b87ef297612349b388e304f20b1c2f941a18d5228ec02b89f5282a0c3c4df87b50c920684423891126fa55e432f859b0b9106864df89f5043e02ec3fa80d301aa1ed446d855f187e15041ae94150f9e01dc1e28739091a07bc0d08525118e4c0ca4b8e25128d1ce605d86490e72241c9b3937d04f2389497b93288e731924abc865f292e4bdcac646a992ca015c4bc8967061e26fc51d864904e20ccca36941f04425ce4438886910de22849b3890d29465274243859b29de257428c85c99c4a4c0c977405792d228ec18787b5137e192413883330176087c2e480570cba5024a45911f1222241c3fa88a126ce035401589bf2a1e27d202bc9f5137e02ec02b851d274e1924a8588d326ce09e4026885b043e1ed446d86290a8209c4199835d1ca20dc48df88e9275605f485b4057937e192405d87b513ea1f9ca1689bf0176192410f87e7108e09e49be86270c521ed42a0805711461fdc06a80d3009a253441d4057937e02ec32487e7108e09e49be86270c521ed42a0835d282a1f3c1b9808100ae1aa41e3883b298e22dc3f785170e72238ca4186b10d5e17ca354c9bf108e4df4a0a808106e61f3c05d864904f217143138629043e1ed42a0835d0e6e4e9c1e185170e723894a4188e911221aa4476483b90c209c419989bf06ba00acaf58db50e2a1f9447495ab216d1f9e313821f11b61fd4450954d01aa034c015941500ee4c422e3c6290c92087c05d87b50a820d74438886911b61fd49b38c3f0abe0354069937d04f21ce401583cf00ea17142e388e28b9326fc51d8649061e02ec3da854104e20ccc1ae9453157a55bca369717283e285c314873910e221a443788e30fea4d9c48685c9121e4df4243802b079e01d42e3c6cd0fcd0c3e4df8a3b0c9209c4199835d061e20ec05d895b129e288c4aa8a0114ca151c3db8abd2ade08745e18c1f0c4e21c443487f511424d9c48794150f9e4df413c93230056013403b85c70146257c0f7494f907628ec18782710666253c4a889a8929f1164365895b04e229841a5883b14760c3c1178023002e253c4b0897f00d2044c7d64961937e09c419987b71786307c43889870fea01a4487494f937e02ec32482710666286c4f88a0d13ca26144a787a9157a55bc5e185470e2a0bdc314862710d254546cd85fb10b655d4127802b009a028c85b895fab561f924adc30f04e2257c4ad83511351257e13883511365256e41d8a3b061e09c419994ef12a3269460f8459134d20ee1878a3b04e225744b3897310760d444bc483b92ca1ea44df86490b12005c41d887110de228448694a32e220f9c31285370166295c216483b84e20ccc117822b06ca54bc17482eb12b64f3c4b0430f92d226fc05d8a3b0c9209c4199883b0e6a0c3ca0887b7157a55bc5e1859b10d24d9c9be889d9e46215a38dc5ef1d6201b2187c27104d209ac41d8211061e06745008977213227d451d822f003e163c29a8459076a27c438d8d95072a27f479894df12fd1c6e29a89bf017619241ae85950b12005c35092f1004a438c216897f139a0f9c08f871a90770c3c0ce835304e1171e08f81210be50c3e1878a6714890c3e51d87a912d60c2c4df864904e2)))) (q (q (ReplayFast.packedGroup 6 0x18441998515040e1e2c2a4854d03f208043cc865d0cde1ac466a80b32a02074461e8c6d0e3e08843dc85e7182a1a9c17482f905c633a41cb870709565c5a353cc6d0a9a33543dc871f0442179c60a82070f322344434885b269609ec17186a705cd1b362578ce88d630d44308466f86a2338a32ec611066614542a4854d03f2080428b8ccf016654040e88c3918ce03f432e9541181e1ac4119965b01fa15342a48ccf0d4e3a4c33784851b791ace73584851cc91ac610385490f320b9c13d934b10be216c42688691c7254bc6708c5916811a9e07e823305a2091c03c807b1b660a9c6bf466f8a9a1524667854f196a082c10381f904021e646c28c9b05ca01ec1f1823319220e546de465d8a9e152465a82070f320ba41758c0f05c60b9413d823317c24d2c4208ca48c2314540fc820129a9179e35982eb04fa5c2c1b345c79e920a9c73544eb9e4e13ac79e458985763d222bdc57b100237ea2bdc2bb054a3a02073c04d009e039a143c04f050d12f629b9556891b02cc0eb430f8576432a163c6350c763202161caf7097a2f92143c4850296038426188b911062294ad74251933e5632099d3cd0266128a0c3c5b10df201fa033d34328a1015e437890d0f521924a2995790b8e197a029d06b054e415200bc0171475008e15d90b8802f005c3db89f6802f27dc033830b04e226fc134826b0c92008c161828712d202ec02b833306ba162400b821d2c9654546cd887110d221ac42d8919058e0c3c1a9848d1296278438a825113ae150c0c381ef2aea014c85b869323151236138806706160a1c011826b0666592c434885b058e0c3c1a9826900ae162400b94fb1462094629883f704a10c3e138835113550b1e14382710666592c434885b061609ac161830f033a0d4c3dd89d102fa09c4199827d29f60c5c38787650a5e28c2033c27100ce0d344f3427f8e4a5182033c9bf0c92008c161828712d202ec138833306ba08bc1168067141627844f7821d0f6e592c52d8a5d10e221a44dd854302fe45440f788e3023e049c387899d14a20cc418384d311c9019e143896904e21ea403389e306a60674163406785860a1c4b48057085e25ac52d827f00ce12344ff817f1349123624689b128a61154529448d8f5205fc163c9bf2a2a192405d827106663dd455e85fb005657aa13fc271066626fc4e689d71342592ca8a8871125e219ca1a406794b625ac011828712d20c3c4fb89bf0c9209c4199964b00ce1dfc8a8406784e20cccb25886d10a626fc3248d9b046e21a443895150f5202ec03381eb0a860b344d889531eea2af4a0885fb0c5209fa033c21d0f5226fc32480bb06ba07bc471811f024e1c4c524898f13621ae4269830728a65564529402385860a1c011896904e20ccc4df835d14d227743248067058e27b44b58a590a86281c53387b72c9629bc4349151106d0b1e03382c300462774534828712d2015c13e89bf0c9209c41998589002e09ac1348a070f6e592c6cd88691496216c0f582c729f655d452c8a6f07ee14bc128c42d08a64bc2033c9bf004629a432482c313ba2564143896901760c3c02b82710666078c0f3817904a2281c3db964b2a2a366c436886910de08dc429890d0af6293c24689ed04fa05f416686a70d62538c50c93571eea2af42fd8d1700ce15fe3f28db48af726fc1ae822f045a1acc47196af0e1e0cc44f64251937e19244ee895904e20ccc1348a070612592ca8a8d9b10da08dc11a885304a227b4246c96b14b629640bf89b684a301f40f189bf045e09f40c08251059a46ac82a86b10b5600d49a842c38046438c5204287804608bc11582e9050e3b3c9e7899905ee281a143c28713ee26fc32482e912d209c4199822b043a1edca11886f121a0b12143ca0505d6276a127c6b90e0d008e01182e905f20bbc17d8a5e804726fc4b480bb061e015c1388611049209ac1348023049e28ec32487af0af6123414392a10cbe4c7416142878f5e26fc324822f045608b42f385eb0bc60a1c3669197211a4a8c8f0915d04ff013413f448d891a40ba2bdc9bf0c9202ec1388333129a366c523900d0af615d400585eb0d210b0e3d789bf0c9202ec32e82c30dba179c2f18287091b1b244df80bb148e114c2464287850e01343484287937e0d74117822b045a449489a916304f238bc304813f108a207c337878284ff00ac03a8609050e586413f828126a10a1e418882d0fa60a1c2bf4691827e00bc40f882710424b7c3f087c92c320afc38d42c3845e08ac11686cd23364aa481791e90586458232ec7af137e02ec117822d0bd620fc8cd92a9205e47a436e82c38b4e182402693a4849f09c4199822f045612ac1278a050f662f0c656886d149a2484add82f313b5093e3d784ab04e20ccc117822b13ee592c656886d14562484add82f313a1008e138861104d209ac12486c912d20c3c02b842f045e1a3c348865d00463eb46c892ad049e28ec2f589f7137e192409e84ab04e20ccc1178589002e459c6cd804d00da1f6c3f18883110258741c38d951cea0f4ca948c90849f1b3c348868b0d9209c4117822b061256ec161834d06a2093c5028995149a255c4da424f8956178c515898b00ca085c4df80bb06ba1514090824f12ee269408194e8849f085c1388333137e59aca8a8d151292268c127825101fe4d42161c6c90585) (q (ReplayFast.packedGroup 6 0x3a0a100c6a708663aa415d8dc70f321e2c2328e57040e13bc17294f7061615ec3838201041607e42e344ef848a13ba2e3c7e7193515ee353825f1c6e119472b84331d520aec6e380ef09de01f406f8e05084a56447448ea70f8a3612277c6a708663aa42328e5700fa037c15d8dc700f603bcac88d8488671a9c2328e5700fa037c103854d0f32153c33d84ef00a201e411982e510660a5c00e87370ec259c42c085b907723a242198e8a89df1a9c2328e5709de16c433d807d01be1a8c3b0873689df16c435384651cae19ec117807d01be1e843c982070f1608043cc855710660e5c172832f2a361a8ca2c82590031119615182a504f61a9c03e80df08ca13bc6e380e3199215ea277c07d01be4fbc153807d01be155c0e586a71d52539c7ae827b2cb6171c09e86b104d236cc36b807d01be155c3b18f7b00fa037c27787fb88323be2277c3cb1c4e557c43b84ef19d9119623286a71d061fec6e584911d7e01f406f805100f601e46c4842703923abc08883c9027a557c6a147fb8d4e092474147f79ae23be41e08f1c8f0701f406f88b30d4219ec72c46a78d4e1fec3c180ef0fee0acc1558ced10023b323f3c2070a9215340fc87e6900301f406f81cb022a35c40218ef90782260a3c1c29d05663a02353c7f705d2081c3cc80790b62200437b86a728ea1e0a400c2e90f32081c40082e50fee091403c48018fee01e42d8807d01be596417482070a9a07e42a787830e6e05c43b0880127be0ac46f38de11baa34a414e848502a20f146e1807f0bfe2ca2400c2b11b711fde174807d01be1fdc39b87fb0ec20ac414e80e31b8616c4b3847fb85620acc6fd47f785d21e64103823305ca01f406f878b0a92152cb2d8783053a1fdc3fd870505e6381415982ab1e923a0478e8ef91d9a0dd407794f70b9616b40e58425052e0c6c29e8f7b0cc2394c39a93ae8ff71fdc1748799040e08cc1728783053a4ee49e8813d07760ba43cc820704660b9403e80df05660aac7408d711d9a03bca7b804d005e1094ac8830b063601b47bd8db31ca61f6c97e8d788fef0ba43cc820704660b943c1878b0e0e0ba43cc820704660b94174820703f205d458647e782ea5c4a3c1c2e900fa037c41985571a111d061d98d4e8e6f1cdc6e382ab1b951cde15882b51d051c6e2a6854f0dbd13be45284ee8dbf17441dc46dd85da2fea32ec65d1aba0f04770446588ca3b341518e808daf1e4c10086cf93860d4a358cd71054e34e232ec3c5077a35222f6cca901b62cc22f3d69d080517962a6854f2f0d162677083cf1a9112062408ca28a7f121499444eb93063b82244d7671119119615382b71cb110a62a5854d0af659542c48de085e715342a783db2f0d036e25884bb193d01f603e86cf01b61bec9dc848905d212ac34485e70a92152c180974308521ecc179892710e65a149a68b9a81b71b3c32e807904661e6410382e50852036c2a4854b0bce0bacba144298bce15242a5836f96d6303428c8c0e81b7197403e8051008e13ac2a4854d1d12167c06d84e109be1b241dd8d1a81b713ac74486cf0cba01e4028813d1a7a0f34aaf407d8d9e197427586dd00fa082c10385490a9a07e410081752e263b8464d84651ab901f636e84890d9e197403c8051008e13ac344853f05d217942148ee11a3235741b7864d0b3e0134018955f10ee21e4aee92df0f92085cb0c96250bda047c35680bb0f5e4c2436f80db124a247c3e181ef26ce01f49be44298dba122432e82e900a21ac42f385150f26081c3c585490a9a07e42a5854f2e261b5c0b7974301fa4b3c03d84290ed60ccca2381e5017a5ab45c946dd8cba1e2c3cc870b0d92014402384eb0bce15242a683070e360444071810317362e5c2588ee1103a357232ec6cf0bce082c10381f90402092432e86f702ea1c6c0888741193635740a48de68cbb092410582070a9215340fc8201091219740ba871b2e260bec64d44898bce152424444eb89d61cdc02844eb840e1b740fc84eb02de1c6c367820b04021d046ae8de70292092464d47418a921534b8986f90e82371c0a88d288e83052c0a68d3c8e6f081c36e81f909d605bc38d86cf2cb217840718405083a1cdc0a58d591aaa1fec69147378d9e596479e8f270ff6368238dc5e72ce91c5e026937289d71c5c02186dd0d9e16e4b2c85e7040e15242a681f90a96153c0ba811500421c6c18386a10b22100c27587370e732e6c5cb84af173d1cde36e86cf2cb21c6c2a7854b0bce010c10381f90e2e05d408a80210b720c1c3508591080613ac2a4851902fe338412482e901fa179c2a4854b00a201ec36b96ad2e851c6e2f386cf0dba081c0fc871702ea0ba42a4854b19ae2e6410a83070a961534666854919ae1a2427c8cda8e2f179c08846dd8e821b3a32ec65d0d9d1196028846500f11b3e3c587930a2a1ac436787648d63179c358969a8d9f179c35886412d351ac62f385490a961ac4b208b9a8d6315242a58b548d53547c1b146a7840e07e437b816d277112ce2598cce8cdf19843328667276e39aa32ec6f707c64f42308c2190d51179e30883330a2a15242a681f90402152c2f38cd7199a02cca80835103a230dc6328cdd01fa0884ab88c0d0a92152c66b87b904421534666854f1966081c3cc865d05ca3d0c1818b3f2e261aa232ec23317be030c3288a168bcf) (ReplayFast.packedGroup 6 0x25863dd895fa5a21d924aec2ef17f5256e0488186832f065c2874959a6be142a4aac67b1cfe55724a9c647177d25461bb82e50b9e18024a7c5a70b5644824a6d55b1239252e93384a29293181c98f4947863a0c8c137494185764912493c2f3052d142628488ec923f12d467948ed8c3a100a460d35f0a212276019964290cf4b34a14965490bf06843b2949890975e7c15d82a523c1210615282b1234520fe28e851717151ad638386b5052d20ee7f883c1246920de25d8c8a905b07d4a2e482b86c204b40c34801860a1aec26d85ff2f2d1ffe062845a8ff70c1c26c87f7844e4b0a3f3d5392de51f5618d92cc8f8b1ef4295856c8f47127427f85010f43068400797488f331ef429a856c8f270f5c51f478b80ba01640c347838b3a4b6a3b1d54308f91d0601081128e6f0f8438dc1b3030d1b5e35c84d30e0d1aceace8303264d1ac604781868d4f084c17b94868cfb0c1c0b9466faeb61a6a007c00f1c0519760078bda8c67003c51c45e5801e3a6a2edc00f2c25171e00797a28b13003cad8457b801e54b22abc00f2acd153e0078c308a9b003c319454b801e58a22a4c00f2e3913ae0078cf4898f003c6894491801e2f4a232c00f2d6910ce007867c8863003c6654429801e3022212c00f25650fae007940087c3003c75a4337801e3a42179c00f293d03d600780f4841b003ca50420b801e176a103c00f25a50806007930c83f3003c96541cd801e20aa0d0c00f0f45061e007820c828f084c19b94c927ad050e0078e030769041e22d83b101cf1efc265976a81c719ecb1140df895a334a03ec5cb11c101ee58b8b4706722c4203cc8210f9257d202acc4b09622c4a028c6651a2d011e2c686a0801f039c100807d01be003c02381cb29cd011e023820105760924071404780aa0e4c007820b00f208042a4854d0f3237ec01c804700f601442d081072e56137c364813d127e07e2083c04707ba003a03dc5490a9a1c041f084dc808f01e46fd803900aa0e4c00782010a9215340e685ad008e1c040fc87f7070e22043f18142808f01e40e6805100aa37ec23088810fc621e43e48d7100aa0efc02380791bf600e400785490a9a57542188ef480ab003c100854d0a9e081c9ef82f300aa01440fc804700f6073432683cd2abe21dc43c813d25be1f24b0c95d5057e563a03dc54d0a9e39ec1e98581028d003e0d0800f00f6061c2a4854d020e081c2f285ff2e25081e03c8dd505763c72083c07b020e061a0d0c0e700f60682007c07b00f2039c03e80df001e4fbc214400f80fa037c00784190cb9003e0c3807b001e041a0fcc0791ae20aec694410780f21e2c2a4854d0f321c0cb89400f80f6039c03e80df27de003c0c3853f0402041c15d8206839b01e477c82bb1ba1041e03c82011ae238c46f681cc801f01ec073807d01be4fbc44488bd0fa222343ff8187090a0dc403d807900fa15242a6854f03f237ec6b880e1029600b4083804f078a003c235846916922cd426383eb0cda1ec49e941f9857616ac0fc8d28840f091c6dc41f9805e56fc44641cd848e014203dc0e700fa037c10381f902de072c07e813d030e082c03c82010a92152c29e8735039a109421980ef2b220454008849109d6119478e807b1b6513ae2a6854f07760f2c3a0446588ca19946ac955f1c6912466c78ed300f71c6c03d44658b56561c43e89050d2a1b44028871b048e353caaf8e148867061c03c84650d62397c73483cb2abd1096073807d01be072c07e84650086109c08a80ef1afe3994425807a839b01f406f81870416106403c83930cba10cc073807d01be081c0fc816f039603f40e6842488671e2c2a4854d0f321c0c1f29744884b0e4c2a5854900fa037c29e873500f2039c19984650a9a3a043588e5f0d6619bc2d58ec1199a333c5cb887d02fe24149b287b10d2907362a5854901ce01f406f820703f205bc0e5853d0e6a109409e820101de56441238079039a35bc11c8ef2839b3cec32e81cd1c6234bc70e8e11009e3b04242894110ee15dc9b841cd8cba260c6a48edd09de295429f418781ce119403e80df1ce2061c6f381cb01de564408a8da10022010c03d871b1e0e197427541a180fa4fbc06f418780f20aec7ae407981ce080403e80df2c060734028818700f216241e483cd1ab9061e0e680510b42039c03e80df0ec2155c100960308ca16e4351867b1ce2171c69c4079839a068403e80df01ce0804b01818700f209ac4c18d491b1e3b84779814b2e961f5427741cd81ce01f406f8cc90401068603e80df0a96039c3b08549039a14f20c3c0e700fa037c3b085570402119407181871b85039e219820108ca01f406f80e71a8634e415a867b1a5203bcac88d23034201ea073c57b01ce10cc03c80510402119403e80df0d4e01ec07184911ce25a246d046a78866080423285490a9a0ad475f86fb27a213843c183bb027a16e42778eaf0fc6220432640e78af6014421980790b420f3c07380470d2208022e3c051079e12ac0738047040e15242a681f901c605bc9b9842b2bcd10ce03e80df08663b3415a85c71eba35c411c87fa8b8f11947408dfb01de080403e80df02d256449dc8db30e0201ea219c2b7086615ee124820089df00bc771443388ca396415d8dcb01de01f406f807b2b223622105c45d2cb2596c21442018d4e10cc7548201056e))) (q (ReplayFast.packedGroup 6 0x3a066248c97068a2e222f9c4850be5282e88982a523bd0d6e1ad8a0a9cf730d439e85de9ce3338c66b851b173539b62678ea29cd7133c6164e69a4e20a9c8e14e659cca41ec0d4903a9ccb06ac0d290f49adf59a466a41c583f635ba0ddc1c50376061a72fc7090d725e24bcb8968949f1e5c5274e599dce138272bc299273e131a67ac0f319e9394e0e681129ca3488415391a69c6f1efc3de869e9c6b1efc7954dd5863a06ec1a94a099baa2822718d0d7054a469a717c98321b938962d0949b046138863a886a29c3b34a4a9d4e1badaa19ec5aac0f701e62d5414a4e1585ee5cca708c7bb0e09382e5938103171129465288e038d4618769cf84308c33186430e445f88be2c9a6fdc8ed1c360faa517c10302b101be0378a2e9bcf1a641034de18c3e186c4e644eba84e13aa6eacdd524020ef49044dd587860f248fc4dd1a1d20aec9274dcb99262c9c5e68c01043231226e3c7bb0ed1370e0fa8450944f0d845134dbd96d62df45748b9d04322d9214dc3232bca0a6a6dcc18d194536ce3c787850e0536866d0891c8d0f1e5c3c886870ca93686bbf8620935f18244d74d8f8b4253426c4cb9b172e12c45744d859b0a0ad415190c89b0b46e415290e89aff45b415290b49ae3474c15291089adf07cc0e74a578aa2295a1bdc1f527f10bc6109837a843308641784d5d8b4e215a621c5f51885050601b814098631a0c61849eb8e5227aa6acc017004d082e119820a938b0aec4e24815842220521bdc54306f5077e0c681de85e31924178474b8f561d2a2abc3610aad3556b528ea297a3088c5e84d4f845e4c126a4c2b5056e436a148c0c9030d06460c882909a87427415291289a7305f4a864d2f9a5e0d0c69c4d3f85c659dc0984a5d94ba08ac16f4d3d9626040c5bd4d39868e2e02697cbad068231ea402c80518da0d1c5be4d298d0a55249664d23acee4d0268dc2fb18d5301e17c82f7168926164c282eb180d34661e291f89a2b09f40be8a4a9a27260c8fe46dd8dba2c2617b82eb1611342617582f716050a461388291065d33d607b8186896712cc6704c2599ea0d0419d8c2499eb2e0419a8b7499e70a4c710829499db36ac87282a52369336e6718c390672319a494c7ad2cfe24a2665cb1d096a31ba664d6c500361e72148c25905220cb2617c80526592e3e93384a4901732bc5c7880b185d328e047825c81bf12e406f4c9fa4ce125c0314c9b8d725e5a506ca0d03411ff61a187fc9897276c15a82f498630c7c14a4c15863e131a604c43129992fee3c8876a97b720aca0c93ce84170d541054bd38cba28e25dfc7ad0e8e51f4a974baf83f602540984ba5865e0644493832a973f0d840988027030e03dc17348b1818622c25c8c51d171128b66318c67162e31b45168c64971759cc59f410f839a043a34dc4310d3513ae2758fa10b2d11de23b811696ab0d7c0c34a33807e0f8241fca33107e5b0c5c84b4980be04bc1dc4b478b024f92281c5030a7929be9408027039a05c2536c04f009a44f24d7c371135d25e60078979030d29a683283b11c5a553a533d5bb20ca3a8a532c5cf0d8d29867d0824094bf2f04a4e8c5694bb275c17149f193ae513a4f1c9f113c5296e02185b693ef275c173472b893a068223aceb908ea3cd2248c5b10ea21242198c3310e5627da52ccd951cea0f047d64a57975e147428b8ba494ab1e5c3c487068e5f1cac3978e7e94a75e549934a4f8f1e293a528cc810e05293e31189d6949b1cc4a254a4988625442523c433275929163478c7894834f545a14a3badea4c5a51cc00f076d28d601080c8946310c435085810d8d28aeae4829693cb1d544f24a2793ae0682511c78f063e0b8a509ca132e6e0f34b8c49d193a24362510d02324d60f3494f4a1b8f760faa50cc12b00c5284e83b907d078e3e12099d34302651b7636e8b1c8c2b18543958596941b4fa4360859692bb257463c4a0b962e318c2588c66940f2a445558acd26b22b4a502d6e31f1128066278069163927fe565851715a527f610d8a7893ef1cbc2cb49f5a10e41fc1e08f90933f267c7d5814d204527c69c88f7d029a3e224f7d11d21f20f347d549ed89be1eec9e249e7886603d49d649e58eba06824f1d3911f0115960e285650451278611181d093bb19741da49db93b643dc7d483c12201276e4ed83cd077e3e7a4edcf9d078e43ba4ebc6c30d7e165a30ec61d034127569f58f0c93a30a948d449cd8dd61bd40d049c3879e0f0c7c349bb9cea3eb41e68d908eb7191c47b405580aa313a3a9c7530eb606824d1c6ef0dfe06824c2cbf505de314a36ad071130a41b2369c9a30da6493c36a92428da71b4c36c9244936f088c0e749b5936a48b41e19224936b0ef41e49238936718b469f83cd1d8526c61e68fbc935754cc9b59007077e404a3d3d31313561e9c7dc49ab877e0f047df49a98786404a4d3cc912d862e224c7c16102ce061a17ac2f5131e48924d2d08b2d4241e24d1d1f723ea1b448f845df8bbe4b424d0c6bb0e09267e0a8814922252676119835505e60b6c2e3859693331eec3b349958f1e1e14382498fa4720f347f6498b844622aa4c3d1f70576433a4c2c3cd1f050a46148859692ff3204103497989360eca4bbc2bb20e925ce9cf8e0a92df4d3c0c3496b81de009a4b4c5b92949259e53f8103152125962d085a72125) (q (ReplayFast.packedGroup 6 0x189417483090c821f0431f863908a6275c6aa82e7064e5c4c0778d6f22d628b4969892999163a422efc1370492098c13585df12520c0c1838db30222371c40290bb2d92459493849298bbe04dc124826b0c822014b6492ca8bbf09ac13686250776177c1818307022236f44c18e2e8bbf09ac1dd86250c8220142298219a5a6491209bc24304c609ac136813703ae08642ef83030daa09ac1318e3d0c822fcc6e689288bbf075c0b492c90612139c27182251dfe1b14add81d527425bcc25491790b2215a4b658d7a843309ac136813703ae0924121826304320c0c37f86ef0daa38f41dd83d70bbe26ce5f98983125346b415392308dab53dc35286818d0654aa2efc2710c7a177a193c1d704e2595c9d9818f0b1a161434081d511823b140fb935d23c108660eb81690612116427095bb22724b0a09bc2490486098c135826d0c4a0ba4a738641064e1b241818307125242ec40291652442476c36a8a2904323e2c0d3813721d2171484d49298956098c13583bb09aa42ec503979922ca20147268a2922ce39c2193c64129ce12ac124826304d61894174832702d60c046e890bb100a459496591db136628a450f821d185e465c2b4845522a232ec969870f1251374619383010c82539c255826304d6189417483bb09ae42ec503979922ca2014726919722ce5d0a193c64129ce0924121826304d6189418483612566139c27181390d8a56ec89c953b100a3744965856b0ad2171cb6582f303420c9c22392d324620f347fc4327830e0c9c75352cb9d2e4912959c30929ce09ac13192b308b24b2a969ccbb0d1e31ac6728ad1174232e2965c4e125870f5ca9d52b3a27242ea098c13105cd177e3b487910bbd49c6740922084332e745748b6504322daa935c5ad0b56168493a4cbb98da339c65d8ba115a549164c19230a473499c0cd80270952016c0c352358526179414a8cf508924e7a915c4d509960eca910ce4d2413325c5c4851b191d478621993b2a3b73fcc91583cd248d39364c1922a9adf4c647264c3d8d9a35bc28b931a97e72fcc63683351879465e1748c6719be338c5cd964b0a3621a466b885b2a7230e438a8f21232e09f46708305181d474e28b8c8ea387088c8bc51a398ce468c19a93a3187146fe09784a523731e1c8c54e919d22319a195d5392de60cac19486812a9146a60c7850c93a710244e951a398ce0d045cd519798ce52fc67151958e4e17928c5c78f0f2e28328c0c1d503164c02094c6a5052e04a40b75139a2725bca8bcc1d727420ae28bbc7b51e3545b606f9744a2d740949368f43254144e6a9c92cc875318e41d4932505e64db2535d13914d54596a9c9506a2a3454414a939f0bc945461978ba503fa4e7c7bd513d9b6a028c03b9178a2730adc15191e49c13382415b82a323c1382692282a723692d563c787970f362832259cb55052d037e06f84b299ab44e467147e78fce3822528c6410c7e114c31c8a508d9b33543668ce2a273303c6678c392a82335a2edd41b1949070e5e482fb15e106e60e181b90bb544d62c0858b0b1a0ae44f84ef39de651ea88fd43d2e6a496c1e39274a2134d7c28950ef83964f2a86bd0d705f20bac60950e3811a4c0286dd6fb199d435e5fb82ef18d5433e65382f9189d432e7898e230b2d230e3dc88c2a1732ac417c8adca16f022c4c75099844e2ab2843d2d10ecd41de0078187028603140134c1b801e061c045802692bb257417582f9183541d64eb943ea0c308743fe4ef3815a029c94093b48d63022c358420d841a3bca057c0af01524a0281dc0ef098d404e35c9534968b2d1417c8b16934b26948098f8d07923e12809c3cb079e41f2565c3b32e1a54d2514cb7d18ca146c6364a1f95222b2c28d8ad2943b28a450e8a1e9fe33fa41e592049fcb34647dfcfe11f7e47f2684c01d019233d230fcd0916260bb45fa4325864a187a09bd0dd103a43a2063c137018d3f7615b92049f7f0f0490340c7818e5b9a665cc95164e0bf46244a29a40228a47ed4baf84062eba5acd21d0576435258ccb5916322c725acc2fb05ee31e258cc2f916b12c2628d8cf880ab015466584bb095a2c62583cd09161212ec25682eb160d26c68ca89b12301348e05680a71a453ef67a9870c9f333fa415d8f9897730acc5dc4fb985660a747eb4fa1a33e0a9c9024eb984b2165a68cceb91a323f6a41dc83b24513afe75f82008c3f187c3994ef9a0ca3be27bdccf5052d3d8e4c191ec89d704bc50684eb0f2e594cb6c4f5d80860f82754d79d1d513d261e78ffa94631d4451881a09e870f344c14b4996920f9279ec5d108a13cd600981149e5708b475a4f2783ee08140ba4f238ba228e278ec3370b2d3c1e4eb82e49df3550c1d88e2d0bb20b9277ad29f2c36408a779d48f0b2d3b8e4eb82e09dc3167c2d2921e9dbb186c30f82009da7010c6114ecda7be0f92761c7cf017a522275ac6f10dce3ad275fc6770e9e530275cc3cb077a3f7275ac20708625302758c64928113abe07b832e9d534ccc8f84ea799ea0a62732c29726865e4a717ce65245638bc0d3906c9d375c6c1b596d319fd03960728c909d173a2c8794e93854a46b24c9c993054a0aec8b74e918686338a745c2a523813a268ed82a5221d2de61a98e830a792dbe5bc8b6f2b6a31b2741ca4d04be5dfa21eccb5087a2f82072c0e51891) (ReplayFast.packedGroup 6 0x3edc1e79184812303e404885070bcd4986aad9260a6334c6498f531b8b1a161430097e2a01750dc125459d8b3a402a7eacfd5054e40c298cd319263a0f1498d531fa2d64c4c1538fcf078e472298ed5ad205d4c6e94682a723994c661e183cf1f920a9c80a5313854e47728f1d2a5054e478a8e5d1cb054e4a22988c5eb0dc5402e36886949f5340bc15d8fa8881f0f0c1e7900b081e3e1a986c7950ecd4c260c38cf5011d27f649689fca60f24b4983821715614c1e49689fd1639463e3038609231d45461fe859682673a8c09949fd843e27f2493d151124d4c160da810ca587020c064526b9556322c5664a7394e62b9a8f9c40f203544f681582a71fa143b681282a71f9d426e84682a720b932fe2a085450a8e32fa00cc26b003125fe4bf9074a0af082c12041918042064412e4bb189b61a7a516d32713e213824bfc99d13e125ce31b897e91bb46dc14e91f28c2b185415590ec8e830a6c95992b506be0bca00cd22100311a4634881a7054a415a348c2a5236d08662d086908033106c00c420d84824b0a00cc019145a083200cc5ff049600641f2959d0bba4f841318741272d083632080191692237431f863904c6005c10c824b20ea17e400b88e508b2114c3e08973041a0a6a5a4c5ff0e11086600c8017046609141aa93e10e120f9446e85dd2b3a2d2431c863f21364e5c10c944e97570444963944f0f3900665d580172e3e006451641f9930647fa00cc23306aa1bcc37485c703f21d34105801883f3171c2da8f6d08a607e25d5c26d1762136c5d58111130d3f762298bd4975709b45d884db083e075c39585ff132a098ca9592c9033a0eec00b83dd24d618fc204829b175600a44c18231104e1fac60a913d20d930561558fdc853754944c3408f811e0a6a23bc785182902a605494308327064c23b50138f7e404a284c0910a114bde1ef8ed292d708bc4b54c9f8022327a23ac58508e93c1e3dd94209cab08449ff436d8a860db2248c7590921275625d89d492ab08bc4aa499d845e267239bc03f0e6d19be2d8866e8c2f16d430b4c158f2230525dfc343177d2ec620d8bb092db1fcc4b64bb1883e2ec265cc2b323d92ec646e8bb111ba135c09b971f04660d5422986410f82261c0b392c7146a005472a92b4976304dc31f801728f6088c08592c92a0207540c59525175718e4783828f047e4db25d3cb33196a445465c4b0996122eac5d88517174d4bbe4c3841725694ace4c386a525690c9e0fd8203064d33f69a781d496132c2428e851919f93abe14b8eaf0529237620d845925de04dc00b92b511ba044272ac137002e114c1f196b30496395472b92b726da4acc7bd48dd81de098c46e86a50d020a4a46ec13701de19043e0836104c6114c72b92b311ba4db2977c137130d4bb65d782e2a5b731ac6458ce0a5a70c04556457b85721a94096857aa497260c90250ed8566492a4c3d0ed1a92261a5aac78716a94af610f96048c2b4af48f9432f8c2a0cba876c2b105560acc87652cb848a550a5a4c4d7044e115c5a48174a5870f7c12547418e824c9a959c5f9250708fc12549bd99ea0a4a4a0c9bd128149c642994eca443106c09b51e1a1ce0aec9254941928243928e9cf7d05763e428cbd41903a1462e1139484a3030f441ee8ea29c5f38bc95f8062a2d74a0c8124e0d86124c5c5a649ff93fe2b324a5c0f1129526d64da8e0d245145962b487c0a2bb437415d9230a2a30d7c1495139a1ee0a948e2509b8f0e462c2ec88c4940f281c17a4f8b8ada07cc6164ecd877e3f22753c455076537466e881d69d0b40241538fc680cf019c14a405b80b60322681ce5909e52c265848d02842b08542b04e71a5424574b0c90249c5f09c48c08bd0946b4b1c1f08a35022913fe21984fe9c030894651c1d52742328a6e8c11301da07526e5d1d3192d36f630e86a09af750dc98b959c9adf0cd45dd4d5598420cec5be42d7a766595c2c688c085231e2c16b829089e713cc2704d059d0a27dc18441cf83fa07d40e74cbb888e0f92617c4571d992dc61d68ea294a35b843d587b51a09177e2ef81a0818b0314a1c49238b8e5b2c0d04851866a2dc21d4c78910a10e9e3c38922826f04dc13582630c4a30bc37c86fb07521904af8938106060c1c1d343a9826e30bc37d86f50df209ac13883bb07522942617c137145b190434f4a299c020c2206fc0df2041281e15b911e93d73a0492249b393d60a4a494c15f030d07060e081b7030d04de20f81368e8344e498b472b80261d022efc20b0cad13fe9dd84ff0e5647821d4c9830c590c9e04a926684331f041d4413784c609ac1368625049204dc2ef81d704320c0c1838db30daa54ac6e38327074f372c5f996c8864f0eec4d9421984da09ac2ef81370492090c1318219064e0894b23954b0f0e1b2c0eb81d501da4b24184811305ce004489c9179262e16347a983b720423a5c8b54327843209b413585df257e4b240eb8137048609c419382230212042c180857b03aa0a4c9a7818f00c60ba4320845b075e27ec06f8e08864f0864135826d0bbe075c07e81370492098c1748309193a190470480ef227235bc8b593171d2e28b449496c8843311641dd826d04d6177c95f92c903ae090c1388625064e088c085857b03aa4d3c1d3864117e60862193c249026e09ac13685df03ae03f4964824304e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123e24783cb079a4a82247d275079e49b2235d2cd2b7510d6966953b19e50e863048607231907e60d08633299e0762050ccff0c8206e4050920303f2580444041f9837251d43208cff0142480c90f864d1fcd02860fc81b919fe02cc833819d0e6a0d44320885d28ea48042cd826f006a0e841dd80a1074e154c413843510450e86059864106a209bc32081b910ba02840fc80b3074233fc83394752402166c1a883a70e6a06742a98827104600d421ac7eb265e028c318807100ee180c8fd853b08b64faca5792c928e210d21d0ccff20ce51d4900859b0d120d4439a819d08d618c431785770cb614ec1eb81d71fb647e407e8d8f027e0334165804f103e35a444192e1074111ae67f90670c56240a0fcc0b30c820d4413781b928ea1904770873503f218c4b00890283f3181c301846b0a76028442e81b90c8233fca3a8351074e52bc96481d7241e024c21a8bff2f06562450e81f888d706e4a3a86411dc2028442e8cff06a20e9c28a94af2592075c395846b086a10b2235c735033a13a45ff85252896560221ad57b0c424fdc946845309525e9a050c85d0372190467f83510e6a067421a8e9924323a548fe85a5171e02cc834803715fa14ec906921503ae52e45ff92131c4e050443b888110fa21ec8b988a50fda232c99786210146028429285270c6218bc21f800d187e13b43da857d0c8a481c469846b091e238a5c7d4750e1a0d441388c9b171e51d464d870d06a214eca5792c90dca12925c7c0ad014e533c35081d90cf22e3a21ac0b30372190467f947506a20e9c29d94af25925e5c64e97132d3e10b422984a707ce51241c987b7125a21c44508435174d2bf603b8f672956524a0dcc64128ea0d440dc8b0d0f765f540dc8b0d0f7619041a88afd0e46517257ecafd0e9e1c9c1a886410166328a57ec1b9161a0d4432087bb28b9070e0e182f905ee2bf2994cd2325920b920dccb4528ea0d4413887bb0d761c1434c81b90e9e4b4411f8d1b8d76348c9648376837351d43dd86bb0e0a1a5c34c864106c20d44138876b03421954125973b2746346c6c59693003a06e41374d1b85b209bc05680a71a7d301ea0d937c968b2d146038d1a99ff1904059835127d621740218351016614ec95f930d2d4633fa986c67b0af65a0267fc3512a3a33fc1a8826f265252bca3a97971bc2328a960c76d03824b04986547d950a2c7457d951516ad421e13887bb0bee17f4843547590ba0d44a3a86410a7602cc9649375295e17fc124824505ca20cca8e8cffa99e328a496c92d06d52b7667f8c7915ba54545f75475a74a1eec32083510b6209c42fb92d128bb14ec3b554598d2e39faa1ec7872fa53c763ab874f08623c72651c1d704de328c12e82230e55465e393951297a7465c0eb453989322f4a1d3c3a70a723cfe1a8848c8ed31d94a2e945e874f0e9c204876898c311543104769874e0d44b23856b0f7a14e479f876b08161c8c0ea84552f491d36b9f93368c6f03144c743a781660e9c1a896470ad614e4a8b81d503161904a3a43a786a2591c29c83a7016650f21d3d647074e1a5c37b835128fa09c43de874d18c2082c12543a7ac8e14e41a883a728fa09c43de876d0ed21c1431b9458a8fb591ca3e86fb10b951f6b2383510ad614e4a6a964702d20d4429c818b036606340c49523026e51d63b694cf29515186baa8308874f1ba41d3545f932a1d92a2ec72328b31c8473f544b919600a4aff5447806a55fc2a9543d8eda5a8c21654398df6546aa1acdb52956215aa18d141054e449a6e5cdcb192150b69a1955b2a0d01461ba80509bcf08cc1aa822b1bcd509e9888f5a939319644e4541391b207a4a094a3194621a7a457c0bd25ea22bc3f75243a3ba0a8c9215421acee0b8433d8596a83f182412a40c1806e0302a06c2f724a5121eb558486a817121ca05941e8c5b373431654099b9a47f2a00cdcd23fd2fee3c48bfaa7ff11449fdd58520154fe62e883d92a7d35a60178d68a16f042c084822d004e4d3c85b43f387e6587a3f3c6f707c619ba3b1c7630fcd4fae29d81d6a7d30eb4253501187960ef4808524fa49e0f0c1e79014a51b139cb3d84e0a49f4a341e2902e9ff33fe491883cd249d4ea6a2a9747293901ae03593a92c2d4f163248a9c949f293c1735195854e44a24bbc977207128ae3dd93c5232a2662264c5810b0a28aa1dcc3b509920ee29f2c5d52e514f4e1ee84e6a3231ae4335432585e60c940d04c0380ee01d48c84b0398062ca40938b028477171411d53d184fe23b43b253cd8dee4e92494c1b512514f163c487910ecd4ee612481729d0b260c74253b78b4e54829d5c7270f7a1d9a9d3c7092f2e1a8a999c65d076d2146999834110a14e967a594cca72354e414d53738e4e2662370c3b3076200443704ee79dce4c9a7d9c7570e9e3eca9b8c30f23d60a9489041778b5a05da9b5c22b00c2009a9b2c5b92ee90cbe138832ea6b3261474b91f6a6a332a4b8b8c54955b08cc1aa8aad278210929a0d54318b21372023c581008d144e39885129c3b1c94ac149a79c3a4c9a289d55b080e144a072c9a701c94cee5aa84a89ef733d47bd5333adbe2dea994c78d29ad49c693888d69faf0a8c15b8fd6a64b478c73483cd22794c8e7db937f1ff94c7e12289509ef73dec9cf8926a63b2874159911e91ef1ab419d88f68bcf) (ReplayFast.packedGroup 6 0x7de0fb82091dd107fe03b860729c907de0ff81f71e1218b410293651a4a0a9469a41ff83ee3c2431684190c5a16e41028d3303fe04fc41387eb005e4d9412a8d731bd22e146eb879f299637d41358dc884ab18b42dc82051a6607fc09f88270fd61684017835f054a39cc6be81a71b6a511c719891d1ccd07fe316820526ca08246f782a51ced07de0fb885f03fe3ddc12a8daf11ea18b44a484191ed123d631684051e6d217e12a81f7040a18b415d82a70b6e217c6fa840508321e7a42fc62d1df610642028e7d1afa39cc4a48e668f3f35446b9479b88aa1b823caceab1a1d1e3602685c5043107fe10285b70c5907de0fb8e1303fe121615d8355854a22d20ffc62d008626cc1538dbe83ef18b491080430052004c104835506be07dc6f78ddd136637d44a785c52c620dd4332881f11c2345c301825d1b7507de31684190c5a01040fb804303fe074491087950f3e1e343cd82bb056a217c764442b878a12145944209849210ac2d38a73041223d45c28d1f1aa2069c1588e9c9aa337a44a48dd69a3f511c74682b11bad2e16202862c84130824102862d1b020ac47698d7294e7106431648f5840a3b4c316442b8c5a16cc102824908563a94bba82b11be910ae20d862c841318b42d98d33040b08243cd862d07a208141ee84a7170a0f7c1dd841b08b2107420c8405085623d453942098c5a0f7c1dd835f027a095400c820904de247420c8d1e8413006431683dd04aa3c9c183813d07be0eec10488b3080a347e53983550b4235dc68f8d511ad625246af4a739ede369c7af89491e5923d62d083550b8a17bc47a8829027e154c68f420984be00640fb862d07ba08140b78255002e08241aa823307a2018c3ca879f0f1a07fc3cd8419080a217c04a9300841f083cb7c8a72a5db0f244c14d458b5a00f46a25249904e21fc71349098cbe24249c451038e9e1d5c105505585760a9c81b86a520a90cde19b870aa11f125caf45073a206069c8425047a0e643ac82381ab223140a60d39028a0e741cc0d481a5211d41ce83981a724914b8621684530c414b7610995bc80d70f1c027806a80fb0dc403e42798c9209e296cc3031862268a95ed3cb0cd5484e2e183c30bdd468e1e883b68a6714ccb795135af26588200fc01b003d11d62c884748e6f095439b4ebf86ea574a4a4c5a71291186e30d85cc9d6b57ec75f4287878a0a1a717c7bd242527263cb89c883730ba40dc46c18d824fa24fed30701ef15444fe408f81ee023a23bc79508ed1c6e0de82550e35341611092bc80ff01fc6824e0d844638ba1b0c4ab1c190a461b082909d374d3474d4c9f8b623ad260dd67725d92e968d18e9095975924565422d845a306a2cac35f1749007e00f8c9e88eb165423a4f078e4a3c1a1b6c7ab06d9163e2c791349e5716c47954ebf9d7e22ca94ac98320cd077629a81dca4f73be475152138e4a5bc267ec271044633f2907c3070e1147ee02192d8a2434aec98c4caf8f5e1ea4657420f841e08441098a78a237324c5c48c491d76320a885d2b70b2e08fc14b4a0d8c764b4450646138c26195a629c22329191ec662987b10f66313a629cca70f72314a178cc8f192e31241788b88a1f70e64b0f5049857649d240ed38b2f1e188a2d2d41711010de602680310b4a19341e685c510ee4becaee8379103a4b7c32d82172d0658624d9c9b31b9a43ea4d9c4052216106488d841b22421074824894f129301dcba589490c0e511c28d93b687330e6444c493d878e013c0178d69046224f41658079042e207c3d792e12bb5019e29e840d2686019ca2889b2a3d7013cad1958ca03749ec80d83c7252947a60fe81f503a14796993899d2a851ace2da80610bba0edc24c959f04561bcc2e385970cf61aca052c169014a04441d395cc94af295cba746878d0e114279ec8ef1e7a1802530d59d14c147561f2845a85bf04d416f4a8985ee2a228e3c3cb0b4a0de28ddd4af17f6081a479c7870f1e1e5c0fc4255883a18b2001c8eb11e64bf43f08255000601b2583cb0700a91dbe3b7961885131c6414494e0a35708fc83a4637826611f20b8c223235618dc18381710446005c1a597a9279202b494051b9959a51b455551ab860e46368d58637258a0d2c8c651ab844618dc08582572327005c985518d831a1b5419446b590661ad231bc18d06be005c8c68637044606341a594fca31b136c26c845a8c6f04240858636a2df09ec9ee50cd9dba3cac22285cc9fd303b49824fc39fd20a9c7e15063806a5712817c609267a4cd27b3c03500dd256e1158cf505b2256c0134ee18ec23842377c6ef09c527263c382d5124d178e2cd85e31391363e73f8994994746e42504c9d808e0ed25d3d1cf286d2e3e2e88afd8b62578a45acafd104e21fc45a960d238d22d645a8b8f23d6169c57e8823265e207c9818405083247548f2807725fe511c28d9496971f106c5c7826d20c52e3e8e3826322de2bf44138b8f04d646ea5c7c03d0fd64b5c20f91e495fb2bf48f48ba720c65d2c8f595fd238e0f7c52d90cd05622e3a5d3c41d2bfa471a5c7c24923552bf62d095fd0aa6471c45ac41d20c5124e45a81ef2c56124a03cc5a1027e0f1c03c4645861655f2315c5a1078e013c6b445278d76384219fc07525ba1fa49978d7901460cfc42b44ed8c12181c8c9448f891e40bc80483c92049)) (q (ReplayFast.packedGroup 6 0x4b4c86b875b2b72092401141078836116431d85350f7a1d943b6830f074e1c9c04f801712be16f438783330e7a09fc083873506aa17dc14843558c3e14d43de87650eda30c4184802380460d544d94023854e008a31dc3a702210c3e083830f08b214d43de809f002e257c2e9876d074e1d943938723066609fc10785f7199618ec2b681f313ee09ec354463b8ad6115429a87bd0eca1c9c684830f0a6a1ef404f801712be174c3b2872304923b8a187c4590a6a1ef43b2876d074e1c9c04f801712be16f438783330e7a09fc08387350523083c08892f118922e246158b271926283c00a82f70206131c4d986a9270a364418786670b424eba083c09f002e0e9c29a87bd0776041c9788013002a106c13f87650e7a257c39384c703360a440f9823f2a9d0a463de8535002e1c8c31d87270ada115460d84e3191e0a44add463b8ba627dcadd8ee303e615b438084e2886b3eac8148f8e820f005c29a87bd0c8207743b2825f04d21c8c3908c31020e092473f83a70e6a2c340888993255a35f2083c5350f7a19043b281dd18621c841dd809f074e04449788d912b723eb400883cf08aa1994425922b0611027e29a87bd0b0a16cc31d85b907161d943938f07020e027c14a84350cca0c24073879b2b7119963b28727052a1db4134825f0e6a517c5868664886b14d42dc863b0b0a1ef43b28727013e0a543b6826904be16cc0838f070716160439a8227004a11542b690d7099a0ec421a86659b02264a21ac5350f7a089c95d856c813f18ec29a85b90eda09a412f85b30f7a1d940838f070e4e4f2c1c585850b3216041d387351d760ba4956830304860c0478e8299003a115404f43b5a6960c5c0be8b98813f0ed4966843528c6138c5028ef522d6406cb5f866505823c8c4b3809f21613c8e05d8f271e462d0ca598b9c9e4f2df4a598b169e475454a13880885832f045f18bd505822a6278ec2e714525c0a75dc5b90b66041c783838b0f7a18ec29a945f0eca1c9c84c8c8f08aa15ac9c79463168a1c32647c5350f7a15b42718455271d1aa66248c8f0d5230aa60dc3031329041e31d85350b721db43de87650e4e09a4783833304fe0e3c1c585b30b0a16642c08455080a306c1748ebb052a4ab43ad8455074e1cd43648025020e039c5818d911f5a365488d806a9d7716cc2dc838b071e101460d84550c7614d43b687bd0eca1c9c1d3826904be4f2c13f80170e6a2ebc75d4f099b223eb41658d949d770ba4121830105ce34242b58c171892320c5c48abb1926323459381211d75306e22a863b0a6a1db43de87650e4e09a412f93cb28be3c249c78c1b1a12089c2b58ccb1f793c2631d85350eda1ef43b2872728be09fc19984550eb7300464a8c491906323c6498c2b0d5a1ecc3ad4f07871e0e9c08882271df7115451a4ee988aa0ed2506c1030f3d07de0fb8a0c9dbb07dc96c433783ee0cda479c1f711e53b260fb90cc9ca707dc729410f83ee043a4adc1f712b53aae0fb91ba8d6307dc3584a3183ee28c20fcc1f703f13a960fb8f1c8a7307dc29c4ca383ee328a515c1f714553a760fb93329d1b07dc85b4dbd83ee36f2494c1f7125139f60fb8f5c9cef07dc7bd4a3383ee28ca192c1f7064926f60fb89bc9ce707dc984497383ee25ca2efc1f70bbd13fe0fb84fe838307dc0e04e6783ee46fa72bc1f7247128d60fb8a349c6707dc91a492383ee248a709c1f7207508b60fb822c9c0707dc83b44eb83ee13aa64fc1f7193d291e0fb8a469beb07dc7914def83ee3caa6f4c1f71db933d60fb8cf4837707dc0dd4de183ee37826eec1f71cad18660fb86188c3b07dc30e475383ee1d4a34dc1f70d3525e60fb897894df07dc53749e583ee2792248c1f7092128e60fb8a38949307dc524498f83ee263a4eec1f713b927360fb89cc934707dc4d1498b83ee262a3d1c1f70f451e2e0fb878a8f4307dc3d0414383ee050a6ebc1f71e0d003e0fb800e8cbb07dc32e463383ee18ca2f2c1f70bc9171e0fb85c68b1307dc2c4454f83ee153a2a6c1f70a99152e0fb854a8a9307dc2a444c783ee131a232c1f708c910c60fb8430885307dc214442583ee10921f0c1f707c122ae0fb88aa85e707dc17940f583ee03d2103c1f7040d08060fb8200839b07dc0e641a183ee06820c3c1f7030d337622f8b41096a333a4f3c1f713cd245e8f691f104723f6227ac4f51eb2245c66e4dc9a75a10ce0fb939f086536fe4ed82b1143936ee14e82b1219136be15890f683270084a6786a10326100a6d3c2b3136536064e88609276e41548354d0983ee395c0108d089afb27446b9c5a7280935ae10196ee9abf07dc358825c9aa3085ca394beb8c8e2faa69ac01325f13496995845a9a3f07dcae880c91ca534464c1922e92df07dc111896e8aff15542bf4d0f82421ee4258966a981307dc7014b8589962642539cb45289e435a322c7350c89294e1fb8450929f4b8c8e19680907720ec4a783c5077a3faa4a7d22507963fb247ac73f13651e7e6e690dd0f3e43ac20e8405083240e4870894921cd217e0fb8c08813b027440f44b7ab1a344425b96168f3f1e7c8748f9b027e209c43f841b0c9a43723cfc41b21ba3e6c4c183bb07820f2c86f90e50ba23c3c37b8701130d1dbe1ab835d178118b601a85a728690d7e1a693aa84ab260c91442098b8a1dba102ca5326d5) (q (ReplayFast.packedGroup 6 0x181c1f696011131178e266938729e6089c3df87a3159105560348d510fe205522aec4bb095a2cf202ec05d047a39ca187ce97061e3232239d02b0c564a22215c223002e4f24a61435f843a5ba217ed72300d90b2681082c907924042164c2c9078a0f0c80242c99e92495a161c3070d3d076e00783b2828f051c57b81db05ee2f020adc069042e235c46c880325aa056c0f48d5083b72f0454c814715ee085c1af836310e21fd40ed82c3179a01a497a82fc858711640edc14715ee2a645f08837179a085c1af836310e22284407886d109a0b0c4df801908562eec23985e317ba076c5f387bb06a2310c622876a83b7051c57b8a99106e2f342f18bdd0032085c1af836310d2216c43888a110da214c40180b31e8e1c5454c814715ee085c28a851717be157408c81f3040604e47158bb701fa394c13e815300520c5c18a82c900ca060c0ed45e3828e2bdc1af84b12e2d157678982c3153226fc2678e23185a4c549e3839317aa10b41f38df288e72eec0a38af705862a644df8b650222343c0818997020e2f743cf8bdf0a2a1ae41a987250f7630d40d08689265624e45ea8bb717c61f3c1c98e6c88572f840a38af706be10ac5b2811102061e7c1a689e917cd10ae0a38af715322f8441b8bcd042e0d7c1b18871114221b4401834b016631140a38af705862a640eb92c901fa25f45ee84cf185a4c545f183930f9e2f521afca99028e2bdc10b82c306660d7c43888db1ade0d041a18b6517ce19043dd83a72a3a1c9c050899926b6465c5f0867b2de61bec28a87b9226a4fd4ab4855c86bf051c57b897117c5051e1618307028d0b0673f938a828f2f8c1608be1028e1b2c5b241478586089c26c8bc1028e2f341af879917cd0d7e54c8345183e0bf622a8bd485832a645e082fd176e0b0417591668583051c5e68bc1058626fc25584ad17ba1ae417582c10ff20d7c5b294530a322f9c5ef87bb0c825e5c13f932b1bad0d7e111936085fb0b0c3fd8be117822f8c16193dd0d76051c5e682fd16ca05c46b797ab2e2e12b45ee42fd95320b0c1a09453183e3d1cb8b8be717aa145428c84ab0f762f7c383942b2f61051e16184db060e17fcb2e938b1782051c5db8cfb17e2286c5f08b6528a62f9a0a3cbe317821edc54c821d05860c1c26d8b490d12239c07e82eb028e0dac0b8886d177635bc48a42c388563f7454c8be30bc62f841af82c315ee088c5e08be505f23d6c8b387f92cbe21b425585150da221340598bf12a022f445db8bbb01fa35bc49c42c395322f8c5e0813d17ca0bf4161435f97822f8c54c847306be04f4161c5e317c20b0c8b345e388b210aa1afcaf717c62f0454c84731eb621bc486886910b621c446d8b65085600643b78be50f5e27040a38301176e1ab41a0835f17ce11645f0854127ea5a4428a8bdf0c062eec0be827d062e1de480685e32e21180e1a6872725621daa1afcbc10c0610aa0a3cbc116ca051c1af860317cd0d7e00c834d0c762f8426b8cfb1ac60d7c4728833276118ee54c8f5b10e2228446d916727ea5a44255851517be2394a148eed0c75051e5e08a991eb621c445088db16ca2eec3018be7028e2f848b393f52d2212ac28a8bdf11ca3bb4a07863ba89a2f520a3cd63028e4f0a301d45308b22f820a3c0fd0a2a051a239cbc105f22f92215cbe515322f342158bd5017a11cc57b8beb17c511ce3018be5179a2f8425c84728c0710ac5f28bcd17aa2f8c1608ad905d23b645ee442b97ca2f3421584b908aa2f82239cbc1086b0be4645442b97c62f0454c8bcd17ca0be4a13439187ce50a21aacb4102062e6a0cbc02708e6065a143c2f705d62c120cdd2b919c9041e19d8d38813f027c124819a813f041c0cd845926ca3c6404f828706aa1bdc1c8909909c60054b49932686ab14d43de856d03e64c7a143c5350f7a0d542b68227050d0d56083819b08b24f32143c3a7041e14d4083819b083a11649b28f190c82027c00b8dfd274a1b9c2f0873528b217dc3018eab040e0ccc321828716160d5458b9411090e2b8a1aac99f276e278a143c6a913a1066e083809f06aa11649b28d3325e2005414390132bd210ac2029013002a004c008869708b2009478c8641074e14d43de8e1d08aa15ac0cd8acb002e23cc00a96930026004495686c90e6a5acc333818703f204ecb628ecf0bbe180c31d86a90dc2300c21a96310562447221ac6e1103e209c3f580a3086a1e6c165804f252e3afc8f3479ba0e64a1a370d0851f1e0b2c84946a9a55a0e8231dc3a113a110ae1aa809f050e190400b85350f7a1c2c20294af1902097c40e4287820e3c641aa8459013e4bc400a8013002234cc9b280250c8214d43de85510df615b422a840503e207cc2ad97912e121b8437586fb0d921cd418186670ed6068482b96c5050e15dc21593b70c7510ae21585c50b86454a143d2ad050e10ac7128ef5079e26a21d0c5a7268a08c2143c63b0d524edc3038609074242bc7dd828723111aa68c793b68ccf1c8c3a894a88ccb0ecc1d8801d2d26553a215d02d253e447494b928b029610aa31dc9650c7618c442b860704be414a31dc90310524ab41184355820e115404f87bd1b790c3e6248abb195a3252148c29d056622d2083c09f0a6a1ef4083822708b2009422a841b0ada5dd4978876d04fe1d9439e84cd002a0ccc39386e1098e) (ReplayFast.packedGroup 6 0x3540a581491dbe5824bbb493b88b21b82481cdcf08b2151c2a08453172a033c34481a50ef61dd40d385470a823b947568761198e1d2449b88731e06317247fc6e108b225c2296c52d031e1b0611281d08803100432a858b0d82114499d84e70a0a18ca3a6c603019e151c2a185450a8216e43a688ff0a2a101449d89031942322464c8a152f06063c200865503a20eb46e149038a2a38ac06783d107ba240c4b8c453197d240e2dc890292771d3471585470a86151411281d1031e246c1e883dd08ae552cab28cbc9237151c2a18455190d240e2518c2d0dc923fe30184190e9a06741328deb0066101479487f1add64c3c70f474d84ca101420c87f112061d340d38f292dd6224444285a911fe3c2a3a6c5470a821d3422c84531729240e3f884051bb25bac44888850b52374c47fc3d10dc11fc66938419080a20723a6c5470a822e1c22a8b8c8c07180c3704745883e3bc2307c74d2dd622643f694cb2ed9180e13286030c1e033c3a18d47027e25c2307c0cf0e86207c981860f1dae208c9978827119a1fac97e8d47005625c42d08409080e3bc477281ab1d5a097c71d807510ae36d4322941e8e870f449b24603819e180c7689365080a0f7c77e8f111a9a5baca0b88988357150c2a081ab0e8a148a301c6030f5e2234414974b0e863bc23d7c5a91a8d1d0e3a1874d88123b5a3a1c88711265baa307c5472c3e00647784603819e4d9420283df0b3a2234443882911265bac797813f1aa5167671485a91acd099606782651aea37346c6841b26ca36b420283bb07a20f7c6cb8d931b521674ba6446f8ce203a423744618792167c1c34265819e09942308da9098b0f8c9e6446188c2364c26280d71b1913162a38d2108361014b0e8dad1b2e221c449974c88c33484016826507ae11846c684050836365c6d683992e9911861e686e084cb15142a08d9f04ca363401d84611b52167c1e4838710fa22f4261814b1a4111866cf846107b234843078d9288c3367c1328d8d01fa15142a08d210796052c6488c8d23162c9a132c0cf0a8a15042dc8d210c1e052c6c983d1080a365c20d86e11b5a0f3cba68da9112a174445e95df0989035e1df87f108c1033e13280cf0f5e180c6d680d7083210146d1968f1b2d183e2a2854102960f14ab685a88c07107413245a98a8e1514ae342658c06246c481803111fe1ebc20582651eca1f54794426581ae16a499b887d119621dc98187af0a8615043a6851f1e661d0c3078ec704ca393a48dc0d70f5e3bc43018ee52d1e3b5c067840b1b19240e30180cf0f5e035c4818d8d1de23b94b47840b1dad240e48186030f5e246c7b2803d0faa102c794491b8f5e35b406b803d0e99240e301803d11fd1d362d4874c91ff035c2d480cf0f5e36b46d1874d8e9a5d72464c089010e240a454c0310076349a3ead6a92e99180e06787af0842101c6d68d8d0c06365a2ced76f1121033e2ce80d7019e00dc2d18d648dc3151c2a08c9108aa320a2cec0d7133e1f54202859d01fa23222cec0d7019e267c3ea8419080a3ca4bae88cd1236232c47f873f1152376497b86e11e5e3c9449d859c91930aec6ec48a98faa267c06780d7137e3c7cbaf88a911925d7420c8f28937f10143eac99f1dae033c06b87d51db6342c2038ee48fab101c772975d119623fc15b8ed5054e3ab471d87d51cb926a61e28d46933f1aa4067499988aa32ca4cbc5470a8a5542370c0cf01ae1cfc28a85a3122a025c2a386e11332267c2028996933f151c20297750b0a56249748efc93331ebc768809108591b8639f85a30dc22664775824905663a1a4ccc545091256346a346e1880a151c3708997a5d23762370ced30a8e4ba479793f31aa5033e3d786e11eae033c7788915132e3c5c2028f3311e201dc3d780d70a8e150c46b83ef1bee225402187d125e25d7c2c29768932f1ebc4cc8f71019e3bc44cb87af0a8e150c2a2807707de2244442958d1ad9235e03b85470a86235a4ccc7af0dc23d5c0678ef10a8e150c7028df708323d942028f3300ee235eb6388d6932f101479946e18f5e033c77884051e6635b403b87af019e3bc448a85470a861b841e78f710b660fbc44a88cb2eea37dc46b88f188323d92370c0770f5e035c2a385430a8a150437085990b663dc436884c1117222f498188f12ec60fd2370c7af0a8a1504bba8df70296130c45c93032dd5033e48a87af01ae16a401b89971eae1b8479980cf12fb266478b40cf8f5e035c1de897d019d26662a3843f1ada0f2c641499781ae16a448a87af132e3c5c4cc8f4501221b847994091892e10fc1d98cbf012215ac007499981ae5d7c3e8887d1851265e3d780d7185225f643b88830f3635b2475c88311d6484a4b8c3d107b23baa48ac5470a8211642298cb4920738ec3078ed691e73bac1e38d4691af150c2a096e4903b150c2a08d532ee23582370c6e12dd51fc699f8e288f5f09b406b826b0812106c91087af1b0e0aac6c147af8f5e0adc75647af985221dc98182b72dd63ada31dc4cb0f7e093a06bc63b1ef2106c77b84091e72108c6d896eb260621dc06b47a390ee561a3cdc5470a8a013c1e0839c8dc34c0c43b8f728c7718ec6d886e11dee10642028f6b12923ce2370c63b1b62492431d974b1b611aa62a3961f2ece226231dc63b083a3bda31dc60308163ce2301c5470a86)))) (q (q (ReplayFast.packedGroup 6 0x16241588e9e8b9b099469581488b1304fc1248f608a47220c200c79b1a4d079e13281e72dd64c0c43b960d0291079e0f381a9029209942a185411e5237640d38521119607b643e960c83cf078429481e10a8e150c4cc41e18a86150466b8265019e1a243bd87750a82079c28a8407083e14bc0f08ce303da06943a4893710e63c0c63341e183c215045cd41ed835209940a480371bb21f546fb41eb835207ac13241e783ce0fdcbb941eb9bee069c7b241e783c205241bf80cf0d121dec3ba8541085a50a431286411882079c0f58d0118ee298c3a341eb8f02511406786890f021dec3ba854118f64dec3a341e78f0215045498ba9157a2e020f0c1a903ce107c0f041e78a8615040f3853119ad079ebb9801708a606a40a4837f019e150c2a08e2b085a10fc1fb85cd07f232840f384a716aa16c416441e78a865dcc2a083f719ee114c65085cd087e110c22081a91c56033c34487810efe1dd425581e7031207ac55a8cf883d71ae437985890951079e25585432ee6150456d8453194206a40eb833303d61dd44c58b5118ea01a463f925318320ba477341e184d6075a0d4c7c50a4607b407e814906fe033c344877b03ce07843ba8541103619e49d988d711e2114c00b81a9080210b428a861706661fc43a48935126e203c43981af06d22e023f8c1e70eea15045d68adf102a31ea30bc1ed02920dfc200842d019e148c3e2881b0cf24ecc4788453002e06a446b85410fe2240cbbf8616920720cc751869f11ff134c08847f18f8a206c0f6814906fe033c2918679276623c422980170352235c2a09589298234bc3f3d6c91305185e3f38c4104ca052401b87f11d6d1006067881b11ae5e820d4c0f10cf214c40c7881d085a16d40d4861725924afc1d6840091e3148cbb948d78f8a07b40a4837f0a5e1904216481d9316042c062481b83da1f140a4837f019e206cb19850b085a19dcaf8481b8f8a07b4a2885230a8214c45cd87e78f8a14bc28a852301fa033c344877b03ce07843ba85410fce06bc9b1880f10d624d43a48d01284a31ea3f3c7c50a6214bc291854118811f16291977a8c074bcc2374523819e151c2a185450c06089c22a85232af632f4b4b84cd0f321a7a291c459019e180c11385230cf24ecc26685e30f8a1a7a291c0cf03da180c22a881b0a561f9c291481b8a16148c3c784cd270d1f9e34f85e38d72178a301c5470a86115430185291965180e22a81ed02920dfc06785470a86151421686030ebe06a471b81110d3e46a4aa584cb1979180e22a85470a8632cc77f811083db180c22a8603080e033c2a385450d52183c0f681111e6232c20f6c0cf080e180c354860f1c6e07b40a4837f0a8e15141d3954b0d961a7c26584d5014a1f9c59a8c85158a28740348745853a34da354d2c70d965742307ce370c1e1a7c564922b2a960442307c3a702222b249e18c9c8c07151c2a08cb507ee5dea2e6c5430a8a150465f83f719d5148e2a38545196107b60f689150dc1112e229977283db07b4067814906fe101c1cb867b106608bc1a7801108961aec24486a30e4e1eec50d861908825b642e684091355122606785b50b623dc41e68d6c88970eec33d951b299a011c2da953f13550d3e1cb867b25c6253cb40834f02e21a7a0f6c0cf080e0e5c41985430a8a15040f6955b089606ac009848908aa10fca9d8cea8913033c2a385430a8a15042018cc1197a533c26593168897033c2a385430a8a15040fa8443011a100c6608cbd170a533a0f6c0cf0292101c1328397061619ec07780372af60fdc0f6844b033a4afcaf580e3069e34c4a6083cd1c95112e07796b3022907b606788330cf64ecc09c8d290776061c0f6811102ce059477c863683db033c69488330cf64ecc09c81870776089422d41aba61a4b8a0d4c67910350526132814903da06a4202841b0356033c1dd9365089637643548df68897106440e848908963d92244c5430a821aa409f8f29104e069c466852083573cbc3548f70835307b420280cf02920eec0f6936504ca12240d48419035637dc799904700661fc20d5c41b03d906a624481ed0292099406785b907764d9420c86a9048a033c6ec8f291d6e386401981a90356231c46788830fda265c6da8efd1c8217447648600891307b406785b902920eec9b282650a8615049568489083209143548dd91e5238640d3974b103e209c44188a50fd623344cb96cf1b6a148c77e8f1f1c821cd42e88ec91c2d1226067936504d623c46fb844b91ae3cca0f6c1490776099406786031dca183c77585b1048a383c2258ed72dd6226444887ed110a265c76885d10c023b2401a81ed1c7623fc778444b9dca1d14225826b1de1112e2448017089512261228e0f0ba23b4424489968897033c2d883bb0c021bdc37886e71dbe18646a383c50b2e327c76886790896277a3a2cead08123bc40d59767119d183e3078ef104ca1d14412974a8e8b1f444818ed70e8a05246a385e10776033c1e38ed12bae024476d96cf1b9e0294125490384ca183c3548ef08c1f180c77282651a8e00ac30748ffa5ae5db23a6ce9d093206823a2c1491dbe0f3c6a346038e8a099420381ed8d523b5a0a4c6e108a624ec13286030e9a1b8447f89031b9e033c344877f0a8e150c0f081ed0eea15046608ac70a62075cb178333167231745e188710fea) (q (ReplayFast.packedGroup 6 0x150441388bf0985009e01b8085019d00160008037019e00140138dcf1ba602162dc808387a234ca013c005006e033c09b8083037a009c0448087113e05940d588c91d0e3b5c71d8899107a4dfc185829d072e3972013c037037a04dc0678265006e06f40f88137007e033c113801703c2050401380f1010a4d942088148828304dc0678743026e033c042867927660eac1d7845a8107001409b80370392005c04181410366003c9804141800a072400b8037007e020c09b80cf0356021433c93b301e207ac01383af2ee5021601b803f1db6050444a87d108de4b8c72e4083806e033c0418089010a20ac455883329720b4421388c91db6180c72e42d18a8e150c2a285410a1a32f422a8cea839304dc06781c904cb1d0c01b803f2b02105c76d8e5d0c0605020e4c137006e00fc06785470a8206cc0e4800f1ca6111c3078cb483571d0c06741498a1a0e9209bc001006e036620e8ed0800b000401b80cf000a19e406c803f276604dc0a481eb08ca06ac097849f1d66071cb6b41eb806e00fc00b80f10d52009a0d5c037019e19e49d9803f0002151c0418089010e06ac232849f1cc638fc1868efc8293089c11296d6826f00dc0788149026e06f495741e1884200da0a4c037002e03c401f80c52ee504de01b813703f61cda09bc037019e19e49d98017007e061c455970124cd036606c84590896036669383cb01b205242a38c830002374c1bf843f1bb204dc6fb8185afba223cba641499be2349c25585450a8205cc6e281510db22ca45969013165d036669383cb002e00046e980cf0956151c2a185b10ba20f649dc82491b8a05445958b2526be1114100805e800b00146ef88a91a4e03641e58df1029205441248dc481b3001469388a91bbe0f240a480d702a2371206bc0cf0a861514326887725be2294234846f01b23704b6a82bf05a2061202fc5b103c1001606780050b6207ac02f83cb027a00042a285412b0e21dc43e88a5117a130436480d71e0207862e8953081af150c2a2846908ce03643308037019e5984a3a93f0800b07ac02f83cb027a001401b85430a8a3d04ac38877114a035a02fc00503d604f40008d671a9a0f6401e8001006e359c6a685d100be4fe40f041eb834a0f2c01e8037081607862118d530faa35b202fc017007e0074086805f003a00fc0d981bd1c0506962a285411176561a0a4c5450a82130c2a18545117222f4452887d08ce15cc1c34005879200dc2a185450a8200146ab958710ee21f445288bd08d2130c06c813d1a3900161e4800481af11a406c8d1c800b167c01885a5070d000600281e100023b7c0a08891110a0692000c037081605240028001110e224c06b83bd1eae5d3479240d7910621dc06b88871126151c2a197610ae20fb206bc3811e65000601b840b000a151c2a185450f36356c1de839d0736001c000856f070e21dc98183ef1aa5001606780050cf25ee406b81eb077e0f046b341eb83c223ca002c0d703c2001476d83c11aad079e0f38f1f03d6091e01b826d1e8907aeba6888f2b0d079e205803681af078406b8d470b52223441481491c923bc20a0c0370846102c778974d1dad035e06b879b132e16741228d2c81af220c3d14005806e1074002814101ae373a0a0c0052d9e229c44289971c1e050412381a985623a1a0a0c5471dd658746a340d781ae001476f845d072600dc210814108de229c4428d47019e151c2a2804f0b5256341d183bb1dd616f457e4141806e00fc07e80cf0a8615142a08e5d106603bc1cb92e32a760504aad86cb19d5035e0d480d683c3107401b41a9914e22140028037083a06964d487ae81af001406785470a861514b67846908ce002406c85790746222445e81a50776035c9b289a8834b15142a084c3027a05020c2d6191b6d050601b8d1d01af00dc20e8dce800b151c2a1854501ae0ef40c2846908ce00140a041858a8e151445387d1110a21f41cd839d0ade061206bc0d710ee220c452879b2d9e069206bc5430a8a035c2348467000a15cc99b40d7914e22143cd80d7034b356c3cd8d27034a359c1df859c834b033c2d883e30dee0294a8d87451a75035e4538885132e1e6c06780d71ab6359c69685b107c61bdc2e986008293108c01b4141801215ccbec839c806f079c20381a9029200dc0a08de5034a0f2c69341a5834a0de448d81e0834b06a40a081e7029209942048df71c4e21dc44181a50802374a0d2c0cf035205040d28df10b620de401b81e7087e5a2cbc385d122f645420d2c1490352050401b8de506f20f24370414186f2078401b81a9029209943c0854708aa050429686e11726315c0d28cb68283078422a837903d600dc0f3814904ca1e042a3854318c2321c62d8cc3028206960d281a728220f247a6414182920994713887d1196150c2a08521028239121bcc45903c107ae01b81e70292150c2a084091eca3d5c0f58521119621f443a83bd12f900de0f38265029200dc2a185410b12148c1bc81a70a42231c46588a510fa5b3c7138383077610240f38f1701223d121bcc4ab03ce06a40a480cf0d12374c1eb95d7081236dc6fb8d2706f22e3c6f8452384ca05240f381a90b5a10246fb8e270a4621da2d6c2650292151c2a185450a82069c29088c7119e232c44187ed10fa3dcc2b783a3000e524a2c4cd61035237ac0a485ad0b9a) (ReplayFast.packedGroup 6 0x434a200c41d07dd0fe61bf83ee87eb005c2c0858b23550fbe6e690d087db23ac6f643dba9ce42ea1ecc6e70c3200121dfc1931f310ef6aa1823f23c9022600b8088875f1904a5742df847a0b7a1d2c7bb03ce093a1d1c121042e01a4457439d8e5e4e2a1cdc47d2a864d0a087c98f021d0e063de945a86f30064137434f880a1142186cfb30a050bee4f2808885a35e2433c95a484eb09d41e583c9205909d693983cf200d09963c786b91d39096e4e19083078a3e32123c02f295908be056804483db12a42238d6a83270ac46d3405d80b2017208bcf89202e408c4a4901e81b3040c1a0879e81171d7c0c982690cf60d3414a876101161d7c216845301b1022e33d87610eb21d7c3a8822f01161a640f683eb0caa0d3414c80d9002a4bc444b408b83da546c2d8808b026e0b6c16a824a81171d7c0c98269011619eca0c876108fa045c1a682990042251421641f9888a5ae2045c08b262e0d34966408b8ebe022a0f7c56b0451022e04581ed869a37f2045c08b0d32064c1348761085a19eca0c81ed1dda114c22a843f2de626e20f6c19304d21d84216834d01b31d843ac867b05325ec406c408b832609a43b0842d0eb21d4433d822f03da07bc045845b0ad60d3468441ef832609a43b0842d0cf61d643a8822f03dd07b63b08269032610b433d87590ea208bc0f681ef852e50b4010894503f107b60c982690ec2114c216867b0d4219eca0c87610eb2133c23e811701b20d34b4941938eb219ec1a682950ea216e40c983eb0d41064e33d834d0532005414a85b90eb200a411786551a124bc43508801013e08a206fd215243241a44a4920c81b300842018dfb0b06064a045c65507f2289a014c35100520e5c29d848c80534e8c0c6808b00520c0441981ee805300a404581e703da0c2416a828b0b7216c42c185810cf64eb406c8bff06120b541d38c67074e1384b8993a304c2095c4fe87272cfa14ec21681a125c24fdc3d280df0ac231445de8aa713e61fca06ccbff074e079cb8984e105d2322c06c83e50e4e4e8c13092e10eae5b2c0d040d9874e138429d8c9105920edcae8848c8053091c0f381ed01160c24145867b08fe50ec1f380d905aa4d243d287270a6613a41d389fd05d24e8c1268599033a1a2439a826126ea0d3c07e80291d8a096c255969f0c6e3a6c1c98871114208c441388cd087a14943fc425b93fa096c645856111a64d9c52f425b93fa51f456e82652ea6096c62e426597da2f5c5e28a9b0c8e02f421c968d1d35096e74d87952b8221a40f4877d285d091e04581e706120b5416983a7251a4c5a045c18d274607b42d880a10cf607bc2bd810b011625ac02c824a83df09844db41edaa36079e320835103cd07ae0098d9883cf1eec0f3853b232d079e0f380b303d651ec05041eb8166079c1388699014209bc111810b03d61ba4640825b232507ae0f380a1044602cc13794750f761a5c34c93a702c21ac4b6286670341079e18380b304de378412e872b27d50006000849283c300049ed41c9800255d20dec00104e906ce00094b68357000440c41a9800207ba0d2c0010fad061600088168293000447441418002238a09bc7590ea2068206cc5332a4e4b3206bc20110bd033e4b58d3e8123088c9e081d081131eec3b44085a1de50f2041c10b12dd00ee096896e806f487415391a480630314365845a804f32445c88c96801b2f3c71e8e8080130c0c49340058b6210c42cb4001819e00242d880010ba2373401386f707b61802000c0010012001478280cf0dee16c400686e51e01003600080051e0a002401b841d1da2033c37b85b12c1a21dc452846f2a36398a004c001006e002406c800100123c447a180828013020c0028089010a0244044803b07ae07840048f611e82003401881371e5d00c601b80831d420ac46f8803f0062033c20a87d51cf212241cb92e32d024634a8d400d87ae1b82004c3d70122022401d8083026e0f3401885470a86151406b864d10ee220443c9303114a1f8c3e4846908ce0034004857d0af201b41fa939d05f63a3a09bd5d70495035e78f8185048d024601d800501ae024474c40d7800a00dc06780d7211e0ac414e82ab1bca39bc47e8ebc81af03c407d82b1053a3702048c79304950226013808900763a1c1588dcf012203bc14e8e5c8123009c0448dcf00763a1c01b82ab106a3ab201dc083019e00ec01386fb01123bac1eb80a51b9e024476d96cf282e22b2048c1e107ae033c33c8497211e024423c801d01f2503c5a383b6811300dc0678041010f0f4ca40403b8106001401d80859e863d4201dc0cf0a8e151437d83d7014a00ec6f880851e82125c8478cb109c603e4223854a810b5b3c3e881ec8077033c1eb80a50df6020c1e68085010e00ec06b408781060f340f3408587ae151c2a28497190a115426e4083800a033c2a18541010602146ad81e11ac2583443e88cb0a3e1cd4ae640859a7600dc158829d0556349c69b88fd1a81020e0008037019e35340428d46804f00140678edf0b72009a01dd3fd0c99009e0028001006e3c140418ede800b00140438027056234ea013c087004e09246b34027800a009c01d8461110220a42cf9476810f001401383cb02960692013c001006e03640138d47004e001406780871dd6022437c81a88113017c0674087879e04fc002814b0a8a))) (q (ReplayFast.packedGroup 6 0x6dc0da818f075e5cacabd801f0ed90656ace81610446005c4c7878b084a4c042c0858b0b1a023499d943b277503e604e86cb04464d848b680c1a1ae000204ec053013a092c053c0b302c2088c00c835106f23a3402c878b2582533c6dc409d80a6092c67f959d07c9014ea3a80528127337c65a965f18cd014e0498223049202741bd810b23262fc403885ff07760064053805329ee12cc1a582570651014e0ce80528153000454f895d05de3bbca3740538d3e435c029850302ee03047d0409d87c6024e07c810b184604243658223002e116c05980c5030e4a040548093013a072c133842c813b1b2c07c82230166075420f80170212042c22d80c51056061c94080a9012606542be881d1bea263c09584c7199201c421794751846067409e8f3b17e620ec04e857104aa0ea41f888990fda20a470f95fd20d90ea67f7923f244e29b48e340f983f606340da81090d96088c124824502ea4d049e682932569007e11180170216062c985934f031e06340da8a5b02121b2c69480f908f60b7c2c684d3003e125c78782330c4a274c1d48745179e336c50e89cb153e0bbc78d946e8e8b0bd49ac456f892219ba236c29108d914ce2b794ce86770cec29946038ba6180a27dc34709f50e8e25a83a28d7b04ac0b643378d6e0cda29cc78f0a7101e603c8d4888eb1af423a40298c8200a2123c03d048d1b962dc86e487eb0c041fa461d8c3a165a194d52b031a1a0c194422b8456442a3a1d3cb1cf5103e8ed8e4c8433013410c40418082103a397c797175518d69648e0c83ef18d40fb451386e247aa0ccc1990a251c6e1488fa08e1b16c475245398f0e14e237fc7bb28bd096e12d8a048df3493c8b5463d8c7a25ca340c1651251198e49382db08790a7e4d988b5053e008a1d9ca1109a60eca029c29100a518de0a583ee8c2f4da45e1426584ca1c0a23cc5b928710df66f38e10813b260c118922f20da027491340f798020bac624407b828e010c08586170cc601ec3da80f703720ba434086370df202ec370837d058a11e406a46f994fe0bdc555468181ee31b454487b50aa20ba405d837d07d20b142558ddb01aa17fc1f2815108a60e4c3e78b3a8ccf02ec1be46378c6e02ec1a18aaa8c6f0ba4085866300f61ed416280f706862aac06a837d08f3054458b437d9dde30fc2f0837d11a501ee33382e9007e042c331847903721a0437082f7066601ec31b834316b51b8605d821d0f6e2f0c24388690bc20df69b3837d04951a0610e87b705ee2bec57f834308b211545e18af312622bd223cc667021611e417b8a7488f3199c08586170cc60ba400a82f7150a0bac3df82250a6e11e422c845514ee54045408a7b1bba29f47678587018608cc451884904f1199e555866708b2319a333c14702162c5c05d803f0086042c30b866303720ba400a8667058a1ea46364667842e02ec17480d51aa2280430f87bf044a14dc22a9501188e37747678d8b04664b24409826b28390b1632487ef0fea4d9c48882c504f1198e634865b85ee2d0a322d46905ee0be45ae42c584660b1231bc2250a6e4e8230bc10b168918169e786bf05710bbe17782f915450bbe5d982ef1791180e35b91031c2117f612f8e008b9b143428581fb2a0916b66da864510ad16a621895f08b4b1efc4d0459fa86e0b22103c6bb0bfa081a2cec78f1446384c1714589ad6628d22bec15f02ca061a2bdc0170a8915e63dd82c7034115be08881e71b39158607681148a8f16042c686b7274d15162fb8c9e806f0a4401b4205aa860814b1c4543969a13940004433886611fa07ad5cf01e915063d6977d23b10cf638a827d067a0c5a299c17d29f1149652b883f0bd62c22291c79f05624672263ca6f07f7116c1fd845088cb0f3c3c1412580561f1c3e1813d0fca04920ffc02b0b3607fa1ccc16908c90abe0888e0b07dd06ce0888cf107dd0526682898d1701037e2678e5f07c903363c3878f0f2e54ac2634079855e0ab44d940019fc201e40009217019a309ca0440cd8a46037c1368079a0d200ac03c841b23fa57f441387eb04d647c4131917320d24b5c20f921480f3037ca0440019d2a150490c839900f2196c32c853307a2481c0d990690056170c02783710b3604fc3ee82cb0c56207c06580cd110656343558121000224940a495370c0a198a0d9c3990a660f44903804f06e2150490c8e95012e09848b9802f027e1f743158609103e085c44195ab2c3a563405e81210365148e1dd8d1280f30e641dd8d1307320f4403c92068733150490c8525226e1c342a183c7079a148c90391fd241a4194699842f20d2587c01583988a87150406f8d128a83106c299d1fd079a344a292c5e11cc1148e1e6934681bf1064202841d01bd130e2618fbe8a3f344c1f7814b13063f6a281c5b325d5130e1dd95851a31130638d826f092706d40df8186891b0cccb8b4489880a0f9223cc4cb097911bea51814688d34f54088879e88cf2d3c2568b5a88cb03bca9144618dfe1f0207cc0f92c6d112e1498681052d10f60d0831f098d10e6212824a884f10149204423856a0adc4d944178e7e4ba216bc2d70a191056397854c882302ec06a940329450fe61fc840385760fba200c5a7288d0fe620c921d083a41ac20292110836252491143ef87de0fe420c90d087df0fbc200903721aa106c86c8949080a) (q (ReplayFast.packedGroup 6 0x1d24955868d205d0df63fd8c59047e1aec00b837d0a4e200469244f9802e0ba405a8b0a89a3086c25d9720898f1dc43bc865e88cf337c41b8c9281b7036c2f641eb83d6347a06dc46701b6247a251c01f045e25ba23dc01f25c511d6445801f23f51196368846488e70e9c08894e707010d1e1a38a0c87ab16cc1ea8f14885711cc910842a88e7079c00b853b08e60d446e344738e461c846c7442b8a7610aa219c7bb210e5f52215c1e726a51096088896707dd0e963dd830709a6242cb4b83a50dae326c33c86990a8a195470392c702e50fc61a693b0875f0bdc05385928753089c266948486f3239451c436d86da3b347e9436d87820f348e6407184d601c2195c01f0cf90ca600f817280e30064320866f0de216c460484550032190433786f10dee17dc37385c7049216c41388e7f04c64e0412294210cee255420d832900e200344918bf31075003630f800d1ec50ca65b789231076009c20f88dc85cb102c22842d784261464b0542cf817a115462b42c7868a1b82160d367138e09da14fc5b51811099e971801f2d01095e2c8828d04b908b60b2822883ab1ca439682c0839317142e19154838f169cb9741b7871a11d49e34195899e1c220bad7130001057e2e88f0e8217173c787410981de548c00f811481eb0924965402380460acc14f40c581ea10ca060c92b29ba09da05ac01f1de502b600f88e68123007c04840a78176051a04ec02112950216916913b0f1a3faa038c01f044605bc21580ad0389014ea7f943e803f005c084810b003e057c04281c1018a06dcac8807102d2014c3658223244209bc116841923a9021600f807102be05a4085822324425404059824304de18d4358891d04ba10b42c1932080e3007c3408017036a088c038800f260202340858109018a071c0e586cb08b60f4400c842c80e3007c00b810902161a04062816900a61b2c038848908b501c61a8801f03960424085868104d60c1c34f8243002e03140da81c702be0c040b482e900a61b2c0ce813d0696097ca7b845b085a0eec1c5808500e2045cb68909b005601b43ef87cd0fd22084051963b1805021600b82d727b22302038c7c10d3e04f421984a300e2417c8e5913d23c600acad3847280e330f466a403b8c0a0b92018c4732549007e1118053003e00c42a38171241e0e5c9ee803b049500c6029801f00e205c4364813d09b600c452d826d049603041358f3b00ba2f3c04291ef1fb247d472d893e810b014c00f84db14b6092c060805d04da0a7408580530496136c52d8171083e33f44c195632359017604e82f48063017400f84db0446005c084810b0062153a02ec08500a64ad4125805d010502761558a1c810b007c0b8822302c2014c0388d9d1abe020e059826e80e3005c0f38e11058e021201dc8e50849007e00f803b18da1b2c00f8083095602d401d843519c500ee01d80a7010612ac133403b816a088c365801f014e01c404184ab02ea13440ca86cb003e02d4b708083013a12ac05381090216088c00b81d50ede051c6318aab21ae1aac10f823d00764d3c9808e8d018a023462b95d90ca2234c0a0836d03921c3c6328c212bee4adc526417584ae05d40ca8c4884af315421a8ca8832b08843fe4175989e418455f40b5814e325400c80b480bb088c02e8e8c816b020c04e80b3003e1a7c36583dd08a61f0405a817506f208f4746417584de5cec3a040b58166042c1118017039606d42a7842d0f16438a041c08300a6042c111801702ea4d840ca83e50166101420c886304be4b22038c09d04661b2c1118071016a095c5f8817526c2000408c92cf0656087c1948cd318c6302c4c486ad059d0ca62578c6b0652304a195cc67181e333c10e8329a71a55da12bc0b5014e12ac12b82678d96088c6488ce118ce2b3426890da84af12ac05a8071014e088c64581d5955631ac624821f0d1e134427c8c62816b007c636801f0d96338c00f86cb044602d425593610d9902d66458071803e01c467482f918d901c604e90d7258a12ac00f86cb00e2294405a8c6b06865c5a05ac0170212042c11e803b018a0be462b84ab0466051c55585db2a8d01c636581d52172007c053809d0466435c962823d1d1a005c98080710212042c01d80c5011a02d434f8223219e134412b8cc518f22fbc65283430f5a185a12bd6e105f2280c5e28c5d18de1aac12b862918ed095e27684ab0ca224ac4588843108e1c4c38889211142520c36d41d5948a0be4670418d805650d2041c0530446020c268818c81070274041810b044604b42ee801700c24d3c21240838212042c00b806101064f7a0cac0a70d9613748b68bf1130a0002053c0530776029c0c6c0c1049503e621f842c818350dc09780f8814f0eec36580a709ba45b45f880c0814f0eec05397750b06160408585b700a6092c11180b3032a10940da818b031a52a20cac12f0212005c11e8ee72602541429883fe814f014c12583bb02121b2c1118017014e28740b084dd21ae08f46f18ee72a764c04746832b2a0a072c1ff40f98212042c00b806120ca020e0628082814f0eec9b0859e803f007c04ec0530495007e00f92c5014e042408586cb002e4d0426e823d269e3a3440e93a3271d007e084810b0d96005c04e80f909ba007c0ca881d08b5065626e8017269e031c22d401f8d961374ace819503fa) (ReplayFast.packedGroup 6 0x48c66740939c8621a442d8871101e05f410e81ad02062d0408087f5146e4f7413d831706261c74049411fa65604da041c17d1e420cf413d808281271edcab78f7501a202dc05c8253005e536a041d3dd181d000e06b8acd18ce1edc001813d05ee24b44349367028e4df41268ba510e2203c0418b9b0222040c1f7879f069a338c27d8cd7149a0c0c13d8b9b01ae319c3db813d05ee24b4438880f19c613ec66b811102061e7c4368853181e4d0ca7697810125020e08f801901ae2b3463387b7000604f417b892d10d24d9c0a3937d049a0d2c041409381ae319c3db8acd027a24b443888a10d92024c65a8ba11fea1f3c2cd82508007047c06b8147168205c45cd83bb0616319c566821d0d9219241a094672846121c43888690b361fd49b38003121e08244954003843a121c2cd80bb0c921edc17595150bf6366c3048237046a000c2f7411f81ae319c5668147017632443db811f16820bdc0ab411f82e20c1c5cd83410dc1037e088834681af31a406b82f9159e0bac1a28c1081af2b3c06b8cd1025e33940dc887111b6047c05380de823f337c257846681bf04bc67281b910da214c43880d719a2047c1ab8acf01be2e7410881972e7a324c67d8c11024e53b40d4827b02fa05fc61d8e8319b1065e0978ce5037221b449087b3023e035c66880df173a54dc0cd83410a6a10da097c11f060e035c6688acf01be2e741088341025e065c47384db10022d24472883318220fc40938c3b1a2a0d8a0cbc0df173a0d0406b8cd11926065c66f84ad2659065e0978025023d04be08f830701ae334406f8b9d002e339c09794eb19be21b41138ac90ff613643df885318225514b57823318760e7419b819719260de420c8fe4832f0c1c2ff824a823f035c66880df1686047c672819703a620145208ce7025e1eb466f8611096a1164649411f9686035c66880df12ae2e7206bc0d7023e085439a80df03361a7c0888a411365085608f8ce5037221b440188690f66035c5a18357159e037c5ce8211147a339c0cb92210222290418483412e0a029c2348c93069a30ec0be96ad034a026404d811b023a1f0c43b88f9070618bc8c090f8823f035c06f811f19ce06540e9cb4301be2e741818111148230441a0837d0f3e0d3461d411f8e6a04bc66f845901be2e74a75886d10062d0c5678c9300d2065c1818c11023e1a9a0cbc0df0329035e06f8b9d002e035c18396970d7211740918ce7025e118c66f8cd9092a178a097cce701be27a45ce4123860e134c64d85ff0749035e56780df173a084467287b3037221c446d88a101ae07c41138cdf024633644f482150abe339c25c85150e4a324c0cb8510824704bc66f40d799ca06e443880df173a048c66f80d713d2339a06bcce50f66236c66f80df173a085425c80d7192504be46d80df05ae2e72091c4cd02461e646734123825e03f467281b910da213471c827b01fa037c5ce8acf0422204466c84cd26c20c0460881231d0630ea097cce5037221c446d87b3025e0ea466f412f825e05bc56784ab2a8d06e606f92dd1739037e06f8b430d96337c5678c69043a06e467387ad03a614542af88df10e6086c5e1921b066613e210dc0df1686007c11192d283ef137c00040df98d2037c6498acf00d206e41d78ce68373037c64983a70856337c67284b918d210d467240df81be2d0c111801f0d96337c0fb8ce718d206e4b8b8333066a30ec9d1826127c507de63480df1686007c0fb88e719c907de56780df16861b2c66f821f03a614543d5855f11be21cc4c440df81be116466f40df959e114c65b80bd0aa204f463487b905ee44543fc835f19163fd46728515012e12acab491050bfe086c06f83e524420e4c188842c83a731a43658cdf0f72007c1118acf036e07dc1508cd9196e063cb1780bd03a6025c85542a1836e339c3658cdf0f72007c1118acf03ee3364a15962f1876025c19c847083ef339c567821f2a9a145c46988d511be216c48c88732a022fcc61d95770542476206bcc69036e2e7467287b3159e051c05d864105f21fe4645835f269a145428c84ab095e025c4388cd919a2228406b8197085906de29d81f6832f114c65b83e708dd035e9ec812f002e0e341c590cb26be2e741ff81970a3a06dc1d58ce707fa035a233cf5519bd10de2338acf043a4f0c56483811926133466884a7012e190404f845505f210b465b836707ce02f41ca8871114210da253cacf08ce11c67ba814685f30be467244678f721ecc66f8ac919c907de00f8f3e81af14bcb19847127b2156c0fd8725094e1e1c3cb81f70eca035ca5883e48657087c786941313a906560888a4107dd037e0568b43099e17fc64d8ce7032a1a249c5901319be54bc17b8871266222842298cd9196e2b3caf083e71be60e4c06f421b86562d0c10d854f0b7217fc2338ce70a2e336471186a28a9f2d241748c690bfe119c673957710e2228446d8acf1b66553466c84532bc232dc1f380bd086e0e4c244446783ce46420dcc4ab0aa2153c5a181b9289255a423381e70bfe46422a7c01f095619f4bc28ce5095e33421bec17d05ee084c1a0811f04fa292c1b387710ee6215419d43458cb60ba451e812d18b2051c119824501761fec66f87b906fa339c2b88b9d1e060d14434886b142e4d9c48c87790c9e153c1394571803e4ed22a7c51d0e96))))) (q (q (q (ReplayFast.packedGroup 6 0x16342c281712d2e258406b8003100a13d4a368d0526ee59b49388bf6846f534c70d423584321064564801709a6136c22d8405046a11e4a4085b90cf6004432a93fe846b0c1c116c19307f1086e20c8ac909b64f0426985810b660e3c51c937907f6183210cc203060e05b20e3c5ab038d049e00f822d1469047600881268237046c08e87d2842b382c3cf41e59f420f2c7e141e386a62dbc3cf41d58a861394a1b82c91995074e1a69372812b04441aa83ee80671ffc04a402d805a3e7c015903c805b00b40198f86839b4a4c94e8949211906e68409279129249f20d6ce350d76017caac41a39ea600020cdc0290d3d065e034832a8323010c23d41838f0a1b3a0c0c2571d720a620abc5c5079e08620a9c80b194d04be136906704c645c413591ed025e0adc0d1920500be4802097c8270fd600d496b841f23fd049e82b824a812706849f2851080e301c457382eb15c901c617b82ed16d1017e2d880710126049c138805f098a1a84a6786791945024e0a9812f0b6201c4049971308ae03fa0a9c12f077613141ef82490002049c1558254825f01c49d2412780e2054c2b74123853a4312038c07101ad029e70f8db5215d01c600b85f70bfe01c42d88545014e19e4a608655024e116a053c249014e131400b85450bee09142ff80710dce1bc404985b10bc2048c22d8c09024f049c29a82690305048e3218653088a1154a1084a113fa048c30f84d10db9048e1ad8000814f035c05385510126048c4fe85e1012629d432485ff1bf25c82091c0a700e2024c12485e1028e1ed432480bb09e20b1448397d126ce025c9be824d04de0ccca058b16814f024c09180a7066609245ab8b1d150a1b8457d40a784d204bc2fb86e70de2024c12484c50b62178422a801702ae26440f881830302075446080a70a1d0606199868903022c7c5918ae716362c543d487130a36191c4844181841e06020c1c01700e21b9c3789459013e186421641818666060406b87ad06d221bc486848725ca191c57a418196be121c57f4157825e115419985ff01261a242f085150ec214a42bd8643041e055c58b818116be504457741818f5a15041b48b53150624c459b415796622cac2a08b12825f131425e41238006048c2fb80710b623674093c2710a6a3aaa091c5f70de216c413884550c3902a605d921b06be0b044344093849213140b981230bee024c00b8c9e812704bc054809302461114093412f825e048c48594b90b6202a404982450bee31644198249098a239400b801f04c20cc4134840b024e4424995845509ea14f45b788dc825f048c05480930bee0924262801706f61bc41ec8451024f116c2108ac8824702a42d88093002e09242628e4711de19bc1bd870d0702116c2058f3c812716c405480930ba21314124860102e6007c0919697258e4fea091c4c5049216c404980a90ba218040b9824518b220cc038801f11ca005c33c957b297239fc0ea81231bd21b3c1374093849213140b980a9025e049c04996c0824f02a40978245002e09242d8815720ea20cc09341579c8e1c8c1004127825e01c4262824906f62394054801728b21c342488381024d04be262824911ca007c05482450cde3164097879110661b3c19685f700e216c41378de904ba064479a412f898a09240b9866f0bee01c43789365002e0f646f7826f1d6a10b2093d3b107f652a2054c3df02a604bc2ff8127003e005c12484c50b621784ac9815700e217e4968951b299e4ec44f88e67015209bc0c88f35295102a61bd801f1466089c05490d70e72245c1a08d5482af092426288e482a717fc2d8812f0eb2114c6de412f8bfe1a7a093c249098a05ca092c7570d3d041610e8213152904067ce82a51f8d03fe71b8dbc81bf03fc20c84051fc6037c7ef40ff9b9a3f6a06fc41d08363e044a48fe6814f19e430c8e7e8127005ca2c85450ca6009422d40838222059c0e64073869a529a001c0030856020a001cc67159a000c61c8ce314e221a442d8cdb010601cc111801f0126029c607833d29f605e466b853103a1029e09683050ae1024e059808280e72d040498c670006336c6718083033a30e456680d7146e029c538886910b621c43fa8715043a55bc06a8d510056019406f8283024a15fc039831881bf554c18a81810afd024e6338acd000630e46718a7110d2216c43887f519b6020c0ce821d146e035c0598093020a03fc06f82a92aa60c540f2956f01aa01942bf40df81260414538886b123221a442d8715033a1edc5df87490c52145471580df26961484adf88ce81bf09ec13e97b3181d024e17b8a7110d2216c436884d100608741f780df1272024a06fc3ef146e1a4c06f955303c606040c18153255a08c403295a081bf09f4049c303181d020e0018c3918ce035c5cd8e4310d2216c0498ce306a6020c06f8b408127035c00b8c67000630e45cd8e4310da214c434885b0202303c049827b27ba2d0408882f702060c0c1f7409397362b3406b80031872309404986410f76005c6338e4310da214c438886910b621bc4868101181e0264450817d146e0c5c9a5870f0ef21c6438e8cd707d609fc9958cb52dfe5114263859b290504060be837d05d60cf45a096af0202338a049cc671c8621a442d8871101e21b4429817d159a087400b81ad02062d040418ce30126303c17596af0203) (q (ReplayFast.packedGroup 6 0x26720f2d3a11bb9075650e82ae82e348840b880f303aa15a4320829e83ab006422d40f3a4420034079817083470a440f2846c82bf41e49348f67228d0036320869f00be4884bc7815f01e6098c0d1801904d60c5cace841b13a60b241bd800c83474884bc787bf0b51057e0799221264e16d400c863908f22974a1b81f304061a7c00c9221067a017cbc789d281e7075407982970cfe16142c696d505264d0c910815f034609ac131832f003207ec25283f9160e3aa21fcd22103aa03cc14b858d0b0a068c131829304d6057c00c93430cfe0cbc0fd84a503ed0e76910839c8347057c0ea80f3052e19fc2c2858d2daa0a4c9a1922100325564787826304d60cbc0fd84a503450e76787824a82bf07540798297052616142c6922111ca098c135832e81e703bc91080f303aa057c00c8173003a0904ae5879d14c216342e982630c8209ac7578785073a29240d1c7090345057e00c80150b6e48841fc824b01e6006400e81d5268648842058fe502be5c24ac2440b81de48840b981d506210fe60779221003205cc0ea861f003203bc91081730a3e2c9a0eac01903aa48841fc8e3508aa49ec3fb81a287f348840d68f0f07ea057c099922103472d140d141d589f2488431c863f0816075412289512a8650fc0fd81f3040637d41fc8a5513a50fe691086250a862d343228b19038627f475841d58c8218fc31c826b09f2488438481eb047e0fe4b22828d262e35ec20d81d505920ca45e786d302a513e6910805f0cf64a0c1fc44e58c8209ac1319221272213d2267c625028e000c75880d6877b25ec61f40e581ee039210dd22104360ef427243ff8bba1e4c1ff84f4871b006c010822a83c71ae41c6411f8dd21bcc26d84d50956044408f82ad099e36747b6853d03c6114c32b9348899f1ba437d83e31dc2133a278c3552e2e33c208fc4d509b60f8c1eb83dd0d9213c427c84cf00321b2426a84db07c60f5c1ee86fb09e213e4374811f026e092c2eb935d112d13e608884ab0d460ab433c81e3033213d487f90f51f4e5f8488b44f189b604441eb83e309aa12ac36482ad09f2136c08886990956135437982ad03c6160c37484f528561cc42ef84f0855b0d546789717055a322a27cd0ff1f4e0b2c88b44f18df65c7a128c6771c4100b648088fb10fe1f242f785c304a200b41c344cf89b6079c22c822902221bec1f187bb08a6133c31984f1083e1084125973b04dd13c600c876a899f04ac39387bb1a110b4635c8e6b0756133c0fd8c350a220b42275c3dd25cd06161ae80bb030903b600f896b1ab203b4b4c44d1843a2a4a054c6490151131e6788d550f3d0856428821486630a8c85e4017802e0cc208fc017023d086e00b821a841b005c10644bd802e28b20c0c0170301128e00b84a2813b005c04e4205802e081225cc0170af1081e00b8206873b005c1ce4415802e105217dc01705f5001600b8004816b005c05a44af802e27da253c01718a504c600b81308943005c99d4497802e293a24ac01712bd11ee00b8742864f005c1934479802e3b8a238c0170c7901fe00b807e88d3005c7334467802e395a057c017015d118e00b907488bf005c884445d802e13aa21cc017173d10de00b8bae886b005c4f84411802e5232205c01713ad0ffe00b895887f3005c9b643f1802e39fa1ecc01726bd0ebe00b85f48757005c62143a5802e32021c6c0172c710e0e00b865483b3005c0ec4381802e4b421bfc01724cd0de600b859686db276c152832a86b70aec902435780be1c2a0fbc28303ed0c6618c863a868f0c0c1838b6927ce2b9a1a2c94d18c10cf620f8990867337347f5833908363fda19ccdcd1fd610147f783391f060cf44a48ff2867b373420c8fea867310746e68fea866f17841bf87e6866302d4050432b86da47148de83c71f8d085608882148633017c809431780be092a18ac9ed09cd0c461438b1705da2fda0a0c6690cda0502160c01f277901de16091f52442493403b83111a8a48b203bc07720e10b06160831385621e7a188c31108364932188c41d0832491c8388405129248f217cc4972cae137c280898e858b276422d42c180ee00d420d8dcd245901de6e6841d245900d683880fd249a00d46a28405245900d6ba58823265e209c3f5881f2606169c01a923d129201dc303962d1c3e587c99c8631292e08440bf8647035e203497242a98a763cfa150c6852e550a66045869e850733742ae845e84e30f9c20841098086042212bd437076e1764a1f42538e56347a128c5c30b8a450a11bc99b2d6e0f3492a42358b1a08fc35240bd817602f45e5421ba4420fd44bf417589c205d2106d32713e213920f5d221049505c613592b48257148c15582b507dd047600f81ea815b02b40b281670256010c056822325c64f740b3816507be151c963820c815b0c1c08e88e702e2010c08e80ad07c105c608e84db06f504760b893dd08322b2422d8405023a04acbba8e050b02086c0fe843884373814269936526f2402c228412ba6ca010c2818708823b05cc269811d02da04ac9fd411d82e21064564845b080a20b49ee84510f121e4410d84c5023a520210dc4191592101422d8171105a11443c884d3002e086c34393c10a2215220b8c19102e108663b28c310ed905c613d84191592005c10c823529a608dc0b982e9244212cc4de942d2686) (ReplayFast.packedGroup 6 0x1b2439a833b01320524001946d23720fa4245964d280e315ca0a87cf0b36181cb0b94650c6102661b3833b0d2e1a6406b8147070602645558c57042202ec06080d31caa1fbc0be817f1136308463294150a560e42060c6970d320264555838318ae0d9c108814702e2025c0128b170a6a116404f8c49085a01a4138409986ce0cec34b869901ae051c1c181e7042650944388869101e4d9c04c8ac3293a0934012811112ce1e7c0d793d7011605e46558aa481330d9c19d86970d32035ca128871101e051c3b783830c861a2404c8f19004a30cc0838b3281335094434936726fa24ac05d821310e2203c0bd88a10fea21cc3db8ba12eae4bd4a0a87cf2822182404d809906e607fc28980c10d5e1c6414281410ce50d9e19d86970d32035c1c181e715222df45c98f47183e2e6c1a0c45917110cee06b814703ce0ccc19d8a91135a2df410e83350f6e0cf478c8b9a867b1fcc2af433b8666035c0a381e7068235544fc8aab1e3225b4001425987d606842ca825907490b8628c8f4681b31c9c0f380d9066a355216bcc6718ca182c5be40d983ce0b5c0a480d910b621a443088db0e4a035c001942315565d0c9fa42d781b2216c43487270ea21d3c0f38ac9041e0b5c06b83352845036634c83810e461c9439387510e9e1c3c0f387bb01b20e34564811105ae0cd43cf835706760ed413d839d05c21bec2b681f3047e12ba170cac9022204aa06cc7270ea2079c19e80d905af044426340d983ce0cf40888d050aa21a641c087250e4e1d44387878f0f720cd43cf82e106ae0ba437d833b076a0d9c996827b10e2236c1d082d701b22cfa1d0c6990702079c6c48b6b16e20eac53342e182221e7c1ab83b506760b841cec9cf16090d5e588810316e50b8613d823f05c10cf639287270e1e079c1ce835706790e766aa8c2118ca0cec9a5916f17ed0e366338cd7187230945cd94fb2696303c13d93dd022203645a0435783ce1d3c56481490e4a1c9c38782e9060a035c001971b10e221a446d885b02920cd43da855f0f6a0d5c19d8c0d0a322daa1abcb732d2230da19dc33b29f62e6219ec78f0f760d5c2558f5511a64d9c0f39717067a322a110c4b1095a120c11087b9071a0da4436885328da14540a987bb0ed6022c1d093dd073a300407b96af18550e86a36851504421ee41b4887111421a5c0f38ae90a322cfcac183e707ee11bc599439d82a60e34a3685150f761dac045848304421ee41b4886d10a6079c9ee83b30a320e7461b83a118190e7634b839d2b050ece5b98b6b07430bacb57439d8f761a641fe83a52cba06821c6c1e7066b0cd41a08b72867b0ba454682eb16ce1aeca1f8b61046631cc5bb4053825a014a0fac1f50b11098e3c88262845f04dc117432f81e6282a186ca0115610bee910826e841b1e1410642f581664aba00bc351002d04963798124813b005404e42f38c824d52177c4db07650aa626182c8842f41943324155842e0552150c0ef0d690a3e13085fc84db0f6c95a42638f1e0c32117c75305f5086e354860e841b1e442ce42079f723f0a0f6c20303d90816362820483a317dc10341cf957632448b38c488377279cae78a46818f09241838223003e02ccbd481bb018e007c154869f1b21031e111801f01665ea415481bb0d3e031c00f884b079e3eb20ddc0c70446007ca208301137906de27683a0818f06dc3658223003e0674063830703761a7c20e840503ae074418096b10776116c217815304be4ab49b889930b4e08c440f882726061facad98db5207e0a9482d41bb818e090c1dd86cb02a6007c117845b016647a421684a7087e2862063c307018e0eec111801f08425ea4365841908b61f04ae681630376111c1808e3314b1031e21083bb060e1b2c22d841909ba007c0e781630486031c25141eb828e515462b418b8ffe0fea0b6c41d08361064202908b253e4a644a4929082a719040974149931a34142688148825f0064057c32f0c7e18e413580af0f8205c4079922102da1a7c125812f0022054c3cb8383272a1e74150820c82a748840a980f282db0cbc31f863904d602bc3e080f3244213142d7815384361d02097c153083604ba0a9c32f0836102431f863904c609b405787c101e648840b6858d1e960e7411981eb051e083410d8033071a4e540c5832f04d602bc07984ab0d3e2dbc17a9351248a1a3c0a941eb8c4a0bbca378a9f22ee25720b6c32f0c7e18e405787c102e203cc1c1821b21ad04be9108dcd025d02be19780f3095605b405789fd099d05b6197841b0812107c179816d244218fc0f5826b01e626544c392b50c2a23fc43383ff0a16017441f42f3865e18e431f83a504d605b4910824505e602bca1f84e5083e1852179c32f0c7209ac31f824507e203cc37e83a504c605b4910862513fa261c95a841f08121d8c17986830c2a142c321833d2e862bac70a8a56867b4ca436a432f88aa05c20e2c26b24421efc12293790b4a1d020b6c17108aa488418b841f01e61acc2da816d2ce20714135826d01e65e8405792c925cd071613592210e5e04aa0b6c0f30de616a2057d221003e088c0b680af04d6071214fca87084907960b381bf045105c6135826d02e248840f2863f0c8259c44c341e5883e05c407980ef0032116c2b585690c7e18e40f28111053e249c9cf86a4853f4884231823f0c26))) (q (ReplayFast.packedGroup 6 0x12fc371412182920ca44fe411b8ca6188a083c29d0655040e006870881b31334a2d40d583c20694b0c811b106103463048075005601b43e387db0fbe4bf4470833f0512507a065c6cf065902de0b38a3480e3035c06a8b16804b034406580b7004a488417480710492036206ecae916822cfc1708b1681b3003433593cb0a2a2d043fc8b168197034403880c10666032a06acc1f166503461838024816f0094183807101820ccc05b80cb962e035c60f8455166502de1dd8071016e009417480c1066612ac9968b40804b0eec01280cb09b202dc25580c106665c5c00140cb804a01c406585e10dda10ac060833315d22c5c06b94110c8608ba065c0250196158c3dd800d0e0a1adc9bc84712795032e012807107760304199800d01aa02dcb1383150bc2032c28a89e50c860344a088b5681a30eec05b946b0181032e0a980b9801a0222012c00d01e61eecbeb87650172145438386bb004a09fc215814901820ccc06b800326ee3d1c4698c6517ee216c1a694fb184102e600687bb0e0e1aecbeb8a55049e0eec05c831103ed01c606580710776034422a800281a31eec00680f3012a4f2c61a87030e421c8c1f840cb88565be406584cb01a203645bf8121095604f4678815501762d8a06cc4ab00d2030419980d910e21fd46a881e92819036617b836281a3032c2b184cb09560304199800d0206034406c82e905da0b3c0aa811902422fe41bb81c50111036606083330956032c06882cf29650346034940d05ee07a4a5940cb895601a41dd842b2df2030419980d5016e0bdc4038a2e817300343dd853509721d92038c1070aa20eec060833309765c5c05b842b001a1eec5c184bb027a30fc3da815b068e497403840b798ce035421581490956054c06083330196037406b817d187e1ed41de88d311aa236468680b9016e216c9b192d501b20344632809b0a321c7c27e944302f60dcc3e595b2820f040c0cb87b501ad03760a9800d01b9032e03480d70956054c0608333001a1eec61f88d310b6032c3b280890e4e1c94181830716362c04a7d8b0e8197054c00680cb01bb074c61040cb8a2a12ac61f88d526c60354215814901820ccc0be80cb035e0c1c27840cb8a2a12ac61f88d310b61ed406a815301820ccc1ac817d0362032c4a1811901b231949a594fb04f6362c5fb40d9801a1eec13f40d588562df406a84ab091a030206ac42b029203041998b8d17022a4c06a842b01820ccc06c884f10d2508c5d440d98856003406c82e905d62db49a082450a4d036621584d3174603041a68b75001a5abc5b686bb060a4d041228e1081ab12ac576806905ee0d8c436880306aa0562069c00d0f761d941d786fe818303040069221287a421c335842b060628ac13640c1801a054c21940a98f6e02a204cd1131ae642c204ac53508b500b658f8b1d14f22bc44c08b0f0f6a0cf2006c69903ce1eec06c802d001a1d8404a80c104b2355204ac00d0ec203643dd802d034218cc10089cd07d6079c35b86b9012a01dc20c833723d9025620c8099258e02549cb80f6812b0eec04a409982e60c4204ace9d1369003604c80d90f7600b40d08633001a1ae44e683eb0d2e079c3b58333012a0c440b9831101fa4ecc08380d32e860bac1b740d381a60bac6078c0d11862daa069caab18ce0b5c9b188d527ea035a04ac0d9005a18cc00687bb0ed60ccc0f3809903421ae44e683eb0d2e1a24000809501aa03f49d9810701a631945fb9457069a3082069c0d9005a273431987bb0342079c1f586b9013200343b58001012a035434b93b3020e0ccc06980dd0005041e472850e81a7079c06c87bb005a27340d086b9013218cc006876b0002034c001834d044103560f380d90f7600b41f589cd03421ae404c8633001a1dac00081730129034e6678ccd0a322e5a04ac333022206cc04a8d8907de2344081839d10da2cf442996af069a0d5a04cc0d9005a18cc3dd81a10d7208044e683eb03ce026429a8ac902220a1c1f78459013e115470584291411030612c8334813303643dd802d139a0fac0f38025062206ca016c6970d321eec1c18147013214540608ac9005a2aac62b8b170176034c3f7889b03d60e4c06a8c490746318c2658f8a81ab116406040d39556354422c8c48805b079c04c851501822b2410786990d2e0e0c0b880d90f761dac045833301ae051c3cb87b706d221a49b3802d15222b0c53f8ca5293a0bdc119824d084a1bec2b681f103e632ac1738aa506fa2a82016c1e7013214540608ac9041e044434c8697070605c406c87bb0ed60ccc069814701ae1edc1b4886926ce190c495823326fa02ec28a86c90e6a027c4ba84872ade17842cd8097034e215c21693e513b600b2069c0c10d321a5c1c1817101b21eec04c85150ed60ccc06b81e71726307c1a040c18d321a5c1c1817101b21eec04c85150ed60ccc06b81470c861e5c0f387350292000c3da80c101a60da44ba8487152221c4434859b017655bc3fa936701aa063413b40d386665c5c2558519284a5044a33887110d217842cd88a126ce4e9c0698ac329461724a4e40d3a84a21a49b388710fea504448781571255030634b869901ae000c3da80990a2a051c1c1817103ce1cd4555974318ae0fa4a0a87cf07ce0e4c70e890b05a233c458b81971891026634b869901ae051c1c1864303ce) (q (ReplayFast.packedGroup 6 0x1dc1e384550832101420e80bd0ac2050a05ed23b246641bc4a49236813f025c002801f1009025e1dd8ed3003e010c9b2809702ca099c0938e7d088e448204bc3bb00864d9403cc267256901c619c83cf00ed01ae81882bb1f55018e1ee85630ad215ac00284d90996018c0ee8c2329024bc422a95a903761b241ee841d1e123424aad822d0dde3b7419282fa80c710742b5856908360f7403184d903ba4ab426586c9000a0044009801508aa10141c78c0901923724038813b1cee061c85d81eb1b224dc47d68d952b720c842cd806b160602f449982f080e3158c2b4841b07ba136400281dd00c600541c784551812132c6e48405060617340f380d3077e01e450f809700d201c204bcc971c1623d2031c4d903ba158c2b5841d2f521b04296818900c613640ee84cb07ba15a40028455071e30246ee802303d60ba418195b913f5018e2b1841d0d82062429691e903ae38ac1ee8569000a5204978809f08aa20e4ad480631346025a0eec5630ad61074088804308aa04720ead2a1253e422c94c92910b46105a0e6c2a51f9d070e55b8aaf0a362a3a0d9cc07187d00b64fe947d191600b20cad49525c1063e124805f130d06360e692a2828317ac06b413981be088400040c5800a14bc06240f981f2116a096c2751441043e1e683cf1d15036604484e681a7064c2019222818b0234a1440b1800a135434f40ab800a136434f409f844a1042030c061089a063204bc663004502361fb845a80b301641204089800a1a7a039c531031e075c286847508590086324821d0f6e0da44ba848710d2166c1048962800b14d404f864100423f140128073000a15ac78c845508b203041d3826f015602c4044808d060221443ad408980e6027c32080211f8a009413780b10156025c3de80d903ba00142b584ab0d12115406083a701120ba4046ca350d7a35649618cf502550226044808d18d64f144a98a9c811b1edc04693c52622509c96e8a8a811b2b445ec835e811302240828ce52b7a570443886ab0fea2fa47a78ad681132f1c6388ab318be31f405d8587072a1aac417407380420774002856b0c8252bc3de8fc51e32115422c80c1074e138c03980ab01620dfc04480c50952119c02d8317003a10e4acc4089a0ca03142544073813e19040108fc504de00966308261085900163de945b004219043b587210e4652bc5fd8fc51e32077422a8459013e0e9c0128379000a085460b83b10591009601081dd0182011a010c26b004a090c010800d186a1c8c390807307e205ea039c021004a15ac26a84cb0e02027c22a800d186a09a42dd842d043e11ea010c459004a1ef40448455004215ac514808b0eca1c9c6844021804a0224184802100e6069a010c073004a022404f87bd0ada07cc1848455011a4f2c39e82e7087a00849e88896811b0e9c01284730112027c7a9830908aa1cd40458491042e097c74582c9007a382c04c40898f7a516c01280890eca38bc22a809f112e23b4284808d0a95022622a87bd004a036418096fd042100963de8089004a2b2406c8455021e5bf40698a30821f022401280d308aa027c3de945b044e0e9c3b28e2f043209a421688ed0a12004c046810f0045034e9e7943f01164f2a05cc00d0dfd009605c8b45074e0ccc22c8455041e0444212819503660abc1f783630f6e0094498939302822cca044c45901a60ccc3de83a7025a1d9471780890e4e1c8404f845520ca0a54122826904be10b49e880211a6a11fc86b81c303a904b604f80d3001a124409c87bd0ea2082c1d3812d045e018450e82af044e2ab2117c0d30f7a1d4482b41c3a78228745fe8cab0eb504e63de875104160e9c9638240825b034c00690d681a71ef40e181f3027204b42b680d30172138a069c7bd038607cc2b683e307ba034c22b82dd047e08bcb7e8136845f1ef42dd84948387070c171808b013e1ef411f8495048a16ea0e1c6c50d861aec9e5823306660e9c11e824f0b6216e41178257050a0a7c10781c30c8a1924495936710d2508c6788459118a276c665428584ae089c56042578d8a08f412793cb0b7208bc2d882db06661ef41d3811128b6135c12b810701ae051c55d86e1189109c614e89830c5646f2117d3cb049e16e42d88599047a1b1419982710f7a0e9c39a81111a6a04f4113945b09ae115412b80c90e6e037c50e825f1e760564117838704ff18ac8fc42718d760e9c84c829f032a06cc12cc6e1028d093e9e586bb0d7e1a82117c88110f620a4997822f10ae04fc90f422f827e45d2110c3cb2401087e28481da842f38b410b4213a09243da108c7591461080600f89e083ff09e4495963c83e310c43634185818e0b020bfcae101ab0a9c8d040d188320b2200dc0110036464a04dc7b52d22236448692d511a6216c9b388df02fe146410f835d0c9202ec0c2827926fa5f4424595792c9a012c2e280750136166c06a80d083d71314380802283d30b0c08840f7989203dc17b8c59164d079e01b810903262d6205bc01f016d078615188b4838b0ba408180ad1b3a1cac0ec8d3f062106c61ec850f081a117a0bdc00d2579056eb5f817b02b64a120d7cfd70671069e2359316834b299c534418d811a03220bec34b045105ee1e783c3201d05e682582a5206505c612092b7289d056e81383c5253105664c1920082ab0bdc00041418bd6) (ReplayFast.packedGroup 6 0x97c13480fd007e017407792cd29ee5424181953b05a63964271849308ae032202ecf3b1d0a0ba402e898300520a9c8b48aa920b101760bb898300ba49d200dc003069606d40df8351003209ac07e801b062e1a2402f869f1eda0e5c3c5872b0dd202a4120401b803600b600c952301d611d40ee84ea8053071c118401b80060d2c0ce801904d64fbc12f826902ee3cec00d80af00520ae43309401013e3734016920320ce1a3ca1a409f9b9a45c2016cdcd1012480a014cdcd0e35006e00c807b04ce044c07583111b162d12001c02900364ad4077801901fa02dc0588245017203b4395826700f6041c0018f4b09c6550c9594003a56a04bc12280cd013e0c2c1cd824d0a2a12ac2b192e7023200b49f68002820f0914b8f40ed8052006c95a80ef003202dc09780b1048a02e40668261021203b4964810725660a6c9a185910b0a12840ca84de820f03bc0978245019a03b400c80f51a361382066c26f0896033469140ed844a0984147859122f102c6014801b256a092c11a810901de006409785bb01624bbcb30801304dd02c6014801b256a042409785bb049608d40778037816609bc13380138022004c0c08240803700a400c80fd0d12017c088872b2ba2028434f8f6d025e1ba418b82410162033c084807b003600dc06f40b181fa02a669f807b0086037c50e80368053006412180b90152573405286fb016200a427940a98172090c00c80a9000a03041798d03061102a605c80b3003202a402184752a4603ac20c8dd1044a13aa054c0b901660924076922104de093417484ab01ae051c2b1926b015206cc63340eda4420ba42558a0704de093406b814701da2fcc9d082251d2206cc93540ed81ae103c68892450e7e31b40548ad28173006408840b7802e044202ec93d1306496a01fc2371356281c88f8a1304be1cfc31687a6806f5cb40ac8983127a47e200dc05d2c6a034200cc019003605a4b8f4019803602e40b48233006e135c00c84ab007e10b41f38453018900fe00d80b9007e007c9638d3509ae114c05b80c9131e032c6ea8b7881970d3429797ac818b035c0a388131586199c65a40b982ce006c00f92c71a6a058439b805988a6032201fc169003600dc09e8245007e0eec02c82b30556491202cc3bb00b2037a01fc01b006e007c963801902d2059c137824509b60584a6780471abe090401f82670aae114cb59403f877604f401f807981be0aac19c403f807e01660ac898304fd00fe155827100ed00de1ee801b82d2006c02197751c0a520408480ad004a160495a824b03fa05840b4801f00b24c9c10686cf000a137200dc01b048a042c00d8169003e4b1c06284d902a6041c2dd80cb006e02e43018527048100de01f8027006d00fe134803f00f100de0a98d3506a600dc137829b01de08d40c040cb82d2006c06284d902a6042c083899509a6007c0e98027006e03bc13392af128e032c4c74037a56a2de401b40cb83fa5acc065847d01d9041e26c815309a605a400f92c71a6a1ba400694b91eda09049ee80cf072e00fc4a3898f2d6603b60a9819908865992062c1690036007c96380ed01561a7c02384dd04823b9c0628de281db042c06b81690956049c0768005069a13746f190d7039d03b600d812704d616ec12f801f258e34d4085816102d23a5c925835321ae041c10684dd0f82290c0769327134e198c95b898f07065aca083c25f003e4b1c69a801b02c205a41a990d707ea0834076810705b60a42083c16902e2513ca0c8107131d049e085801f028600140934143803e05a495a80ef255e34d4085801b02a616ec1378143287a5cac11a81812685050e00f81279d2e27aa085c1690036091406880ef003e4abc02e931d1426097c32596930f4e26ac1858da4803705a4085801b01a2017c093401b82d2092c0bf810b02d2059c7a586a5030a006c0c482668217050ca8c805f02d2058401d817f1e961a94a1f87870f1e042c0c7834d0ecd063e0a1951902fe3d2c352805f02d2059c00f8e81030a3a5c13392450313041c5ed418582d24d020bfd51902d2058401d80ef003e316420a8153255e1a944a3939f0892263a01dc03b29ed050e0b4824b00be05a40a0c9830e3504ee223927e824f081c38d83c1052205fa083c4552d6503460838a1c809f08c46b48823009e4cbc8be8d5d24b102f616289790a122772057cae12495027e12e94912d8a1534723408987ae03e2012c01f02ce39f200dc3bb000a02bc3658005012e02f413780250ac6006c12488052d91006e1dd85290ac6159c22a8227000a3b64472801b0fee076c98d80d10cde186c53283252569009605e826f0112115404b809f085a00946d0891d0d0a03c476c949481e30c0435240bd817a108404f40bd811203c417a409f844e022404b809f007e11543658a34813f10b41a2826e8113025c0c7808908463fe415d879e812f025c04f80bd000a1a7c21140bd813e02f420c81530eda061440240bd8776025c04f818f017a12ac2dc86a10cf63614155814125b502f62dc951b0dca533c6d5846922d9027e20d841d012e027c1ea80770f3e0ce420c8405027e0a9415d881f114a02f48f0897724a2252492040bd8dca16e4350951b0cc246c48db84f72365027e19c8419080a02f41e3818f00ed025e1dd801f0086025c113841b2eea3b4c2c0809f0672)))) (q (q (ReplayFast.packedGroup 6 0x17fcac2802517720aa2016c5ff048a550c0d68c59007600b40fb40218066000c36480f301de03f4199827b04961c241198689072e20cc071830b057e06b41348147069601141dd8111027a260cb968f3b046220843e4882510b2209c3f0881f25fa01842f48d69000e01442f8864903fe008442182ff2cdd0146939941f2309011600180f32e5a040c0228111130604f40138c971e7608c440f92fd0d920144030cf850172401a028c0d70bd200840158c4e808b092cb968f3b0462207c98192fd025a0b244d280392bae35e41f98fbb047226c2019c051011600cc34f4039825a26946bc85e7136100ce019824300a2097c12480830cf6192c36483030dea5b546fe93431862399400e830b139a4e6474e82c9130609a4123972d0462207c97e82c9011a057c01c8d7922fa45fc7db83ed230900ce134805101161a7c02883170106017c019864b008a05cc33d8333016e024405b83e50bba4f84216939700c2399451d817d12b502de18c8c2e81230eec4c1805f062e0f942ee93e10482017c1dd80cb0d92091c71285bf0aee5cb411888210f9217c40b980bd14fe048428a978f27160c5c1f2839310464cbc11983eb028e1e943708f1b017618c458e96ed08a6315a019c05104be020c33d941901160ccc34f8317008a017c0b9867b0066024406b8b1304b229fa048c983017900ce16494372bae404c73280330409020e028808b2b9a020a046d07d1f0a1e348264083810603244c1408384d20144041864b062e08cc046842d07ce114c22c84ab0189023604584592f5e114c5d888b30aca047c1a58d0881070144325867b2832131406480d7062e02fc11982472e5a08c440f92fd0116325c022825f028e033405b842d07ce204c04186c108aa2e1c55c82c7188d020e045845b2f5e023422184410cc633d4041809106a620fc185907b1af2460a041c08b2f5e19ec114834b0106139a066c67b2832022c45985630d46101c3748033099237fc6ac82d9051603ec1a9857125cd032e6d7815881930144262867b2832192c1dd8dbf062e09a405fca3f286e1774a19849903da061c2b580f91166134c2b240bd817a037c800814d1f3901461348dcd017e0324124821300a21e34121914f05764272028c0bf0426091c91081770462207c96f80c90486014415d907f229e013411d82bf2686499412f837501c215548c340518486084c123922102ee08c440f80c913de26cc84e92df009a171411d82bf268643c412f8051215903267ce82bb201102fe0c9815307de034c15d835b1a8a41aa05ed36f2e4d02e66bc8fb6816f480c15890f881631b940068968815f22d436891c4807343e4939914d007201ba054c3971a9e20ca04fd1c520b23d9c894408fa08644646d290b281130aac18940879b7638c2041c6e90c661864399406d80da1e7a039c073056a3a4a039c3310f3d01b6152912680d30d8cb2581048057192405d97cf091622dc9fa86270056234c9b3827904ee01349cd93bf00d90176000800307dd016e7548003130d01561ef805f0832016c02a824914aa3b4c011898702e609142d983bf00ba0ddcaa186bb040604d4ac29559069e116a02ec33314aa50b49788311002a0004493829300ba1efc1a580dd14fd01760a8863680b70924769805500b6064c000405b9da6008c02a83d5026605cc7a94057864e5c2202aced3098a0924116402580aa092402f8a550776116c01282e504060dec6168282804b092402f8a550776062c68c815302ee091479d80570462207c09992fd056627d4012803b160d009668c802505660eec22d8a5502a652f462c837b06520a84a7b845114a61eec185831b09ea101c6bc919880af05cc02281e3050501561dd824900be2954202845b08a2080c616845b08a20dec141403b8bfe092402f8a552fae178407a81d1035a0fac3d2803b13fa015c02a84bb00020ac4b9082f7032e192454b405580b60bdc02a830d0566409202dc00101be12d40348ad480af015c6778c77096a055202bc4bb00020ac417b8197156500ee01d8b5716962c7c02b8b5e807729fc01d8b5b163a2bec1a186e0807729fc01d8aff15e22be402bc343095a5c5a01dc9fd26ae3bbc489805501b621cc1a19422805b17fc124805f14aa178406b861f01ea07440d68c9713fa00b41a1942305ee29fc596805715e500b606b8aa7177a313c02a8eee804b0aac19c83cb056648c200cd28f211243ec94d4003804a00ec00c802d0222000c26f849b038200fe223845a805b00ec016801f258e000c09d85d50bba174401f844705dd00fe26e83ad08b500ee1eb8002805b000c1eb845b003e4b1c00197490032000c17c898f003e059c1f092c702a600ec016812504c61d3201dc0cb2f0214f2016c167003e28cc4c783e1010605840b4826f04da0c8c047803b0572163c2c2801280330064001802502a60f5c044845b088e02cc08881671465009600183d70006009400f86a90e5615ac2b48005025e0064059845500b602f2012c0030d5204442668ea68033000c1e997750b0200643548ee88033106400183d3083604240218087083a101405f8447004a394c08881e510ba01cc0d78a6b1b9627fc0348b8a80070064001811080373cec0bb80af013e37345da94011daa480a001c02d00325744395800306a2006cae68249069606d40ce826b27de) (q (ReplayFast.packedGroup 6 0x21b44358853123248243ec91d90eee0b34602403d80aa0aec74b804504b60104b5e91f28063004c084802d06024d0c09e801504be090c910801300aa014c01e830b069a0d2c0cc8067006100f6956801300aa00a441387e1027a0eec0259441052a00f424486610e6a06dc9568029104a241441387e1038e0aec34a80990da23ea427790a680a70054099802d06020c1c009805522da01441a6834b00ce50b427a815b01c901461498413052900f61a98223137900560168013002a0c040b1816b2d62061c01e84552b9e5acc14b85852a5100f6016801506020c1c00983dd0079012e17e806a807b004c016803d02c65ac40b58187268604f41cc825f24420154b9587870f2e27242f295cf06160d341a580672f0200c627a80310576023a01ec1632d6205ac0c38c3107a614e400784dd007a11841a6844719e500f64ee844f034100560168013048600540258309007a0f740284025857e004c02a830b05160a3401240518026138ca9d966701f64b34b79954908ee536201ec01307320f4c02882d5000a0d4c18e831f00790146112853717a616342c292f1002211541dc404b8026015476e80e709aa07e4031404985764ab4053803e808b411485a8da5223900fe02291d2807b45940f787a0804b009484a92a91b4a466a012c9b3007a00fc6d289c52c32449200ac02d0026097c121802527a64884009805507324ab401488270fd612ac3648edd06061cf4a168049033a0d2c1498295002a161497883bb07a6012c15d804f208a36d485a404f80de38942e1909e809700dc84a8db523350126910835309ea0c2c156808e808b5864819403fa3a65864828403d80d658648b1403783923892016c013021208b2015cfc105763e52012c4190025008632481fe802700940108249048600b40158013056e00dc4198983006500de00982b7004200ac01680250492090c18189830066066c1808110806749b493a900902ae453a009c02d00420924121801313060212015c02d004209241218013005500b601280210492004cb6482b7056a123c33d802d106603c4181819b022100b66e690f321ee0f3c7ce40258042004c01280030492090c015c983010a0ad484e90f70f1a3e72012c0030042092400983bb18960094015867b02d60c04055803f096500ae01080130006009437d83bb01b100962118dcd22b900860158147002600840168833002602d4050812f00be5cb4010831701663cec11888210f92209443288270fc209bc1268397061608cc344800301fa067413d823d05b602a403d819b01be017401281590d9206b438585f11c4a27f43d2864903fe17044219367037a21344348907057a0dac39d8348805b004c010805b008a00f4afe8827005a0914019402d802603bc01580b5014204bc12585bb046a00da015c02b002600b44198049005600b441980ef0496567400182970e120f94963931a805b00ac009802d00be01261228045007a000c079817700b608c4413803380660aac15b8ff1249500ce43f87e106723b041e591412b2e47da016c02b005a000c12580330fee0442019c02b04660afc077814702224abc09e8149000603ccb96839706161a2407e835d002609ec79d826f04620934412886500660aac06f805d004a35a4024804b04e6211c9b381a910d2013c34f8e9b0e6a0d240cf9294809f03044024025804a037a019d72d1e7608c441087c9104a216419c80772d9235a412a804904e6210c9b3884d10d20af436c957328460bfa016c033005603f4009802d1306011660a8cb9246100ce001802b802600864c3805f0112037c1f782b523da01dc1e68f62802700cc01086a50b1a5ac49a194f71066000c009824901de272417480fd066609ec1a5834d02224b1c2be920f270e07d465d83b705923a5c15e884d10da01a462440218066000c009824900420f9418082d304ce0444013d6db0925008600983030602090c12482e90066000c08895d106a20d2c15c81a70b1a3d4c1db82c9061d006e413887f103e4bf409689a51c4e00e2009c03304be004c010800300361a94a7b8f4b06160eec079802a8037004c01383bb0066099c01080ef048a550c134800301e6017c00d8053061600aa00dc011000603cc088807b003605d422a86de8057017c4c182690055009e009802100663d2c15c831b0616017c00180f304d23734015401380420a6401980030496009c9f08235048200cc1338269000603cc2dd824b004e4f841f283bb046a03bc16c82db00265b6c26080450616260c015404581e628ec1a9939916422794216402b80760acc93b907f1b4a461a013c021053200cc1338011049608d4120824b0066000c079972d04d23cec118881f25fa099c00880fd005a035c2dd8235004203bc16d814700260114185822b069a0d2c64b8e970222492c09e87f7219e1f04013802b0c32260c2f49322808b00cc125823501de099c00180f30b76004c79d80fd005a5cb49668d7b0036260c022401b839601ec00d4045800628ec079811106a604f43fb873522da013c800402d891e0acc06f805d004b0f3c09c40218066000c010802d29ee0c2c18d8025130609a42ff800301e6091407b803ba2e2480c6d29066804b00cc0018021005a53dc352867f268600949c3834b022100960198021000600b4077805f14aa249c3df82670022) (ReplayFast.packedGroup 6 0x1c124825f0032003600493651afe53d495680b10b7210146b8800d000a00ae22a802b0dea3022015c5b901fd0036040922106c2116c006842f2b6624bc44c830b0fda20a41a98231033a028c4b2401980260eec1e383cf0012003c9b2800708323a24956963110464cbc19785a1028e0ccc058824305d210140dc8019085e030c32893a90876069422d89df266a228c184800510e61bd4375955706a615649a4820f0616070c6d28ec280334ab4b18881f260600241978019054a4104b0f91068027003c1dd9365000e02c4121824900120c1c9c18419018e498400e825f255a0eec9108009002635fcb6e845b080a10bc6b895b3113220a411885730b4e259488e889d252d004e1dd83cf080a004a00ec0050306516a009c0091d124ab4910852508b61cd42178099054a0062003c00f0486092400480030df6573400284f30026361404b80030052168437d80092b9a0014279813d255a58c441387eb0f1a35a40bc80070832007405182b50d2100a60048339056a0a8c7cb4013801e02c400a85910cea5734002813707ba004a012c0091f3e0a947e4401ba55a4884004804d0f1a13bc6bb8d7f0fb615d42aa896480271becb65972a801f009412182490012003c009801b000609a40d7802900ed006e00482692175004e00780252442092412180090026000c00d8035035e00a6a1896c90f19006e124800f0486097c00d92210026000c79d8029104e21fc0158009005a260c01982a7015e027a016c01327de48840098003091e0a9c0968f3b0052209c43f8823265e002499283891daa45a200dc307003500ae91081c70059006e9108013003e04f479d8029104e21fc00181c7005600b401b803106a60c2c00d4031803e000c3ae8755258e00c201bd221038e002474289831aee46540194031800a16ec00483bb263202548b69749080e13fc08d8468805b002487696cd070a0f34989848e80573cec910802910464cbc413887f0026000c004802b264a123c09683890e7e0a9c6ae916880573cec910802910464cbc0098003038e002474289831aee448c0198e691daa4532009c0091cea26ec4c1400f883a0094910824904860024009800f000600d40d7943102ae3822012c009056e0782007c2490486004c021800900564fbc0168031002606fc0ce93ef0086097c23a8003080a003c02b9557023a10bc2298025050605b2007c4052442002418482bf2b7610dc24b838b1ea6003c0b640319fd2000c124810d0d9e03ac3c78db328c100b6001922106a205ec9e5889f02620c22015c4190492090c009801f02ca010c77d8013003e05941838003008639f408a8a350056111c04e402b80260594021801f146a10bc0019221080a114c012916d03a900969108009004a0a9c00c8fd11faa3dfc4a48fca804b00ac0124019827e207c98192210012006482591332c3e44b200cc02f244200240ab801923be41744a491d080270024242922126e226cc1539035080a10648608949218d0026009841d001219ec00a8012803b1e7c8198d0721490056a3c800d29610026004801300aa00b4121801502120072015d2210056055c828916322be25248ac402ba0623e44815894920310096910840503190076211879f12820ce403b82bb00e21e348a04015a442004c1cc84230f3e25dc92882bb083247844a484268013004c0848008801f045c09f881f25be58648ad91570802413a004c01504be00b4121801300aa48840e392ad0052207c413882111064b7c3f087c900120afc00783bb003a0094738803d259a0f4401590151f6a17cc80e402b8f1a12dc8aa401da442004c02a92ad0052207c96f82bb003a429cb8383d12201007615d922100260154956802910421f2440f92df009600fc00e92cd061600da00ed22100aa4ab401488210f92012c15d881f038e007401583d10d161b4430490a300fa43f2007c02d00120c0c15f9221002601549568029103e4b7c007801504be090c0188025034e3d4c7384031805a002418182bf2442004c02a92ad005220843e4881f25be003c00a825f04860aec01892cd06160114025803f006f369484b90b102ae3e52018c2bf244201549568029262e00c418582bb00aa00dc7a99110806f101415d88210f92208c99788270fd6207c96f92210056012c76a8037000a0d4c0ce8048806f0d8420c910e801300b4910801300aa4ab401488270fc2003c00a824326860c2436480090776007401e83d1006d00f64d992a11f521c5c8b0401d877601549568029103e220c15d83d1009e444488690a70a7e4402004c02d2442003c18480150026015436492ad0052097c0a3824305d20144185834b0062010400487bf007900265128009003a0992020c9b3041e4ab437c80d71a7a00dc861403190421f2491082bb00a60112007c013032200c401683012d6200540098041044e0ea4094800f0b1a468a029c02b009636948e9903308ca4102025c2bb00d642a42329112808300b4910801300620c0412f803d07a2014201ec01306160d341a58067285a13d404782bb23324a9c6d290908057425c8588157005500c601683012d62005412f8333002600c400286cb06a60c2c084802d0602089c09485850b1a1b2c002830702de046422c8133268600b491082e90026015413d92f1036200f437c830f192e035cb5d8caf06ca))) (q (ReplayFast.packedGroup 6 0x1784125800d000609a479d9631104e21fc2d080090016435c16f9327047e4e5c2f080110012332c5d3813d04e1004600483bb174e0342007c00903460502006c007001e0014006400f8022002406f82b11f2d00361239631104e21fc00882470b42002400582b10c9a42f2005cd4b233d0016003800900aa0014005807705560a8c8d3400b801201540038005010e002c2dc80430006001c02a800d0495002e00482911ca1001600380550496001400492b50b7204ac021800300aa002c060800e8017002495a85b902561a7c02394cf002e0444963843504810006004800105560a748da400580aa001c004800501be3ee414e82b10b723e5c0018043038a533c0ec8a72800b00140218003000e0154125800b0b7200360068103001f02b42a38d9d2ba21cac0ec80cf04810036004869f29621d6400b872f0861002e09f88210f92209c3f0881f110600bc2d08009052211b425b800f01aa482a002c00700aa092c09f88210f92209c3f0881f110600bc2d08011000a002c25b800c80230a7415283ee801b0024006800f87a22e9a006c009217e0ac48d0400b801221040918000800b001c02a824b0956001436482cb07ba002a002c0090046005433a8591016216e434f8005097a56741ee972a80170024003802300aa092c5d3800b108243f2005c00700aa092c0048ba7002a52042c6867500220904993944f09be018c2714007801e090c1248009000e002c00d8009001a361403b800300390036006878d13060062006c00907760f3400980a500e5002e134800704860924004800b001a006e19c80290546000c7e38fcf25da3f4a006c009001a000c00d8077003b0a8c8e2823923b9006e00680030026006c3c682390033002404282a32251004e00496c9079a0f3c15191c0801b00240398d85001a0f343c6400b800e003c12182492442002c01080130032260c80292210016004c79d972d001208c44c1881f011a3f1c8038fb120063d9c2e289490d923ff400f8ffb087e00747ff957b2972141c282869f093a1d64049401d914a0dd433895f91a2e13a43108fb680330924121800f000e002c010801d2442002c001801300323cecb968009046208e440f808d238a452c9379273009a35dc4a4813d003e495c01294b92b02044424f8026804b498c1ba80e90aaa097c8c2401fa5be220c1b894f1073e5c1c2e59753050256da00ec249000e488479d972d0462209c43f864d04924884003972d0486003c005802100261e3417480fd0d1224f4046824324424534010914912920924b968f3b0462209c3f582432286451421f9221229a0ccc17480d70cb2097c0a391231026418c6cd8c56803300644c192688033260c3c691468027000c09682c9134a004c00c8d45200900661dd80f900320f248018949003a3ff200cc003003a045a009d72d0776000c4d28553103e4b7c97e82c9025a004c00c83cb003d00860e5876103d1007e07c926f1292497c00ec43f0435006600189a51a8a49a2009c009079e0f348e091472c3209f412f80388017004c00e8983003a00cc00583c90031007600481008027004c00e8009003e055c11c9138803f002411c8d42803b0024a7a810f0055004e004800b00261e344c18d42802700244c191388017580c0058013000a5732009c3bb244203e2005c00906d9001e20e800f0492090c003800b002616e49108009003a0444299872b03be52a200ed22100120c1c0b2801f2962533c73e8d350cee07f419694a88037002400d878d2485006e004913f054644ba009c00919da361401483cf0f1a0036004800d056a3b2a006c00900d9002e007800b26ca010c0068111037e114c129400d8016010c007936502ca007c1f092c71a6a0162005c013000e003c0588243244200240058019003a003400d8021004a5d2c7be82a51efd009640f88830a7e0f44012402180123e8c1528fcc80370024a62400d8486002c00e82490066001c00c92ad0026003c004800d00de1b2400d401d80123ebc7c9401b816216e44598361000a1a7403f867703f638ac367400d8016001c00c800f01620024183830127061064100801d04be00b4be4916c8017004c003800f04860924005802b016200341e8825f244200246bf8021054a052c8eb913101c2006a010d2ad00124324822910d223a429c88080750ce203a42d389ae801b4ab42d081572c62207c413882111061f843e484b707a2002484f82a52255002e12f802100160924003800d001d008600582490486001c009802b01ae4ab4199800f01620ba400481572c6205e440f88270fc2051c1ae802126ce2114434964b16262a9c0a5814f028a02ec03290a12c5606aa005c2490486001c009802b01ae0ccc00780b1001204f4183830127061064100801d029249843d881470c92002cb6e883f09020d342438bf5189a2dec47b8c1c8017192417485a102ae17a46b48d9b001631345bd809b189d00ae00494f50f1a540a009c013000e09240078031006a00142dc802a806b0eec9b2801900660f0c01280b10b720d8422d844504a22732018c249001e0eec9b280130066001c004830706024e0c20c80c7003a097c018403380120572018c3bb26ca00641e18025005b16e4910845b080a111401687c10d3500b63a88759026e046c22e865d03e1006600481cd1f49004e009800f0776) (q (ReplayFast.packedGroup 3 0x4712005c0090046017c0434001800a001c004800b0256000c03c8001001a0a8c14e8916801b00bc2f0824b027e207c44188270fc2168441087c9096e209442c8011028e002400682ab0db20544ab991af0bd21b84ace82bf05fd00360048239233d002e00385e104961684002800904d23cecb18882710fe004400580df053a0e1c7e3400b800e00142f0824b0022003400180f304d23cecb188823265e209c43f87eb04be1684005829d1e760e1494a9171007616b4901400b800e00142f0824b0022003400182691e76002400586c9059638942de801307ca4f848e788c4802700245d391bd04724722005c007000a) (ReplayFast.packedGroup 0 0xe00040058003000a0024007805f062e00440ac829d1306)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39285 : (runProg 6 (evenMask 217) (s39285,get4 s39285 0) p39285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s39285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R Z6843 u68 68),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R Z4538 u96 96),Z7649,(R u79 Z750 79)⟩,⟨Z1911,(R (R Z5610 u42 42) u106 106),Z1911,Z1911⟩,⟨(R Z2694 u120 120),Z6242,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3641,Z7004,(R u1 Z213 1)⟩,⟨(R u26 Z1239 26),(R Z4745 u72 72),Z7789,(R u26 Z1239 26)⟩,⟨Z2135,(R Z5752 u96 96),Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z6448,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3816,Z7142,(R u26 Z465 26)⟩,⟨(R u84 Z1428 84),(R Z4980 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2328,(R Z5870 u120 120),Z2328,Z2328⟩,⟨Z3117,Z6579,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z630 15),(R Z4079 u96 96),Z7448,(R u15 Z630 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5144 u96 96),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2525 113),Z6054,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3244 63),(R Z6719 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R Z6875 u68 68),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),Z4630,Z7686,(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2745 113),Z6276,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3686,Z7062,(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1292 26),(R (R (R Z4831 u42 42) u72 72) u106 106),Z7847,(R u26 Z1292 26)⟩,⟨Z2236,Z5779,Z2236,Z2236⟩,⟨(R (R Z3015 u90 90) u106 106),Z6483,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3860,Z7172,(R u15 Z519 15)⟩,⟨Z1483,(R Z5010 u96 96),Z1483,Z1483⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5955 u68 68),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z680,Z4138,Z7569,Z680⟩,⟨Z1789,(R (R Z5177 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6084,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3262 127),(R Z6740 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,Z6896,(R u65 Z68 65)⟩,⟨(R Z969 u87 87),(R (R Z4666 u42 42) u106 106),Z7711,(R Z969 u87 87)⟩,⟨(R u104 Z2006 104),Z5704,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6319,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3733,Z7099,(R u15 Z318 15)⟩,⟨Z1343,(R Z4866 u72 72),Z1343,Z1343⟩,⟨(R Z2263 u42 42),Z5828,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3061 127),Z6520,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z569,Z3884,Z7352,Z569⟩,⟨(R u26 Z1512 26),(R (R Z5038 u42 42) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5987 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,Z6663,Z3195,Z3195⟩⟩,⟨⟨Z710,(R (R (R Z4343 u42 42) u87 87) u106 106),Z7592,Z710⟩,⟨Z1822,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2596 49),Z6119,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6792 u68 68),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z6968,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4712 u120 120),Z7754,(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2096,(R Z5731 u96 96),Z2096,Z2096⟩,⟨Z2912,Z6414,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z3765,Z7120,(R u1 Z415 1)⟩,⟨Z1389,(R Z4903 u72 72),Z1389,Z1389⟩,⟨(R Z2291 u106 106),(R (R Z5848 u42 42) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3095,Z6552,Z3095,Z3095⟩⟩,⟨⟨Z595,(R Z3998 u72 72),Z7396,Z595⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5090 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2479 u40 40),(R Z6015 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3222,Z6691,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z730 15),Z4466,Z7626,(R u15 Z730 15)⟩,⟨Z1858,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1858,Z1858⟩,⟨Z2647,Z6148,Z2647,Z2647⟩,⟨Z3357,(R Z6824 u68 68),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R Z6847 u68 68),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R Z4548 u96 96),Z7657,(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5616,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2707 49),Z6250,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,Z7027,(R u65 Z227 65)⟩,⟨Z1254,(R Z4750 u72 72),Z7793,Z1254⟩,⟨Z2193,Z5764,Z2193,Z2193⟩,⟨Z2965,Z6456,Z2965,Z2965⟩⟩,⟨⟨Z486,Z3827,Z7149,Z486⟩,⟨(R (R Z1443 u90 90) u96 96),Z4987,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2341,Z5882,Z2341,Z2341⟩,⟨Z3121,Z6586,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z645 79),Z4092,Z7453,(R u79 Z645 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5150 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2529 113),Z6060,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),(R Z6726 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3496,(R Z6879 u68 68),Z35⟩,⟨(R (R Z810 u72 72) u96 96),Z4644,Z7692,(R (R Z810 u72 72) u96 96)⟩,⟨(R u102 Z1969 102),(R Z5661 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2764,Z6286,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z282 102),Z3701,Z7066,(R u102 Z282 102)⟩,⟨(R u26 Z1298 26),(R (R Z4851 u72 72) u96 96),Z7852,(R u26 Z1298 26)⟩,⟨Z2241,Z5785,Z2241,Z2241⟩,⟨(R u63 Z3019 63),Z6492,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z539 79),Z3866,Z7322,(R u79 Z539 79)⟩,⟨Z1494,Z5015,Z1494,Z1494⟩,⟨(R u102 Z2376 102),(R Z5960 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3162 127),Z6615,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,Z4158,Z7576,Z690⟩,⟨Z1799,(R Z5187 u120 120),Z1799,Z1799⟩,⟨(R u49 Z2549 49),Z6091,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),(R Z6745 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,Z6900,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4674,Z7728,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2013 104),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2815 63),Z6338,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3745,Z7104,(R (R Z349 u72 72) u87 87)⟩,⟨Z1362,(R (R (R Z4883 u42 42) u72 72) u106 106),Z1362,Z1362⟩,⟨Z2273,(R Z5836 u120 120),Z2273,Z2273⟩,⟨Z3071,Z6530,Z3071,Z3071⟩⟩,⟨⟨Z579,Z3903,Z7358,Z579⟩,⟨(R Z1524 u22 22),Z5043,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5992 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3200,Z6672,Z3200,Z3200⟩⟩,⟨⟨Z715,(R Z4364 u87 87),Z7600,Z715⟩,⟨Z1832,(R (R Z5462 u87 87) u96 96),Z1832,Z1832⟩,⟨(R u49 Z2609 49),Z6126,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,(R Z6809 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z159,Z3614,Z6977,Z159⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4722 u120 120),Z7760,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2105 u42 42),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2926 49),Z6420,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3774,Z7125,(R u1 Z426 1)⟩,⟨Z1394,(R (R Z4914 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2295,(R (R Z5852 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3100,Z6558,Z3100,Z3100⟩⟩,⟨⟨Z607,(R (R (R Z4022 u42 42) u72 72) u106 106),Z7413,Z607⟩,⟨(R Z1630 u24 24),(R Z5116 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u104 Z2497 104),(R Z6020 u68 68),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3226,Z6698,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4488 u42 42) u106 106),Z7631,(R u15 Z735 15)⟩,⟨Z1885,(R (R Z5496 u87 87) u120 120),Z1885,Z1885⟩,⟨Z2661,Z6154,Z2661,Z2661⟩,⟨Z3375,(R Z6828 u68 68),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R Z6853 u68 68),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R Z4564 u42 42) u106 106),Z7666,(R u15 Z760 15)⟩,⟨(R u102 Z1957 102),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2724,Z6256,Z2724,Z2724⟩⟩,⟨⟨(R u65 Z238 65),Z3663,Z7033,(R u65 Z238 65)⟩,⟨Z1280,(R (R (R Z4761 u42 42) u72 72) u106 106),Z7809,Z1280⟩,⟨Z2204,(R (R Z5770 u42 42) u106 106),Z2204,Z2204⟩,⟨(R u26 Z2980 26),Z6464,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3831,Z7164,(R (R Z508 u90 90) u106 106)⟩,⟨Z1465,(R (R Z4995 u42 42) u106 106),Z1465,Z1465⟩,⟨Z2345,Z5915,Z2345,Z2345⟩,⟨(R u63 Z3125 63),Z6591,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4104,Z7466,(R u79 Z656 79)⟩,⟨(R Z1762 u106 106),Z5156,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2534 113),Z6066,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),(R Z6730 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z6883 u68 68),(R u1 Z39 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4654 u42 42) u106 106),Z7696,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z1989,Z5671,Z1989,Z1989⟩,⟨(R (R Z2778 u22 22) u38 38),Z6292,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3719,Z7077,(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z4855 u72 72) u96 96),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2249,(R (R Z5817 u42 42) u106 106),Z2249,Z2249⟩,⟨(R u63 Z3031 63),Z6498,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3875,Z7329,(R u79 Z550 79)⟩,⟨Z1499,Z5020,Z1499,Z1499⟩,⟨(R u102 Z2383 102),(R Z5971 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3166 127),Z6620,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,Z4170,Z7580,Z695⟩,⟨Z1812,Z5192,Z1812,Z1812⟩,⟨(R u113 Z2569 113),Z6099,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),(R Z6769 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z6931,(R u1 Z101 1)⟩,⟨Z1038,Z4690,Z7732,Z1038⟩,⟨Z2029,(R (R Z5714 u96 96) u120 120),Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6344,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3756,Z7108,(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1369,Z1369⟩,⟨Z2277,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2277,Z2277⟩,⟨Z3085,Z6535,Z3085,Z3085⟩⟩,⟨⟨Z585,Z3943,Z7365,Z585⟩,⟨(R u86 Z1546 86),Z5047,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2454,(R Z5998 u68 68),Z2454,Z2454⟩,⟨Z3210,Z6679,Z3210,Z3210⟩⟩,⟨⟨Z719,(R (R Z4442 u42 42) u106 106),Z7607,Z719⟩,⟨(R u104 Z1845 104),(R Z5471 u87 87),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2623 113),Z6132,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3324,(R Z6814 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z194,Z3618,Z6989,Z194⟩,⟨Z1142,Z4732,Z7765,Z1142⟩,⟨Z2121,(R (R Z5740 u96 96) u120 120),Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6432,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3797,Z7131,(R u65 Z441 65)⟩,⟨Z1400,(R (R Z4955 u87 87) u96 96),Z1400,Z1400⟩,⟨Z2303,Z5858,Z2303,Z2303⟩,⟨Z3108,Z6563,Z3108,Z3108⟩⟩,⟨⟨Z614,(R Z4032 u72 72),Z7424,Z614⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5128,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6028 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),Z6703,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4514 u96 96),Z7638,(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),(R (R Z5507 u87 87) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2672 u20 20),Z6159,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3394,(R Z6834 u68 68),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R Z6862 u68 68),(R u65 Z23 65)⟩,⟨(R u15 Z764 15),Z4582,Z7680,(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5643,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2738 113),Z6263,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3670,Z7055,Z249⟩,⟨(R Z1286 u90 90),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),Z7843,(R Z1286 u90 90)⟩,⟨Z2223,Z5775,Z2223,Z2223⟩,⟨Z3002,Z6475,Z3002,Z3002⟩⟩,⟨⟨Z512,Z3847,Z7168,Z512⟩,⟨Z1471,(R Z5006 u96 96),Z1471,Z1471⟩,⟨Z2352,Z5934,Z2352,Z2352⟩,⟨(R u63 Z3137 63),Z6596,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4114,Z7485,(R u79 Z660 79)⟩,⟨Z1783,(R (R Z5173 u42 42) u106 106),Z1783,Z1783⟩,⟨Z2541,Z6072,Z2541,Z2541⟩,⟨(R u127 Z3258 127),(R Z6736 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3521,Z6890,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4660 u42 42) u106 106),Z7702,(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2001 u40 40),(R (R Z5689 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6310,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3725,Z7095,(R u15 Z305 15)⟩,⟨(R u26 Z1307 26),(R Z4860 u72 72),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2259,(R (R Z5821 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u127 Z3050 127),Z6512,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3880,Z7342,(R u79 Z557 79)⟩,⟨Z1504,Z5032,Z1504,Z1504⟩,⟨Z2390,(R Z5980 u68 68),Z2390,Z2390⟩,⟨Z3185,Z6627,Z3185,Z3185⟩⟩,⟨⟨Z706,Z4184,Z7585,Z706⟩,⟨Z1817,(R Z5441 u87 87),Z1817,Z1817⟩,⟨(R u113 Z2575 113),Z6108,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),(R Z6784 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z6961,(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),Z4702,Z7739,(R u86 Z1058 86)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5726 u96 96),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2860,Z6408,Z2860,Z2860⟩⟩,⟨⟨Z406,Z3761,Z7116,Z406⟩,⟨Z1381,(R Z4893 u72 72),Z1381,Z1381⟩,⟨Z2287,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2287,Z2287⟩,⟨Z3091,Z6540,Z3091,Z3091⟩⟩,⟨⟨Z589,Z3967,Z7376,Z589⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5052,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2475 u40 40),(R Z6008 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3216,Z6684,Z3216,Z3216⟩⟩,⟨⟨Z723,Z4452,Z7622,Z723⟩,⟨(R u104 Z1850 104),(R Z5486 u87 87),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2634 113),Z6139,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R Z6818 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3633,Z6996,(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),(R (R Z4740 u72 72) u96 96),Z7771,(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5748 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),Z6439,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3810,Z7135,(R u65 Z450 65)⟩,⟨(R u26 Z1407 26),(R Z4960 u87 87),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2314,Z5864,Z2314,Z2314⟩,⟨Z3112,Z6568,Z3112,Z3112⟩⟩,⟨⟨Z618,(R Z4046 u72 72),Z7436,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5137,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),Z6038,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),Z6711,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4527 u42 42) u96 96) u106 106),Z7643,(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),(R Z5602 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u84 Z2683 84),Z6164,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3415,(R Z6838 u68 68),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R Z6844 u68 68),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R Z4539 u96 96),Z7650,(R u79 Z751 79)⟩,⟨Z1923,Z5611,Z1923,Z1923⟩,⟨Z2700,Z6244,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7006,(R u65 Z221 65)⟩,⟨(R u26 Z1241 26),(R Z4746 u72 72),Z7790,(R u26 Z1241 26)⟩,⟨Z2189,(R (R Z5761 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u113 Z2956 113),Z6452,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u26 Z471 26),Z3817,Z7143,(R u26 Z471 26)⟩,⟨(R u84 Z1429 84),Z4981,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2331,Z5871,Z2331,Z2331⟩,⟨Z3118,Z6580,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z632 15),(R Z4080 u96 96),Z7449,(R u15 Z632 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5145 u96 96) u120 120),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2526 113),Z6055,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),(R Z6720 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R Z6876 u68 68),(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4634,Z7687,(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5657 u96 96),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2750,Z6280,Z2750,Z2750⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3688,Z7063,(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z4836 u72 72),Z7848,(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2237,Z5781,Z2237,Z2237⟩,⟨(R (R Z3016 u90 90) u106 106),Z6484,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z524 15),Z3861,Z7297,(R u15 Z524 15)⟩,⟨Z1490,(R Z5011 u96 96),Z1490,Z1490⟩,⟨(R Z2372 u38 38),(R Z5956 u68 68),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3152 127),Z6610,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z686,Z4142,Z7573,Z686⟩,⟨Z1791,Z5179,Z1791,Z1791⟩,⟨(R u49 Z2546 49),Z6087,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),(R Z6742 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,Z6897,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4668 u42 42) u106 106),Z7724,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2007 104),(R Z5706 u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2806,Z6330,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3735,Z7101,(R u15 Z320 15)⟩,⟨Z1355,(R (R (R Z4876 u42 42) u72 72) u106 106),Z1355,Z1355⟩,⟨(R Z2264 u42 42),(R Z5829 u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3062 127),Z6522,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z573,Z3885,Z7353,Z573⟩,⟨(R u26 Z1513 26),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5988 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,Z6664,Z3196,Z3196⟩⟩,⟨⟨Z712,(R (R (R Z4344 u42 42) u87 87) u106 106),Z7593,Z712⟩,⟨Z1826,(R (R Z5458 u87 87) u96 96),Z1826,Z1826⟩,⟨(R u49 Z2597 49),Z6120,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z6806 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3596,Z6970,(R Z139 u68 68)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4716,Z7756,(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2099,(R (R (R Z5732 u42 42) u96 96) u106 106),Z2099,Z2099⟩,⟨(R u49 Z2917 49),Z6415,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3767,Z7122,(R u1 Z421 1)⟩,⟨Z1390,(R Z4906 u87 87),Z1390,Z1390⟩,⟨(R Z2292 u106 106),(R (R Z5849 u42 42) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3096,Z6554,Z3096,Z3096⟩⟩,⟨⟨Z601,(R Z4002 u72 72),Z7397,Z601⟩,⟨(R Z1627 u24 24),(R (R Z5091 u87 87) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u104 Z2491 104),(R Z6016 u68 68),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3223,Z6692,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z731 15),(R Z4470 u96 96),Z7627,(R u15 Z731 15)⟩,⟨(R u104 Z1861 104),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2652,Z6150,Z2652,Z2652⟩,⟨Z3359,(R Z6825 u68 68),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R Z6850 u68 68),(R u1 Z11 1)⟩,⟨(R u79 Z755 79),(R Z4550 u96 96),Z7659,(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5632 u42 42) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2712 49),Z6252,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z7028,(R u65 Z232 65)⟩,⟨Z1273,(R (R Z4753 u72 72) u87 87),Z7794,Z1273⟩,⟨Z2197,Z5766,Z2197,Z2197⟩,⟨(R u26 Z2969 26),Z6460,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z496,Z3828,Z7151,Z496⟩,⟨Z1447,(R Z4988 u120 120),Z1447,Z1447⟩,⟨Z2342,Z5890,Z2342,Z2342⟩,⟨Z3122,Z6587,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4094 u42 42) u106 106),Z7458,(R u79 Z646 79)⟩,⟨(R u102 Z1750 102),Z5152,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2530 113),Z6062,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3251 127),(R Z6727 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R Z6880 u68 68),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4650 u42 42) u106 106),Z7693,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1970 102),(R (R Z5665 u42 42) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2774 u38 38),Z6288,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3703,Z7069,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2242,(R Z5786 u120 120),Z2242,Z2242⟩,⟨(R u63 Z3024 63),Z6494,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z543 79),Z3868,Z7323,(R u79 Z543 79)⟩,⟨Z1495,Z5016,Z1495,Z1495⟩,⟨Z2377,(R Z5966 u68 68),Z2377,Z2377⟩,⟨(R u127 Z3163 127),Z6616,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,(R (R Z4162 u42 42) u106 106),Z7577,Z691⟩,⟨Z1800,Z5188,Z1800,Z1800⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6092,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3267 63),(R Z6746 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,Z6919,(R u1 Z90 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4676,Z7729,(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2015,(R Z5711 u96 96),Z2015,Z2015⟩,⟨(R u63 Z2820 63),Z6339,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z354,Z3746,Z7105,Z354⟩,⟨Z1363,(R (R (R Z4884 u42 42) u72 72) u106 106),Z1363,Z1363⟩,⟨Z2274,Z5837,Z2274,Z2274⟩,⟨Z3073,Z6531,Z3073,Z3073⟩⟩,⟨⟨Z580,Z3923,Z7359,Z580⟩,⟨(R u86 Z1534 86),(R Z5044 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5994 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,Z6674,Z3201,Z3201⟩⟩,⟨⟨Z716,Z4422,Z7601,Z716⟩,⟨Z1833,(R Z5465 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2610 49),Z6128,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R Z6810 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3615,Z6981,(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4724 u120 120),Z7761,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2107 u42 42),(R (R (R Z5736 u42 42) u96 96) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2927 49),Z6428,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,Z7126,(R u65 Z434 65)⟩,⟨(R u26 Z1395 26),Z4916,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2300,Z5853,Z2300,Z2300⟩,⟨Z3101,Z6559,Z3101,Z3101⟩⟩,⟨⟨Z610,(R (R (R Z4024 u42 42) u72 72) u106 106),Z7418,Z610⟩,⟨(R Z1631 u24 24),(R (R Z5120 u42 42) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u104 Z2498 104),(R Z6022 u68 68),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3227,Z6699,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z737 15),(R Z4502 u120 120),Z7632,(R u15 Z737 15)⟩,⟨Z1886,(R Z5498 u87 87),Z1886,Z1886⟩,⟨Z2664,Z6155,Z2664,Z2664⟩,⟨Z3378,(R Z6829 u68 68),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z6854 u68 68),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4570,Z7673,(R u15 Z761 15)⟩,⟨(R u102 Z1958 102),(R (R Z5636 u42 42) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2727 113),Z6258,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,Z7034,(R u65 Z239 65)⟩,⟨(R Z1282 u90 90),(R Z4764 u72 72),Z7811,(R Z1282 u90 90)⟩,⟨Z2212,(R (R (R Z5771 u42 42) u106 106) u120 120),Z2212,Z2212⟩,⟨(R u26 Z2983 26),Z6472,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3832,Z7165,(R (R Z509 u90 90) u106 106)⟩,⟨Z1468,(R Z5002 u96 96),Z1468,Z1468⟩,⟨Z2347,Z5918,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6592,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4108,Z7467,(R u79 Z657 79)⟩,⟨Z1765,(R (R Z5165 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z6067,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3255 127),(R Z6732 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z6885,(R u1 Z40 1)⟩,⟨Z917,(R (R Z4656 u42 42) u106 106),Z7697,Z917⟩,⟨Z1990,(R (R Z5680 u42 42) u106 106),Z1990,Z1990⟩,⟨(R (R Z2779 u22 22) u38 38),Z6298,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3721,Z7078,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2250,(R (R Z5818 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u63 Z3037 63),Z6499,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3876,Z7330,(R u79 Z551 79)⟩,⟨Z1500,(R (R Z5029 u42 42) u106 106),Z1500,Z1500⟩,⟨Z2384,(R Z5972 u68 68),Z2384,Z2384⟩,⟨Z3175,Z6623,Z3175,Z3175⟩⟩,⟨⟨Z702,Z4174,Z7582,Z702⟩,⟨Z1813,(R (R Z5432 u87 87) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2570 113),Z6100,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),(R Z6774 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z6938,(R u1 Z102 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4694,Z7736,(R (R Z1046 u17 17) u22 22)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5715 u96 96),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2846 127),Z6348,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3758,Z7110,(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1370,Z1370⟩,⟨Z2278,(R (R Z5841 u42 42) u106 106),Z2278,Z2278⟩,⟨Z3086,Z6536,Z3086,Z3086⟩⟩,⟨⟨Z586,Z3955,Z7368,Z586⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5048 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2466,(R Z5999 u68 68),Z2466,Z2466⟩,⟨Z3212,Z6680,Z3212,Z3212⟩⟩,⟨⟨Z720,(R (R Z4444 u42 42) u106 106),Z7609,Z720⟩,⟨Z1846,(R Z5472 u87 87),Z1846,Z1846⟩,⟨(R u113 Z2624 113),Z6135,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,(R Z6815 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3619,Z6990,(R u1 Z199 1)⟩,⟨(R Z1150 u24 24),(R Z4733 u72 72),Z7766,(R Z1150 u24 24)⟩,⟨Z2122,(R Z5742 u96 96),Z2122,Z2122⟩,⟨Z2935,Z6434,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z446 65),Z3799,Z7132,(R u65 Z446 65)⟩,⟨Z1401,(R Z4956 u87 87),Z1401,Z1401⟩,⟨Z2304,Z5859,Z2304,Z2304⟩,⟨Z3109,Z6564,Z3109,Z3109⟩⟩,⟨⟨(R Z615 u68 68),(R Z4034 u72 72),Z7429,(R Z615 u68 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5131 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),Z6030,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),Z6704,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4515 u96 96),Z7639,(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),(R Z5508 u87 87),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2673 u20 20),Z6160,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3395,(R Z6835 u68 68),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z6869 u68 68),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z4586,Z7681,(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5648,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2739 113),Z6264,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3680,Z7057,Z258⟩,⟨Z1287,(R (R Z4809 u72 72) u87 87),Z7844,Z1287⟩,⟨Z2224,(R Z5776 u120 120),Z2224,Z2224⟩,⟨(R Z3012 u106 106),Z6476,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z513 15),Z3848,Z7169,(R u15 Z513 15)⟩,⟨Z1478,(R Z5007 u96 96),Z1478,Z1478⟩,⟨Z2358,Z5942,Z2358,Z2358⟩,⟨(R u63 Z3138 63),Z6598,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z669,Z4116,Z7487,Z669⟩,⟨Z1786,(R (R Z5174 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2542 49),Z6080,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),(R Z6737 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z6891,(R u1 Z44 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R (R Z4662 u42 42) u106 106) u120 120),Z7703,(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2002 u40 40),(R (R (R Z5690 u42 42) u106 106) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2796 102),Z6311,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3726,Z7096,(R u15 Z308 15)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2260,(R (R Z5822 u42 42) u106 106),Z2260,Z2260⟩,⟨(R u127 Z3051 127),Z6514,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,Z3881,Z7343,Z562⟩,⟨(R u26 Z1506 26),Z5035,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2394 102),(R Z5983 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3186,Z6628,Z3186,Z3186⟩⟩,⟨⟨Z707,Z4186,Z7587,Z707⟩,⟨Z1818,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1818,Z1818⟩,⟨(R Z2593 u82 82),Z6110,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3291 127),(R Z6785 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z6963,(R u65 Z127 65)⟩,⟨(R u86 Z1059 86),Z4704,Z7740,(R u86 Z1059 86)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5727 u96 96),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z2870,Z6410,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z408 1),Z3762,Z7117,(R u1 Z408 1)⟩,⟨Z1382,(R Z4894 u72 72),Z1382,Z1382⟩,⟨Z2288,(R (R Z5845 u42 42) u106 106),Z2288,Z2288⟩,⟨Z3092,Z6547,Z3092,Z3092⟩⟩,⟨⟨Z590,(R Z3974 u72 72),Z7390,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5053,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2476 u40 40),(R Z6011 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3218,Z6686,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z726 15),(R Z4458 u120 120),Z7623,(R u15 Z726 15)⟩,⟨Z1852,(R Z5487 u87 87),Z1852,Z1852⟩,⟨(R u113 Z2635 113),Z6140,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,(R Z6819 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3635,Z6997,(R u1 Z207 1)⟩,⟨Z1235,(R Z4741 u72 72),Z7782,Z1235⟩,⟨(R Z2131 u106 106),(R Z5749 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),Z6440,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3811,Z7136,(R u65 Z452 65)⟩,⟨(R u26 Z1410 26),(R Z4962 u87 87),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2318,(R Z5867 u120 120),Z2318,Z2318⟩,⟨Z3113,Z6570,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z619 15),Z4052,Z7443,(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5138 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2516 49),Z6040,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3239 63),Z6712,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4528 u42 42) u96 96) u106 106),Z7644,(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),(R Z5604 u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2687,Z6168,Z2687,Z2687⟩,⟨Z3417,(R Z6839 u68 68),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3436,(R Z6845 u68 68),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R (R Z4542 u96 96) u120 120),Z7651,(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5612,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2705 49),Z6246,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3644,Z7007,(R u65 Z225 65)⟩,⟨(R u26 Z1242 26),(R Z4747 u72 72),Z7791,(R u26 Z1242 26)⟩,⟨Z2191,Z5762,Z2191,Z2191⟩,⟨(R u113 Z2958 113),Z6454,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u26 Z473 26),Z3823,Z7144,(R u26 Z473 26)⟩,⟨Z1430,(R (R Z4984 u42 42) u106 106),Z1430,Z1430⟩,⟨Z2338,(R Z5872 u120 120),Z2338,Z2338⟩,⟨Z3119,Z6583,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z633 15),Z4082,Z7450,(R u15 Z633 15)⟩,⟨(R Z1735 u38 38),(R Z5147 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2527 113),Z6056,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R Z6721 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R Z6877 u68 68),(R u65 Z32 65)⟩,⟨(R u79 Z788 79),Z4636,Z7688,(R u79 Z788 79)⟩,⟨(R u102 Z1967 102),(R Z5659 u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2753,Z6282,Z2753,Z2753⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3697,Z7064,(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R (R Z4842 u42 42) u72 72) u106 106),Z7850,(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2238,Z5782,Z2238,Z2238⟩,⟨(R (R Z3017 u90 90) u106 106),Z6486,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z525 15),Z3863,Z7306,(R u15 Z525 15)⟩,⟨Z1491,Z5013,Z1491,Z1491⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5958 u68 68),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3153 127),Z6611,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R Z4146 u96 96),Z7574,Z688⟩,⟨Z1796,(R Z5184 u120 120),Z1796,Z1796⟩,⟨(R u49 Z2547 49),Z6088,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3264,(R Z6743 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3540,Z6898,(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4670 u42 42) u106 106),Z7726,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2009 104),Z5707,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2808 63),Z6335,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3739,Z7102,(R u79 Z341 79)⟩,⟨Z1356,(R Z4877 u72 72),Z1356,Z1356⟩,⟨(R Z2265 u42 42),Z5833,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3063 127),Z6524,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z574,Z3886,Z7354,Z574⟩,⟨Z1516,(R (R Z5040 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5990 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,Z6667,Z3197,Z3197⟩⟩,⟨⟨Z713,(R Z4352 u87 87),Z7594,Z713⟩,⟨Z1827,(R (R Z5460 u87 87) u96 96),Z1827,Z1827⟩,⟨(R u49 Z2598 49),Z6123,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,(R Z6807 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3602,Z6971,Z146⟩,⟨(R u86 Z1110 86),Z4718,Z7758,(R u86 Z1110 86)⟩,⟨Z2102,(R (R (R Z5733 u42 42) u96 96) u106 106),Z2102,Z2102⟩,⟨(R u49 Z2920 49),Z6416,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3769,Z7123,(R u1 Z423 1)⟩,⟨Z1392,Z4908,Z1392,Z1392⟩,⟨Z2293,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2293,Z2293⟩,⟨Z3097,Z6555,Z3097,Z3097⟩⟩,⟨⟨Z603,(R (R Z4006 u72 72) u96 96),Z7411,Z603⟩,⟨(R Z1628 u24 24),(R (R (R Z5095 u42 42) u87 87) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2493,(R Z6018 u68 68),Z2493,Z2493⟩,⟨Z3224,Z6695,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),Z4474,Z7629,(R u15 Z732 15)⟩,⟨(R Z1868 u68 68),(R (R (R Z5492 u42 42) u87 87) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2655,Z6151,Z2655,Z2655⟩,⟨Z3372,(R Z6826 u68 68),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,(R Z6851 u68 68),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4558,Z7662,(R u79 Z757 79)⟩,⟨(R u102 Z1955 102),(R (R Z5633 u42 42) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2717 49),Z6254,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,Z7030,(R u65 Z233 65)⟩,⟨Z1274,(R Z4756 u72 72),Z7795,Z1274⟩,⟨Z2198,(R (R Z5768 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u26 Z2972 26),Z6462,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z506 u90 90),Z3829,Z7160,(R Z506 u90 90)⟩,⟨Z1452,Z4989,Z1452,Z1452⟩,⟨Z2343,Z5902,Z2343,Z2343⟩,⟨Z3123,Z6588,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4096 u42 42) u106 106),Z7462,(R u79 Z647 79)⟩,⟨(R u102 Z1751 102),Z5153,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2531 113),Z6063,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3252 127),(R Z6728 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R Z6881 u68 68),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4651 u42 42) u106 106),Z7694,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1975 102),Z5666,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6290,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z290 86),Z3706,Z7072,(R u86 Z290 86)⟩,⟨(R u26 Z1300 26),(R (R Z4853 u72 72) u96 96),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2247,(R Z5787 u120 120),Z2247,Z2247⟩,⟨(R u63 Z3025 63),Z6495,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z544 79),Z3873,Z7324,(R u79 Z544 79)⟩,⟨Z1496,Z5017,Z1496,Z1496⟩,⟨Z2378,(R Z5967 u68 68),Z2378,Z2378⟩,⟨(R u127 Z3164 127),Z6618,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,(R (R Z4163 u42 42) u106 106),Z7578,Z692⟩,⟨Z1808,Z5189,Z1808,Z1808⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6095,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3268 63),(R Z6747 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,Z6922,(R u1 Z91 1)⟩,⟨Z1023,(R Z4682 u120 120),Z7730,Z1023⟩,⟨Z2016,(R Z5712 u96 96),Z2016,Z2016⟩,⟨(R u63 Z2821 63),Z6340,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z364,Z3747,Z7106,Z364⟩,⟨Z1364,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1364,Z1364⟩,⟨Z2275,(R (R Z5838 u42 42) u106 106),Z2275,Z2275⟩,⟨Z3079,Z6532,Z3079,Z3079⟩⟩,⟨⟨Z581,(R Z3931 u96 96),Z7360,Z581⟩,⟨(R u86 Z1535 86),Z5045,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5995 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,Z6675,Z3208,Z3208⟩⟩,⟨⟨Z717,(R Z4426 u96 96),Z7602,Z717⟩,⟨Z1834,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2621 113),Z6130,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3322,(R Z6812 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3616,Z6982,(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4726 u120 120),Z7762,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2108 u42 42),(R (R (R Z5737 u42 42) u96 96) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2929 49),Z6430,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3794,Z7127,(R u65 Z437 65)⟩,⟨(R u26 Z1397 26),Z4917,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2301,Z5855,Z2301,Z2301⟩,⟨Z3105,Z6560,Z3105,Z3105⟩⟩,⟨⟨(R Z612 u68 68),(R Z4026 u72 72),Z7420,(R Z612 u68 68)⟩,⟨Z1659,Z5123,Z1659,Z1659⟩,⟨Z2503,(R Z6023 u68 68),Z2503,Z2503⟩,⟨Z3228,Z6700,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z739 15),Z4506,Z7633,(R u15 Z739 15)⟩,⟨(R Z1892 u38 38),(R (R Z5503 u87 87) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2670 u20 20),Z6156,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3380,(R Z6830 u68 68),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z6855 u68 68),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4574,Z7678,(R u15 Z762 15)⟩,⟨(R u102 Z1959 102),(R (R Z5637 u42 42) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2731 113),Z6260,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3666,Z7035,Z244⟩,⟨(R Z1283 u90 90),(R (R Z4765 u72 72) u120 120),Z7834,(R Z1283 u90 90)⟩,⟨Z2214,(R (R Z5772 u42 42) u106 106),Z2214,Z2214⟩,⟨(R Z2986 u42 42),Z6473,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3841,Z7166,(R (R Z510 u90 90) u106 106)⟩,⟨Z1469,(R Z5004 u96 96),Z1469,Z1469⟩,⟨Z2348,Z5922,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6594,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4110 u120 120),Z7480,(R u79 Z658 79)⟩,⟨Z1770,Z5168,Z1770,Z1770⟩,⟨(R u113 Z2538 113),Z6068,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3256 127),(R Z6733 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3517,Z6888,(R u18 (R u1 Z41 1) 18)⟩,⟨Z934,(R (R Z4658 u42 42) u106 106),Z7700,Z934⟩,⟨(R Z1998 u40 40),Z5686,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u102 Z2787 102),Z6300,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z300,Z3722,Z7079,Z300⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z4857 u72 72) u96 96),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2251,(R (R Z5819 u42 42) u106 106),Z2251,Z2251⟩,⟨(R u127 Z3045 127),Z6500,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3878,Z7331,(R u79 Z555 79)⟩,⟨(R u26 Z1501 26),Z5030,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2388 102),(R Z5978 u68 68),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3177,Z6624,Z3177,Z3177⟩⟩,⟨⟨Z703,(R Z4178 u120 120),Z7583,Z703⟩,⟨Z1814,(R Z5433 u87 87),Z1814,Z1814⟩,⟨(R u113 Z2572 113),Z6106,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),(R Z6778 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,Z6959,(R u1 Z103 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4695,Z7737,(R (R Z1048 u17 17) u22 22)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5716 u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2849 127),Z6402,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3759,Z7114,(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,(R Z4890 u72 72),Z1371,Z1371⟩,⟨Z2285,(R (R Z5842 u42 42) u106 106),Z2285,Z2285⟩,⟨Z3087,Z6538,Z3087,Z3087⟩⟩,⟨⟨Z587,Z3959,Z7369,Z587⟩,⟨Z1553,Z5050,Z1553,Z1553⟩,⟨Z2467,(R Z6000 u68 68),Z2467,Z2467⟩,⟨Z3213,Z6682,Z3213,Z3213⟩⟩,⟨⟨Z721,Z4446,Z7611,Z721⟩,⟨Z1847,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1847,Z1847⟩,⟨(R u113 Z2632 113),Z6136,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,(R Z6816 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3620,Z6991,(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),(R (R Z4736 u72 72) u87 87),Z7767,(R Z1151 u24 24)⟩,⟨Z2125,(R Z5743 u96 96),Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6436,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,Z7133,(R u65 Z447 65)⟩,⟨Z1404,(R Z4958 u87 87),Z1404,Z1404⟩,⟨Z2312,(R Z5861 u120 120),Z2312,Z2312⟩,⟨Z3110,Z6566,Z3110,Z3110⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z4038 u72 72) u120 120),Z7431,(R Z616 u68 68)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2512 49),Z6031,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3235 63),Z6708,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4522 u96 96),Z7640,(R u79 Z744 79)⟩,⟨Z1897,(R Z5598 u96 96),Z1897,Z1897⟩,⟨Z2681,Z6162,Z2681,Z2681⟩,⟨Z3397,(R Z6836 u68 68),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z6873 u68 68),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R (R Z4624 u42 42) u106 106),Z7684,(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5653 u96 96),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2743 113),Z6272,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3682,Z7058,(R Z269 u38 38)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R (R Z4810 u72 72) u87 87) u120 120),Z7845,(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2229,Z5777,Z2229,Z2229⟩,⟨(R Z3013 u90 90),Z6478,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z517 15),Z3854,Z7170,(R u15 Z517 15)⟩,⟨Z1479,(R Z5008 u96 96),Z1479,Z1479⟩,⟨Z2364,Z5950,Z2364,Z2364⟩,⟨(R u63 Z3139 63),Z6600,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z671,Z4118,Z7567,Z671⟩,⟨Z1787,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1787,Z1787⟩,⟨(R u49 Z2543 49),Z6082,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),(R Z6738 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3525,Z6892,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z951 84),(R (R (R Z4663 u42 42) u106 106) u120 120),Z7709,(R u84 Z951 84)⟩,⟨Z2003,(R (R Z5692 u42 42) u106 106),Z2003,Z2003⟩,⟨(R u86 Z2797 86),Z6312,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3729,Z7097,(R u15 Z309 15)⟩,⟨(R u26 Z1311 26),(R Z4862 u72 72),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2261,Z5823,Z2261,Z2261⟩,⟨(R u127 Z3056 127),Z6515,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z3882,Z7344,Z565⟩,⟨(R u26 Z1507 26),(R (R Z5036 u42 42) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2397 u106 106),(R Z5984 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3189,Z6656,Z3189,Z3189⟩⟩,⟨⟨Z708,(R Z4340 u87 87),Z7588,Z708⟩,⟨Z1820,(R (R Z5454 u87 87) u96 96),Z1820,Z1820⟩,⟨Z2594,Z6112,Z2594,Z2594⟩,⟨(R u127 Z3293 127),(R Z6788 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,Z6966,(R u65 Z128 65)⟩,⟨(R Z1075 u87 87),Z4706,Z7743,(R Z1075 u87 87)⟩,⟨Z2083,(R Z5728 u96 96),Z2083,Z2083⟩,⟨(R (R Z2883 u24 24) u40 40),Z6411,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z3763,Z7118,(R u1 Z411 1)⟩,⟨Z1387,(R Z4899 u72 72),Z1387,Z1387⟩,⟨(R Z2289 u106 106),(R (R Z5846 u42 42) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3093,Z6548,Z3093,Z3093⟩⟩,⟨⟨Z591,(R Z3978 u72 72),Z7391,Z591⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5054 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2477,(R Z6012 u68 68),Z2477,Z2477⟩,⟨Z3219,Z6688,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z727 15),Z4462,Z7624,(R u15 Z727 15)⟩,⟨(R u104 Z1855 104),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2636 113),Z6146,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R Z6820 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3637,Z6998,(R u1 Z211 1)⟩,⟨(R u26 Z1236 26),(R Z4743 u72 72),Z7787,(R u26 Z1236 26)⟩,⟨(R Z2133 u106 106),(R (R Z5750 u96 96) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),Z6442,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z3813,Z7140,Z459⟩,⟨Z1413,(R Z4964 u87 87),Z1413,Z1413⟩,⟨Z2319,Z5868,Z2319,Z2319⟩,⟨Z3114,Z6571,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z621 15),Z4072,Z7444,(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6050,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),(R Z6713 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4530 u96 96),Z7647,(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),(R (R Z5605 u96 96) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u84 Z2688 84),Z6234,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3418,(R Z6840 u68 68),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,(R Z6846 u68 68),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R Z4546 u96 96),Z7655,(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5615,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2706 49),Z6248,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,Z7008,(R u65 Z226 65)⟩,⟨(R u26 Z1245 26),(R Z4749 u72 72),Z7792,(R u26 Z1245 26)⟩,⟨Z2192,Z5763,Z2192,Z2192⟩,⟨Z2961,Z6455,Z2961,Z2961⟩⟩,⟨⟨(R Z481 u42 42),Z3826,Z7147,(R Z481 u42 42)⟩,⟨(R u84 Z1440 84),Z4985,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2339,(R Z5874 u68 68),Z2339,Z2339⟩,⟨Z3120,Z6584,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z634 15),Z4090,Z7452,(R u15 Z634 15)⟩,⟨(R Z1736 u42 42),Z5149,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2528 113),Z6059,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),(R Z6722 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R Z6878 u68 68),(R u65 Z34 65)⟩,⟨(R u79 Z791 79),(R Z4638 u120 120),Z7689,(R u79 Z791 79)⟩,⟨(R u102 Z1968 102),(R (R Z5660 u96 96) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2755,Z6284,Z2755,Z2755⟩⟩,⟨⟨(R u86 Z281 86),Z3699,Z7065,(R u86 Z281 86)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z4849 u72 72) u96 96),Z7851,(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2240,Z5784,Z2240,Z2240⟩,⟨Z3018,Z6488,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z3864,Z7321,(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5014 u42 42) u106 106),Z1492,Z1492⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5959 u68 68),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),Z6612,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z4150,Z7575,Z689⟩,⟨Z1798,Z5185,Z1798,Z1798⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6090,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3265 63),(R Z6744 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3542,Z6899,Z88⟩,⟨(R u84 Z1005 84),(R (R Z4672 u42 42) u106 106),Z7727,(R u84 Z1005 84)⟩,⟨(R u104 Z2010 104),(R Z5709 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2814 63),Z6336,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3742,Z7103,(R u79 Z344 79)⟩,⟨Z1361,(R Z4879 u72 72),Z1361,Z1361⟩,⟨(R Z2266 u42 42),Z5834,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3068,Z6527,Z3068,Z3068⟩⟩,⟨⟨Z576,(R Z3895 u72 72),Z7357,Z576⟩,⟨(R u26 Z1519 26),(R (R Z5041 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5991 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,Z6668,Z3199,Z3199⟩⟩,⟨⟨Z714,(R Z4356 u87 87),Z7596,Z714⟩,⟨Z1828,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2608 49),Z6124,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3319,(R Z6808 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z154,Z3613,Z6972,Z154⟩,⟨(R u86 Z1111 86),Z4720,Z7759,(R u86 Z1111 86)⟩,⟨(R Z2104 u42 42),(R (R (R Z5734 u42 42) u96 96) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2921 49),Z6418,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3773,Z7124,(R u1 Z424 1)⟩,⟨Z1393,(R Z4910 u96 96),Z1393,Z1393⟩,⟨(R Z2294 u106 106),(R (R (R Z5851 u42 42) u106 106) u120 120),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3099,Z6556,Z3099,Z3099⟩⟩,⟨⟨Z604,(R Z4018 u72 72),Z7412,Z604⟩,⟨Z1629,Z5115,Z1629,Z1629⟩,⟨(R u104 Z2494 104),(R Z6019 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3225,Z6696,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4486 u42 42) u106 106),Z7630,(R u15 Z734 15)⟩,⟨Z1871,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1871,Z1871⟩,⟨Z2658,Z6152,Z2658,Z2658⟩,⟨Z3373,(R Z6827 u68 68),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3456,(R Z6852 u68 68),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z759 15),(R (R Z4563 u42 42) u106 106),Z7663,(R u15 Z759 15)⟩,⟨(R u102 Z1956 102),(R (R Z5634 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2719 49),Z6255,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3661,Z7032,(R u65 Z237 65)⟩,⟨Z1277,(R (R Z4757 u72 72) u96 96),Z7808,Z1277⟩,⟨Z2203,(R (R Z5769 u42 42) u106 106),Z2203,Z2203⟩,⟨(R u26 Z2978 26),Z6463,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z507 u106 106),Z3830,Z7163,(R Z507 u106 106)⟩,⟨Z1464,(R Z4991 u96 96),Z1464,Z1464⟩,⟨Z2344,Z5914,Z2344,Z2344⟩,⟨Z3124,Z6590,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),Z4102,Z7463,(R u79 Z648 79)⟩,⟨(R u102 Z1757 102),Z5155,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2533 113),Z6064,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3253 127),(R Z6729 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3501,(R Z6882 u68 68),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4652 u42 42) u106 106),Z7695,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z5670,Z1977,Z1977⟩,⟨(R (R Z2777 u22 22) u38 38),Z6291,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3716,Z7074,(R u102 Z291 102)⟩,⟨(R u26 Z1301 26),(R (R Z4854 u72 72) u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2248,Z5788,Z2248,Z2248⟩,⟨(R u63 Z3030 63),Z6496,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z545 79),Z3874,Z7327,(R u79 Z545 79)⟩,⟨Z1497,Z5019,Z1497,Z1497⟩,⟨(R u102 Z2382 102),(R Z5968 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3165 127),Z6619,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,(R (R Z4164 u42 42) u106 106),Z7579,Z694⟩,⟨Z1809,(R Z5191 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2568 113),Z6098,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),(R Z6766 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z6927,(R u1 Z92 1)⟩,⟨Z1037,Z4686,Z7731,Z1037⟩,⟨Z2022,(R Z5713 u96 96),Z2022,Z2022⟩,⟨(R u63 Z2824 63),Z6343,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3749,Z7107,(R Z375 u40 40)⟩,⟨Z1366,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z1366,Z1366⟩,⟨Z2276,(R (R Z5839 u42 42) u106 106),Z2276,Z2276⟩,⟨Z3082,Z6534,Z3082,Z3082⟩⟩,⟨⟨Z583,Z3935,Z7361,Z583⟩,⟨Z1536,Z5046,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5996 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,Z6676,Z3209,Z3209⟩⟩,⟨⟨Z718,(R Z4428 u96 96),Z7604,Z718⟩,⟨Z1838,(R Z5467 u87 87),Z1838,Z1838⟩,⟨(R u113 Z2622 113),Z6131,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3323,(R Z6813 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3617,Z6983,(R Z167 u20 20)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4730,Z7763,(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2109,(R Z5739 u96 96),Z2109,Z2109⟩,⟨(R u49 Z2930 49),Z6431,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3795,Z7128,(R u65 Z440 65)⟩,⟨(R u26 Z1398 26),Z4920,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2302,(R Z5857 u120 120),Z2302,Z2302⟩,⟨Z3107,Z6562,Z3107,Z3107⟩⟩,⟨⟨(R Z613 u68 68),(R Z4030 u72 72),Z7422,(R Z613 u68 68)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5127 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6024 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3229,Z6702,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z741 15),Z4510,Z7634,(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),(R Z5504 u87 87),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2671 u20 20),Z6158,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3392,(R Z6831 u68 68),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z6858 u68 68),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R Z4578 u120 120),Z7679,(R u15 Z763 15)⟩,⟨(R u102 Z1960 102),(R Z5640 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2732 113),Z6262,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3668,Z7053,Z247⟩,⟨(R Z1285 u90 90),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7840,(R Z1285 u90 90)⟩,⟨Z2217,(R (R Z5773 u42 42) u106 106),Z2217,Z2217⟩,⟨Z2992,Z6474,Z2992,Z2992⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3843,Z7167,(R (R Z511 u90 90) u106 106)⟩,⟨Z1470,(R (R (R Z5005 u42 42) u96 96) u106 106),Z1470,Z1470⟩,⟨Z2351,Z5930,Z2351,Z2351⟩,⟨(R u63 Z3136 63),Z6595,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4112 u120 120),Z7482,(R u79 Z659 79)⟩,⟨Z1782,(R (R Z5172 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u113 Z2540 113),Z6071,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),(R Z6735 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,Z6889,(R u1 Z42 1)⟩,⟨Z935,(R (R Z4659 u42 42) u106 106),Z7701,Z935⟩,⟨(R Z1999 u40 40),(R (R Z5688 u42 42) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u86 Z2788 86),Z6304,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3724,Z7081,(R u15 Z302 15)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z4858 u72 72) u96 96),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2252,(R (R (R Z5820 u42 42) u106 106) u120 120),Z2252,Z2252⟩,⟨(R u127 Z3049 127),Z6503,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3879,Z7338,(R u79 Z556 79)⟩,⟨Z1503,Z5031,Z1503,Z1503⟩,⟨(R u102 Z2389 102),(R Z5979 u68 68),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3183,Z6626,Z3183,Z3183⟩⟩,⟨⟨Z704,Z4182,Z7584,Z704⟩,⟨Z1815,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2573 113),Z6107,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),(R Z6783 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,Z6960,(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),Z4696,Z7738,(R u86 Z1057 86)⟩,⟨(R u104 Z2061 104),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6404,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3760,Z7115,(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,(R (R Z4891 u72 72) u120 120),Z1375,Z1375⟩,⟨Z2286,(R (R Z5843 u42 42) u106 106),Z2286,Z2286⟩,⟨Z3088,Z6539,Z3088,Z3088⟩⟩,⟨⟨Z588,(R Z3963 u120 120),Z7372,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5051 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2470,(R Z6007 u68 68),Z2470,Z2470⟩,⟨Z3215,Z6683,Z3215,Z3215⟩⟩,⟨⟨Z722,Z4450,Z7620,Z722⟩,⟨(R u104 Z1849 104),(R Z5484 u87 87),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2633 113),Z6138,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,(R Z6817 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3632,Z6992,(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R Z4738 u72 72),Z7768,(R Z1153 u24 24)⟩,⟨Z2128,(R (R Z5747 u96 96) u120 120),Z2128,Z2128⟩,⟨(R u113 Z2943 113),Z6438,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3808,Z7134,(R u65 Z449 65)⟩,⟨(R u26 Z1406 26),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2313,(R Z5863 u120 120),Z2313,Z2313⟩,⟨Z3111,Z6567,Z3111,Z3111⟩⟩,⟨⟨(R Z617 u68 68),(R Z4042 u72 72),Z7433,(R Z617 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5135 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z6032,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),Z6710,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4526 u42 42) u96 96) u106 106),Z7642,(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u84 Z2682 84),Z6163,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3399,(R Z6837 u68 68),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R Z6874 u68 68),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),Z4628,Z7685,(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5655 u96 96),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2744 113),Z6274,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3684,Z7059,(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1291 26),(R (R Z4827 u72 72) u96 96),Z7846,(R u26 Z1291 26)⟩,⟨Z2230,Z5778,Z2230,Z2230⟩,⟨(R (R Z3014 u90 90) u106 106),Z6479,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3858,Z7171,(R u15 Z518 15)⟩,⟨Z1480,(R (R Z5009 u96 96) u120 120),Z1480,Z1480⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5954 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3140 63),Z6607,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z679,Z4120,Z7568,Z679⟩,⟨Z1788,(R (R Z5176 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u49 Z2544 49),Z6083,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),(R Z6739 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z6893,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4664 u42 42) u106 106) u120 120),Z7710,(R u84 Z952 84)⟩,⟨(R u104 Z2004 104),Z5697,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6315,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3730,Z7098,(R u15 Z315 15)⟩,⟨Z1341,(R Z4864 u72 72),Z1341,Z1341⟩,⟨Z2262,Z5824,Z2262,Z2262⟩,⟨(R u127 Z3057 127),Z6516,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,Z3883,Z7348,Z567⟩,⟨Z1510,(R (R Z5037 u42 42) u106 106),Z1510,Z1510⟩,⟨Z2401,(R Z5986 u68 68),Z2401,Z2401⟩,⟨Z3194,Z6660,Z3194,Z3194⟩⟩,⟨⟨Z709,(R (R (R Z4342 u42 42) u87 87) u106 106),Z7591,Z709⟩,⟨Z1821,(R (R Z5456 u87 87) u96 96),Z1821,Z1821⟩,⟨(R u49 Z2595 49),Z6118,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3296 127),(R Z6790 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,Z6967,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4710 u120 120),Z7745,(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2095,(R (R Z5729 u96 96) u120 120),Z2095,Z2095⟩,⟨(R (R Z2884 u24 24) u40 40),Z6412,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3764,Z7119,(R u1 Z414 1)⟩,⟨Z1388,(R Z4900 u72 72),Z1388,Z1388⟩,⟨(R Z2290 u106 106),(R (R (R Z5847 u42 42) u106 106) u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3094,Z6551,Z3094,Z3094⟩⟩,⟨⟨Z594,(R Z3980 u72 72),Z7394,Z594⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5055 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2478 u40 40),(R Z6014 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3221,Z6690,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z728 15),Z4464,Z7625,(R u15 Z728 15)⟩,⟨(R u104 Z1856 104),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2645,Z6147,Z2645,Z2645⟩,⟨Z3353,(R Z6821 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3639,Z7000,(R u1 Z212 1)⟩,⟨(R u26 Z1238 26),(R (R (R Z4744 u42 42) u72 72) u106 106),Z7788,(R u26 Z1238 26)⟩,⟨(R Z2134 u106 106),(R (R Z5751 u96 96) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),Z6444,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3814,Z7141,(R u26 Z462 26)⟩,⟨(R Z1419 u20 20),(R Z4965 u87 87),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2327,(R Z5869 u120 120),Z2327,Z2327⟩,⟨Z3116,Z6572,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z622 15),(R Z4078 u96 96),Z7447,(R u15 Z622 15)⟩,⟨Z1712,(R Z5142 u96 96),Z1712,Z1712⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6052,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3242 63),(R Z6718 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4534 u96 96),Z7648,(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),(R Z5606 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u84 Z2693 84),Z6236,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3420,(R Z6842 u68 68),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39285 ok39285)

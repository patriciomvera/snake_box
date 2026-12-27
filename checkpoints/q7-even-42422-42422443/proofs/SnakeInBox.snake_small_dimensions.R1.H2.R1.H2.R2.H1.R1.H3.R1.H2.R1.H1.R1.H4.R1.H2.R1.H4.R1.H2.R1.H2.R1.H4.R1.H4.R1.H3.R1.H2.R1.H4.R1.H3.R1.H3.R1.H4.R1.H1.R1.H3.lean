import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s18560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855301925681393827856) (lf 57349) (lf 57349)) (node (lf 64324987412517) (lf 1098953083653816328) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925283) (lf 990893084232089638) (lf 1925283) (lf 1925283)) (lf 3162443)) (node (node (lf 79174032212100) (lf 810743598491795502) (lf 79174032212100) (lf 79174032212100)) (node (lf 1441222253865320480) (lf 882780301003620360) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1957999) (lf 1044942878038360132) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 1237015) (lf 9298086866831360507980) (lf 1237015) (lf 1237015)) (node (lf 59929625469003) (lf 990899676335603724) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255135803) (lf 1099005866386817128) (lf 8255135803) (lf 8255135803)) (lf 918823944650850332)) (node (node (lf 303139) (lf 127556167467044) (lf 303139) (lf 303139)) (node (lf 12618104422856248573974) (lf 990873289130475540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3440913) (lf 131954482479176))) (node (node (node (lf 1335431) (lf 1134986279256768528) (lf 1335431) (lf 1335431)) (node (lf 135802102669463) (lf 74769609555976) (lf 135802102669463) (lf 135802102669463)) (node (lf 15638241477) (lf 1098969576329019430) (lf 15638241477) (lf 15638241477)) (lf 3473751)) (node (node (lf 9887797112474236461060) (lf 1080962874132201524) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11953940559313576148996) (lf 1044949471886901256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1657395039200706664) (lf 1098999267706437724) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 783715955024183312)) (node (node (lf 6107144219) (lf 666607515869544456) (lf 6107144219) (lf 6107144219)) (node (lf 12322920488879339913230) (lf 1044956066809085964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1153060609606975708) (lf 837765199141748782)) (node (node (lf 819750800901554310) (lf 107764958822468) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810525) (lf 134148203560996) (lf 1810525) (lf 1810525)) (lf 3490077) (lf 981897979403911246))) (node (node (node (lf 2483200005) (lf 113254932742168) (lf 2483200005) (lf 2483200005)) (node (lf 11585104751532957843482) (lf 9002758780282980319240) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15503777959) (lf 127557308317738) (lf 15503777959) (lf 15503777959)) (lf 3178861)) (node (node (lf 10035172900632860393480) (lf 105558888218688) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 126457663250626) (lf 114359141564428) (lf 126457663250626) (lf 126457663250626)) (node (lf 16577880275) (lf 1044949475913433156) (lf 16577880275) (lf 16577880275)) (lf 1080953530431176720)) (node (node (lf 10537361557) (lf 1098953083654234120) (lf 10537361557) (lf 10537361557)) (node (lf 16174948557) (lf 8560036929110215540756) (lf 16174948557) (lf 16174948557)) (lf 2023663) (lf 107214464008244)) (node (node (lf 25841409253391) (lf 108864469827654) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810589) (lf 1044942872669356068) (lf 1810589) (lf 1810589)) (lf 3309867) (lf 131952335061104))) (node (node (node (lf 13355786375) (lf 810733700605444124) (lf 13355786375) (lf 13355786375)) (node (lf 1482909) (lf 801715507710803976) (lf 1482909) (lf 1482909)) (node (lf 1925227) (lf 8560172053591711318066) (lf 1925227) (lf 1925227)) (lf 3252619)) (node (node (lf 5570453523) (lf 981896874993221704) (lf 5570453523) (lf 5570453523)) (node (lf 99740291233317385855918146) (lf 1044926379994693644) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2023543) (lf 8560280150977884684358) (lf 2023543) (lf 2023543)) (lf 112163272884248)) (node (node (lf 1269911) (lf 909808494965243924) (lf 1269911) (lf 1269911)) (node (lf 1728661) (lf 1098979474081218580) (lf 1728661) (lf 1728661)) (lf 3195139) (lf 981890282822516800)) (node (node (lf 131954281660560) (lf 1099005865245966440) (lf 131954281660560) (lf 131954281660560)) (node (lf 843877) (lf 1044950569250865188) (lf 843877) (lf 843877)) (lf 3506497) (lf 1080943082922508304)))) (node (node (node (node (lf 90119) (lf 79170609152016) (lf 90119) (lf 90119)) (node (lf 101716973740181) (lf 6567707497755597504520) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876069) (lf 7453367402570055188518) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 1138699) (lf 819754093060210740) (lf 1138699) (lf 1138699)) (node (lf 1597507) (lf 7748524298456525225992) (lf 1597507) (lf 1597507)) (node (lf 7449731119) (lf 1044943977549987910) (lf 7449731119) (lf 7449731119)) (lf 3473791)) (node (node (lf 5838659591) (lf 1135019264605601868) (lf 5838659591) (lf 5838659591)) (node (lf 51132458639373) (lf 1044943972181000204) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980598971) (lf 9003002015344788996178) (lf 16980598971) (lf 16980598971)) (lf 107212853395484)) (node (node (lf 1368227) (lf 134148203995172) (lf 1368227) (lf 1368227)) (node (lf 104576584825608357357961242) (lf 801731996492808228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178773) (lf 138551552344136))) (node (node (node (lf 1597579) (lf 85766739034136) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651925142) (lf 891787497707962376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 1098976173398310954) (lf 7047274567) (lf 7047274567)) (lf 3178845)) (node (node (lf 5301739535) (lf 927840487338524724) (lf 5301739535) (lf 5301739535)) (node (lf 15369543813) (lf 8560235080896750436360) (lf 15369543813) (lf 15369543813)) (node (lf 16175145169) (lf 7453376426261984362564) (lf 16175145169) (lf 16175145169)) (lf 864780748316999696)) (node (node (lf 14698111123) (lf 74773166325768) (lf 14698111123) (lf 14698111123)) (node (lf 114912858267791) (lf 747678904554389524) (lf 114912858267791) (lf 114912858267791)) (lf 1007735) (lf 107214061240366)) (node (node (lf 8486322024707295297670) (lf 114362363183167) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 68725718491165) (lf 990889780730806308) (lf 68725718491165) (lf 68725718491165)) (lf 3490079) (lf 1135020366734786638))) (node (node (node (lf 13221568645) (lf 927853678659469336) (lf 13221568645) (lf 13221568645)) (node (lf 1126004372998078618) (lf 909801896485928968) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642341) (lf 1099005860212703274) (lf 66528037642341) (lf 66528037642341)) (lf 3342701)) (node (node (lf 1224996691971768328) (lf 7600977398250670227520) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1035941177349128326) (lf 107756703219724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16309182643) (lf 8560280149878373056580) (lf 16309182643) (lf 16309182643)) (lf 1134996725959720976)) (node (node (lf 270351) (lf 107764957872140) (lf 270351) (lf 270351)) (node (lf 1728595) (lf 114359141744660) (lf 1728595) (lf 1728595)) (lf 8658067577) (lf 878307492936286266)) (node (node (lf 11745419407) (lf 990902975072010314) (lf 11745419407) (lf 11745419407)) (node (lf 16980353229) (lf 1044943972181000228) (lf 16980353229) (lf 16980353229)) (lf 3162419) (lf 138549404860536))) (node (node (node (lf 13355901063) (lf 918820090991411228) (lf 13355901063) (lf 13355901063)) (node (lf 532543) (lf 909828288926007304) (lf 532543) (lf 532543)) (node (lf 7449960491) (lf 990906279176929330) (lf 7449960491) (lf 7449960491)) (lf 3473785)) (node (node (lf 12013756563) (lf 113255469662280) (lf 12013756563) (lf 12013756563)) (node (lf 120410416455883) (lf 101167015542796) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798679) (lf 114362766164042) (lf 7986798679) (lf 7986798679)) (lf 119859854393368)) (node (node (lf 1564815) (lf 81371108990996) (lf 1564815) (lf 1564815)) (node (lf 14161584277) (lf 882786898073387028) (lf 14161584277) (lf 14161584277)) (lf 3293443) (lf 105564055994432)) (node (node (lf 63225878454323) (lf 74769206706184) (lf 63225878454323) (lf 63225878454323)) (node (lf 106994141370981130044981282) (lf 1098999263142838308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973) (lf 7084252365015470014480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134986279256653840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416622741) (lf 7453151213295266594824) (lf 12416622741) (lf 12416622741)) (node (lf 7047258149) (lf 9002893904764476096550) (lf 7047258149) (lf 7047258149)) (lf 3539279)) (node (node (lf 13624270987) (lf 7600923348458071916596) (lf 13624270987) (lf 13624270987)) (node (lf 680003) (lf 9002902895471056437256) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 111063023321162) (lf 16040911055) (lf 16040911055)) (lf 13086818339)) (node (node (lf 13745439023113) (lf 981897974504931406) (lf 13745439023113) (lf 13745439023113)) (node (lf 990906280989769924) (lf 111057922768908) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2072701) (lf 9003056064037875679324) (lf 2072701) (lf 2072701)) (lf 1080971123422527516)) (node (node (lf 3691372583) (lf 107758515421226) (lf 3691372583) (lf 3691372583)) (node (lf 121510733373595) (lf 990883183660941348) (lf 121510733373595) (lf 121510733373595)) (lf 3326229) (lf 1080976071694614604))) (node (node (node (lf 1089541) (lf 864790088797028376) (lf 1089541) (lf 1089541)) (node (lf 105565532897460) (lf 1044909887320260616) (lf 105565532897460) (lf 105565532897460)) (node (lf 16040927463) (lf 127555697705002) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 13892722831) (lf 1135006070466347060) (lf 13892722831) (lf 13892722831)) (node (lf 56630687899719) (lf 9003001974662858768392) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852679251) (lf 891820485607211076) (lf 7852679251) (lf 7852679251)) (lf 918823943845543952)) (node (node (lf 8043618171440365453450) (lf 882780300131205128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1071971074416656526) (lf 909808493555646484) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 115457138689183988937637950) (lf 95668451065902)) (node (node (lf 7046733833) (lf 990899676537126980) (lf 7046733833) (lf 7046733833)) (node (lf 1810651) (lf 108863999754276) (lf 1810651) (lf 1810651)) (lf 3227941) (lf 131954482479190))) (node (node (node (lf 2617319431) (lf 112158239719448) (lf 2617319431) (lf 2617319431)) (node (lf 12550840477) (lf 1044909887320309768) (lf 12550840477) (lf 12550840477)) (node (lf 7584161865) (lf 990893085037396018) (lf 7584161865) (lf 7584161865)) (lf 3457393)) (node (node (lf 14026940553) (lf 9298077853035035983936) (lf 14026940553) (lf 14026940553)) (node (lf 57729259970569) (lf 120952453365772) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727597867109) (lf 1098986069003436100) (lf 68727597867109) (lf 68727597867109)) (lf 107214061027352)) (node (node (lf 188431) (lf 120952655151116) (lf 188431) (lf 188431)) (node (lf 12470512453668972421186) (lf 7231925398996240449556) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8658034753) (lf 105564055601216)) (node (node (lf 1581231) (lf 120960238477404) (lf 1581231) (lf 1581231)) (node (lf 778319) (lf 111057922768932) (lf 778319) (lf 778319)) (lf 3359031) (lf 810727101253746704))) (node (node (node (lf 40133315338247) (lf 918820091662532636) (lf 40133315338247) (lf 40133315338247)) (node (lf 1581247) (lf 1044936277747367944) (lf 1581247) (lf 1581247)) (node (lf 137454927306954) (lf 8117513246216660074546) (lf 137454927306954) (lf 137454927306954)) (lf 3219847)) (node (node (lf 29139004497941) (lf 138546787303496) (lf 29139004497941) (lf 29139004497941)) (node (lf 8043708269824413548682) (lf 13960151052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1693423836756623476) (lf 1044946171472969802) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 13087211544)) (node (node (lf 2214830097) (lf 107764957872164) (lf 2214830097) (lf 2214830097)) (node (lf 2007237) (lf 909808495837659156) (lf 2007237) (lf 2007237)) (lf 3457287) (lf 112161125400648)) (node (node (lf 92487031319405306755432466) (lf 882780298318807048) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1876163) (lf 882796790993469478) (lf 1876163) (lf 1876163)) (lf 3162439) (lf 783705504831881232)))) (node (node (node (node (lf 1335429) (lf 927820693847523344) (lf 1335429) (lf 1335429)) (node (lf 101717107957927) (lf 8559955857719852957704) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564549) (lf 1098992669428711462) (lf 7852564549) (lf 7852564549)) (lf 3293523)) (node (node (lf 42333143965709) (lf 9298023803242437673012) (lf 42333143965709) (lf 42333143965709)) (node (lf 1728707) (lf 909801898767892488) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242088) (lf 134154378739828) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 79169333690384)) (node (node (lf 1261025489527685128) (lf 1080983764853276758) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 120960239378628) (lf 13959528460) (lf 120960239378628) (lf 120960239378628)) (lf 14020102025499227553884) (lf 1135014318951071772)) (node (node (lf 6912663591) (lf 127556167467050) (lf 6912663591) (lf 6912663591)) (node (lf 990912328639266970) (lf 12348375076) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490073) (lf 1135019267223158860))) (node (node (node (lf 4630585349) (lf 918839882200645656) (lf 4630585349) (lf 4630585349)) (node (lf 12886417588) (lf 828753600028393480) (lf 12886417588) (lf 12886417588)) (node (lf 16040911047) (lf 1044942872669356074) (lf 16040911047) (lf 16040911047)) (lf 3228003)) (node (node (lf 13892968591) (lf 1080966172667084858) (lf 13892968591) (lf 13892968591)) (node (lf 98530627489893313900199942) (lf 81366276538380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7718199347) (lf 8560199085085080240196) (lf 7718199347) (lf 7718199347)) (lf 89619862044688)) (node (node (lf 51129237020685) (lf 990866690986729480) (lf 51129237020685) (lf 51129237020685)) (node (lf 132505178595533) (lf 1044916484390027284) (lf 132505178595533) (lf 132505178595533)) (lf 2105535) (lf 107214061633582)) (node (node (lf 162734700527624) (lf 107759388057668) (lf 162734700527624) (lf 162734700527624)) (node (lf 14832853197) (lf 12348915748) (lf 14832853197) (lf 14832853197)) (lf 3211559) (lf 1080983768276009050))) (node (node (node (lf 79187223900077411688054791) (lf 131949449314328) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12953493661) (lf 7231925392399170682888) (lf 12953493661) (lf 12953493661)) (node (lf 131957033582820) (lf 7453367409167124955186) (lf 131957033582820) (lf 131957033582820)) (lf 3178869)) (node (node (lf 1543675923) (lf 1080969471739166784) (lf 1543675923) (lf 1543675923)) (node (lf 1663051) (lf 801731996492808204) (lf 1663051) (lf 1663051)) (node (lf 16980549875) (lf 1044949476047650886) (lf 16980549875) (lf 16980549875)) (lf 107215269134360)) (node (node (lf 1319067) (lf 747678908379611156) (lf 1319067) (lf 1319067)) (node (lf 1089990970752647314) (lf 114361558532116) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2105585) (lf 927847087293972544)) (node (node (lf 1581201) (lf 990907373118521426) (lf 1581201) (lf 1581201)) (node (lf 14832771233) (lf 127557308317732) (lf 14832771233) (lf 14832771233)) (lf 3375425) (lf 918813493921251344))) (node (node (node (lf 4899086345) (lf 1080949679992782876) (lf 4899086345) (lf 4899086345)) (node (lf 1581121) (lf 7453367386077380771848) (lf 1581121) (lf 1581121)) (node (lf 13429734148749317144652) (lf 891820490707484740) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3441021)) (node (node (lf 10537312403) (lf 138546787582024) (lf 10537312403) (lf 10537312403)) (node (lf 1679437) (lf 134152767569932) (lf 1679437) (lf 1679437)) (node (lf 2056315) (lf 1044956073788506204) (lf 2056315) (lf 2056315)) (lf 864780749122306076)) (node (node (lf 4362346513) (lf 111057050353700) (lf 4362346513) (lf 4362346513)) (node (lf 14832672917) (lf 114359142285332) (lf 14832672917) (lf 14832672917)) (lf 3293453) (lf 13086933064)) (node (node (lf 8929061900174174208146) (lf 945830694041518088) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892547) (lf 936846590168416294) (lf 1892547) (lf 1892547)) (lf 3375433) (lf 810727105817378832))))) (node (node (node (node (node (lf 90117) (lf 9298023783451228373008) (lf 90117) (lf 90117)) (node (lf 64324987412501) (lf 666607514057605128) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990851) (lf 1044936279760633894) (lf 1990851) (lf 1990851)) (lf 3244363)) (node (node (lf 9195012228) (lf 918829986596061230) (lf 9195012228) (lf 9195012228)) (node (lf 1581241) (lf 9002893888271801679880) (lf 1581241) (lf 1581241)) (node (lf 7584211023) (lf 107764488437828) (lf 7584211023) (lf 7584211023)) (lf 3383707)) (node (node (lf 1677910023) (lf 981896874993303628) (lf 1677910023) (lf 1677910023)) (node (lf 51132458688525) (lf 1044942872669356044) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980599027) (lf 134154378182764) (lf 16980599027) (lf 16980599027)) (lf 918841536836894748)) (node (node (lf 319523) (lf 12818677796) (lf 319523) (lf 319523)) (node (lf 1794139) (lf 1044916484659019796) (lf 1794139) (lf 1794139)) (lf 3457297) (lf 10939727944))) (node (node (node (lf 1597575) (lf 1080943083460100112) (lf 1597575) (lf 1597575)) (node (lf 100617327796375) (lf 801715503818375176) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443547845) (lf 882803388063301674) (lf 16443547845) (lf 16443547845)) (lf 3490135)) (node (node (lf 1171471) (lf 98964100153396) (lf 1171471) (lf 1171471)) (node (lf 11953940561512599404548) (lf 114358336978952) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194345) (lf 127555697737832) (lf 16175194345) (lf 16175194345)) (lf 878297594512916496)) (node (node (lf 6107389979) (lf 666607518017028104) (lf 6107389979) (lf 6107389979)) (node (lf 114912858300615) (lf 120953527566348) (lf 114912858300615) (lf 114912858300615)) (lf 1056887) (lf 864786796906020910)) (node (node (lf 1035927981531652258) (lf 107764488331332) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 68725718605901) (lf 101167015542820) (lf 68725718605901) (lf 68725718605901)) (lf 3522845) (lf 981897981551394894))) (node (node (node (lf 4630683653) (lf 131948912115736) (lf 4630683653) (lf 4630683653)) (node (lf 12550824091) (lf 101164196904968) (lf 12550824091) (lf 12550824091)) (node (lf 1908841) (lf 134154378182698) (lf 1908841) (lf 1908841)) (lf 3244397)) (node (node (lf 1224988445433233416) (lf 1080969471201968192) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 113263053914246) (lf 1044916484389896204) (lf 113263053914246) (lf 113263053914246)) (node (lf 16577880243) (lf 114362363510852) (lf 16577880243) (lf 16577880243)) (lf 1080971122617221136)) (node (node (lf 10805813397) (lf 1098953083654496264) (lf 10805813397) (lf 10805813397)) (node (lf 14027432081) (lf 747678909252026388) (lf 14027432081) (lf 14027432081)) (lf 1958079) (lf 1080971125033140276)) (node (node (lf 61026049810471) (lf 108858899685446) (lf 61026049810471) (lf 61026049810471)) (node (lf 16980353229) (lf 107759387836452) (lf 16980353229) (lf 16980353229)) (lf 3326251) (lf 131954482544752))) (node (node (node (lf 11208351879) (lf 810733702887145500) (lf 11208351879) (lf 11208351879)) (node (lf 2072757) (lf 9002812823478508863496) (lf 2072757) (lf 2072757)) (node (lf 7449976939) (lf 9002893911361545863218) (lf 7449976939) (lf 7449976939)) (lf 3375481)) (node (node (lf 12013707411) (lf 1080976068271767624) (lf 12013707411) (lf 12013707411)) (node (lf 99739700883462732043010058) (lf 1098969576328445964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 990900776921169990) (lf 8121147495) (lf 8121147495)) (lf 113262784528408)) (node (node (lf 1269903) (lf 114359142178836) (lf 1269903) (lf 1269903)) (node (lf 14832787653) (lf 7305793440084505690132) (lf 14832787653) (lf 14832787653)) (lf 3219847) (lf 981891934036115520)) (node (node (lf 1466419) (lf 1099005860212703327) (lf 1466419) (lf 1466419)) (node (lf 876645) (lf 1098993765584617508) (lf 876645) (lf 876645)) (lf 3522881) (lf 79172890460176)))) (node (node (node (node (lf 155655) (lf 981863889644355600) (lf 155655) (lf 155655)) (node (lf 134702591025331) (lf 828743704423596040) (lf 134702591025331) (lf 134702591025331)) (node (lf 7315726437) (lf 936856485773213734) (lf 7315726437) (lf 7315726437)) (lf 3359055)) (node (node (lf 2885787659) (lf 837768494790950964) (lf 2885787659) (lf 2885787659)) (node (lf 565315) (lf 8117459179931387346952) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 1098987173078532166) (lf 16175194319) (lf 16175194319)) (lf 3506559)) (node (node (lf 12282159251) (lf 1080976068808933452) (lf 12282159251) (lf 12282159251)) (node (lf 59928551661581) (lf 114362765885452) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250203) (lf 1044950569519480914) (lf 16846250203) (lf 16846250203)) (lf 981874339434151964)) (node (node (lf 1466531) (lf 105015709843494) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357895706) (lf 101166210138148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227925) (lf 927853684363739212))) (node (node (node (lf 1335443) (lf 918820090991050776) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651826838) (lf 909801896485879816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 107764488110122) (lf 7047274535) (lf 7047274535)) (lf 3244381)) (node (node (lf 3154239495) (lf 98964100268084) (lf 3154239495) (lf 3154239495)) (node (lf 1026932878448541828) (lf 9002956938666584981512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17248952529) (lf 936857587298123844) (lf 17248952529) (lf 17248952529)) (lf 878307490117713936)) (node (node (lf 12550627467) (lf 105012487602184) (lf 12550627467) (lf 12550627467)) (node (lf 131405666967695) (lf 81366679322644) (lf 131405666967695) (lf 131405666967695)) (lf 1007727) (lf 918841538044854318)) (node (node (lf 2617548809) (lf 114362363404356) (lf 2617548809) (lf 2617548809)) (node (lf 1567320846287716428) (lf 1044932977064558628) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3522847) (lf 1135020368882270286))) (node (node (node (lf 13221666949) (lf 112155958018072) (lf 13221666949) (lf 13221666949)) (node (lf 1581243) (lf 114358336438280) (lf 1581243) (lf 1581243)) (node (lf 8121032805) (lf 882806693980307506) (lf 8121032805) (lf 8121032805)) (lf 3285391)) (node (node (lf 9731956873) (lf 918839882871832640) (lf 9731956873) (lf 9731956873)) (node (lf 57729259987013) (lf 111055640756236) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224480056519836713138) (lf 990899677409542212) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135014318145765392)) (node (node (lf 778273) (lf 107758515421196) (lf 778273) (lf 778273)) (node (lf 63228026216531) (lf 1044916484390076436) (lf 63228026216531) (lf 63228026216531)) (lf 8658067569) (lf 927843788759089210)) (node (node (lf 16040452263) (lf 111057922941002) (lf 16040452263) (lf 16040452263)) (node (lf 14832738461) (lf 945866977925742628) (lf 14832738461) (lf 14832738461)) (lf 3227955) (lf 138551552344184))) (node (node (node (lf 13356032135) (lf 927827290380369948) (lf 13356032135) (lf 13356032135)) (node (lf 516155) (lf 114361558433800) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 1044949474705473586) (lf 7181262891) (lf 7181262891)) (lf 3506553)) (node (node (lf 14161240211) (lf 1080977167783411784) (lf 14161240211) (lf 14161240211)) (node (lf 120410282221707) (lf 114361155076108) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880247) (lf 8117513259410799607882) (lf 16577880247) (lf 16577880247)) (lf 131952334995480)) (node (node (lf 855771900466610318) (lf 12818137124) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1810629) (lf 936857584076898324) (lf 1810629) (lf 1810629)) (lf 3318163) (lf 107215269593152)) (node (node (lf 63225610002451) (lf 747672307484426248) (lf 63225610002451) (lf 63225610002451)) (node (lf 1892581) (lf 127550597431332) (lf 1892581) (lf 1892581)) (lf 3260741) (lf 702640711539064848)))) (node (node (node (node (lf 1106053) (lf 7600977371862391160848) (lf 1106053) (lf 1106053)) (node (lf 16443187381) (lf 936830095480487944) (lf 16443187381) (lf 16443187381)) (node (lf 7852630117) (lf 990906278371622950) (lf 7852630117) (lf 7852630117)) (lf 3162451)) (node (node (lf 13624369291) (lf 864790090273521716) (lf 13624369291) (lf 13624369291)) (node (lf 1614019) (lf 7748542312855034740744) (lf 1614019) (lf 1614019)) (node (lf 16040714415) (lf 1098989372101787722) (lf 16040714415) (lf 16040714415)) (lf 113262784528419)) (node (node (lf 10330320810210796666888) (lf 1080977167783477326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 114362968260804) (lf 115462680231948) (lf 114362968260804) (lf 114362968260804)) (node (lf 68727329366109) (lf 1099005860212736104) (lf 68727329366109) (lf 68727329366109)) (lf 89620667629596)) (node (node (lf 3154436103) (lf 108864469516330) (lf 3154436103) (lf 3154436103)) (node (lf 120410684874907) (lf 91266713174052) (lf 120410684874907) (lf 120410684874907)) (lf 3375385) (lf 1080976073842098252))) (node (node (node (lf 872488965) (lf 98960878764056) (lf 872488965) (lf 872488965)) (node (lf 105565532897460) (lf 74774038741000) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577798375) (lf 134152767569962) (lf 16577798375) (lf 16577798375)) (lf 3514795)) (node (node (lf 11745222795) (lf 7527109351664846848054) (lf 11745222795) (lf 11745222795)) (node (lf 47833655336967) (lf 1044909887589253128) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852679219) (lf 9002902928456405270596) (lf 7852679219) (lf 7852679219)) (lf 918841536031588368)) (node (node (lf 1286173) (lf 891817738707189768) (lf 1286173) (lf 1286173)) (node (lf 1071971074416623758) (lf 114359141695508) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2105595) (lf 107214061355054)) (node (node (lf 162730271342600) (lf 1044942878508122180) (lf 162730271342600) (lf 162730271342600)) (node (lf 14832853197) (lf 13960151076) (lf 14832853197) (lf 14832853197)) (lf 3260709) (lf 10939727958))) (node (node (node (lf 4764803079) (lf 1135019264605519896) (lf 4764803079) (lf 4764803079)) (node (lf 1532061) (lf 74774038790152) (lf 1532061) (lf 1532061)) (node (lf 8121032777) (lf 1044936280565940274) (lf 8121032777) (lf 8121032777)) (lf 3482023)) (node (node (lf 14027071633) (lf 927847084408291392) (lf 14027071633) (lf 14027071633)) (node (lf 12101532526851584983048) (lf 127550328438796) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68727597867061) (lf 936859786455629894) (lf 68727597867061) (lf 68727597867061)) (lf 107214463729688)) (node (node (lf 778263) (lf 127556167467020) (lf 778263) (lf 778263)) (node (lf 12470404365078690807826) (lf 936846588960456724) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 8657969217) (lf 107215269199936)) (node (node (lf 1433745) (lf 13959528543) (lf 1433745) (lf 1433745)) (node (lf 1810641) (lf 1098989367538040868) (lf 1810641) (lf 1810641)) (lf 3359035) (lf 837748699420622864))) (node (node (node (lf 1677795335) (lf 8855355975473992138780) (lf 1677795335) (lf 1677795335)) (node (lf 1564859) (lf 101164197445640) (lf 1564859) (lf 1564859)) (node (lf 68727060930667) (lf 8560280139982768406578) (lf 68727060930667) (lf 68727060930667)) (lf 3375485)) (node (node (lf 83417800140907063963435012) (lf 1080983764853276744) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8634004080183119200394) (lf 120958627840012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1693419988264583272) (lf 9003056054142271029322) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 138549404860440)) (node (node (lf 4362346525) (lf 107758515421220) (lf 4362346525) (lf 4362346525)) (node (lf 1613973) (lf 945870280889876500) (lf 1613973) (lf 1613973)) (lf 3178765) (lf 112163272884296)) (node (node (lf 6863008549520194945170) (lf 891787497707765768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1876131) (lf 114360349704230) (lf 1876131) (lf 1876131)) (lf 3211591) (lf 7527055287578597376016)))) (node (node (node (node (lf 1597573) (lf 981863889644470288) (lf 1597573) (lf 1597573)) (node (lf 135802102669491) (lf 666607518889443336) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564517) (lf 8560280133385698639910) (lf 7852564517) (lf 7852564517)) (lf 3342675)) (node (node (lf 9887580933094851559428) (lf 918833285130944564) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1613893) (lf 9002920909869565952008) (lf 1613893) (lf 1613893)) (node (lf 1657386792662171752) (lf 1098993770148298834) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 107212047581200)) (node (node (lf 1261025489527668744) (lf 1135026961187029078) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1695823) (lf 134154378182668) (lf 1695823) (lf 1695823)) (lf 16980599029) (lf 810743601377476654)) (node (node (lf 56628003266567) (lf 882810542271004722) (lf 56628003266567) (lf 56628003266567)) (node (lf 1126020867820241050) (lf 111055640805412) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3522841) (lf 1135019269370642508))) (node (node (node (lf 1409392645) (lf 1080969471201902616) (lf 1409392645) (lf 1409392645)) (node (lf 1531963) (lf 936839991085285384) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 1044943972181000234) (lf 16040911015) (lf 16040911015)) (lf 3260771)) (node (node (lf 7600842263877932630150) (lf 1080966173204283450) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 98531217785703672605851654) (lf 747678904554258444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577896691) (lf 909834884116725828) (lf 16577896691) (lf 16577896691)) (lf 107212048089104)) (node (node (lf 10477894764999764770828) (lf 990896930509520904) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 114912858316945) (lf 1098959680723779604) (lf 114912858316945) (lf 114912858316945)) (lf 2056439) (lf 1135002774548742190)) (node (node (lf 10994736874783047434250) (lf 1098986074036666436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 139103053766861) (lf 134152767569956) (lf 139103053766861) (lf 139103053766861)) (lf 3424553) (lf 1080983770423492698))) (node (node (node (lf 9597689991) (lf 138546787581976) (lf 9597689991) (lf 9597689991)) (node (lf 16980123829) (lf 936846588155150344) (lf 16980123829) (lf 16980123829)) (node (lf 15638249700) (lf 936856486578520114) (lf 15638249700) (lf 15638249700)) (lf 3277173)) (node (node (lf 3422724115) (lf 9298239982621621616704) (lf 3422724115) (lf 3422724115)) (node (lf 50033081294923) (lf 101166210138124) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980549861) (lf 114362497728582) (lf 16980549861) (lf 16980549861)) (lf 10939334680)) (node (node (lf 1319063) (lf 882810540257738772) (lf 1319063) (lf 1319063)) (node (lf 1810643) (lf 990893083024130068) (lf 1810643) (lf 1810643)) (lf 2105537) (lf 927848738507571264)) (node (node (lf 1974465) (lf 115455969452114) (lf 1974465) (lf 1974465)) (node (lf 2105553) (lf 13959528484) (lf 2105553) (lf 2105553)) (lf 3408193) (lf 927820693310210064))) (node (node (node (lf 4899151881) (lf 1134992876326535196) (lf 4899151881) (lf 4899151881)) (node (lf 175926223028256) (lf 936856483759947784) (lf 175926223028256) (lf 175926223028256)) (node (lf 13429788193594314408012) (lf 909834889216999492) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3473789)) (node (node (lf 10537312389) (lf 927853679196356684) (lf 10537312389) (lf 10537312389)) (node (lf 51132458688581) (lf 891820483057057804) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389615731) (lf 120960238583900) (lf 8389615731) (lf 8389615731)) (lf 878307490923020316)) (node (node (lf 1319069) (lf 115461539381284) (lf 1319069) (lf 1319069)) (node (lf 16443285653) (lf 1098992668220751892) (lf 16443285653) (lf 16443285653)) (lf 3326221) (lf 119859854393416)) (node (node (lf 8929061901273685835922) (lf 990866690986311688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892515) (lf 801732000385220646) (lf 1892515) (lf 1892515)) (lf 3424585) (lf 837748700360425488))))) (node (node (node (node (node (lf 155653) (lf 918813493921644560) (lf 155653) (lf 155653)) (node (lf 64324987297813) (lf 6124985639985762959368) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 101166210711590) (lf 1990819) (lf 1990819)) (lf 3260747)) (node (node (lf 9664798854) (lf 7600977388355065577518) (lf 9664798854) (lf 9664798854)) (node (lf 1581217) (lf 7453376393276635529224) (lf 1581217) (lf 1581217)) (node (lf 7584210991) (lf 1098986073566904388) (lf 7584210991) (lf 7584210991)) (lf 3408255)) (node (node (lf 3691192343) (lf 1080976068271849548) (lf 3691192343) (lf 3691192343)) (node (lf 59928551710733) (lf 107759387836428) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980599019) (lf 8560280157574954451026) (lf 16980599019) (lf 16980599019)) (lf 927831143905607708)) (node (node (lf 352291) (lf 7248535588) (lf 352291) (lf 352291)) (node (lf 51133398278219) (lf 9003056024455457079316) (lf 51133398278219) (lf 51133398278219)) (lf 3490065) (lf 13087211592))) (node (node (node (lf 1204363) (lf 810733698323546136) (lf 1204363) (lf 1204363)) (node (lf 135801968418983) (lf 101164196855816) (lf 135801968418983) (lf 135801968418983)) (node (lf 134155989721284) (lf 114361155076138) (lf 134155989721284) (lf 134155989721284)) (lf 3391835)) (node (node (lf 1140973575) (lf 8855355988668131672116) (lf 1140973575) (lf 1140973575)) (node (lf 15369609413) (lf 1098992667415445512) (lf 15369609413) (lf 15369609413)) (node (lf 16175194321) (lf 1099005864776204392) (lf 16175194321) (lf 16175194321)) (lf 878300893047848976)) (node (node (lf 10537361547) (lf 74771018842120) (lf 10537361547) (lf 10537361547)) (node (lf 131405666967755) (lf 127550597431308) (lf 131405666967755) (lf 131405666967755)) (lf 1056879) (lf 878307492130979886)) (node (node (lf 1035923583015338118) (lf 127556168122472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51133398229021) (lf 882803388063301668) (lf 51133398229021) (lf 51133398229021)) (lf 3359007) (lf 1080977171206242382))) (node (node (node (lf 4630814725) (lf 8053653528) (lf 4630814725) (lf 4630814725)) (node (lf 16845856947) (lf 882780298319052808) (lf 16845856947) (lf 16845856947)) (node (lf 66528037642343) (lf 1044950569250865194) (lf 66528037642343) (lf 66528037642343)) (lf 3260781)) (node (node (lf 1224996691971784716) (lf 105561169920064) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1035941177349128326) (lf 91262015537164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846315731) (lf 1098992671441977412) (lf 16846315731) (lf 16846315731)) (lf 89619862323216)) (node (node (lf 990879889489084564) (lf 81370235961356) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16174948497) (lf 801722100888190996) (lf 16174948497) (lf 16174948497)) (lf 1153058960071049406) (lf 1135014320561684532)) (node (node (lf 11142328850567594852366) (lf 1098987168514957382) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832738461) (lf 1098986069003108388) (lf 14832738461) (lf 14832738461)) (lf 3359023) (lf 1135039058432458864))) (node (node (node (lf 13355835527) (lf 7527136358968959959068) (lf 13355835527) (lf 13355835527)) (node (lf 2072733) (lf 882806691161735176) (lf 2072733) (lf 2072733)) (node (lf 7315742795) (lf 8117459203021131530290) (lf 7315742795) (lf 7315742795)) (lf 3424633)) (node (node (lf 12013723795) (lf 112158239719496) (lf 12013723795) (lf 12013723795)) (node (lf 99740291179273090748661770) (lf 12348375052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 1044943972449714246) (lf 8121147479) (lf 8121147479)) (lf 10939449368)) (node (node (lf 1564827) (lf 990873288258060308) (lf 1564827) (lf 1564827)) (node (lf 16443482323) (lf 936856484565254164) (lf 16443482323) (lf 16443482323)) (lf 3227907) (lf 1080969474624847936)) (node (node (lf 32439284441139) (lf 134148204101727) (lf 32439284441139) (lf 32439284441139)) (node (lf 876647) (lf 1044956066809085988) (lf 876647) (lf 876647)) (lf 3547567) (lf 1134986279256260624)))) (node (node (node (node (lf 155659) (lf 1080943082922901520) (lf 155659) (lf 155659)) (node (lf 12148170901) (lf 7231790284410349322248) (lf 12148170901) (lf 12148170901)) (node (lf 7852597349) (lf 8560172046994641551398) (lf 7852597349) (lf 7852597349)) (lf 3457359)) (node (node (lf 5033271307) (lf 864790089333997620) (lf 5033271307) (lf 5033271307)) (node (lf 581699) (lf 8560181037701221892104) (lf 581699) (lf 581699)) (node (lf 16175194287) (lf 114362766786634) (lf 16175194287) (lf 16175194287)) (lf 3539327)) (node (node (lf 12282159239) (lf 9298239989218691383372) (lf 12282159239) (lf 12282159239)) (node (lf 59929625468941) (lf 990902974870536204) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846119099) (lf 9003056058540317540434) (lf 16846119099) (lf 16846119099)) (lf 981891931620196380)) (node (node (lf 10773348927598900822020) (lf 1098969576328912934) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121510733439179) (lf 909818389160312868) (lf 121510733439179) (lf 121510733439179)) (lf 3277077) (lf 927853686511222860))) (node (node (node (lf 1597587) (lf 95662343831576) (lf 1597587) (lf 1597587)) (node (lf 9076653868811560468630) (lf 114358336389128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449927719) (lf 13960151082) (lf 7449927719) (lf 7449927719)) (lf 3277149)) (node (node (lf 5301985295) (lf 981883682867068980) (lf 5301985295) (lf 5301985295)) (node (lf 1630279) (lf 8560280116893024223240) (lf 1630279) (lf 1630279)) (node (lf 1153054011731804368) (lf 8117459212916736180292) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 89619861930000)) (node (node (lf 14698111115) (lf 860285394489851912) (lf 14698111115) (lf 14698111115)) (node (lf 1071971074416656582) (lf 101165002162196) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 974959) (lf 927837191689322542)) (node (node (lf 7046750245) (lf 945863686705791044) (lf 7046750245) (lf 7046750245)) (node (lf 1567303803656044572) (lf 1098976173398310948) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3178789) (lf 119859854393430))) (node (node (node (lf 1105927) (lf 981896874993221656) (lf 1105927) (lf 1105927)) (node (lf 12953542813) (lf 945830694041763848) (lf 12953542813) (lf 12953542813)) (node (lf 66528037642313) (lf 891813893235064882) (lf 66528037642313) (lf 66528037642313)) (lf 3408241)) (node (node (lf 14026940559) (lf 8855355995265201438784) (lf 14026940559) (lf 14026940559)) (node (lf 40136939708425) (lf 13958938636) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007157) (lf 1044942872938086468) (lf 2007157) (lf 2007157)) (lf 107212852920344)) (node (node (lf 221207) (lf 13959421964) (lf 221207) (lf 221207)) (node (lf 50033618214931) (lf 1098959680723828756) (lf 50033618214931) (lf 50033618214931)) (lf 8658067521) (lf 981891933633462330)) (node (node (lf 16040452239) (lf 1098989367538212938) (lf 16040452239) (lf 16040452239)) (node (lf 778331) (lf 990902974870536228) (lf 778331) (lf 778331)) (lf 3309875) (lf 702640708586242064))) (node (node (node (lf 1122313) (lf 1080949679992668188) (lf 1122313) (lf 1122313)) (node (lf 516151) (lf 945857085945036808) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 114361155551282) (lf 16040943819) (lf 16040943819)) (lf 3539321)) (node (node (lf 14161436819) (lf 113257751363656) (lf 14161436819) (lf 14161436819)) (node (lf 129207314800843) (lf 107764488110092) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781943) (lf 8560280153176907939914) (lf 16577781943) (lf 16577781943)) (lf 131954482479128)) (node (node (lf 1318945) (lf 105015306240036) (lf 1318945) (lf 1318945)) (node (lf 2007261) (lf 8560181044298291658772) (lf 2007261) (lf 2007261)) (lf 3326211) (lf 1135012670153392192)) (node (node (lf 63225878437907) (lf 801715503818178568) (lf 63225878437907) (lf 63225878437907)) (node (lf 1925349) (lf 1099005860212703268) (lf 1925349) (lf 1925349)) (lf 3293509) (lf 7526974222785304559632)))) (node (node (node (node (lf 1138821) (lf 918813494592765968) (lf 1138821) (lf 1138821)) (node (lf 1499191) (lf 7748299118475156291592) (lf 1499191) (lf 1499191)) (node (lf 7315693637) (lf 1044949473900167206) (lf 7315693637) (lf 7315693637)) (lf 3227987)) (node (node (lf 111061010333835) (lf 8855301945472603127860) (lf 111061010333835) (lf 111061010333835)) (node (lf 1630403) (lf 8117477194329896861704) (lf 1630403) (lf 1630403)) (node (lf 8855513644349823500462) (lf 127557308973160) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 79167186206736)) (node (node (lf 1261025489527685140) (lf 1135020364117229646) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 120960239378634) (lf 120960238452748) (lf 120960239378634) (lf 120960239378634)) (lf 14020102025499227619436) (lf 107212853674012)) (node (node (lf 6912598055) (lf 13959421994) (lf 6912598055) (lf 6912598055)) (node (lf 138003407790235) (lf 1098969576328445988) (lf 138003407790235) (lf 138003407790235)) (lf 3408153) (lf 112161125761100))) (node (node (node (lf 1409359877) (lf 98964099989528) (lf 1409359877) (lf 1409359877)) (node (lf 12416630964) (lf 1098953083654012936) (lf 12416630964) (lf 12416630964)) (node (lf 15638257863) (lf 891820483057057834) (lf 15638257863) (lf 15638257863)) (lf 3162467)) (node (node (lf 11745222791) (lf 864791188845625398) (lf 11745222791) (lf 11745222791)) (node (lf 56630687883271) (lf 9003056017858387312648) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986896979) (lf 936859786321412164) (lf 7986896979) (lf 7986896979)) (lf 927831143100301328)) (node (node (lf 15944730714125) (lf 909832137216704520) (lf 15944730714125) (lf 15944730714125)) (node (lf 1071970524325265550) (lf 945837291111481364) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2105591) (lf 1080959579020197934)) (node (node (lf 162734700544036) (lf 1044942872669577284) (lf 162734700544036) (lf 162734700544036)) (node (lf 16980353243) (lf 120958627840036) (lf 16980353243) (lf 16980353243)) (lf 3309861) (lf 13087211606))) (node (node (node (lf 4764852231) (lf 113255469662232) (lf 4764852231) (lf 4764852231)) (node (lf 2072763) (lf 1098953083654062088) (lf 2072763) (lf 2072763)) (node (lf 131957033582820) (lf 101167016017970) (lf 131957033582820) (lf 131957033582820)) (lf 3506545)) (node (node (lf 936836693155233928) (lf 9298086860234290741312) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1477237857281687560) (lf 7248052236) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13724918087124272316468) (lf 8117477228414757322822) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 107214866432024)) (node (node (lf 778255) (lf 7248535564) (lf 778255) (lf 778255)) (node (lf 12470512451469747699730) (lf 8117369114535909539860) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 17249050865) (lf 918839888039215168)) (node (node (lf 1974447) (lf 134154378182719) (lf 1974447) (lf 1974447)) (node (lf 2105565) (lf 115462680231972) (lf 2105565) (lf 2105565)) (lf 3391803) (lf 864770297587499024))) (node (node (node (lf 1677860873) (lf 918820093944234012) (lf 1677860873) (lf 1677860873)) (node (lf 1564855) (lf 1098979473275912200) (lf 1564855) (lf 1564855)) (node (lf 68727060930661) (lf 9003001997752602951730) (lf 68727060930661) (lf 68727060930661)) (lf 3391869)) (node (node (lf 10182836929063844724740) (lf 131949449314376) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8634058123378647646346) (lf 127555697704972) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1693423836756623464) (lf 990907380701823058) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 138551552344088)) (node (node (lf 2214797329) (lf 108864469516324) (lf 2214797329) (lf 2214797329)) (node (lf 2007189) (lf 990906277163663380) (lf 2007189) (lf 2007189)) (lf 3244301) (lf 113260637044808)) (node (node (lf 8929061901273753084066) (lf 909801896485683208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1925351) (lf 1044926379994726438) (lf 1925351) (lf 1925351)) (lf 3260743) (lf 7084360451406527102992)))) (node (node (node (node (lf 1138823) (lf 1080943082923016208) (lf 1138823) (lf 1138823)) (node (lf 101717107859607) (lf 9002677715489687502856) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778560549) (lf 1044926380263669798) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 9887797105876965343236) (lf 927840484519903284) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 55530505183301) (lf 945870280084570120) (lf 55530505183301) (lf 55530505183301)) (node (lf 1657395039200723052) (lf 1044956072177893468) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 734172510832263184)) (node (node (lf 1269787) (lf 131949449314390) (lf 1269787) (lf 1269787)) (node (lf 12322920488879339946054) (lf 990907372917112844) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 17249050869) (lf 878300895061114926)) (node (node (lf 88859811120685952352403462) (lf 990889780932476978) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1126020867820175514) (lf 13958987812) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3391773) (lf 113260637110350))) (node (node (node (lf 2483134469) (lf 1135012667535654936) (lf 2483134469) (lf 2483134469)) (node (lf 32439015923739) (lf 8117315064743311228936) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781959) (lf 114362765885482) (lf 16577781959) (lf 16577781959)) (lf 3309923)) (node (node (lf 1187857) (lf 918839882200711232) (lf 1187857) (lf 1187857)) (node (lf 98531217821732469624815622) (lf 101165002031116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846332147) (lf 945870284111102020) (lf 16846332147) (lf 16846332147)) (lf 981874338628845584)) (node (node (lf 10478164982626875818004) (lf 1044940126038065160) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16174948559) (lf 7231871355800711905300) (lf 16174948559) (lf 16174948559)) (lf 2056431) (lf 1135014320159031342)) (node (node (lf 10994736881380117200906) (lf 1098986069003329604) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1810637) (lf 909834881834975268) (lf 1810637) (lf 1810637)) (lf 3162411) (lf 119859854639194))) (node (node (node (lf 10134560903) (lf 7084360458003596869660) (lf 10134560903) (lf 10134560903)) (node (lf 1581213) (lf 8117369107938839773192) (lf 1581213) (lf 1581213)) (node (lf 16108036326) (lf 7748515314347014651954) (lf 16108036326) (lf 16108036326)) (lf 3309941)) (node (node (lf 5570207763) (lf 927853678659469384) (lf 5570207763) (lf 5570207763)) (node (lf 58829979623499) (lf 882796790993436684) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980549813) (lf 1098992671576195142) (lf 16980549813) (lf 16980549813)) (lf 13086818328)) (node (node (lf 1319055) (lf 882786897200971796) (lf 1319055) (lf 1319055)) (node (lf 1728709) (lf 1044936278552674324) (lf 1728709) (lf 1728709)) (lf 3162371) (lf 105564055715904)) (node (node (lf 1974417) (lf 120953527591004) (lf 1974417) (lf 1974417)) (node (lf 1712289) (lf 134154378182692) (lf 1712289) (lf 1712289)) (lf 3440961) (lf 79170608758800))) (node (node (node (lf 79174032212100) (lf 1080949680529866780) (lf 79174032212100) (lf 79174032212100)) (node (lf 175930450911294) (lf 8117450172732132589576) (lf 175930450911294) (lf 175930450911294)) (node (lf 13429788191944845590604) (lf 114362364133444) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3506557)) (node (node (lf 12147990677) (lf 8855365009061525962828) (lf 12147990677) (lf 12147990677)) (node (lf 59928551710789) (lf 909834881834975244) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389615707) (lf 1098999269317050460) (lf 8389615707) (lf 8389615707)) (lf 89620667236380)) (node (node (lf 1319057) (lf 120959097602084) (lf 1319057) (lf 1319057)) (node (lf 1098999269451923604) (lf 8117513229723985657876) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3375377) (lf 131948912115747)) (node (node (lf 1482805) (lf 1044909887320064008) (lf 1482805) (lf 1482805)) (node (lf 1990891) (lf 882806693175001126) (lf 1990891) (lf 1990891)) (lf 3457353) (lf 864770298124697616))))) (node (node (node (node (node (lf 286725) (lf 927820693310603280) (lf 286725) (lf 286725)) (node (lf 12416622771) (lf 666607514460258312) (lf 12416622771) (lf 12416622771)) (node (lf 8929278100447367282850) (lf 1098979475289178150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293515)) (node (node (lf 9664798852) (lf 8855355985369596788782) (lf 9664798852) (lf 9664798852)) (node (lf 2105537) (lf 936857583271591944) (lf 2105537) (lf 2105537)) (node (lf 7449927727) (lf 114362498351174) (lf 7449927727) (lf 7449927727)) (lf 3441023)) (node (node (lf 5838675991) (lf 112158239801420) (lf 5838675991) (lf 5838675991)) (node (lf 59929625468997) (lf 909835981346619404) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980599003) (lf 990907373990936658) (lf 16980599003) (lf 16980599003)) (lf 927848736091652124)) (node (node (lf 417827) (lf 134153237332004) (lf 417827) (lf 417827)) (node (lf 67626072694859) (lf 91262283989028) (lf 67626072694859) (lf 67626072694859)) (lf 3522833) (lf 138549404860488))) (node (node (node (lf 1335435) (lf 864776894657298456) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925158) (lf 882780298319003656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 990889780730806314) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 3154255887) (lf 918833288083767348) (lf 3154255887) (lf 3154255887)) (node (lf 13758931077) (lf 8117513223126915891208) (lf 13758931077) (lf 13758931077)) (node (lf 17248952553) (lf 134152767570028) (lf 17248952553) (lf 17248952553)) (lf 837759150552727568)) (node (node (lf 14698127515) (lf 105012487553032) (lf 14698127515) (lf 14698127515)) (node (lf 114912858300559) (lf 1099005860212703244) (lf 114912858300559) (lf 114912858300559)) (lf 1056863) (lf 95668450951214)) (node (node (lf 1035927981061849222) (lf 134152767570015) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 68725718605853) (lf 114361155076132) (lf 68725718605853) (lf 68725718605853)) (lf 3473695) (lf 113262784872526))) (node (node (node (lf 10000343173) (lf 138546787188760) (lf 10000343173) (lf 10000343173)) (node (lf 16845856923) (lf 891787497708011528) (lf 16845856923) (lf 16845856923)) (node (lf 8121032807) (lf 127550597431338) (lf 8121032807) (lf 8121032807)) (lf 3309933)) (node (node (lf 1224996691971784712) (lf 1135012667535720512) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 126457193447558) (lf 12348325900) (lf 126457193447558) (lf 126457193447558)) (node (lf 16846315699) (lf 8560235113882099269700) (lf 16846315699) (lf 16846315699)) (lf 107212048367632)) (node (node (lf 270359) (lf 6375637004) (lf 270359) (lf 270359)) (node (lf 1080978823360118928) (lf 101165002211348) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2105473) (lf 864793393975787578)) (node (node (lf 11142328850567594819598) (lf 945866978798223434) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353181) (lf 114362497417252) (lf 16980353181) (lf 16980353181)) (lf 3506479) (lf 1135039060579942512))) (node (node (node (lf 11208417415) (lf 9298023790048298139676) (lf 11208417415) (lf 11208417415)) (node (lf 1135012671697354908) (lf 891813890416492552) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7315742763) (lf 8117477217419641045042) (lf 7315742763) (lf 7315742763)) (lf 3449251)) (node (node (lf 14161207443) (lf 1135019264605519944) (lf 14161207443) (lf 14161207443)) (node (lf 99740291233316286277107722) (lf 127550328487948) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121147447) (lf 9003056051943247773766) (lf 8121147447) (lf 8121147447)) (lf 13086933016)) (node (node (lf 1237135) (lf 1044916484390510612) (lf 1237135) (lf 1237135)) (node (lf 16443400389) (lf 8560172037099036901396) (lf 16443400389) (lf 16443400389)) (lf 3285391) (lf 1080971125838446656)) (node (node (lf 63225610018867) (lf 666607512983797768) (lf 63225610018867) (lf 63225610018867)) (node (lf 942187) (lf 120953527566372) (lf 942187) (lf 942187)) (lf 3178821) (lf 6641530507245635469328)))) (node (node (node (node (lf 548883) (lf 79172890853392) (lf 548883) (lf 548883)) (node (lf 16443154611) (lf 7305577260705321746440) (lf 16443154611) (lf 16443154611)) (node (lf 7047258181) (lf 882796793678037030) (lf 7047258181) (lf 7047258181)) (lf 3490127)) (node (node (lf 5033517067) (lf 7527136372163099492404) (lf 5033517067) (lf 5033517067)) (node (lf 614467) (lf 891787500258377736) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 990902981044699210) (lf 16040943823) (lf 16040943823)) (lf 10939293720)) (node (node (lf 100065692762246) (lf 1135019264605880396) (lf 100065692762246) (lf 100065692762246)) (node (lf 114912724082885) (lf 1044946171204288524) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298289549712696230074) (lf 1044956067077619804) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1080953531236483100)) (node (node (lf 1368103) (lf 107764957872170) (lf 1368103) (lf 1368103)) (node (lf 138003542139083) (lf 114360349671460) (lf 138003542139083) (lf 138003542139083)) (lf 3293461) (lf 112163272966220))) (node (node (node (lf 7158066364012550996100) (lf 918829986595848216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105565532897460) (lf 990866690986508296) (lf 105565532897460) (lf 105565532897460)) (node (lf 6912794663) (lf 120958627840042) (lf 6912794663) (lf 6912794663)) (lf 3342685)) (node (node (lf 11745239183) (lf 1080962874669400116) (lf 11745239183) (lf 11745239183)) (node (lf 47834058006599) (lf 990866692060708872) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990771) (lf 8560181070686570725444) (lf 1990771) (lf 1990771)) (lf 107212047974416)) (node (node (lf 14698373275) (lf 882810539452432392) (lf 14698373275) (lf 14698373275)) (node (lf 936862535504150670) (lf 882786895388770324) (lf 936862535504150670) (lf 936862535504150670)) (lf 909407) (lf 927848737299611694)) (node (node (lf 7046750217) (lf 945863680263340100) (lf 7046750217) (lf 7046750217)) (node (lf 1567320846287601692) (lf 107764488110116) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3195173) (lf 131952334995542))) (node (node (node (lf 1543577607) (lf 1080976068271767576) (lf 1543577607) (lf 1543577607)) (node (lf 1532085) (lf 990866690986557448) (lf 1532085) (lf 1532085)) (node (lf 8121098345) (lf 114361558777906) (lf 8121098345) (lf 8121098345)) (lf 3441009)) (node (node (lf 10805715081) (lf 918839885153534016) (lf 10805715081) (lf 10805715081)) (node (lf 57729259986953) (lf 115454224138252) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727597867123) (lf 9003056050843736145988) (lf 68727597867123) (lf 68727597867123)) (lf 95668450738200)) (node (node (lf 221199) (lf 115455096930316) (lf 221199) (lf 221199)) (node (lf 63227757748243) (lf 828760197903564820) (lf 63227757748243) (lf 63227757748243)) (lf 8658034801) (lf 102265521111098)) (node (node (lf 1071961176664227982) (lf 115462680338514) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778327) (lf 1044946171204288548) (lf 778327) (lf 778327)) (lf 3326259) (lf 783705503086870544))) (node (node (node (lf 1140924423) (lf 85769960620060) (lf 1140924423) (lf 1140924423)) (node (lf 516143) (lf 990893082218823688) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 1098992670234017842) (lf 16846250187) (lf 16846250187)) (lf 3187075)) (node (node (lf 1220629) (lf 131948912230472) (lf 1220629) (lf 1220629)) (node (lf 8634058124478226456770) (lf 111063023042572) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13872528070710259515496) (lf 990902975944425546) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 10939727896)) (node (node (lf 2214830105) (lf 12819300388) (lf 2214830105) (lf 2214830105)) (node (lf 1810581) (lf 8560199058696801173524) (lf 1810581) (lf 1810581)) (lf 3408135) (lf 1135014321366990912)) (node (node (lf 92487031301390908245950482) (lf 101164196659208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990885) (lf 134148204101668) (lf 1990885) (lf 1990885)) (lf 3342661) (lf 8855139796094808195088)))) (node (node (node (node (lf 1204357) (lf 918813496874467344) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578646) (lf 8117233999950018412552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315693605) (lf 114360350244902) (lf 7315693605) (lf 7315693605)) (lf 3277139)) (node (node (lf 42333143932939) (lf 864790092555223092) (lf 42333143932939) (lf 42333143932939)) (node (lf 1663171) (lf 8560199052099731406856) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 13960151148) (lf 1974385) (lf 1974385)) (lf 89619861536784)) (node (node (lf 1261021641035644936) (lf 1080977168320561230) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 120960038027460) (lf 127557308317708) (lf 120960038027460) (lf 120960038027460)) (lf 14020102025499227619420) (lf 1134996726765027356)) (node (node (lf 3691307015) (lf 120952655151146) (lf 3691307015) (lf 3691307015)) (node (lf 1126020867820241098) (lf 97859890659364) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3424537) (lf 112163273244748))) (node (node (node (lf 2483101701) (lf 105557948629016) (lf 2483101701) (lf 2483101701)) (node (lf 12886417590) (lf 747672307753074696) (lf 12886417590) (lf 12886417590)) (node (lf 15638257831) (lf 114362363183146) (lf 15638257831) (lf 15638257831)) (lf 3195235)) (node (node (lf 13892706439) (lf 981886979388538938) (lf 13892706439) (lf 13892706439)) (node (lf 98531217821735768226848834) (lf 1098953083654602760) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986896947) (lf 8117477227315245695044) (lf 7986896947) (lf 7986896947)) (lf 927848735286345744)) (node (node (lf 18143888187405) (lf 945860934235734024) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027448525) (lf 990873288056274964) (lf 14027448525) (lf 14027448525)) (lf 2105583) (lf 95668451344430)) (node (node (lf 162734700544008) (lf 107764958199876) (lf 162734700544008) (lf 162734700544008)) (node (lf 14832853149) (lf 127555697704996) (lf 14832853149) (lf 14832853149)) (lf 3326245) (lf 138551552344150))) (node (node (node (lf 4765048839) (lf 113257751363608) (lf 4765048839) (lf 4765048839)) (node (lf 1581237) (lf 828760197098258440) (lf 1581237) (lf 1581237)) (node (lf 131957033582820) (lf 7305793456577180106802) (lf 131957033582820) (lf 131957033582820)) (lf 3539313)) (node (node (lf 1204243) (lf 1080969471202082880) (lf 1204243) (lf 1204243)) (node (lf 1477237857281671176) (lf 134148203511820) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13724936101522781798452) (lf 8560199086184591867974) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 105564055535640)) (node (node (lf 86441664369572614215221262) (lf 134148203995148) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12470512453668770955282) (lf 8560090972305744085012) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2105597) (lf 918841539252813888)) (node (node (lf 16174817455) (lf 134154378182751) (lf 16174817455) (lf 16174817455)) (node (lf 17248788689) (lf 120960238452772) (lf 17248788689) (lf 17248788689)) (lf 3350935) (lf 79169669234704))) (node (node (node (lf 40133852274697) (lf 981870486714236956) (lf 40133852274697) (lf 40133852274697)) (node (lf 1564847) (lf 7305793433487435923464) (lf 1564847) (lf 1564847)) (node (lf 68727060930637) (lf 9003056040948131495986) (lf 68727060930637) (lf 68727060930637)) (lf 3416479)) (node (node (lf 10182836931262867980292) (lf 1135039055815114824) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8634058124478159274122) (lf 12348915724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693423836756607080) (lf 1098993771758911570) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 783715955829489692)) (node (node (lf 4362346521) (lf 111063492804644) (lf 4362346521) (lf 4362346521)) (node (lf 16443482309) (lf 1044949472692207636) (lf 16443482309) (lf 16443482309)) (lf 3260685) (lf 113262784528456)) (node (node (lf 8929043885775664726162) (lf 114358336192520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990887) (lf 7231925408891845099558) (lf 1990887) (lf 1990887)) (lf 3293511) (lf 810727102596153360)))) (node (node (node (node (lf 1204359) (lf 79172890968080) (lf 1204359) (lf 1204359)) (node (lf 135802102669479) (lf 747672307484622856) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443580645) (lf 9003056034351061729318) (lf 16443580645) (lf 16443580645)) (lf 3424599)) (node (node (lf 9887797112474035109892) (lf 981883680853655604) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 97926681079912863791333380) (lf 990906276358357000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1657395039200723048) (lf 120958627971164) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 878287698908119056)) (node (node (lf 3959660571) (lf 1135039055815180400) (lf 3959660571) (lf 3959660571)) (node (lf 12322920488879339945998) (lf 1044950569250865164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16980549853) (lf 819750800632234030)) (node (node (lf 127005875364007) (lf 1044940128856637490) (lf 127005875364007) (lf 127005875364007)) (node (lf 1126020317460381850) (lf 127550328487972) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3473693) (lf 113262784593998))) (node (node (node (lf 4630618117) (lf 112155286896664) (lf 4630618117) (lf 4630618117)) (node (lf 11585104751532957909018) (lf 747672312182259720) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577781927) (lf 1044946171204288554) (lf 16577781927) (lf 16577781927)) (lf 3342691)) (node (node (lf 9346855575561) (lf 927847081589669952) (lf 9346855575561) (lf 9346855575561)) (node (lf 98531217821735768159698950) (lf 882786895388639244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443662515) (lf 990906280384888900) (lf 16443662515) (lf 16443662515)) (lf 981891930814890000)) (node (node (lf 10478164982626875817996) (lf 105012488142856) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14027448465) (lf 936839991890591764) (lf 14027448465) (lf 14027448465)) (lf 2056383) (lf 107214463893556)) (node (node (lf 1433647) (lf 1044943978019749958) (lf 1433647) (lf 1433647)) (node (lf 2072797) (lf 114362363183140) (lf 2072797) (lf 2072797)) (lf 3244331) (lf 1135026965952036954))) (node (node (node (lf 11208302727) (lf 810733699665920028) (lf 11208302727) (lf 11208302727)) (node (lf 2072769) (lf 8560090965708674318344) (lf 2072769) (lf 2072769)) (node (lf 16108036324) (lf 8117450195821876772914) (lf 16108036324) (lf 16108036324)) (lf 3342709)) (node (node (lf 5570256915) (lf 112155958018120) (lf 5570256915) (lf 5570256915)) (node (lf 50032947060747) (lf 114360349671436) (lf 50032947060747) (lf 50032947060747)) (node (lf 1135041812513980596) (lf 8560235114981610897478) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 112161125400600)) (node (node (lf 1564833) (lf 891794096455729172) (lf 1564833) (lf 1564833)) (node (lf 2007251) (lf 101165002752020) (lf 2007251) (lf 2007251)) (lf 3187075) (lf 107215269314624)) (node (node (lf 16174817425) (lf 127556167499880) (lf 16174817425) (lf 16174817425)) (node (lf 140752254009504) (lf 990907372917112868) (lf 140752254009504) (lf 140752254009504)) (lf 3473729) (lf 981863889643962384))) (node (node (node (lf 79174032212100) (lf 810743595270570030) (lf 79174032212100) (lf 79174032212100)) (node (lf 1441222253865320480) (lf 8560172030501967134728) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13429788193594314358860) (lf 990899682509815876) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3539325)) (node (node (lf 810733704834072708) (lf 927853681478058060) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 42336231399437) (lf 114362363183116) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389615675) (lf 127557308350568) (lf 8389615675) (lf 8389615675)) (lf 107212853280796)) (node (node (lf 1581217) (lf 120952655151140) (lf 1581217) (lf 1581217)) (node (lf 12618104422856248672278) (lf 8560235087493820203028) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3408145) (lf 131952334995528)) (node (node (lf 29140480991253) (lf 74774038544392) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925315) (lf 114361558679590) (lf 1925315) (lf 1925315)) (lf 3539273) (lf 7527136352371890192400))))))
set_option maxRecDepth 524288 in
private def p18560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x127a2cfc5830b3d359e30b85ea9abb28bc1e98a2c9a9b03dc006809e9a930f045da4d3f8bda169a69ac5c30b5134be02d805d02d534562b485a699f7055c31e4b15818a1274586c5870cad1a3624584ac8d1702a4063468981da13240fc4687830a35fa342c29716191a0e1458d3e814300ec05046778826352233ac4131a9919be67d8b148ccf0c146bc4661861635da13fc26904fd194e0c08d2e85470a2c1514633851635722c8c0430b2118c62358d668be70a342f94627808234d20e2c26f038906f60c281bc837706140dd45e582f2345215bc28d056d0af614682bc833b060c0ce41c784de071a172c28f05c906360c0818c83e3061c0f8427d84d209f213dc26904f50a7e145829e86ab0a441aa42b9851a0ae215dc28d05750afe14682be86a30a441a8435385220d4a1c5c3cd07150c7e1e8831e8ae317942b845e38bca178a2cdc5e50b35161e2f2858682af18cc0ab45a18c661682307c6330c1d175e31986268b0b18cc2c245998c661662008c5d7002116de2eb85b68af7175c2bd45cf8bae173a2b4c6310ad115e631885788c3318c430c456d8ca615b2328c6530ca11836329860c8bfb194c2fe461f8cce187a2fdc6670bf5196e33b86748c4b19dc31245d58cee175231cc6830c7115be341856e8c3b1a0c30e460b8d06182a2e9c6830ba5174634185d08c97192c32d462d8c9618b2315c6610c55180e33086028aeb19842ba45ab8cde16aa2aec66f0ab9184e33786128a631a2429846818d1a14c231fc6850a6118f634585308c771a1c29846398d0214c21f4c63b07d118de31c83e88c6b18dc1f445ab8c6a0fa22d4c63f07d1169e31e83e882af16a40ab45a58b4e055a2b8c5ab02ad15be2d2815680b315bc02c456d8ae20162008c56d002115a62b480108acb159400845618ac200422aec55d002136361918318847f09ac11f424184d609021c4c3cd07110dfe1e7837e87030f3c1c0431d87a20c72190c3d106410b8e14782e285cf0a3c17342e1851e0b821abc29106ad171622085c49aeb11ac6ba4d39851634e26c5c4171a8d355e1358d56839f09dc0e742ab85260aaa17bc29705ed0bc614b82f085df0a5c177422784ea089a115c275045508b613a822c849309cc12441a78312069a0d1c189034506a60c481a883e7062c0f941f7831607da1acc29906b106860c481a0858f0a54163422984ea08a20fdc18b03f507d60c581f483f3062c0fc42c5852a0b12160c29505810b0e14a82c285e70a5c17942f5852e0bd2092c297024902d614a80b48b2f199c2cb4d8980860a8232cc3f709bd17260f785c90cde196426a45bb8cce16ea311c6330c450b262c7865c816b01ac22082c8816702d4059802e85430a2c15045a38bca168a6c3c43708b5199633386649b0b10dc22b4d838a6a14ec2904d81908a01d44074d7f88ce022c1f481bb0c7e170e2eb85c29647007c03e443f887e10ec2a241ef830e07ba588c189086e068a582c54909a6145a580c185011606f257ecafd160a2c0417e8b22960b2bf458882fb16092c461808afc961b0bd417b832506312bf65888b0d060e2bf26becd210ae535ee2a585169af30c0c17f8cca9aef00fc1514d75830a023c0de42a3882a0a8a2afc30b082a119c1458185011600fc2af45ed8c6217b2697c0dd0082081469a8d2f01e9163e318858e9aa7129c25185448b230a2c18481391a72354c2f785d70b2135ce183830913fd143e1fa83f70a1d31ee2208c7a9ae314fc29e853b033e08b40b381ce9adf156c6b6c34307bd09fe2a6827e9ad7105c23381850116351c0dd8d699a4216b26b3c08f0375359633785c89ac702c406a4cd19ac6106c20b8cd09ac72f0c2098bc4842f09b410b4d5d80720a7a2e2c21918f505a634185c482bf057c0b480d48b3b19dc2ce4ce98a0a140c20341a58312069263dc18918f532d658c8cc31aba32d258ccce905fe0bf458c4ce999d20c2c5854d6183562f6a6afc14f0189357618282fd15fd356e242849e9a5302e46944d5994f62a8c18589f699f733ec6618309163133ee183830d15fd2c5658a8cfb061632fa6abc501024608fa6aac2730a1a15126a9c20301b603da6a8c6430b61353e30e86830b253536289830d08f9352e2f885e69a93144c26b4d47830200f40c64d4588ca11e26a1c28b0545350623384789a7f0a7c23e8d3d8bd2190e33086428b7b190423c45678ace196c26b455f837a16f42af85e7054534ee22884788c03180433785e69a73106402182a29a6f037407b4d35883608140c64d33852212c406e83569a6303dc697c5b30b1b192c2c64d2d8c0219bc2b940a182720c34050447f820e139408c84f508f71664319866a810f141c1cd4085810e004c04243e388fe0f8c23d4d2b88ca0c0423e4d2989260cc2693c493066917de31885f69a37346c2de4d258cde18022f8c55f0be1348e23384651735348633785bc9a3f0a0c11c46178ace185a2f9c4290575158e2b185f29a3b180c33086149a3719bc32046718a96127a2dcc6710b71181e25484588ad715ac3034d199592108456945cb8b9616fe33085be8b07194c2c14d17821a042c0174d15814e031a63dc06b034d0a061348280824b049409382f495732ae4648830b18f52ae618282ff1905279e68a89e7006600dc55c49e79a2a280c01e89e69a2b00d401d804113d1) (ReplayFast.packedGroup 6 0x272703c4bf03e93816045809e9c07119c5804e018aea16c215ec2cf0852014c15e465f883612cc26a865f1bff16dc0c64dfd84ea09dc02f81a09bf709ac27f86389bf3154c44bc179112d130e26384c29bef13fc28c4df596b232641028bb29be715640be834507bd37c627284ee9bdf113424d4db5815a36d2286c12f0a1a0e6a6f6c11f09fe08fa2adc17f0ab537ae276822c9bd3041c272837e9bcf13942784cb795fa199c65b830b19dd039e07580e702d537960bb827e9bc7124c05c83329bc317542ed4db182e2152c04c8db088bb11741f5845e818305c42c285a10181160e2c180c49bbf01dc08c4ddd89fa14626edc0e303e537661ac837c9baf0a6414b83989bab007c07f459585d2375209dc5950275156e2ad83de9bab14cc29b839d02c60cc22cfc0c70b3e04f26e9c051085634522b5c321063e10a42b582e69ba302746e7c57b0bdd37362b485c09b5b05ec6d64dcb8b2e17741404dc982fe156c326488b8aae222a6e3caa1145a06b451d43c582f60f146d64dc5850204fc2d085e09b8702a40624dc187920c62150cd5f054136c623b8db0878f155c1e34dbf8b0e17fa2c1c5830b4935de22880791aed36f623e8dbb8af619226dcc2db0c160c7a6dbc2db1b6b122418f44c3898615120e2c489038915ae2b585a69b6700fc04f4db1814e121458a4daf823e04fa120c11f09fe09026d6c55907bd36ae2a68da7850214646d1c65b0bb5368603b80c68cff154c33f4d938aae0f0c6944d918b2e16026b6c14f112d357e2db85ee9abb05a42be45018a020b6c1c548b18502366408c48a99a2e08aa451c50d073d225e14082d501892206242867f9b520c7424e446388ee152c1d4812109fa0b6c28c84630715168e2d1867e8ff301e4345459d80be0692060cd5f027d028e05180c10b3a225c45488b10ff2220445148b1912e1564454817d111522a61a2833d0ff2228c454807902f222be05480c7114f160c2ef827a91170efc1ef459d84be0306458859d0182028c45181dd0ff2220603c8239010a29aa431c4370349167645880c1014615640bf83df07823572060c0a3068a0cf43fc88a3115201e405480c1112e15342bfc1791b3d03060518341114e0d143fc88a3067a22a405480c104ba218a250c1070231030603c83a902e20264060857f0b0616742ef813f023e222c125827f112d0f1e0bd83c707bd0b4e241831e837301e406340a3894206e42a388af0ab6225c05183c51146114416988810ff205e403c82810bba17ec16b829b0631220645184511102195c2f1827c915b110416342d386860cdc3fc88a902f201e46d040a3915e06e42ad8897094214dc2a3886302e636a42ee85e10bbe17ec2c28651077a35b43fc88a308a201e4456849f018e120c051831911520a6c19982ad05a535b643188971b52177c32888a308a222066ad81d311012c3609083a7115713f41c5483583622a8a250c8af0372229c2ab855b112e22c423b88a308a2126c32b85e3106a3692231c5d70cf906e64558265115e22ac4318b0d112e36a42ef86510bc216142a981730a22128417c81b9078634a43fc88a308a201e424f849b0192118c6a4c4171b16354423e4d2982fa35b2586c25f1157128445583c51b463522456c3430ff205c403c8d929157218c45784a11162152c45588971b5217842ef85d70ca2228c2288d5b093e2204295848311520cdc69482d905d222b409083a7071522ae58688b08c9b0ef41ef44a1837219346d388af1146114412f889702e6154c6d485e10bb2177c2c285d30ca2126c6ad849f110214ac12a888b023e09046b581d311561fe224dc4a10a4a126a326c8a7114622bc22888b108ee152c250864d0cb6195c2f18dab10c605ec2a5825304ba222c44b84ff1b4a14640bc83a10ff236441ef4dab915e22c423b854b0752146427f888b1b52092c44b4da982e636926d3c26510c536962a982809b4705ec1ef834306820cdc45187f9115e22a403c81790aa636860548d9f8502031c16ac5850bc106e60dc826505a936462a988a31b22195c2f18281106b05dc41a4d9d8b06031a6cdc41f08b5365e328849e915701e4064431d8bc6195a16ac863037220d46ce83a105aa1fe403a8085063a05fc6cd431d80ea05bc1ef8d930b06177c13d8d9685ab0e840be83df06860d1419f88a3114e22bc454807b08a2120c45582af05aa17e42fd860b0c9e0c74180849a9b3b20d40dc88a300f6367404283bf145d367603d81b902fa0efc1ef80d1145d365e12f88968b2b16742ca4d4984ba225a0dccd49074206e445188b102f60f7c41a807b1b2e021412e8d9b847228926ccc5990bc1365e1a28343067e22bc45388a90a96114424184770932193c45585fb1b29334e16d82af19a5365615782d49a9306e46ca82391a91365612e81b89b27031c06480a9013222a419b88a69b230d1419f88af115235be2288483093d35764588863161b228c0ec87f902e201e40e881db110222bc053854b08a2356c58680c68373347c43188a3116220d40b7807b037235741d083a9114e05fc1ef83371ade0d0445487f9115622bc0548483055e031c190860b0af906e641a886302de22c444b827f0bba16ec41a807b03722894228808503ba22ba6aec8a31aba363e0ec80849abb20d403d8d5c9aff03440424d798912071a6bbc0c7161a)) (q (ReplayFast.packedGroup 6 0x106c11e818d01ba037c2d685b31246248450d8a071a4216ac3258d6b1602135c26a848709fe1524271863f0baa08fa0f8c049009607c411e80e101ba282211ec41b0026005c018804b00920aa422f84b1031a16cc32584d509ae15242d886430302118414885ad0b56184c1fa835706aa0f3427e82c7047a19d4274836b149d13a62748181011635ac2ae826f090e0424055819b056a15b4298423d94a62a3c04582b50ab907c600980170062012c02482a908be11842588929140624945198a21144603742098185011607c411e84af0376162c32185a78cea16961b58a2e8b17037425882910c2a162c31b856506aa34dc08480ab03360ad409b85a4895f0fd423082910b8216fc30c85690c6e0d5415a84ae83e307c42e58e0288bf117c25ac4b50402080c50144b594120814511445f83fa0ff41fa84b1052207e40fb823b08be280c5198a2101ba06140458e03144a170410c8569143e015c257c2c71451117e1fa84610302081420d8a1b140e282c70182190b7e281431b842b08b6286204fc2a7055201240258031002e00540098a1d146a027c54d8ab7095e16b46c5897d03fa07fc55a8a6308be12d41fa845a896b0bcc17a848b08b60fdc21981f9094e3552257c0490096287406e8a35156e027c54d82a7002e00546908613096a07f40ff8a630b4e0bd41c18357095e27822d3c3fd13c112d602480310096287406e8a35156e12d44ef438787ce0d5a04fc049156e0234024804b143a28d41548031002e004c1828387013e12d609c836b15610e1e1828465082e02340c0894112860a442b9857b0af2349432485b512f60b9c23c847d12fa0e141c384970a96120c6bd8ab508b219cc2138639096a169a4f0c1f90476380c52a458d8b1a15da2d2c56d0b49277e6988d8a9383184c2c445cd8c3217324dfc507072d25f6208818d03fe06b45318a75148208644be83f7034d26ce232830512f6267c7118478933f0234182809c92f70234232897a9333081c0fc823b1c06281a4c9c429059e014c15d498b8432069a4c3c1ff14c625f44c1c1ad148125f60fe81f7043229d24bdc30505c925de10c81f692eb0fb41f58323058a25b600e82f28b7300f401b89f08b5f16e42d7496b883a01140c64953926e13c20ccc1ef1aca16b20cbc183032e066468a493f82e6371249dc0e109720d5a49bc5e30cd924d60bb828092671544278866d0bc60a02497c551050124b618382a287df0fdc1f7845a9257350c69e8478916711dc58a463588ce19d22a1c38505cd057e6a88478809b262c0268e2d1bfa057c1a0827704e214e61a181e082bf150c29c827704e2057c25681e08beb17042bc8e04809b262c70c804c8acf17dc2d343658ace17d20fdc46b1a6a35d204bc0970ab90136712804d03f61044207897083f726cc20e8980809b3894026898a83d703842ae41e9820e379c23d811483cf08cc4d0404d809a079c0fe88b303d22604100899e83d307f413a827103d208c44b741e983fa22cc13a8277040224b20f3c1e7136625c46fe81b1125d079e0268e1b03ce12cc0fd81e912ea06c470d89c10c6a119c4c941e983f607ac4c181b103d107ae0fd82cb085212cc0c3828b04ea09dc4958dfd124e014c01c81a1034600741fa896b08ce07ac2d389770bee0d94179492b896606c46fe863508ce24aa0fdce1b137e26044ef8dfd127a0b344a9830b1b16357c31941e783f6079c4cf41fb9266079e139827504ee07ec0d0404d84e609d413b804d03ce24cc49a81fb803e07ec1fb81a2926b09d413b81a0926709d413b896d125b068402f81b1125922ce139827504ee06a60fa81f307ee007c0d441e784e609d44d9898113c2277c4cf828b008a12fc0fa81fd031a16d42f6866112a5013670d827504ee061c02689b3137e26044ef828b1bfa24f41668953061618cc2f385ef0b6e362c0f381a3084e16ac233899886cb0c6c15d41ed81160272026c1ed06ca01346fe892e809b01340f4cdfd127d0136026846712f501360f488b30c6a12e402648b39bfa24d2026c0451c3609d413b81a1034637f4026801d07ea24cc49b85f105ea0b2c2f3838d053e0c1c49d463583d20a2c45981870c6a158c026ce1b04ea09dc0d081a31bfa013400e83f5126624d417982cb063617ca0f4c045051622cc0c382fd08ca07a40f385a70c6e17b43218d3b053d22ce70d827504ee109c21481a900be24ca0f4c2fd008a386c0c685b50bda0a7c1658dfd1265079e139827503d2079c459497b9bfa24aa1b2c1ed1bfa249a0f6c1871c3609d413b81b10342068c4b88975130e260c026801d07ea109c145803905a225ac23381eb12ee0bcc18d85f30be2158c2f386350c6612e41b2897a83d7119c145818704e609d417e808f053e179c2d5855d03da07ac4594365860e0d944be4e259316389413b827507d6068a717c4670b5538b670c898a9c57004c1554e2988d60b92713c3f505e538964c582ab04ea09dc00981a09c470c6c05e8497068d38861ab86190b69387e2b485b49c3b14fc0b2835d06d60e6a70dc27504ee110403581a89c3309d413b8b109a57105c0c68d511a5537fe6a18dff0bdd385e068807e856f10a415b4e1580c20b1a709c08f08d60b9a708c08d013d383e14680530ad1262e4c5827504e208da706c0ed099207ea705c4211c1301241554e019c02) (ReplayFast.packedGroup 6 0x391e00980150175090e074824303e538ce27282af1c660e02124c18b0ec209243a34e45878237ca721c3bf1be5168e27e83a70242168a720cd4709e538fe1d0837c9bfb10c422c449582e60a021fec3f707fa125208ac0f1022907ee08384e502ee154413f8dfd0bba187c33281fa822b05bc14085dd0bc2165c2d081148b4704f42d18b049c7b0d2430f8de89c37379426989529a530d246f444918312062c11341159c360452174c49105d1148e1de8d2889ef05dc078892489e713dc29184f29c6b139427a4cd7950a335c1688ca8990f325464382cb18f9286e50d8e351c7a2fb26d3ca1f17ba2ccc1018ba68237046c6d34e3d840608145d54a5394a62f626a7cd4f0231293e5278cc494a7294c5df4e3b820e38e209dc0f1027538e61578e3789ca0e0271aca1b167104ee0b7813b022938ce0a883209c6301146a14cdb99b62a8a23dc47b02312ae655c8af715da0bf45774e1f81b6387a717c42f057d38b617e82a29c4b046423d84f099cb2acc66682cd19c9336e66182cd19b5388e63e8a6b059a321a6c4ccf1164a0bfc666462581d2362225ac6250bb5046e25a8a1d03fe298a08bc11b028e045a70dc14d0279386610289b29bff15446fec1771161373e1018b2a97a32f0c56a82ff17a10eee1dd8520849304bc1244dc580d606926dbc2130471369e25a8a349b2f0a0449b84f49aa314f429b8d509b2b134c6f34a9195222ad41658a829b13090c0fc4d7b8a92134c2784d75802a0074041405d80be01741164d6d975e35b451245f9855e36541c0861d0bf135b61668bb09aaf0abc1c04d5581c607da658c2cf05a232c26a8c3bf0a41351e332864e977b351c5de83051591351e18582fd159534ee5df830b159934d606d898a93bf00f44ef468588da1a12341c4150d0522062a9888092fb103c4be446b807e11aa280c0ad1b6d048e09185009a3b107468e45b9808a16e2698c17304fd198614586608c63061431846278302189a0acc33702b13476022829e936710744d94cab8116119c0dd4b57883e361a58ac4310866151210bc4e7042d0e6e093839a96030fe41f88454956f01a4161416182c2056c0a24a5588da0bda504c06502d5281e52a8a0714120b3c6604a07940e29ea52aca55140e29da52aca091955294e1658bc6949f33741658d009483292c4fb8aa31ad628b250fca1f03fe08146374a1f96f608045a94a1b943631dc1028b56943708040ff8b8494130b441668cd8940f2a841658a8693c301340d689a48dcf130c0fc46e5816205aa2cac17702290ece37286e7080d0e760b9817902ee1f32198c62b0c290ba6247840682b30ecc174859507be05640ae839d0a7a0cc24d9c0451bfd266629b853d0a410b2602082050591262e25981ee92fb0b2c6c4420b841607da4a0c4bf09bd0e1e1098d1e83370e141c3819a927306043138d690c6108c61418230925701242df4929830a102c71749259b960452490c28b0c6a34f433044d589621352456c02501fd19e62f7857b03d9197614182668c7f0a0c0f0459f82e2167a31dcd2512f518666e7829e8bab164c08c45cb8c1e0c7a2e1c0470b7f017c04145a781c607e22d2c4111a8d162e7028dcf054515b627786650c750b2625882c91a6d150e2328301070a0b821acc3fd06b113a625f81f8895f097c11c446b8612350a164c2c909ad071605681c488c312c468a445f878a0a02213c55304f90f166cb85de845f0864117435580c20b0a192c3a9013205c42a58d6d1b890ad627281070aa20a042ee85970c3e199408c81fb87020b3c27a41e38a9a13f46d34109882a24aa06fc3410789027e03588ac80ab01240258017002a0a9c04f84b101be0154501892701ba078c0fe84b506d607ec0fc810914560bcc516832507b6130a084c0490096280c1b58a2f027203742588303070a042411ec6150c560eb20fdca2f0692143451082f514560e1423583571a3a066a0f1c0490096280c01881e30b1e34dc09c85a483c7012451984b10cba19dc2d2405581be027c15a81e300aa081420d84b1054e012401880151b16277c2d685b50b6204e469286130af2190c1ab838305ea0dac54a89b3153d015601882b5013e106c0f18205030212c402482910c4e194c2d685b50b66184c2c7864b06ae0d5469b84d709aa0f340838137026a04e42a484fd09ca146433c867d0c3e175c1c0838b011a15a402a815706d624e20f1c2b5013e106c06f84b1054e01240258031002a07ec25a81e283f7012402581fb1415078e0f1818c83f70054025804901be0ad404f82a70552005c00981fa83c716b4309835707060bd4508838503c507ee11e841b09620a441fb845f05ea2844103842707ee06040fc823b03f6281a22fc4b107060d5c30d85c31332286a15ac09f0836060425882a90092012c00b80130522038406e8a091416286c11e83f7084e26642df863708ce281a11ec45b143206b44c58a0483e306b450241e386d6285a06fc0df013d066e04683030a8504260248357070a169202cc5ab011606146908b0100b206ea06fc46109620124025803100260a440f881e301be280c5198a2101ba104c0c2808b095e2c040dd810900b216aa084c0490c82169a02cc2910c2615741ab8355021202ac0cd82b51aae175402c40df83e2078c00980170062012c02482a908be118425882910302))) (q (q (ReplayFast.packedGroup 6 0x24a42588c70812f0c340298ba9012e31c2632c35d1ce231941868e0c98cb38846328053061a0dc41b58c75012e2ea2632c30d18ce0dac6324c679bee0fb417c82ab00260c3418283f5058a0c8c1b58c669d170c8c1624e71861a0dac6344e219bee0fb418682f906d629767048a5c9bef0dac1868df718e30d746384df7869203741b583711bed38361b58c709bf3319c4ba8c64812f0374148803b0302081431389df012e16b26fbc305061a0be46338ba918ea31c417a84b10c4e0e0c71042d585aa030a459c4e51d1505262a588b2819307240d240c3818605240644dcf8a9e17742ef86650ca2373c27a493f8a9a04841d3893e9b9702a46fc4dad8a9637da6aecd5d018d26b64d68b1a8dc31d5c3aa802e8dbf1b8436f802e9a2713946fd86631c6926ee0bb8dca936f0a4c0f341ef81c207ba4d6ccc50616340a4d0ccc1061633fa4a9caf112a631f24cdc415081e1064689498f86162f6a4b8c3fb07e6115a4adc421086a116a4a4c33d1b59079e65a83d30ccd0166026897103ce07f44c78949136e362c6b585ad1aca3aec4dd8059134208444ad80db0322262a02ccebb137625c44a481e703fa26dc6c585ad082e263c233803d009a060c13982751336383473889ad052212c40d580589d77079c10989a083cf09d413881e69ce3035c13982751c1a07cc10689ad01ba256a23ec46708f915760c2808b0ab916362c680f48ba3060c73844e79ba218ca0f2c4b106ad05360f284e709fe05343318d7a829b17442e9814c825b10d41604129825a04a26d1c5171b4624ba094c129005d228e2458dfc873f058c1cf412f825e228a75cc41908d53ade05883329d6b074c2204eb386b626ba758c35d129d3abe1ad89dc85c700fc1718601053d018603080829d5b0d844b442e387a20f341714eab929e0d844a249c1938234da2dec4650b7925761b7895c86a312c41e683cf06a10cc61e683cf09623a9c19883509d4f0f347534ea986a6359e30d85b70c4d0a8e1e683cf0962359c1514ea78a260eaa6b3cd6706a10b861e883cd08ca0b8215bc3d1079e0ada171c08d05c508f609c823d06a53a9609c83ac86a70f341e780dd06a53a8e1718d250c5107be25c81ee9d4311941734499815a126274fc17500ea11fa6b4c373028930d661a8c39059e29125c0c83300ea1fda318ca31152e27f4528841b007a18c46b4818c8fa301ec03c87d096e30fd41f6845a96d3130c0fa482980ea20a2262cb8116d20bec5b844c1898a13042a24e9d82de05c43ec44bd907e01d440244bb897a12ec2a241b982f206e2059c0f901f602ca6bcc0ad1af13a6e646852d09e93a6614081510bba3a5e2cb8dde9a5b267c696897a9b3f05e403a8d9e9c6f041c71b4ddf82ea377a6cccd991b49373e296849e972f373c5cb458b8616162a74ac485014e35da749c2c11ca210f621e85449cb339646454e918312073a6f8c44d1c823232032c0650585351e22684851a8e37c2747ccf31a220e146864c8d8a9e323224cc4891b6a12640e34e8d8906153c226849f0c9e195430f860f1c653a2e22684f49d13120c24e405b8102016c03083329a8f351c24f42ef88de0bba24cc60f0b8d0e2e16d84830a9611dc1d184fd093219542eb860f0716053c18f4e8781ba036c62e4e6988a2126a6e2c41d1cd11fa60ba87e8888311046e24bff992a2ffc0d68bb29d0b325c578830b18f93a0e0be83de8cf319e414f4c07980e06b45dd4c01980232740d68bb49d03005c00f80829cff06dc2dd85dc9cfb006401080829cf704646cc827a9cf3017c21d4d638c5617a260dcccf035a3042597cb2f167a06b45b34a3d82fa0cfc6b1496b947a25ac0d881ab183539b65dc8a73035630126b0cc171ac22a8a60eca511ad627f251fca3f183a2fac0d58ab2947f39b451981ad147d39b60d88e6c893b12746d24e7780f604624f9c9f3059627f2673c2d1059a339a73ac45308a2216215ac1770569127618e849c9c53023c7144a3d947a28bc0d68aac95c32b4c0d58ae09ce706ac6034e7180ae34524f5c9eb035a27f2737cad3035e2b124b5cbe5035e2e42150c96b083a01141504e6d972606bc5f54d5f92d6357c68e4e6b8822344a5c5cb8b144a28e651c8a709717300c5c581af176d300e0d881ab180539a620a840f17d5399e2088417083a333221dc43b034928e60d68a38946f29440d68a369ccb12c426b4e6397fe2ecc0d58a6a9b8f30546e34e6198fa29ac1688c9497eb114c228890a970f2fd40d781b1170d2fd65cf81ab17e9305660a81af03622e3a60acbd9035630526dec467011636f404e4cbb882a33421e2c553078a36a265bc11f127d22de090811f116d3236226849e8593106c09c82c8893b154c24e4b09859a2c2206ac15b02ce035257ec4fd02420e9c1c4495385fe323210bc9530929053610b814d047d199e57e8cb70cce0c341848cba824712d409145cb8b96178272fc077022d11ee083847b1bcd17e603b844d09ca041c2fc4e5d89ca33ea6fbc4771bed24de269854902f209fc49b8de68fd305dc0b787e89b930cdc6e44e5b876a148272cca75059a321272bccc519ba0b345524e2f80ae38ba72ac309161d394e6518af506163202197c0b1065d365e2a88d969ca310e41604e4f99e20bec66644f7820e13da726c5510aa623d2725c44d155a392667082cd1991) (ReplayFast.packedGroup 6 0x15c422684e50ad90bee14b83a305f61ef42268cf08d27343c1658ce28d031b843ad87928c431cac27780df00460a4c00d8295052e2c0403f868104c21b3437f869f0e221c243108a07089a01dc38383d3155a29fc54b833705f61c0a340c72b04c21c522fcc54b0a921f0a16fc26905bd0d361e783cd0f590b7e12c812e85630a4c14a829905620acc15782df068a17e403b86c3069a1b1a2fcc293052a0a6437886ed069b1134725838519bd0d1614a829915160e1454442df8d7e1eec37485f90f790ace20183f107fe0a4c1fc829505320ecc3da86bb0f621eb403b844d1552392a158c40307e20ffc1fc8297053a0abc1d987b50d761ec403b844d152d0a761498295052e335a06fc295052e0cb414e82b30d3e1abc35b86110782037c35f86b305621aea159c559065a0a5414b8e451be60d1429187070dfe1c0c1d8870d19a61c2214ec32d080600b401183f100520ffc1fc801b052a0a5c14e86cd0dba1b8c30883c101be0ecc37486df05630abc16d83a319a90a7605e832d00460a24149801b052a0a5c14c807f0d021b64383879f0d261ddc3a9861101fa01dc3c687a307462a545538a8b142e29f416f82dd069a0d2c15882b300860a7468a4681852e1b2c37f86810c22037c3bd877305b60e8c03a8a948d970a4c14a829700ee1b2c1578621150e29dc54286ab06822a2c17d87968d970a5c38486110782037c3d6878f05b60e8c54a462180ee02a40ba81071c72367431044ef8e56008c149801b052a0a5c14c86f50f961c6430880fd07821efc1be84cd0f121edc27787c7065a391406f87ab0d9601fc3cd82af00ee0b6c54244ef89ca153c22684ef0cd619a431186511c761eac5d28d5b0e791cae39586f502de1d7c3b1c75b0f351d7e37a83bd0dc21b2c3a9875f066e308a3afc3bd0dc21d4c3e386cb0e9a156c0978da50bba3a5c3c446e186861b82395c75b05260a5c39583bd062d1cae01680230052006c3cb86df0ee61e3c2a4816f03f60b4c097872b03b2076c3598e950f251b5614b82990da91d6e14b89b68eaf113c71a474d820e1eda3a4c4e50e111c960f487ac8df713fc27e874c8db30f0438346ab87821c52340c3c10dfd04f60b98121027919ce6f08dec8ae31214241872b174a1e32240c41508f234f4319433982ee3692097cc27025e0efc3b7412f825e1bec1e08c26825f0a4c14b8673025e05c43558343062504be169872504de1dac52e8549090219cc19c86d90d0204bc08f85708db30f341e8876302b21d6a097c12f02de1b62097c48105320a5c3a4812f0ec604843b5854914ba0b4c392826f0ce60ce41e686810ae31d5c2b8875f020e1b62240c297053213fc5de433985a61c9414a829709021214244876706721d6a3abc2d30e4a0a5414b80a7015a1aac3ad833b065d19ce3ab8293052e19cc3b38cb5065a1d6c3ab8293052e0d1435580990cce2c2c16d83b10ec50cb614a829709160cf4196467385a61c9414a82971b621aac339875b18af0cfc197467385a61c94242854b07520a5c14c83d108c61d8c09787491b5a19cc6fd8a5d0ed50b4e0e982d2984f0a4c14b83170cce1d5a36ac6e9025e1b52570ce6f03622b82611c7c70f561f2c37a87b70bf21e22169c1d105a52fde2a7844f1d3d26fe14b8299137d2c2e14b83d316152f4604c8dae94bb13943af42d383aa0b4a3a9c3410dc30a4c14b83108c230edc52e42d3974a1d6c3b384830d5602a4169876f0a962fdc6bb875285a70b4c5e1876285a72f4435582d300f21d4a169c767174a1d6c05486e105a618442c380c717ef05d436c46e18ece00b401183f100520fe400d829905b61b841e1875308b211445568aa9870a2aa25e8c023003602025e1c2970532141c1da8396974b124c5d24bbd8e9213f40978762974b0a5414b80b906692d46077892494bb049c6eb4a59999229f44d0c2cf19590ce619c832c8d0f02e469345f789d21a2407480868beb2ef45e84461936631f2095c12b01290b1618782c487af399c6e28bc308162f021c6c9a1162d0d3e330803f1ba10af60838d4f1c6d025e6a58d1c80b317d470140518616025c1828c5918b6297415e8051003a00541a7805907190d3e04b830b069e315c028801d002a316c029838d9c2e29621a7c30b012e316c1828c5900a2007419182c2857b10ac2148bf71752315a02cc0330616025c1868c5f00a2308c233818501122974205834e80a32974205830b012e0c3462f805917ee060c2158c230116119c15e8a59006601441a7c36f06b60db45a88c5d18c63a1c1488460857b025c1858d7f18b5016604b830b060a316462d82f9061a317c1c78059057a0f5c21f42bd94ba025c185830518b2316c5d48c57031e2e942e082bd1afe296215ec5f708520a34205830d0616025c62f830518b20be4019805313260af418d849905e2308c1c6818501161a1c62e834f0ad12e961858097184e167452c8097061629740d88ba4984f025c1858c23037e32aa1c7c46f071e0bd25d4c32301692976185809718b63184254830b012e1174630432781220c9c17842ef871e0bba4bac4a908b9025e04b830d06e60dac5aa42c592ea0c8c1558013002a389c162409785f20c341828c65002a025c155836b1bf231a204bc36b061a025c1b88c74812f0c34613828d05f2025c52e8421175231cc31384290b5a)) (q (ReplayFast.packedGroup 6 0x1ea43d0893f0eb10a5e35a86c90d7a118c34e412385ba1ad435e869d0d521a9c1d282970246369216ec1df013205c412987a10eb21d2c1d28553196d094e24180a91b9603143b08db90af9077e382870b0df2120c05482db02f2172c6d2414d8aae0ed42838667072e0d9c29041178056074c01581d5022e1ac407f878b0ee202a43c8834709060f1c3cc81d10a961d540bc8d76822f1ac407f878b0ee202a4380817103aa1e4424181d10eaa154c6bb40ff8172124c748402b83be1cec131871b00561c8c07f86f702e609ec2ee8597029a077435086cf01e201d408b41df80561c8c36787270e6e07ec39840ff829a00ac39181df0742094c350817912921cb439382650e7603fc2ee861f0e6e1b3c71d873084a707740a641df84a61c840a6826504c21cec38d81df03ba1a820efc4ff00561c8c0bc80ff0bb6196c0ef427f8952398a0efcb050e6d05360a685dd0cca1cd401587230aa61cdc39888b30e4d05360158723084e1cd207fc02b04fe1c8a015c2fb05ba00ac38f824b0e42053439b402b8506062c0c48731044e138417d86cf0e6e041c16f8405005600841f98189003214442a481df04ae09740ec871b09be03fc03e8971177639cc5b089871569077e36782df03be1a840ba80751c490b7e16f82fb84be1cea16fc73709a60b7612b871a85a715442bf42af855e182c30e83210a5a355a03fc019004201fa159c04901010ac621785d0853b1b2403c8786852f05cc0b886a8852b154c22f429382ee36642ca412f859e31e207eca67059629c206fc2cd05a23222014c2d11875008e53e8a8b05962ab200dc01b01fa04ba00dc0290de20a4c363817500361e9c5d28739065a1f0c3c28da500ee17842c285e4803700a414986c70de2037c5e187bd0046006c14a8297077e1ed43c2807f00ee0abc1a28a84852700a406f8bc30f7a0a4c14a82970aae0efc6c98e83067e1e5c3c287a70f6a0b6c1578ca919aa0c24583428987920df2014c02901be2f0c201802307e20ffc14983f900360a5c1df87ad0ef20ecc1448e43065a1aec03f87530f3e01dc3c782db152a29e41838a9885130ffc1fc802901be0fc420183bf07661de45e187ad0f622c04226828911160a74011829300360a5c03f8d93067e1e3c3cf82db19da395465c429d81be0efc3bc8b010512222c5e187ad05260a5c1588d93067e1e3c3cf82db053a2a5c1668cb885630a5c35d82b300ee2a5a144c0230526006c14a817d07ba0a22014c0df00520b4c13186d285330f2418b42178aa224d2016c40d06ca17ca014c02904ca037a014c2d301be0b740fe802d0526006c14c80ff0d9a0df426686dd137e1ba4272802d004600a4149801b052e085c1d286df1b261d4c03f8b0105620c4419b86e2842f0b7c0978551042d0b7e36e802307e20a4c1fc801b052a076403f81db08b6392c37642dd877e037a169c10709ca037c07e812f02ee15441498299050224942ee80ef0cca13c426683bf06f90a2603f8a06822b153c6a340fd84be037e20183f101be137c07e811505120ef43b14289805a0a4c00d829906fa097407f411581fa037c3a287cb0dea1d3420183f109be0a4c14c812f0aa204540bb871907822d441be425196562d141008b4c81fb0a2413782dd08060fc41ff83f904a21bc407e85491af6198c1d983cf05be18e46fd82d285bf121424486ed065a1b8a128c2df01be100c1f884df005a0a4c00d829904a203fc1be83bd0eb61c0a128c2dd05be094409782fb09a6037c20183f109be0d2c1e0832f02ea076c30882970532076458086af0d7e1134747434b83b6008c149801b052a0764580878100fe1b0c03b8a90865f094409782dd05120b7c17d84d30a92037c20183f109be12141e0829305320df407781e91be21de217dc25d0e29094616f80df05ba100c1f884df1bca17742cb82511bca1774332854d09a6379c19742df81be0b7420183f109be0b7c097854d02290b7e149840307e2037c26f8299003600b409980ff06fa0b7407882df09a60a0c5b042df80460fc414983f900360a541e9878508b6020c50342d389fa1b52144c2dd08060fc406f84df05be1bc439c82d30a9a0a2216fc2dd08060fc406f84df052e152426982df05f62e941a584e5126e379c70d869b0cd619b437186230bc6125413f86cd028e355c1e086e1136e20fa1a5c40307e20ffc1fc83b3065f134c2a48293052e0a6470d811502ee14a43a48da30c220e841be80ef0e4a0e8c18b878e85f715243688e1b09ca1cca16fc2d30da2134c2a48295052e1ca439981071bce19ac31185991c76377c3978c570d450b7606f80a30a921b4c16e82d3025e1c74369873f03b2076c352874302ea3a5216ec0df01461cfc0fd8740851337942ee859704a20456016829300360a64099811501fe38fa128c29305321aac1be80ef0f6a041c2ca40fd88060fc41ff83f909ca0eca06fc72b052a0a5c27780df0c422c0407e87150dfe1c44226825107620ef41e9870d0e060cbc1c5870684a31c4414982970dc21c0c23b8e4f1a1d03f658085f905120a4c14a82970532184407e83c106fa0b7c3708251099a1bec34082fb0f0a1a443bc877b0ee60e8c23b84c51a1e338c6658d0719de1114224897d06960b7469f42fb869a15b423b829305f63334665844d07461ef217dc29505f61a4a2b6c7970f1e) (q (ReplayFast.packedGroup 6 0xb04161845987d638aa224c8e509a6239a222c54f09e910f620c841d19762fba21cc0f10b45101e06082c684072eec5d182031659100620089f305a22c22202c22b045a100e1038238834f10fc0d3440195f62c0c16789f087ff087c2a243fb95ee2bbc1808af287f30fe45b38a19059a2db21fcc3f905a20b2c50743f9941a0b3c5b143f189da13ac05043e788de15121f1c20115d50f1e6728cb115020b2c5474029986a0f1c0148a46878f0b2c1668a508293052429043a5874a16d21ddc23b0d110e9601d858f0af235321cfc0dd13bd0e5e14681ed0aba15ca040c36b010107de26181f682cb06040c18b8e810302140ee8085019e02040b28d2f084211641fa8d7f003a382c70e839e862b0e541d9416588420c540b28433072d0c562518dfc82cb0594253845c82cb05940408d7f003a382c2a283a5062a0ece23782f6874b05942a2839506290e7e17b831485b739fc140428f88ca0a3c20984b105b503de06e813900760a5c2c480f685d7023415d400d882611941478385096218dc1f486030c2e003204ac03b0b1a267a00dc01b05d6025219dcbd702722b3219acac7176a04e459640818092020a02dc4211146382c024805b061e0cec19a80b70101016e75b805a85db0bb4285839f06690e5e210845a87171074718435980ce018c0b540ed81da13244bb434d840634d21a2c44f09e50bee05484831aed0ba610282a085bb00f401d8b2c85b716ac2de42bb9b1600f4700429d8026375214bcd250c26066a11ac35905ed079610c8234801b3a8400681e4852b27844b74253840a2d3a124c507077507ee2b98e0483bf05c41d48bd081eb121414a40c180d22822005c09901810006000800b01e9070e2b382ba8383152c23b8ddc825310e421e401b803604a2059c01b0165066600d88a88313006c1744149803633a208bc01b1a2d00be00d802e8143006c203407d8a260f8a015c0a10a2615dc2bd864b0c92135c1f386748033006410a811700430a0c11b4019822e0a0c0a48021003208e41c381fd04220662010c149022e0a0c11c838703fa08440ef4019822e0064141876900fa17642e985e10f660f3c015826f004200f411c86ef03fa098c130824f020e05dc6c587c90e261d3c2da811f048215e40ab80a70d8a07b40ee84770f81008608b801905060524010823880fb109c13d87c102f2077436240218312062c5c481fd0422084c5948b9501b612cc20985c88033045c010801903820e2c0fe8211042601f40e14199831606245628ad91576066457141df831606245c98bfb168630840ccc0db0332189a0e1c149031606240e18b8f182e2b7c5fc8b3f1832362c06d8199896606620e1c117050600ac0df81e1031212a416d833d03be28fc0a483f3004e10040c4801905e60aac0e18305061630220e1c117050600ac35880a704a507060ee811705060524015823904c6093c0e0855104fa17742ec85bb0cca05a46bc81c3147a01b40db844f0f5e0d1437541c38f4a1d5c3ce41c180561d943b687470ed21d74242854f089e0f3c689414982920a5c1d9838b005606fc010818907f6098c130825703c203445c58a3f069a077c10882130116279c0e18751058e07020e1c1891716084c108802107f600ac1a681c3058e07043bf87830dfa113c1e241c1869a119c015819503160b741d281ab00f62eac5f68b3917921a3c37986ef0966134406d85d082930a5c1d9838b00560e5c0a4834d038607041318261049e0774015826f03f61d7436b876d0ed20bec12483cf020e1fa42a48e5c83f700ac1ce827b0bc216141e381fb0d920a742f243c780561a5c36d83b580f217920fdc54d1b3e1ae435681fb0d890ece1f983fb0c0d0a5e1f983fb08b639f414b43a58316297c5188ab514322a3420b84b301b60a342e84397804200640ee808084a71ac43aa877104a61e521c5cd1f022d0d16083834486cb113c6e7411783120d940ee89711716034408b436583120064010807d17160fcc1fd827f08ad0d360c4834b970e28dc510434582ee39ea197cadb035a2bd2196c1650a890c962a788b285c70bfc17141b9815206e2190cc0314710c7e2a884f686232fcc0d58a4a85f71d1c08f86f885bf080432f424989f213f427f824885b70d0429c42d3807e38120a4c18905062e2a08bc18917fd02be054857e80ff301465181ad177100ae015811700fe02bc74885370a45048e0bb829480ff00ac0e8807e81ff05e46d2407f8056045c09183f307f6116400c8021010203fc0c48b8b047207f403f87750d5a1dfc3a881490db501fe015811702460fcc1fd807f08b20064010808105b60b4c16ec45308a21f0216dc07900f61a5a169c2f9146226cc53f830f06e218c455a407f8056045c09183f307f6115c03f82978312371a091c189091a15641a081cf02ba193208bc02b022e0754091425380f20b4a0efc189029b2b844f589e8824707440e98122829302a42a98d9e8247100407f802705e60fcc00c812307820aac33341238802009c17981230d821e943b2870f015205e404c80c5112e15f4292854d0c161f1418f814d05b61ee2091c401004e0bcc091814d02921ad4364869d0d52120c23b867e8293052438287170df211dc0bc8e88829302640b881df090602a46e581490ed9077e3d483250eb1048e0918255052e077c04c817104a6) (ReplayFast.packedGroup 6 0x105c34842f5889e23e2049c09305ea0cb21e2c88309a222f447183c510d11496292886f089e21b2340c1dd08ba02f42688b1f188a341468686811a1513ce22684f2887b10f4668469d955e2f9c0d88d0e872b024c17942f5872a0bd21ffc1cb07fd1a6e1668b6a89ef2a94516820114b50e461c884f68b9317241828cb8839f027c0e780b91ca11a5e34b8b03164a0c1c59046978d2e33341848d0e8d2f0c341858cc88d2706ac4c04393878e10046de802881d703ac11ac093072608d222cc45917151a462068beb08262fb2206c411081a102c5f7453d8a7a2c82347c86d075223da340c5131b7914f65f28d0f05d633b2296c44d1b9d032e29680ca8057104c01544f182720eba1f2cab51432081451843c5890a0f121cec58501890dee4b58357829a0c3451f4315950229e418289f083ef2b3458d8205158107ce0f981f685cf0e74413400d84ba098411c40078a6613c2002c0930629000e01b803300722b2403689e7159a0dec56b8369159e12c400280311a320aac1878acb06f22b441c283570c2e0be4001800715aa00341f2860505cd070e14681c289e314f427841bb811638146be81ba81f727dc0d88b1681f30054456402f81f603e4017467f96422b440d889fa8ceb27dc02a8a9c8567017c15946638286050469746078c0e266c5e2840d1781162610d82450a8909ce2c48bbe83e709cc0f9465f880e06920d4c21903510ad642e8861056a209232cc5491d3d193655a81ab183d18de0d889828c63121431e46218356306230ecd01198a0b445524611977e302c0d58a7a8c170a2c1488cbc845b045c11646079336106c2088cce8c0735c40f0431d863a36922fcc44f1ab50e6609383988be728d45f681af1729126e04c80c2863b0c7424d45d19b1e01722e6c03f1599172e6f18c7b0171172617f830b19e109fe13f84788b8735cc540830d13e116f65488ce719660b3c667456d8ada366a160c3c708020c341858a58825f0b0416180fd87ea25b206fc12f01be03f22b8c3410ae102ee00f80bb01c900b6258802c8b47119c0af459d861629f2291c52313dd04be640812f14c9166601f810988ce042213fcd3d053d057613f8b8a8167057405981448b2332845ad82051769159e2b3858d8b1a0c241858c9e8b1b2bdc1838af28aef320453281b1175d136626c84db0141159e6418c7f061a2bb20afc41702be0632273ca75040a282a265cc4b175e08046424407803e101a1c7c38f189d124e1f582aa891b27bc237caf503622b1a05bc333016e218a05cc4930172073a212c4a91969101e00e813106b1100e421844f10890f5664a8a6b03622eca1cbcca7177208141008b5f1aaa31521c7cc9904022eca163ce73177509462288a7081c31344651405d80ba09d411b405d9afe0172067c2510ace07fc1028c2880bb0e1c02e40cb918a113c461405d847208dc04280cf019635d473e80e1008e08242e1805d0a6a0dbc74140e1847208dc04280cf01963a046ba8e7d049e100c13080e1009200bc2df805d1a5e14d409883b11d05038611c840303fa02140ee845d017a0f5c237857101c219bc26882c705e20e3c5ee8bab16722f042c88acc871f26cc60d8b0300562d9a178ccc913662f92070c0850472100c11b821503fa093c131846f0ae2077422e842504c2033c0658e811aea39f41d8813102d608840708cb5071e0bc41ea835b080e132c27340e1810a033c7408d75076204c46978083006215c40ee845d017a01b426883b10ae20f541ad848d0252294c4d9857718c230346578b031872331c0708193072d11be04281dd08ba08e4130824f03fa074c06780cb1d0235d403685bf088211bc73c859d006205ac75b83f502620bdc1798cb509a20b1c1d8848d19f2293c5298513136634ac65c42c7999a26cc5f5412982520b1a2c5c4771cd115de1eb85290aee16b46b28b2f035a306c1a68c608b1333141008c5a8aef303c5f88d6b15b915c61de83188a5314a40c641298a1e04a22b6c51b16290ff61f5865881d307e41fe86e681cb03940744567972e2e8229ccb5d176e07fc62944d197ea1342236cbbf131e2b321f3c46d07cd11865d98df508c1016e030805a8a530114294452d88a6114446c452b8a5636aa294c03d00822afa158c46705611496228845310f9139e0c4833289a3239422788e287e321cc227887483330fc40cc44c7802e2c8a057c54d015d0ee618583b88747105c23e41c187460702247c5531add0bb601f858a83eb131c0fa4081891e0bb202dc05b0101082e25f820a887f063c21f44818072139a1dcc46709010bde18982f707720c62248c89b11ce2394434883f11c210e60b7843880bb017426841ef927617340f7419989220662074c0e902d5148e532830b14e5142e1828c8e85d70c1417544f989f227d417e89fe89f30c2c17f8a9883eb09140fa44f781260bc227ac359034913c612282070dcd13be08388b08233041c08c82af0b2509f62a8827c89d72be41868ca0887f013421f44d7956e135a203c129080d135e2208deb058112b6299853d0959134613a8117005e05ac074822c899329bc64e81b1176913166178139168d0186024806089872ff45d781ad19010cbe1978ac6891b237c472883f117a12260838dfe88df087411b4463841e2502087c221021d0ac614682b088b3068c22c81a088bf))))) (q (q (q (ReplayFast.packedGroup 6 0x56e06082c2822f05e413b410586b2069a020c37104c60102067cbdf02722cd2020c373019e010412f83c30aae14840fa82650a1209246c982330292045c13887f710be227c44688331112028c45b83cd125e04142f081570152029c44e887f066e172a0a4c203029207ac0ff857c82930804129410b83622e62067c0cf04620f0c2ab82a50032052421b825f1b060f7c0ad8404819f0f0c2ab8521095a097c28482a51b2600640a489991b06180c245810b080a067c0f040419b26006402082a70786360c2ab85210a120a940a4825f13321414067411b823e08fa067c0190472033c21b819f095a0782067c199044e009424540418786155c29081f50082033c08d82318682117208dc3731b4d033e02082310786099412f851101460be44ba8373056a046c57840418786364c132825f05f2144406783730466028c16e833502362af45728af515ee010422685a28237046c64f813916bd0b7641285cf06ae1f9a08dc3351a92119c26240cf8786155c29081f50a06364c12f82f90a2208cc1cb82dd06e6286c067840d02350b7657c85f5158d046e16e8435066a119c6de8d4900f2021408d44ad868212b2197ca1b0362046a044c5d117fd01fe04485d1098601fc1b58c01061a0cba044c5d100fe0c2c197404d809a02222a2c04d0cc508d6026823487ff01341ff44c1809a162225dc04d0ad904a60268128880f013420340e5809a03921f3c04d07cd069e02681a686b301341ac40c1809a0302245c04d0dcd10ee02684c0874f013425d4389809a3a4a178c04d0dc90b9e0268b14852b01346a9416b809a1512074c04d02d502ee02680e9004a02ea0fdc1751b4104fe220843b1d6d04f60b98838825f15740fd4121864604ba05bc48b1bc602da04ac3a709fa04840b985e10bb616842eb865b027a04fc455838905e22c1406e809484ef114c6cb426f84de18c213ac9bb0b2909c633387e905cd013613a8277009a24f4138805d13490136138829500ba09dc02681ad124d0a5613a829484ef09d413b81af009909de349804c84eb09d413b827105ea07822fac1fd040a080455e8d5515d112f625e807900f61f62044c1dd08ba02220cbc0db032d127e41487ea89031a6c509428b8cbe2ccc01a8a2c838f12140e340d9811610541458467026e04d4019868304fe18cc240854b0bce02fc6908cab090a127c32a815701b2013c2ae420b8432082a2e4c541061a14fc2e482c506d633822e4c36b19f11506569854106e62b0a2a0c371164e189c2a0835d163d15062d9864b040a12c433b836b164114fe29f82fd060a2c0c1b5853f060a0c04590453f961e0c34676836b0b91009e6b38d328037009c00d41878522061a283c5570a0d03262a085f480c7018c06440078a7e001a1cbc1fd072d15b628e856c84ff105413f401b803a006a283c5071cb519ce2a7854b11f1199e0b7817102e61f5232fc0370082284a208c41117b2103c5df44118822107466046198c32154c2a6890c8c3323342a588d083d72dec59d8d7f143a07ac0d8845d1709181e47788df08ee23c20f5c1eb0c0e28740d88b3a8c0f2d840ed805c83d72e142548b7a839f07f411c4065813e02e403281ce830f061c0f542d587d6069213ac04d031e09d413882d5046e05722e7c5cf1132099442e45cf84c6098412b88668a7729d41008a568a6b00f40f641978966061c0cb85a90b9e262a07bc53b0a6a10fc07b45f58a6a086c0f945bd973630f42de81b105ea30fa2dec0d1149109b618d834680d701ac136457d8b7a31dc5d6857d0362298a2dec97518dd15f66bf8c6e85ab0bd404240ff85aa03fa29ec1dd1b0e14b6042815c8a3310846c244f9879e0f3448144f59ac6350a21ace051b7611f21f9c52d01fd0f1619e868c876705dc27289328727041c73b435782ea01dc2a88e990afd0abe054868b055e15f2196c03f0c3236ca18ac6731a610bd60ee845c85e3153428c426d886a3a2a11ac54504362da208bc26d04d222d202acaa700aa27ea07bc21f034502261a182610111039e18a81b10be9022604481d30042095c10381fd019a034c51e84d7147a279c1e9837d01ce03dc333823502d608741bd40f78c0e077405e84d105e20f141c983c70a2616f2044c1d30042095c131824f040e07f406980cd147a0f4c0ee80bd01120aac009801501ee1a744b5867f043a06940b583f5072a14f42688305152a06c45e640f783ba03dc17a83b305e60fd40d2835681ef279c0ee80bd09a21aac1f9821d034a05ac1fa839506ba045c19680f687e7053451f808b0d5d02261f5840907da0fcc154835d01110ece1d98303061a33c21d9cb0f06022c92044c9e7042a077405e8089072a045c34e853d09f225ac33f84d10cbe01441c181ee822f077408b86ad05eb14941d483b305ea1a3a1d9c453073f114448f411783ba02f41e284d10d4a1a0407b83b30a262e145938139073d02260ee80bd02d613d408b896b029a28fc044830d09a21abe15d83b28d5b03dc1868301161d1aae5738c47189200ac5a546a986de0c62353c36f06e60c5a352c901121a243c74689088d47230c43688f3127e23da07bcd0b19e22c9407b8b828d4329445188a97143224e455a43b395a62fb40158b3885330f241d982988d3f27b40288a60876709241d9852089f32a9c68281b117bd0c5627c8314865b) (ReplayFast.packedGroup 6 0x55c6628133037e06a460c81ad0356340402d8aa4826703bc6fa81fd08ce00f465581bb1a4204cc32083a30a2219720abc0dd052203bc01e855f0cc226cc11d85e703fa37d450f8d210aba32ac0df81930352306202ccd030abe3314681803d00b204e41b58cfc8167058c059412f862632d408b4035806a29d402d80d10566055a01ac037006a0dac6508af9027204bc64983031c2215cc692861306ba326c06e819a825f328457c8139006a0b14645835d00a6326c06e82c519160a3457c8ca709d604bc619403796b225d45968b5d006e35fc5ac409d8b6a15e42d68d2505b20c0c714809d04d9030606085d4820b07d4121810483f300fc01c804513d107362738a2483330774296418b820e05d403b82ae822f062c43a887109ca07743f6819910ca045c434419983b6062e43a887310e2062c3f68bf71055062e439887510e213941f884450cda178c0c583391055062e0ec886482af301c652412584d6047c092409d817a066404e415382f224ca072c4a502d5034e14b85731c2103360f984c1091502ee20f853c810f10646a140278a3e14740138e83004e083c0668226804f083c25784bf041e09540fc84c704be0dc428f80270cde021c26684bb1cc220fc47288bd0766237a013c4bf041e09540fc80870a3e17dc101851d0a36062c1ee80e5064e131c05d806b046a11c411284ed004e2e2a05dc4a50656073405d40cd81a60334072408789b612fc28f8371062e083c312835f010e055c0a98025044f09542744157897e083c28f8371062e080c0ab806b043613b412a81f90ae211542638b8a8407083c12a8e0683130c0c1868a9882af147428d818b087e08941f384d882ab10fc0d24153897e062c3428a5508460622004c00904dd036600480d88297002467d412d801237ea092c0090b0503ae0048156818300242b740a1801214c204bc0090c790206004863880d7147428d816a808732845da820118a100ee1ff8236806f06c45054027883e0e9c050400982960f4c01b8081079a03ac1848009004e04e41d686290c5a184c2f583530cc200ec0a589c30182276a013c14b0076010c4af8323175204944ac8923035e04b44b34009806e02041848043004e01ac004896712d2198404b85e6801300dc040830907a20f341e78139075a18a4317862d0be215ec2f5846b07c20afc0048db2824b052c01d832306a903ae0218965010200dc013835f13b20d4c30b85eb0cc2277204bc5f1044e2d5c4ac406b8102103c01b803f0596025c14f403b8076054c0218037004e01ac1af812480d700ec0218037010200fc03580ea82a7020401b82ff061227220a5c14b0086258a0a5c02702960d7c4e7414b804e0db404083530c2a18ac14d8037079a080c75289d0824b0f344e48961047a271a040c02706e20202075c969139603ac4ee4081810226d44ba89aa810325cc0d889310ba2268a021c375004d00de013803706ea251201bc027006e179c309835306be253a01bc0371296010c01d8951125a255201dc36d004d00de1b880278076009c758803b0102251401b8ea9128d02061b980278076252c01b8027007625544a88307066202040218eaa810300dc20c803b12aa254418384f51d4d009e01d836f128a00ec01b83cd06b6253c013894680d708cc3008e2c807700ec01b89d300d602044e841138272189c10283a4810308c431686450c6a2652035c03b006e274c03580811356044c1b589d082270c341984081807e08fa01dc0370076104c040803f06160a8c6a185eb0c5a08c408983d313b1044e040803700760f4c01f84130616350c2f5862d046217bc2db85e71a42044c6c581fd04022674344823b1c06265a089c3d312fd0206129835d04a6092401d80370102271c1a8861b0c2a16dc315823113920de44b0862712f10206129803b04ee141c187803b006e0f441e6814b02a605541e7808111f62454474830d08ee0ec448989d912fe0774013881902262152040c30f058a0f3c040833d067e181c09282a5102a208423b881c854b14bc0a581550a4e0f3c1528d7712090a9604c887b08ee21e2092c30f076e04940bd8d6884ef0c3c1e883cd079e13e4488833d067e246440d84770132246c132887684a700ec01b897304a60c344d88eb3061a26c41e6802712b9094e1e989b11d4e18b432286351321092601b803b07a20c144bd86050c2e18b41a88ea7049226bc1ad89b084930c141e8897b0c0a18b4753861706a20dac1ae89d8847f0c2c151422787a20f3c71740eb811a0f441e68226807708fc4dc837312d20dac01d89dd027203aa113c3031d46089a075c37312d200dc1ae898513b608144e0835081830c8c16180eb07ba030211fc037047e276c1a886170bd63ae41e989dc847f3abc01b83cd1d720c242f5862d075a04e47564231861a3a9a113c3cd06063a92101c94d13a20c244d540979a960ada035c35b139d00de4f289890406089c4de8957061600dc4e282cd012e08fa01bc957044e26f4101841713ae00dc17181ab036227344c6806b13c500de4ab8203006e0f4411889cd00f234b2118c20313ae2ea4118423f87a20f3c02982cd057108ce17e82e0844f089c4f184210406275c2548d85046306ac4c642278362080e4a185d1134d044e03b81fb1b22044a0d3c25d03c1067e186836b09910666045808d0b79)) (q (ReplayFast.packedGroup 6 0x16c4321863506b632fa055cbbf0c4e16cc32585ad0c2616dc2da8205030226a43058cbd0962194c06e8d3309aa16a42b48e6509fa15242718487020602ac0a541d7977e081431385b10c8618d465f803d0b6a163c69b835b1979070e0458dcd1955067e6528a7503622eea097c3d30acd049e185834e80ff01fc2468013033e29ca03fc01303ba016c159807e817705e40b987ee80d701ac10980bb08b903061768a4280cf03040338263084210dc22e806303aa12a44318e8504661182086c263038610dc2548d9b0946076c2aa81d51b0e10845b88b1110c6043400f801d0106095413284430916075c0518239045213846c183c905e61094097888f024e365a0ebc239071d070e0cc80c18506098c11c40a5823e09ac03a854902e2139408384a11d3e0af423d80c10b26114c223844b099e029405485d3025a070c234824082d72c6c1f18acc807705ac07b81d70075003e6b2898b0966003c2d5423f945a2a9410284f71aaa284a11ac45101e90146575805118d9038664380b78ba2281a041c441016d011e02380830a8a0a7201ac4171cd500ae11a802b1256080a015c1dd08ba0dac1b98371017a35fc264823f01c2134401b8035091a2edc069802a847f077422e8d7f06d61324246830d14e608f665181b1177108d60ee845d17fe35fc5c5423382820a72118c5411649002e1d4800a82a72f6c5668b9d17ae2f746558d1b0c69051e5ba8b79158218d45a440778c9a17ca016c171063e0294054821709ca12242ee85e102a6365c03b861f028e00b471b42278426141a0f9cd31096a2c32035cd9b07fa10cc218806a828f188c2c2837f02a2051c06241bb873e23e2070c1dd08ba03820bec5c302f906de194834682fb27ec2ce8aae82c301dc0fd8dbf05ad057e20b8d4082ab153c2fc409387ce024a00dc015003504ce2a98132827b009c231412782de04f202ac04900a902c60f9822500b10206295849c80e339d4201404b8fa22e02004c009107d00c603880a50afd002600487d90062213c025883907e62142025c0090fb2097408b8e9d0062213c02588530a96074474a882e801300240ec8838801300c44278009067e21242418851191a195c2f1827c801300c44278851089a076441c8009022e04f407a81d3105d0026018884f10a2076441c817d07823a0c42585330a6e3a3442480b106660ab404f8009024e0e6c178836102c1002642884e504d200c4427804b10a6152c42680b909fa20bc00484850c4602041c085d9028e06ea025c83f04be20e4018884f04ca045c6d485dd0cca2144192884a8063076c01881dd0fb220e40bc8851125e17842c2883f0372055c4244031907207743ec817910a224bc2f08585088612f401885e5105d00c62f085850bba16ec0ee87d9107e12f40dc81b71092063c05c401383ba02141018975067a2e2c00982ab07d610241f6842303aa069400e82f3009e077424b84bd14d229c45128a7314ce29d46a2842903020a3c3248a6d0b6e0da43138036802725d45c5833d0ab2077424b8013002a00c402582a903aa05540d283f507ee0bcc25e8a69006e2894539846502be07f4069851b09bd080e1ea81931cc507e620d84171a0507d60bc8175107506ee1408da5026506a650383d3058101160d48045007a2bfa0d4c5cd177d00ce0fc85b9144e00cc564406780ce218c0cdc1d508b9064e2108d86828714ec51241418282050c07441638a1e0b9a099c5510a9a247a089c4b301b60ac2069c205006902360ea87f080c314fc687405982d60914245404f809e256c04f8163147d013e030895b06d60dcc1b8819300b202340278cf917ae06c454f404f809e033e58b8acd036227da027c9e7009e104c28980cf16660cec21a8b9c819f144c164809d942606c45bb404f97ba07ac0278c42811b01640c9837313ce256c1b58371058a117c18d808d019e02740f580dd0272034c6798bd303622a6a04ec513013a044c1648b6f03622842089c4b105222cc45e78413013e2e340c1842b0226348c1f441138a2618b427840cf819e2b2c04e8ad6819f033c50081b1164d033e04e819b161d027628983850a86181431683aa811b279c33f8291013a1a445f28b37145e2fa45e680dd09621194046809f1722060c6e9409d813a2ac40d88d10813b02746c58627040225ac26485c516a902762d68d2512f633b40d88a9480b30dac1b9835d06e2016458e8b7d1a1233d45ef8627058a117c2d68ceb063618ea02cc2ad06e20d741b9836b12b601640c981a9013a033c1628bcb03622a4a067cb7317aa044c67b409d86e20d741b982ad06d6256c02c809d17aa06c454e409d86e20d741b98193055a0dac4ad80590352023423289e7013a2f8c067851308be0c6c17286050c5a0eba04ec1b1155604cc50a8627092e027452641a9959e06c44fc419392b6064c15685c906020c340cd8acb058a2b320cdc14d036202d44fb832313e9064e156895b0b920dac33f8305032606c454f82c51529064e5eb82c51799058e70483eb1c29055e2ac83c4826701f432480610b6e189c50a405997c2172458f8b7f1a0a044c686404f93aa013c099823b00b1013e06e829108ce105c045803d031a35ac6a4815f057616b42da80a70a9634842ae85791c06381427f8139026e04d428b867d0b0a03ac02780c6826703bc50f8df503fa) (ReplayFast.packedGroup 6 0xfbc100809d003606ac5fc401b83fa006c6aa409d83fa030427b823f0037038c10d801a81072dc406081d503ba020c58888630432007417b84bd09ee0272008c01f083a011401e80c103aa125c058829f1abe17a4100864301922c4410c8010819335846a083108163007c14d80c1008a0c2c58c8d610cde0be40ea808301ee0bbc14a401f81820754022815d10c6007c06480b10616325a058c4cd02ba357c0fe838f0946129c05840c983aa0a6c060815d0882388a060c1dd010902fe0848b9c817b125c6818aa50772310a04ec09d008d011602280c1163501160678acd099a02fc02281fd03ee05ac57880e30192006c07d404580022b34068829b008a16d42f6838b0cde0d6c5898653017901160008acd083a0a6c022818c8183030456640cf817e117406740d195e22b342e880d100d603ea068c5d113ee01ec0248b1b159a00041748ac0818301ac07d80bf8ba22bc205ec36f158102ae04c8dc2814b029412f88f6814b23cc052825d10d9029647a80a504ae2282052c4391085027e47a81d9101a097c47b877d049622e447780a5108502261d888ef0a1a210c69488f480df20443fd83150fd501b605f8145023a03aa011c0231c920b444d0405981a600da01ac41b006900ae0ee845d0056027c023805900da0b4420880bd03622b345ed8d3b011101b6015809f0822011c02c806d017a0e3460a8eb5140e01ba04fc02b013501be58b806f1881017e5668bdb061a2f5a02cc02b0002016404f829b1aea17440e982f905ea00ac4a98bff00be069409f8e26813f016417a829b005617445ff84111d6a038401580bd15e201bc6164059805602f44fb8059154502766ac89b31459026e14d8000811301bc5ce407386d6011a037c03f0cf1016e1b7866e80b3292c045812680a329cc53280c113dd01360fe8ab313fa2a5c1758a30805700ac028804d03a6076419f834301a207740048059119a01ec228845d14e101660bb8059110e23f403d80ad0232241202cc1770672177c3288235091e2212028c1d303b20d0c0ee802b09a20142015c02b009a04ba015c343009a00aa029c0e70a7e3622028c1dd0012220c45e88e3090a048a026c1d90472084410981d901a2013411c40498422347a000c001000f0dcc0234001808e000402485bf008e000402d80888003001c023800107aa398c0ea85188003001c0238051033628b414581bf1b8e00045ce818517b62ccc5668cab011617042bc805917aa0a4406e856900de014c04d8bc7067617141bb8da680b307f407683671b4d00066e38b9d030a28b45ed8b33051606fc5668cab011617040008bd500e6016406b80db174e082c1b1815280b3163c02c856880e7371c146809f178d0166039810301e500062c78a2d052203742b4807300010146003804700a202740df814b019a02ac02c8aa5084629040ff813d14b5016606681b11a02108c02c81ff027a31aa066c83519fd02ae10280599ad603ea028c19b000d00460288c6d02be3092003c047000e016c4958088800f011c1458007088200445098b3316922dac0d88053006e2ddc007806b16f22b045a98da703d6362c04585ad0b62061c3218b7306c6051a008c28b00b228b45ce820308822f1c029828d030a063c0078bdb159a2e9c04580db0ac200442b281c30ac615d4055819317b102ae324860908ce0a340c28993081610a46bc84990b52171c1828e131c2212e42eb8afd08f9016602c80cd001e02aa066c3d500d63262055c05908820a2c066806b015607fc52d81b118d502ae035814b01f6110409b85b50b6215e432180ab01b604d209bcd8b0b4a33fa09ac08b00d604d45508aa30b4a04dc2d6414b988206c45254137811601ac09a8aa1150e0a34214892909720d9c54e4135830206c47078cd8819b06041458d03154a310c66e8b1b0afa369c045828d00a6387c6c540598516016410182830c4e16b42da85b11aca15e432180ab069a085411b40ab98da01446128aeb02be07b424b813480b3003c0c983d48037128c2538058801f0a0c103822e800f011c1458dc71cc601ac6b081650036005c00380ab1476292c5168aa50cea27dc5208467011607e40c68191032a16b40078d21026e296a055cd611b8e01ac14580ab03f206ac0c68bf318322b7c2d886430c6a0dac60940ab81aa398c6b08dc7084201ac1458b9d17ba2b345c784670116104c4ad80ab178e128c253828d085e065c5d382070199001e00d80171cc6371c03581fd1b4e0324003829508b9035606a8a12826f081c1dd81bc826b02f431f401b808e398c6e38421003602aa081c3630675006e6e384a71cc60a0c2108019004208e4127820704c6006c22d40d5966606ac59f401b884210cc6f58163045a0aac0b3801a81570a0c31f845701aa08dc2198404808f30dc661813514f6040c0558bbf15fe380c69085ad1b1607f4023413595fe2efc0558e031a4216b40d881ab1b16330460581fd00d631f40f2827282072d940818cc1026a29ec0d88bbe820702ac5df806b198a040c31341358ba231f2081c5ad1a42380c57f40ab95fe31f40558cc500d633045df81b10ba229ea055c23b01562d940818c5b18fa08246ed821905060174308410381562d945df803d082e08040c685b10c8618d41b78cbe81572efc20b8467007a022c1028d6b03ae04d409b80ab0c4e))) (q (q (ReplayFast.packedGroup 6 0xc254821103aa081c26b801100460bbc1c883d901ca088404880e907da0344155407f80ce045c0b9827b0bc21614307807f110a23741da809c80ff36d405f87f91105004e00d801302ba02d4022812480270114009810f01fa004403f846f08a6043207ec0fd0331043e022807f023a0352059c0030952006c087812f00260b1401f846f026a004408680b3059e0dcc1b88059176104d6087812f0036075422c412f821e006c0ae80b5024b037c00880fd83aa03f2087c1db047102461798395003a0094048810f01d103f60d180fd0341047e05888c7118a230432c8836823b01ec03c8082823327a41828a2a82230e8400f83fb06063242086cca31ca60c341b58c9c821306c4070c01b007d029e00080519afe00fe5398a25014e290c53a8051006e189c2d8864313de00fc532863506d629ba053c03f06e22992028c03f06e6299201fca730536014453a806b144a00fc190405181c2290c53289ef1242022c330855f00a2049c2f3811f1a4232ac053859e81c3148c5328e19144900fe29189ef01c2125c22e818f14ca00fc20a8251053e179c2f78d210af6290c655853505a6029c0e381711ab9038629189ef14ca166452140618a7e08c4030830319e1019e00488bd119e019c465818b1192114c5fb8e9f119a15240ab810d11a1031605180e1112a03144468831089a153c08486570cda3a6a084c5870b3607ec0a88dde81c30314418888d00060cf4448818b1125008e07081a907f210041e981170272008a069c0ef01a5039625580e4820701e405b40fb87ba03a2079c84701db01d405740eb8906323205dc16703921012015c02b0175012e015804a81cf00ac31f40e3805606da059c02b0fa1006600c80b281bb00ac0d340d9805609c2017c019005d035e01584bc81ab00ac6c040d18056391a067c02b03c1033601587e0819300ac34c40c780561a52062c02b0fe9030601587d2817f00ac3f940bd80561f6a05bc02b0fc902c601587fc815f00ac40840ab80561f5a052c02b103d027e0158800813b00ac40940998056205a046c02b10290226015880e810f00ac3e7408580561f72041c02b0fc501f601587cc80e700ac411406f80561f52036c02b068d019e01587fe80bf00ac401405b80561f7a023cbbb0362329201ecd8500d6019a01ccb8b00d60b1c53a401f87f60c34285401b80560212008c1db00560044001833d117e1ff441b80750152007c06385810b2e128446040118022000c19e834104f200ac01c8271003609ec2f08585008e00f425e40478936016a00dc279005609c424f88af10d50046001833d068209e4015803904e2006c4028807002208e4407892f0bc2183c113880b0a020232008c341100a1fac10a88110752004440587eb102234c42ee861f0fae09e411c880f03fa0ec44048de9069207bc286806e8073003400dc003005600e41a0833d00361f5c402880702ee24bc254808d0bba165c01580470942202200dc02b0aa2000c19e8341003615fc25e855102f224bc00184a903aa15fc6cf8841008e20b200dc179125e17742cb833d0152210403a84a10952006a02dc68b11b9011e2ec81690bc2183c6bc8db5035e0b6429f8ca2807b02ac03a8840807300ac407803900060cf4132803c807305e40018341067a229c01c40458952000a01ec02b101e23e46c080af11d900e643788e5015623b2016c3410005007e0ba88368037055c474400b807223d400588c3108600f4477400b80160292008c173127e07cc18281e28017006c461801111c600e400588f704ca21b404c884311de23d4726802d112d006e00888e30072002c47b826510da02644778843020e05d412d801b1142053c09d400b91de00e4005801f04ba230a00fc2790089002e421801111c600e4436801f0132002c461401191de004447b825f0082210c08388c311ea39341d9821704ea13342ee80ef1c7a0a22008c0390022007c461854d02b223ac0548d9f1085004601c815911d602a447783b104ca05ec47b884311ea05d42a4804504b2093445088b909a6365413581e908f619ac008839c808b23d442188c3007b01d424440398056203200fc09f10d9006e06285810c3e022409288b8801721b40bb854d05021784015880d0016238c44b801b015223aa00dc51104f20564351401181de0444036400781160c2c20a80d90659001600283888007011c00d8497000e0304035803d17b6017c5eb8a2d17ba000c03e86470bda021c00040078022030400f8b33000e0a6c2368a2d00722f6c24b80be803f011400f804700d6125c0088b9d17ba119c20984790c8e17b469c8072808b01145ed8011802201ca022c045061601ca023c01b007a2f6200dc01b007b0044000401b8002030451680450036125c16883b91739006e5ed88350036011c0ee82b3035a305a00fc00100372f6c008c045007a03040ea8497053600441ea8dc7019a110418580b700b5004600d8011003d006e00f801b053603040ea804501060c2c70c848108820352041ccdb0882358200fc06b053603040ea8045154a02f472b84410c41006e14d80c103ba006c00f806b154a26b435484bc803f006c14d80c1008a020c1ba861c80370a6c00d80c103aa0114041801f01c1020e01e8497019a0c2c02dc27f08ce052a00fc4411b8d006e14d805b13660a6c266801f0106) (ReplayFast.packedGroup 6 0x6c019800303a2097c125801f007a0044431803f008a067a008c36f06ea006c008401f8066037c01883ef0b4d0046019803d171600e473683ef0a26169c021400380320d841b7837300060054133850d00be007c248400386ea0dcc21e801b05f2010400885110006009406f80e10c6615da008c01b0066027c02f819f01c20044022c4d301a9010600d809f171500661b98049013e006c132837506de00cc07780df001600f412e80cb033e007426980190282040414988448063050c26582cd01ca35b2012c025007d0036029805f04ae016c02f81fd0036005404e801d019a01040bb803f050217742f085d90bb616ec2d085850ba6196c018845101ba01740dc8077001a012412780b9008a279c048818f09fe0c540ef82410366168c16f85148063006c02d801d008200fc11b821500be0054066809d037e07f404f8ab3146205dc14085dd0b2e0e4c052805502ee0b6c091803101fe10b46c585af0339010600a801d019a006c04f80710082012c039817905f6215c5508337001211dc18e405b80be07f400d809f08a62acc518805b013a06fc60e405b8036016a02fc01b00a6347c01f405b850600fa029c07900f6010200fc2390acd007600f801d016201d441b401d80f2007200fc01b0166027c01f8a31047207f400f829b00b626ca00fc01b003d01366b58c38803f0054029804d003e114402f83bd013e2ab2030c4830ce1017e00f8451009a017c16b85fb0c9e17f43348001066e19c473484830a260d14469405f803e114400a805f107a058400080a9066e2352026c01f00ce0004026806108a20b5c2ff85fb0b0e193c2c5801f002a017c061830d1cd1018600a80538166047a026c3d312ea02cc556401f80a601b4067800b00f2005400f80610166152423f804c80b70e341e9869680a305c40b780408097005442d4041802a02dc04180410012026423b804b00b6070433d86511bde02aa020c09900a201bc2a9804100fa012c02d8083092a025403140518496030412f80b70132152c6e48083017a02ac24180510109012e04c8015016e152c0258087090a0e0c020807d018e032403f803304ae01bc06c8d31110203d42f085d908ea11dc239860f02d2174c0048159017a02b40e28db5011e093c2b580c109f604b425b811a80ff005405b804b010e02640418155089e134c720404b8096018e00a80b68097010403e8099009611dc1d481d100de0364040404b801202ac0ac80bd008201f404c808301d6195c2f18d3100950146272826b09fe028404b860d0c4638ca025c1d100dd01061308033002a02dc020808309a60264055808503a204540434041802a02dc1308033013201bc04184d3084e177433284f3015500ce02080c5050600ca020c279047200ce02580e08047059c031822a802b008c00a84dd04be01fc1b880148047005426e825f04720054035804105f21444011801b007e0f5c0198025053e15da012c5e90c86009423e823c804b042c6184023803600540358023066e01045c580b501bd005601283bf0046098c12f80a306e608e4028803701ae012c069801517720c3456340a384be098c012807f877e08e400d856700fd0096011855700820cdc05180250531028e02080a300460cdc020855704ca098c07c82988047008c0208dc08047008c1df809b0cdd028e1df85570a0e35441be843b1bb1008e132811704c6222c0b6817f0012019c01685dd0046241c46f8357011900b64978da50059008e08385970cca1654078802311360c9405140af9956095c05740e59cb2080462640dd807a114c06e40af837e027201ec847015e05d400580ed01ca0a0c07680af02ea00f400540e5807e363c01ec8c70aa613bc47840178796005a001c0030079002e001800a8057000c01540e38006039a06ec0030375034600180e280e3000c03840cf800607d2066c0030265032e00180dc817f000c30c40bb80061492059c0030195027e001845c813b000c067409980060332048c003117501de001891680e7000c42c406d8006027a030c00311b10176001807280ab000c48e4053800620ea026c00311ad0116001887c8077000c036402d8006242a011c0031149007e00188da802f363418b401586e61642009c5f30c6e01da001c02d00050046079807b0205000e0098003009a007c2e8804500a5000e001801f0ba2013402283d306f6007c1418239040e000c25584a5046e0f741ae8013009a01141e9806102ae00442e8804913ce08540fe8387043e087401d805d01d2091c00a81d5034a0984203838308a60474011869f05be07bc5554015803e000c25284ab00760a0c11b83dd043a01140ab821f00ba03a41238239040e0d74009804d07a60184008821503fa0e1c2e883eb0556005400b826102620e0c229811d00aa1a7c0c481ef13f1017605d806301a2124a026c1db01ae024400f82370472017402280130022027404c84530099027600f82370022019c004818b06ae241a048c1db00ce0024022815711ba02741ab88fe803f006c00f807f81ae00fa00fc013003e0dac55c401f8222007c64f4023823228ca009c013008a055a00ec07b00dd004e0098021000612a416c801303b602cc13081d500fe156402e8211040e004426b8023003a02441bd401d81ee0f9c1798015003a0b5415540918026076c02e80b304c2)) (q (ReplayFast.packedGroup 5 0x19400381af00050026000800b036600140da400380021a445f58b9f0116000a003c00113ce27a40d98a331446280c5108a290306015c06d828d0385000e00081b517da2eac59c8b9f02262f22000c001000604240fe800e8007027c0008033001206fc00f4001813e000c00080330422084c00d89e7006a06342d68d21050602740df801700310006141809d037e000c01982110036279c1098035031a16b469080130022013c14d8283013a072c0e48021043e087400083db01f600ec0498686800707f4001809f050636dc003400f801e00ca009c01b069628fc655814c8023004c0fe801104ae02740df809f003f006c00f803e802700cc0088109001f000c0074011813e038c00d8d1f03fa0984108821304c6279c01a818d0b5a34840088065037e006c0098401078e32ac0144013837e0be46af80188023038c032821104260a0c07180110036007400a85e10b0a06fc006800b00260c3c34386a1089e02ec04488ed02e61a2a009c1fd037e006c52040118506007400a85df0ca20034005803d01360c3c34381b106ca01844764007800e006c197400f800e05240358538800f001c1b88007004a008c0198373001e006c04f8013013e0042012c0230066001c00180591be9008e003809f03fa081c12b809d037e0a6c053801f803612340d88ca31ad630c2008c01b0021006600d802d03620062008c011036207c2003c007041a000a003c007050636dc00f4007804a007c035820f097e189401384cd003600e40038285050e0414111822501d20ff401140078036123400e8269007e00dc0d88ca31862001c0458079024d009600f806b0055007e04f801f005e081c019801b001e00940d88011002708140094025803600941f28013035a3864502402f803e0a0c1038033005e06ac1178c11040a2cf2017c01b141a08145414025804a356200fc01b003e073401b8205013e011a016c9f1150232ac522401f806610f429485ad1a4200b400f89b2805b2bb464180af185500ae00d8576804b0f4c0be401f9d0a0f4c2c64019999a01345814017801a0a8200ac27b084e00aa008cb39168206ac50c400984ae0272002c44f01a9000e1b78373000600441ed83dd001200543538017000a056a00ac361002200241ed8015000603440908399003201a41194019805e04ac0944009802a000c1b9803301de0a7416183370646079c004811700a200340058673089223940f488de802300541b980ef0ab6006418c866f00ce002405f80d9002100661b9866f06e60c640bd83df0a8e156c0778067001205dc008c02d04ea1774083859711be397c04640038092006414e837306ea) (q (ReplayFast.packedGroup 1 0x2c04f80e1000a0002001c09f000500060008bb680070a0c0e785d1050600cc130801d002a17742dd821113ce084c103809d037e0034004818f029a) (ReplayFast.packedGroup 0 0x3001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18560 : (runProg 6 (evenMask 217) (s18560,get4 s18560 0) p18560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h28 h40 h84 h86 h88 h94 h100 h106 h108 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s18560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4856,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1297,(R Z6730 u70 70),Z1297,Z1297⟩,⟨(R u113 Z2536 113),(R Z7339 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3661⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z5429 u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6846 u118 118),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2806,(R Z7649 u28 28),Z2806,Z2806⟩,Z3880⟩,⟨⟨Z512,Z5795,Z512,Z512⟩,⟨Z1932,(R Z6997 u70 70),Z1932,Z1932⟩,⟨(R u63 Z3140 63),(R Z7831 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4154⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6222 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2214 u44 44),(R Z7168 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3394,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4893 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1377,(R (R Z6749 u82 82) u85 85),Z1377,Z1377⟩,⟨(R u113 Z2570 113),(R Z7397 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3721⟩,⟨⟨(R Z273 u22 22),(R Z5548 u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1736 u42 42),(R Z6866 u40 40),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7684 u28 28),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3990⟩,⟨⟨(R u15 Z622 15),Z5957,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2002 u40 40),(R Z7031 u70 70),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z3224 u118 118),Z4322⟩,⟨⟨(R Z964 u84 84),(R Z6454 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2348,(R (R Z7201 u82 82) u85 85),Z2348,Z2348⟩,Z3456,Z4630⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5013 u76 76) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1471 u30 30),Z6778,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2636 113),(R (R Z7471 u40 40) u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3810⟩,⟨⟨(R Z375 u40 40),(R (R Z5711 u100 100) u107 107),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1812 u100 100) u107 107),(R (R Z6894 u40 40) u70 70),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R u113 Z2952 113),(R Z7751 u40 40),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4038⟩,⟨⟨(R u94 Z703 94),Z6025,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u112 Z2070 112),Z7065,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u127 Z3257 127),(R Z4400 u107 107)⟩,⟨⟨Z1141,(R Z6594 u118 118),Z1141,Z1141⟩,⟨(R u112 (R u106 Z2387 106) 112),(R Z7254 u82 82),(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,Z3524,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5109 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z6816 u118 118),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2700,Z7594,Z2700,Z2700⟩,Z3854⟩,⟨⟨(R u1 Z426 1),(R Z5756 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1892,(R Z6929 u70 70),Z1892,Z1892⟩,⟨Z3018,Z7791,Z3018,Z3018⟩,(R Z4088 u76 76)⟩,⟨⟨(R u79 Z747 79),Z6139,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7117 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3319,Z4534⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z6706,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u49 Z2509 49),(R Z7280 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3618,(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4862 u100 100) u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1317,Z6735,Z1317,Z1317⟩,⟨Z2541,Z7354,Z2541,Z2541⟩,Z3670⟩,⟨⟨Z194,(R Z5511 u100 100),Z194,Z194⟩,⟨Z1659,Z6850,Z1659,Z1659⟩,⟨(R u63 Z2826 63),(R Z7657 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3884⟩,⟨⟨(R u15 Z530 15),(R Z5806 u107 107),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1942,(R Z7006 u70 70),Z1942,Z1942⟩,⟨(R u127 Z3154 127),Z7839,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4168 u107 107)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6231 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2318,(R Z7175 u82 82),Z2318,Z2318⟩,Z3412,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4911 u76 76) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1390,(R Z6755 u82 82),Z1390,Z1390⟩,⟨(R u49 Z2597 49),(R Z7422 u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3742⟩,⟨⟨(R u15 Z309 15),(R Z5564 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u106 Z1758 106),Z6871,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u88 Z2904 88),Z7733,(R u88 Z2904 88),(R u88 Z2904 88)⟩,Z4006⟩,⟨⟨(R u79 Z657 79),(R Z5963 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2010,(R Z7037 u82 82),Z2010,Z2010⟩,(R u63 Z3237 63),(R Z4332 u100 100)⟩,⟨⟨Z969,(R Z6541 u40 40),Z969,Z969⟩,⟨Z2368,(R Z7223 u82 82),Z2368,Z2368⟩,Z3465,Z4646⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5021 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1499 u85 85),(R Z6785 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2658,(R Z7487 u85 85),Z2658,Z2658⟩,Z3817⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5717,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1817 u107 107),(R (R Z6907 u70 70) u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2958 113),Z7763,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4046⟩,⟨⟨(R u15 Z728 15),(R Z6062 u70 70),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2083,(R (R Z7075 u40 40) u85 85),Z2083,Z2083⟩,(R u63 Z3265 63),Z4472⟩,⟨⟨(R u88 Z1161 88),Z6615,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2391 106),(R Z7262 u82 82),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3553,(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5148 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6821 u28 28),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2713 49),(R Z7614 u40 40),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3862⟩,⟨⟨(R u65 Z449 65),(R (R Z5762 u100 100) u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1899,(R (R Z6959 u28 28) u70 70),Z1899,Z1899⟩,⟨(R u63 Z3035 63),(R (R Z7801 u40 40) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u79 Z754 79),(R Z6163 u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z2171 106),(R Z7135 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3325,(R Z4546 u124 124)⟩,⟨⟨Z1242,(R (R Z6714 u70 70) u82 82),Z1242,Z1242⟩,⟨(R u49 Z2524 49),(R Z7289 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3635,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4867 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1326 94),Z6740,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u49 Z2545 49),Z7361,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3688⟩,⟨⟨(R u65 Z233 65),Z5534,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6855,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z7665 u28 28) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z3934 u100 100)⟩,⟨⟨Z567,(R Z5823 u107 107),Z567,Z567⟩,⟨(R Z1971 u118 118),(R (R Z7014 u70 70) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3177,Z7850,Z3177,Z3177⟩,Z4180⟩,⟨⟨(R u20 Z922 20),(R Z6311 u85 85),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2330,(R Z7184 u82 82),Z2330,Z2330⟩,Z3420,Z4610⟩⟩,⟨⟨⟨Z35,(R Z4968 u76 76),Z35,Z35⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z6761 u82 82),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2621 113),(R (R Z7431 u28 28) u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3756⟩,⟨⟨(R u79 Z335 79),(R Z5586 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1773,Z6880,Z1773,Z1773⟩,⟨(R u49 Z2920 49),(R Z7739 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4014⟩,⟨⟨Z669,Z5991,Z669,Z669⟩,⟨(R Z2027 u111 111),(R Z7045 u82 82),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u63 Z3247 63),(R Z4346 u107 107)⟩,⟨⟨(R u20 Z986 20),Z6555,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u112 (R u106 Z2375 106) 112),(R (R Z7229 u28 28) u82 82),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3491,(R Z4684 u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5027 u76 76) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1532 94),(R Z6790 u85 85),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u20 Z2666 20),(R Z7574 u28 28),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3829⟩,⟨⟨(R u88 Z398 88),Z5724,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1834,(R (R Z6913 u70 70) u82 82),Z1834,Z1834⟩,⟨Z2976,(R Z7768 u118 118),Z2976,Z2976⟩,(R Z4064 u76 76)⟩,⟨⟨(R u15 Z735 15),(R Z6087 u70 70),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2104 u42 42),Z7097,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3271 63),(R Z4514 u100 100)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6639 u40 40),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7270 u82 82) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3572,(R Z4737 u76 76)⟩⟩,⟨⟨⟨Z148,(R Z5159 u107 107),Z148,Z148⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6826 u28 28),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2750 u85 85) u118 118),Z7619,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3868⟩,⟨⟨Z471,(R (R Z5778 u100 100) u107 107),Z471,Z471⟩,⟨Z1919,(R (R (R Z6975 u28 28) u40 40) u70 70),Z1919,Z1919⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7815 u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u15 Z760 15),(R Z6194 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7150 u118 118),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3345,(R Z4554 u100 100)⟩,⟨⟨Z1260,(R Z6721 u70 70),Z1260,Z1260⟩,⟨(R u113 Z2528 113),(R Z7297 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3642,(R Z4803 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4877 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1369,Z6745,Z1369,Z1369⟩,⟨(R u49 Z2549 49),(R Z7382 u40 40),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3704⟩,⟨⟨Z262,Z5541,Z262,Z262⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6861 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2880 u40 40),(R (R Z7672 u28 28) u40 40),(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R Z3975 u76 76)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5854 u107 107),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1976 u70 70) u118 118),(R (R (R Z7020 u40 40) u70 70) u118 118),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,(R Z3201 u30 30),Z4188⟩,⟨⟨(R u20 Z926 20),(R Z6338 u85 85),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2343 u111 111),(R (R (R Z7190 u28 28) u82 82) u85 85),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3437,Z4618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5003 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z6767 u28 28),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2632 113),(R Z7450 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3769⟩,⟨⟨(R u79 Z346 79),(R Z5669 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1787,(R (R Z6884 u70 70) u82 82),Z1787,Z1787⟩,⟨(R u49 Z2932 49),Z7745,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4026 u107 107)⟩,⟨⟨Z689,Z6013,Z689,Z689⟩,⟨Z2059,(R Z7050 u82 82),Z2059,Z2059⟩,(R u127 Z3252 127),(R Z4364 u124 124)⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z6563 u118 118),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u106 Z2379 106),(R (R (R Z7236 u28 28) u82 82) u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3500,Z4698⟩⟩,⟨⟨⟨Z113,(R (R Z5054 u76 76) u124 124),Z113,Z113⟩,⟨(R u94 Z1538 94),Z6808,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7589,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3842⟩,⟨⟨(R u1 Z408 1),(R Z5750 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1871,(R Z6919 u70 70),Z1871,Z1871⟩,⟨(R u106 Z2997 106),(R Z7779 u40 40),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u79 Z742 79),Z6107,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2135 u107 107),(R (R Z7111 u28 28) u40 40),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u127 (R u112 Z3298 112) 127),Z4522⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z6659,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u112 Z2495 112),(R (R Z7275 u40 40) u82 82),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3614,(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5180 u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1606,Z6840,Z1606,Z1606⟩,⟨(R Z2776 u22 22),(R Z7643 u28 28),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3876⟩,⟨⟨(R u106 Z492 106),(R (R Z5788 u100 100) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1924,(R (R Z6981 u28 28) u70 70),Z1924,Z1924⟩,⟨Z3124,(R Z7827 u40 40),Z3124,Z3124⟩,Z4146⟩,⟨⟨(R u15 Z766 15),(R Z6203 u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2180 106),(R (R Z7156 u40 40) u118 118),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3378,(R (R Z4568 u100 100) u107 107)⟩,⟨⟨Z1286,(R Z6725 u70 70),Z1286,Z1286⟩,⟨(R u113 Z2532 113),(R Z7325 u40 40),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3652,(R Z4824 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1298,(R Z6731 u82 82),Z1298,Z1298⟩,⟨(R u113 Z2537 113),(R Z7340 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3665⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z5464 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6847,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u63 Z2814 63),(R (R Z7650 u28 28) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3881⟩,⟨⟨(R u15 Z517 15),(R Z5802 u107 107),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1933,(R Z6998 u70 70),Z1933,Z1933⟩,⟨(R u127 Z3151 127),(R (R Z7832 u40 40) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4156⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6226 u82 82) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2295,(R Z7170 u118 118),Z2295,Z2295⟩,Z3395,(R (R Z4582 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4901 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1381,(R Z6751 u82 82),Z1381,Z1381⟩,⟨(R u113 Z2575 113),(R Z7413 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3722⟩,⟨⟨Z300,(R (R Z5549 u100 100) u124 124),Z300,Z300⟩,⟨(R Z1737 u42 42),(R (R Z6867 u40 40) u118 118),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u88 Z2892 88),(R (R Z7685 u28 28) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3992⟩,⟨⟨(R u15 Z634 15),Z5959,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2004,(R (R Z7032 u70 70) u118 118),Z2004,Z2004⟩,(R u63 Z3233 63),Z4326⟩,⟨⟨(R Z965 u84 84),(R Z6455 u28 28),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2356,(R (R Z7215 u28 28) u82 82),Z2356,Z2356⟩,Z3458,Z4632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5018 u76 76) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1479 94),(R (R Z6781 u28 28) u85 85),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2647,(R (R Z7473 u40 40) u85 85),Z2647,Z2647⟩,Z3813⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5714 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6898 u70 70),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u113 Z2953 113),(R (R Z7752 u40 40) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4040⟩,⟨⟨(R u94 Z709 94),Z6027,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u112 Z2071 112),(R Z7066 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u127 Z3261 127),Z4412⟩,⟨⟨Z1142,(R Z6595 u118 118),Z1142,Z1142⟩,⟨(R u112 Z2388 112),(R (R Z7255 u82 82) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3525,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5113 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z6817,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2701 49),Z7596,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3858⟩,⟨⟨(R u65 Z440 65),(R Z5758 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1893,(R Z6931 u70 70),Z1893,Z1893⟩,⟨(R u63 Z3023 63),(R Z7792 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z6143 u40 40),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2167 106),Z7128,(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3320,Z4536⟩,⟨⟨Z1235,Z6707,Z1235,Z1235⟩,⟨(R u49 Z2510 49),(R Z7282 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3619,(R (R Z4749 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4863 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1318,(R Z6736 u28 28),Z1318,Z1318⟩,⟨(R u49 Z2542 49),(R Z7355 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3680⟩,⟨⟨(R u1 Z200 1),(R Z5530 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6852,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),(R Z7659 u28 28),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3885⟩,⟨⟨(R u79 Z550 79),(R Z5814 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1943,(R (R Z7009 u40 40) u70 70),Z1943,Z1943⟩,⟨(R u127 Z3164 127),(R Z7840 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4170⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6246 u28 28),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2319,(R (R Z7176 u28 28) u82 82),Z2319,Z2319⟩,Z3415,Z4590⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4912 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1392,(R Z6756 u82 82),Z1392,Z1392⟩,⟨(R u49 Z2598 49),(R (R Z7424 u28 28) u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3745⟩,⟨⟨(R u15 Z317 15),(R (R Z5575 u107 107) u124 124),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1761 u100 100),Z6873,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u88 Z2905 88),(R Z7734 u40 40),(R u88 Z2905 88),(R u88 Z2905 88)⟩,Z4008⟩,⟨⟨(R u79 Z658 79),(R Z5970 u85 85),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2013,(R (R Z7038 u82 82) u85 85),Z2013,Z2013⟩,(R u63 Z3238 63),Z4336⟩,⟨⟨(R u20 Z973 20),(R Z6543 u40 40),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z7224 u82 82),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,Z3467,Z4648⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5023 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z6786 u40 40) u85 85),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u20 Z2662 20),(R Z7568 u28 28),(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3823⟩,⟨⟨(R u88 Z385 88),(R Z5719 u107 107),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1821,(R (R Z6909 u70 70) u82 82),Z1821,Z1821⟩,⟨Z2961,(R Z7764 u118 118),Z2961,Z2961⟩,Z4048⟩,⟨⟨(R u15 Z730 15),(R Z6063 u70 70),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2095,(R Z7079 u85 85),Z2095,Z2095⟩,(R u63 Z3266 63),Z4482⟩,⟨⟨(R u88 Z1162 88),(R Z6623 u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2392 106),(R Z7266 u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3557,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5149 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6822 u28 28) u40 40),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7615 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3863⟩,⟨⟨(R u65 Z450 65),(R Z5765 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1906,(R (R Z6964 u40 40) u70 70),Z1906,Z1906⟩,⟨(R u127 Z3057 127),Z7804,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4110 u76 76)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z6174 u82 82) u85 85),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z7138 u40 40),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,Z3326,(R Z4548 u124 124)⟩,⟨⟨Z1251,(R Z6715 u70 70),Z1251,Z1251⟩,⟨(R u113 Z2525 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3637,(R Z4758 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1327 94),(R Z6741 u40 40),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u49 Z2546 49),(R Z7379 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3697⟩,⟨⟨(R u65 Z238 65),(R Z5536 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6857,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2852 127),(R Z7666 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3942⟩,⟨⟨(R Z587 u44 44),(R Z5825 u107 107),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1973 u70 70) u118 118),(R (R Z7016 u40 40) u70 70),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨Z3194,(R Z7852 u118 118),Z3194,Z3194⟩,(R Z4182 u124 124)⟩,⟨⟨(R u20 Z923 20),(R Z6314 u85 85),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2339,(R (R Z7186 u82 82) u118 118),Z2339,Z2339⟩,Z3432,Z4612⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4969 u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z6762 u82 82) u118 118),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2622 113),(R (R Z7433 u28 28) u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3763⟩,⟨⟨(R u79 Z340 79),Z5589,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1774,(R Z6881 u118 118),Z1774,Z1774⟩,⟨(R u49 Z2921 49),Z7740,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4016⟩,⟨⟨Z671,Z5994,Z671,Z671⟩,⟨(R Z2028 u111 111),(R (R Z7046 u40 40) u82 82),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u127 Z3248 127),(R Z4348 u107 107)⟩,⟨⟨(R (R (R u20 Z991 20) u24 24) u28 28),Z6558,(R (R (R u20 Z991 20) u24 24) u28 28),(R (R (R u20 Z991 20) u24 24) u28 28)⟩,⟨(R u112 Z2376 112),(R (R (R Z7231 u28 28) u40 40) u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3493,(R (R Z4686 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5028 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z6791 u85 85) u118 118),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u20 Z2667 20),(R Z7575 u28 28),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3830⟩,⟨⟨(R u88 Z399 88),(R Z5730 u124 124),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R Z1841 u40 40),(R (R Z6914 u70 70) u82 82),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2978,(R Z7769 u40 40),Z2978,Z2978⟩,(R Z4068 u76 76)⟩,⟨⟨(R u15 Z737 15),(R Z6090 u70 70),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2105 u42 42),(R Z7100 u40 40),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3273 63),(R Z4516 u100 100)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z6647 u40 40) u118 118),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z7271 u82 82),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3589,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u20 Z149 20),Z5162,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6827 u28 28) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2755,Z7627,Z2755,Z2755⟩,Z3873⟩,⟨⟨Z480,(R Z5780 u100 100),Z480,Z480⟩,⟨Z1920,(R (R Z6978 u28 28) u70 70),Z1920,Z1920⟩,⟨(R (R Z3095 u28 28) u44 44),Z7816,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4118 u76 76)⟩,⟨⟨(R u15 Z761 15),(R Z6195 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7152 u40 40),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3372,(R Z4556 u100 100)⟩,⟨⟨Z1282,(R Z6722 u70 70),Z1282,Z1282⟩,⟨(R u113 Z2529 113),(R (R Z7300 u40 40) u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3644,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4889 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1371,(R Z6746 u118 118),Z1371,Z1371⟩,⟨(R u49 Z2550 49),Z7392,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3706⟩,⟨⟨(R Z268 u22 22),(R Z5542 u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1712,Z6862,Z1712,Z1712⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7677 u28 28),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,(R Z3976 u76 76)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5856 u107 107),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1977,(R (R Z7021 u40 40) u70 70),Z1977,Z1977⟩,(R u94 Z3210 94),Z4314⟩,⟨⟨Z936,Z6410,Z936,Z936⟩,⟨(R Z2344 u111 111),(R (R Z7194 u82 82) u85 85),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3439,Z4620⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5009 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1447,(R Z6772 u40 40),Z1447,Z1447⟩,⟨(R u113 Z2633 113),(R Z7458 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3771⟩,⟨⟨Z349,(R Z5705 u124 124),Z349,Z349⟩,⟨Z1788,(R Z6885 u70 70),Z1788,Z1788⟩,⟨(R u113 Z2940 113),(R Z7746 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4028 u107 107)⟩,⟨⟨(R Z692 u30 30),Z6014,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2060,(R Z7052 u82 82),Z2060,Z2060⟩,(R u127 Z3253 127),Z4366⟩,⟨⟨(R Z1046 u22 22),Z6566,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2382,(R (R Z7237 u28 28) u82 82),Z2382,Z2382⟩,Z3510,Z4700⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5056 u76 76) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1539 94),(R Z6811 u40 40),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z7590 u40 40),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,Z3847⟩,⟨⟨(R u1 Z414 1),Z5751,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1873,(R (R Z6920 u28 28) u70 70),Z1873,Z1873⟩,⟨(R u106 Z3008 106),(R (R Z7780 u40 40) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z4082 u76 76) u100 100)⟩,⟨⟨(R u79 Z743 79),Z6130,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z7114 u28 28),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u127 (R u112 Z3300 112) 127),Z4524⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z6667 u118 118),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R (R (R Z7276 u40 40) u82 82) u118 118),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3615,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5182 u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z6841 u40 40),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R Z2777 u22 22),(R Z7644 u28 28),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3877⟩,⟨⟨(R u106 Z503 106),(R Z5790 u107 107),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1929,(R Z6992 u70 70),Z1929,Z1929⟩,⟨(R u63 Z3125 63),(R (R Z7828 u40 40) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4148⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z6210 u82 82),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u106 Z2182 106),(R Z7157 u40 40),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3380,(R Z4572 u100 100)⟩,⟨⟨Z1287,(R Z6727 u70 70),Z1287,Z1287⟩,⟨(R u113 Z2533 113),(R Z7330 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3654,(R Z4839 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4859 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1308,Z6732,Z1308,Z1308⟩,⟨(R u113 Z2538 113),(R (R Z7341 u28 28) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3666⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z5473,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6848,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u63 Z2815 63),(R Z7651 u28 28),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3882⟩,⟨⟨(R u15 Z518 15),(R Z5804 u107 107),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1934,(R (R Z6999 u70 70) u118 118),Z1934,Z1934⟩,⟨(R u127 Z3152 127),Z7837,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4158⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6227 u82 82) u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2300,Z7171,Z2300,Z2300⟩,Z3397,(R (R Z4584 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4907 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1382,(R (R Z6752 u28 28) u82 82),Z1382,Z1382⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7416 u40 40) u85 85),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3735⟩,⟨⟨(R u15 Z305 15),Z5556,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u106 Z1755 106),(R Z6868 u40 40),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u88 Z2895 88),(R Z7686 u28 28),(R u88 Z2895 88),(R u88 Z2895 88)⟩,Z3996⟩,⟨⟨(R u79 Z646 79),(R Z5961 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2006,(R (R Z7034 u70 70) u118 118),Z2006,Z2006⟩,(R u63 Z3234 63),Z4328⟩,⟨⟨(R Z966 u84 84),(R Z6482 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2357,(R Z7217 u82 82),Z2357,Z2357⟩,Z3460,Z4638⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5019 u76 76) u100 100) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1480 94),(R Z6783 u85 85),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2652,(R Z7476 u85 85),Z2652,Z2652⟩,Z3814⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5715 u100 100) u124 124),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1814 u100 100),(R (R Z6901 u70 70) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2955 113),(R Z7753 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4042 u124 124)⟩,⟨⟨(R Z719 u70 70),(R Z6031 u70 70),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u112 Z2076 112),(R Z7069 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u127 (R Z3263 u111 111) 127),Z4420⟩,⟨⟨(R Z1153 u24 24),Z6599,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u112 Z2389 112),(R Z7256 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3536,Z4726⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5139,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6819 u28 28),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2706 49),Z7601,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3860⟩,⟨⟨(R u65 Z446 65),(R (R Z5759 u100 100) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1894,(R (R (R Z6934 u28 28) u70 70) u85 85),Z1894,Z1894⟩,⟨(R u63 Z3024 63),(R Z7794 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u79 Z749 79),Z6155,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z2168 106),(R Z7130 u40 40),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3321,Z4542⟩,⟨⟨Z1236,(R Z6711 u118 118),Z1236,Z1236⟩,⟨(R u49 Z2514 49),(R Z7287 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3620,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4865 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 Z1320 94),Z6738,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2543 49),Z7359,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3684⟩,⟨⟨(R u1 Z201 1),(R Z5532 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6853,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2841 127),(R (R Z7660 u28 28) u40 40),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3886⟩,⟨⟨(R u79 Z555 79),Z5815,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1944,(R Z7012 u70 70),Z1944,Z1944⟩,⟨(R u127 Z3166 127),Z7841,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4172⟩,⟨⟨(R Z889 u22 22),Z6291,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2326,(R Z7180 u82 82),Z2326,Z2326⟩,Z3417,Z4592⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4956 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1393,(R (R Z6757 u40 40) u82 82),Z1393,Z1393⟩,⟨(R u49 Z2607 49),(R (R (R Z7427 u28 28) u40 40) u85 85),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3746⟩,⟨⟨(R u15 Z320 15),(R Z5579 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1765,Z6878,Z1765,Z1765⟩,⟨(R Z2906 u118 118),Z7737,(R Z2906 u118 118),(R Z2906 u118 118)⟩,(R Z4010 u100 100)⟩,⟨⟨(R u79 Z659 79),Z5978,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2024 u111 111),(R (R Z7041 u28 28) u82 82),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u63 Z3241 63),Z4338⟩,⟨⟨(R u20 Z974 20),Z6546,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7226 u82 82),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3488,(R Z4676 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5024 u76 76),Z88,Z88⟩,⟨(R u94 Z1529 94),(R Z6787 u85 85),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2664,(R Z7569 u28 28),Z2664,Z2664⟩,Z3827⟩,⟨⟨(R u88 Z389 88),Z5722,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1822,(R (R (R Z6910 u40 40) u70 70) u82 82),Z1822,Z1822⟩,⟨Z2965,(R Z7766 u118 118),Z2965,Z2965⟩,(R Z4052 u76 76)⟩,⟨⟨(R u15 Z731 15),(R (R Z6075 u40 40) u70 70),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2096,(R Z7081 u85 85),Z2096,Z2096⟩,(R u63 Z3268 63),Z4496⟩,⟨⟨(R u88 Z1165 88),Z6627,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7268 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3560,(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5154 u100 100),Z141,Z141⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6823 u28 28),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z7616 u40 40) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3864⟩,⟨⟨(R u65 Z452 65),(R (R Z5766 u100 100) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1911,(R (R Z6972 u28 28) u70 70),Z1911,Z1911⟩,⟨(R u127 Z3062 127),Z7812,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4112 u76 76)⟩,⟨⟨Z758,(R Z6182 u82 82),Z758,Z758⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7142,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3327,Z4550⟩,⟨⟨Z1254,(R Z6718 u70 70),Z1254,Z1254⟩,⟨(R u113 Z2526 113),(R Z7291 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3639,Z4759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4870 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1341,Z6742,Z1341,Z1341⟩,⟨(R u49 Z2547 49),(R Z7380 u40 40),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3701⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z5539,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6859,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2855,(R (R Z7670 u28 28) u40 40),Z2855,Z2855⟩,(R Z3973 u76 76)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5827 u107 107),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1974 u70 70) u118 118),(R (R Z7018 u40 40) u70 70),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,(R Z3199 u30 30),(R Z4184 u124 124)⟩,⟨⟨(R u20 Z924 20),(R (R Z6323 u40 40) u85 85),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2341,(R Z7187 u82 82),Z2341,Z2341⟩,Z3433,(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4977 u76 76) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z6763 u82 82),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2623 113),(R Z7444 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3765⟩,⟨⟨(R u79 Z343 79),(R Z5598 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1785,Z6882,Z1785,Z1785⟩,⟨(R u49 Z2926 49),(R Z7741 u40 40),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4018⟩,⟨⟨Z676,Z5998,Z676,Z676⟩,⟨(R Z2029 u111 111),(R Z7047 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3249 127),Z4358⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z6559,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u112 Z2377 112),(R (R Z7234 u28 28) u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3495,(R (R Z4688 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5030 u76 76) u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6792 u85 85),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7576 u28 28) u118 118),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3831⟩,⟨⟨(R Z401 u70 70),Z5731,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z6915 u70 70) u82 82) u118 118),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2989 u42 42),Z7772,(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u15 Z739 15),(R (R Z6095 u70 70) u118 118),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2107 u42 42),Z7103,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3292 127),Z4518⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6649 u40 40),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u112 (R u108 Z2492 108) 112),(R (R Z7272 u40 40) u82 82),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3591,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5163 u124 124),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6828 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2764,Z7629,Z2764,Z2764⟩,Z3874⟩,⟨⟨(R Z483 u42 42),(R (R Z5786 u100 100) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1922,(R (R Z6979 u28 28) u70 70),Z1922,Z1922⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7819 u40 40),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z6198 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7154 u40 40),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3375,(R Z4558 u100 100)⟩,⟨⟨Z1283,(R Z6723 u70 70),Z1283,Z1283⟩,⟨(R u113 Z2530 113),(R Z7304 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3647,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4891 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1375,Z6747,Z1375,Z1375⟩,⟨(R u49 Z2551 49),(R Z7395 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3716⟩,⟨⟨(R Z270 u22 22),(R Z5543 u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1724,(R Z6863 u40 40),Z1724,Z1724⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7682 u28 28),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3978⟩,⟨⟨Z618,(R (R Z5860 u107 107) u124 124),Z618,Z618⟩,⟨(R Z1998 u40 40),(R Z7023 u70 70),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u94 Z3216 94),Z4316⟩,⟨⟨Z943,Z6435,Z943,Z943⟩,⟨(R Z2345 u111 111),(R (R (R Z7195 u40 40) u82 82) u85 85),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3452,(R Z4626 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5011 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1464,Z6775,Z1464,Z1464⟩,⟨(R u113 Z2634 113),(R (R Z7461 u40 40) u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3773⟩,⟨⟨Z353,(R Z5708 u100 100),Z353,Z353⟩,⟨Z1789,(R (R Z6889 u28 28) u70 70),Z1789,Z1789⟩,⟨(R u113 Z2943 113),(R Z7748 u40 40),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4030⟩,⟨⟨(R Z694 u30 30),Z6018,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u112 Z2064 112),Z7058,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u127 Z3254 127),Z4368⟩,⟨⟨(R Z1048 u22 22),Z6567,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7249 u82 82),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3517,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5104,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z6814,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z7591,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,Z3848⟩,⟨⟨(R u1 Z415 1),(R Z5753 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1879,(R Z6922 u70 70),Z1879,Z1879⟩,⟨(R u106 Z3010 106),(R Z7781 u40 40),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u79 Z744 79),Z6131,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7115 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3317,(R Z4530 u107 107)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z6695 u118 118),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R (R Z7277 u40 40) u82 82),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3616,(R (R Z4745 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5190 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z6844,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R Z2778 u22 22),(R (R Z7645 u28 28) u40 40),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3878⟩,⟨⟨(R u106 Z504 106),Z5793,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1930,(R Z6993 u70 70),Z1930,Z1930⟩,⟨(R u63 Z3127 63),(R Z7829 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4150 u100 100)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z6218 u82 82),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u106 Z2187 106),Z7159,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3392,(R Z4577 u100 100)⟩,⟨⟨Z1288,(R Z6728 u70 70),Z1288,Z1288⟩,⟨(R u113 Z2534 113),(R Z7333 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3656,(R Z4849 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4860 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u94 Z1315 94),(R Z6733 u85 85),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u113 Z2540 113),(R Z7342 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3668⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z5478,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6849 u40 40),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u63 Z2824 63),(R (R Z7653 u28 28) u40 40),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3883⟩,⟨⟨(R u15 Z519 15),(R (R Z5805 u107 107) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1941,(R Z7001 u70 70),Z1941,Z1941⟩,⟨(R u127 Z3153 127),(R Z7838 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4160⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6230 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2312,(R (R Z7173 u82 82) u85 85),Z2312,Z2312⟩,Z3399,(R Z4586 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4910 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1389,(R Z6754 u82 82),Z1389,Z1389⟩,⟨Z2594,(R Z7419 u85 85),Z2594,Z2594⟩,Z3739⟩,⟨⟨(R u15 Z308 15),(R Z5557 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u106 Z1756 106),Z6870,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u88 Z2903 88),(R (R Z7687 u28 28) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z4002⟩,⟨⟨(R u79 Z648 79),(R Z5962 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2007,(R Z7035 u70 70),Z2007,Z2007⟩,(R u63 Z3235 63),(R Z4330 u100 100)⟩,⟨⟨(R Z967 u84 84),(R Z6491 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2358,(R (R Z7220 u40 40) u82 82),Z2358,Z2358⟩,Z3464,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5020 u76 76) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1483 94),(R Z6784 u85 85),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u20 Z2656 20),(R (R Z7486 u85 85) u118 118),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3816⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5716 u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z6905 u28 28) u70 70) u82 82),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u113 Z2956 113),Z7756,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u15 Z727 15),(R (R Z6035 u70 70) u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2079 u100 100),(R (R Z7070 u28 28) u85 85),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3264,Z4470⟩,⟨⟨(R Z1154 u24 24),Z6607,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u112 Z2390 112),(R (R Z7258 u40 40) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3542,Z4728⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5147,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1549 94),(R Z6820 u28 28),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2707 49),Z7608,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3861⟩,⟨⟨(R u65 Z447 65),(R Z5760 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1896,(R (R Z6943 u70 70) u85 85),Z1896,Z1896⟩,⟨(R u63 Z3025 63),Z7795,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u79 Z751 79),Z6159,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2170 106),Z7134,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3324,Z4544⟩,⟨⟨Z1239,(R Z6713 u70 70),Z1239,Z1239⟩,⟨(R u49 Z2518 49),(R (R Z7288 u82 82) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3632,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4866 u100 100) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u94 Z1321 94),Z6739,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u49 Z2544 49),(R Z7360 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3686⟩,⟨⟨(R u1 Z213 1),Z5533,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6854 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),(R Z7663 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3899 u76 76)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5816 u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1951,(R Z7013 u70 70),Z1951,Z1951⟩,⟨Z3175,(R Z7849 u118 118),Z3175,Z3175⟩,Z4178⟩,⟨⟨Z917,(R Z6310 u85 85),Z917,Z917⟩,⟨Z2329,(R (R Z7181 u40 40) u82 82),Z2329,Z2329⟩,Z3418,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4957 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6760 u82 82),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2610 49),(R (R Z7430 u28 28) u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3749⟩,⟨⟨(R u79 Z334 79),(R Z5584 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1770,(R Z6879 u118 118),Z1770,Z1770⟩,⟨Z2912,Z7738,Z2912,Z2912⟩,(R Z4012 u100 100)⟩,⟨⟨(R u79 Z660 79),Z5990,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2025 u111 111),(R Z7043 u82 82),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u63 Z3244 63),Z4340⟩,⟨⟨(R u20 Z980 20),Z6547,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2374 u42 42) u48 48),(R (R Z7228 u28 28) u82 82),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3489,(R Z4682 u107 107)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5026 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z6789 u85 85),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u20 Z2665 20),(R (R Z7571 u28 28) u40 40),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3828⟩,⟨⟨(R u88 Z396 88),(R Z5723 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1828,(R (R Z6911 u70 70) u82 82),Z1828,Z1828⟩,⟨Z2966,Z7767,Z2966,Z2966⟩,(R Z4062 u76 76)⟩,⟨⟨(R u15 Z732 15),(R Z6079 u70 70),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2099,(R Z7095 u28 28),Z2099,Z2099⟩,(R u63 Z3269 63),(R Z4506 u124 124)⟩,⟨⟨(R Z1181 u85 85),(R Z6631 u40 40),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7269 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3561,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z5155 u100 100) u124 124),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6825 u28 28),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R Z7617 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3866⟩,⟨⟨Z459,(R (R Z5776 u100 100) u107 107),Z459,Z459⟩,⟨Z1918,(R (R Z6974 u28 28) u70 70),Z1918,Z1918⟩,⟨(R Z3092 u44 44),(R Z7813 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u15 Z759 15),(R (R Z6186 u28 28) u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7149,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3342,Z4552⟩,⟨⟨Z1259,(R (R Z6719 u28 28) u70 70),Z1259,Z1259⟩,⟨(R u113 Z2527 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3641,Z4765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4874 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1364 u28 28),Z6744,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2548 49),(R (R Z7381 u40 40) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3703⟩,⟨⟨Z256,(R Z5540 u124 124),Z256,Z256⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6860,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2859,(R (R (R Z7671 u28 28) u40 40) u118 118),Z2859,Z2859⟩,(R Z3974 u76 76)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5835 u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z7019 u40 40) u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R Z3200 u30 30),Z4186⟩,⟨⟨(R u20 Z925 20),(R Z6335 u85 85),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z2342 u111 111),(R (R Z7189 u82 82) u85 85),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3434,(R Z4616 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5002 u76 76) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z6764 u85 85),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2624 113),(R (R Z7446 u40 40) u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3767⟩,⟨⟨(R u79 Z344 79),(R Z5667 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1786,(R Z6883 u118 118),Z1786,Z1786⟩,⟨(R u49 Z2927 49),Z7744,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4020⟩,⟨⟨Z682,Z6006,Z682,Z682⟩,⟨(R u112 Z2058 112),(R Z7049 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u127 Z3250 127),(R Z4362 u124 124)⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R Z6562 u118 118),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u112 Z2378 112),(R (R Z7235 u28 28) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3496,(R Z4692 u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5034 u76 76) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z6806 u28 28),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R (R Z2695 u84 84) u124 124),Z7588,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3832⟩,⟨⟨Z406,(R Z5740 u107 107),Z406,Z406⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z6916 u70 70) u82 82),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2990 u42 42),Z7773,(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u15 Z741 15),(R Z6099 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2108 u42 42),Z7104,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 (R u112 Z3293 112) 127),Z4520⟩,⟨⟨(R u88 Z1217 88),(R Z6651 u40 40),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u112 Z2494 112),(R (R Z7274 u40 40) u82 82),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3613,(R (R Z4741 u76 76) u100 100)⟩⟩,⟨⟨⟨Z159,(R Z5178 u107 107),Z159,Z159⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6839,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2767,Z7631,Z2767,Z2767⟩,Z3875⟩,⟨⟨(R Z484 u42 42),(R Z5787 u100 100),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1923,(R (R (R Z6980 u28 28) u70 70) u118 118),Z1923,Z1923⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7822 u40 40),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z4130⟩,⟨⟨(R u15 Z764 15),(R Z6202 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2179 106),(R Z7155 u40 40),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3376,(R Z4560 u100 100)⟩,⟨⟨Z1285,(R (R Z6724 u40 40) u70 70),Z1285,Z1285⟩,⟨(R u113 Z2531 113),Z7322,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3649,(R Z4816 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4892 u107 107) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1376,(R Z6748 u82 82),Z1376,Z1376⟩,⟨(R u113 Z2569 113),Z7396,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3719⟩,⟨⟨(R Z272 u22 22),(R Z5546 u100 100),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1735,(R Z6865 u40 40),Z1735,Z1735⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7683 u28 28) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3980⟩,⟨⟨(R u15 Z621 15),(R Z5872 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2001 u40 40),(R Z7024 u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u94 Z3222 94),Z4318⟩,⟨⟨Z961,Z6438,Z961,Z961⟩,⟨(R Z2347 u111 111),(R (R Z7199 u82 82) u85 85),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3455,(R Z4628 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5012 u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1470 u30 30),(R Z6777 u118 118),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2635 113),(R Z7465 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3774⟩,⟨⟨Z354,(R Z5709 u100 100),Z354,Z354⟩,⟨Z1791,(R Z6891 u70 70),Z1791,Z1791⟩,⟨(R u113 Z2947 113),(R Z7750 u40 40),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4032⟩,⟨⟨(R Z695 u30 30),(R Z6022 u118 118),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u112 Z2065 112),(R Z7061 u40 40),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u127 Z3256 127),(R Z4384 u100 100)⟩,⟨⟨Z1129,Z6590,Z1129,Z1129⟩,⟨(R u112 (R u106 Z2386 106) 112),(R (R Z7250 u40 40) u82 82),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3521,Z4708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5105 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z6815,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z7593,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,Z3849⟩,⟨⟨(R u1 Z424 1),(R (R Z5755 u100 100) u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1880,(R (R Z6925 u40 40) u70 70),Z1880,Z1880⟩,⟨(R Z3013 u124 124),Z7784,(R Z3013 u124 124),(R Z3013 u124 124)⟩,(R Z4086 u76 76)⟩,⟨⟨(R u79 Z745 79),Z6135,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z7116 u28 28) u118 118),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3318,(R Z4532 u107 107)⟩,⟨⟨(R u88 Z1228 88),(R Z6702 u118 118),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7279 u82 82),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3617,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5421 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1629 u28 28) u30 30),Z6845,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R Z2779 u22 22),(R Z7648 u28 28),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3879⟩,⟨⟨(R Z506 u76 76),(R Z5794 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1931,(R (R Z6994 u40 40) u70 70),Z1931,Z1931⟩,⟨(R u63 Z3128 63),(R (R Z7830 u40 40) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4152 u100 100)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z6219 u82 82),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2212 u44 44),Z7160,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3393,(R Z4578 u100 100)⟩,⟨⟨Z1296,(R (R Z6729 u70 70) u118 118),Z1296,Z1296⟩,⟨(R u113 Z2535 113),(R (R Z7336 u28 28) u40 40),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3660,Z4850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18560 ok18560)
